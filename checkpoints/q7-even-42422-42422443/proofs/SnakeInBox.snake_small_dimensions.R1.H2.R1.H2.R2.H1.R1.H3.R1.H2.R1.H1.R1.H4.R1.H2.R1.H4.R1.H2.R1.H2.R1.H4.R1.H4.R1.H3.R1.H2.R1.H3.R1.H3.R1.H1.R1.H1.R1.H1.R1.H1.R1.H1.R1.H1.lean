import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 1564815) (lf 131953073193006) (lf 1564815) (lf 1564815)) (node (lf 61028197556239) (lf 12818645028) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449731119) (lf 8707745989688981749780) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3506545) (lf 10403029131) (lf 10403029131)) (node (lf 1974465) (lf 13825441870) (lf 1974465) (lf 1974465)) (node (lf 8191327264458147414166) (lf 14967046232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 1062968266563715108) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 900825484228100160) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057749) (lf 103358120001544) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105595) (lf 972892974139195448) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 131948912148504) (lf 12550627475) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 122604941836296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 972854491232010252) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 118760544075846) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 102266795671606) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222141603906) (lf 909832140035276850) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723048) (lf 8117540251321749930004) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474236461066) (lf 3375485) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 837769598330101906) (lf 15033401440) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 53332287332377) (lf 1062964973599031378) (lf 53332287332377) (lf 53332287332377)) (node (lf 66527500640313) (lf 118758665027626) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981046451145187346) (lf 85767007469592) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 106115557187741) (lf 8265123235300205346880) (lf 106115557187741) (lf 106115557187741)) (node (lf 123160135155868) (lf 107759119400968) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067521) (lf 882808888037507132) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 12080873500) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745223) (lf 129755190755336) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892551) (lf 111060070252556) (lf 1892551) (lf 1892551)) (node (lf 3162411) (lf 9002983996548232970314) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 10000375941) (lf 10000375941)) (node (lf 1892535) (lf 131953878499386) (lf 1892535) (lf 1892535)) (node (lf 64327672045651) (lf 12617244732) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880243) (lf 108856349229092) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 11677491246) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796951) (lf 105565196484672) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354476007638) (lf 76972793364488) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 115460666966066) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659591) (lf 16107044888) (lf 5838659591) (lf 5838659591)) (node (lf 1581121) (lf 113255335444556) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450662432) (lf 16375513096) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3219847) (lf 972880880585080892) (lf 3219847) (lf 3219847))) (node (node (lf 121508719763613) (lf 1080962877085319196) (lf 121508719763613) (lf 121508719763613)) (node (lf 50033081294923) (lf 1004418175020449804) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 81367618846740) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 990907373722501202) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 13745036271621) (lf 13745036271621)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 14966898758) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205941) (lf 1062957271447273508) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 18143082815497) (lf 79169937670160) (lf 18143082815497) (lf 18143082815497)) (node (lf 1405189058262908952) (lf 1080981570393604182) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8191345281055680184474) (lf 3758391304) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 972885277557686328) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48932092846101) (lf 12080611352) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 1008919572671791182) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 8117513256112264724548) (lf 3375377) (lf 3375377))) (node (node (lf 516123) (lf 1116978477548601372) (lf 516123) (lf 516123)) (node (lf 1053955576127045770) (lf 122607492284452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408012) (lf 945837291111645204) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3522881)))) (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 12483723322) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 860285396771553322) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 891794097059708948) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 16107044948) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777753) (lf 852063) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 134148204068900) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 136349106503696) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 900825486912454720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 891816085010481160) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 1098993765584617528) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 117653516222488) (lf 14698373275) (lf 14698373275)) (node (lf 118211393167559) (lf 12818251784) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 7231970430594467725324) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 134153707094086) (lf 3490077) (lf 3490077)))) (node (node (node (lf 873778601320824964) (lf 3408215) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 303139) (lf 12214501430) (lf 303139) (lf 303139)) (node (lf 102158438020456222074355730) (lf 1062954527366152242) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 9003001981259928535060) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089973376620322962) (lf 7084369475098456277038) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 66526963769417) (lf 120959097700444) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 134151828045866) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339626131) (lf 11677319192) (lf 99516339626131) (lf 99516339626131)) (node (lf 864795044787683484) (lf 109956800544840) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 778331) (lf 13288128520) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 891816087292264508) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 109961632350236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166948361) (lf 105012755988492) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044900) (lf 9396092940) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 129756465823826) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 12885524544) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158293) (lf 13154902084) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 6979780644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 12885450816) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 109963242995784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 81367618715656) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 129754318340146) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 864786790262095896) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 119852807913548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1013431976714764448) (lf 118754235842568) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 1098981670956892220) (lf 3293443) (lf 3293443))) (node (node (lf 121508719730829) (lf 8265042150715703230492) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829174300683) (lf 122604942589964) (lf 58829174300683) (lf 58829174300683)) (node (lf 16846250187) (lf 972858889278357524) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 990910672257384536) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205143286557491204) (lf 3309929) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1433771) (lf 136352864600136) (lf 1433771) (lf 1433771)) (node (lf 48934106587207) (lf 108864469794886) (lf 48934106587207) (lf 48934106587207)) (node (lf 134706416615604) (lf 108858631045156) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1224996691971768328) (lf 85771570872336) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33539064487963) (lf 123157382922336) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 294920) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 1098986069003108408) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054252200188107210772) (lf 105558217064472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97926681079912863791333380) (lf 1117010363385823316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9002677717688710758412) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 8117540277710028996676) (lf 3490065) (lf 3490065))) (node (node (lf 778255) (lf 8265123215508996046876) (lf 778255) (lf 778255)) (node (lf 59928551710789) (lf 107764957872164) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957302051044) (lf 1062930883168108564) (lf 131957302051044) (lf 131957302051044)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3457359) (lf 548883) (lf 548883)) (node (lf 4362346521) (lf 13825900622) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998050958) (lf 11409285162) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 118757188632596) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619602099) (lf 131955757547606) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106603545) (lf 15838576735) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440393833) (lf 972870983906426922) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 1008885487811264528) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 981890277923455040) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 990895278289027080) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 1098999263142838328) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025421) (lf 8322187288) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489772093634) (lf 1564680) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 9002857861673805905932) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1098987168515031110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 160535408844834) (lf 136351656640566) (lf 160535408844834) (lf 160535408844834)) (node (lf 1089988771729391762) (lf 108864469516344) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332403) (lf 93462246801444) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771571798154) (lf 3408255) (lf 85771571798154) (lf 85771571798154)) (node (lf 134702859460757) (lf 1116988373153185838) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048137830297584173128) (lf 666609712007053320) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058410315284696) (lf 107764085456946) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 98966516703378) (lf 12885426200) (lf 98966516703378) (lf 98966516703378)) (node (lf 532543) (lf 963880277192114248) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 1062958370958917640) (lf 1827035) (lf 1827035)) (node (lf 17249018081) (lf 118759872987196) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 117658213859356) (lf 103914386186381) (lf 103914386186381)) (node (lf 12101460469257547055112) (lf 122604942196748) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282196226605860028488) (lf 8707809035685718540300) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522863) (lf 129756868477016) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 4764852231) (lf 4764852231)) (node (lf 102816082649227) (lf 119859653066816) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327403610181) (lf 1004421477313478724) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 972880879511109668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (node (lf 16577388695) (lf 12080611404) (lf 16577388695) (lf 16577388695)) (node (lf 121510733439179) (lf 9932275720) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 12616958008) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 105565196386328) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231151776) (lf 1008923970718318668) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 1062970465587003400) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8707755023276515573828) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 981870486714155036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291179273090748661770) (lf 891817739512496148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 765693304271880212) (lf 1941613) (lf 1941613)) (node (lf 3244349) (lf 1099008059235991656) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1812045835) (lf 3195245) (lf 1812045835) (lf 1812045835)) (node (lf 16040452267) (lf 14362001484) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 1004418179181199434) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 14764703780) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 12080775184) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 9150485880549023481910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 6979616776) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 990902974870536248) (lf 1056887) (lf 1056887))) (node (node (lf 1946378251) (lf 109956263641112) (lf 1946378251) (lf 1946378251)) (node (lf 125357748953282) (lf 1117015860944044116) (lf 125357748953282) (lf 125357748953282)) (node (lf 1089999768121016514) (lf 1062926485121433612) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3277077) (lf 990899677141106756) (lf 3277077) (lf 3277077))) (node (node (lf 1319055) (lf 102266258800686) (lf 1319055) (lf 1319055)) (node (lf 59928551710733) (lf 122609103093796) (lf 59928551710733) (lf 59928551710733)) (node (lf 16108069092) (lf 7969840197942238478356) (lf 16108069092) (lf 16108069092)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 6510092321) (lf 15033860192) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 1098983323848310826) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 134150351650836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143932939) (lf 3506553) (lf 42333143932939) (lf 42333143932939)) (node (lf 133603213615283) (lf 136354072559706) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106505241) (lf 16375513183) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077785) (lf 108863060230186) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46731190542357) (lf 1008885489690476560) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656265465914) (lf 963875879145603136) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 123709890977949) (lf 909834881834975240) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 7305793462074738245692) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 1080987063388209176) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646665) (lf 120952453586952) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8707745985290935238668) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 120959835799626) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3293529) (lf 4630618117) (lf 4630618117)) (node (lf 1499311) (lf 12482871354) (lf 1499311) (lf 1499311)) (node (lf 48933972369477) (lf 12818645048) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846332147) (lf 11945787428) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3539327) (lf 1140973579) (lf 1140973579)) (node (lf 134152566751380) (lf 900819993112412214) (lf 134152566751380) (lf 134152566751380)) (node (lf 136904298930391) (lf 891789696731021320) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754200477912) (lf 8117459203021131530290) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1677910035) (lf 688152) (lf 1677910035) (lf 1677910035)) (node (lf 1581247) (lf 109959484964936) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 14496235528) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17248821441) (lf 134153036005436) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638229) (lf 136349911810076) (lf 103914654638229) (lf 103914654638229)) (node (lf 118760746303684) (lf 1004413776973873164) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 9002983962463372509196) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 134155183489116) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124075) (lf 12885917760) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995510293) (lf 909835989198389318) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 945863679390810148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892968591) (lf 109956800512035) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 123157382692948) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 81370839941128) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 1098981670956531768) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 18143619751945) (lf 12080283672) (lf 18143619751945) (lf 18143619751945)) (node (lf 680003) (lf 123153624596556) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1099008059235991560) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 120959433146436) (lf 3195149) (lf 3195149))) (node (node (lf 270351) (lf 8043708243428550230044) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 14966489108) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 97866467393556) (lf 68727060930637) (lf 68727060930637)) (lf 3408193))) (node (node (node (lf 2885902347) (lf 3375473) (lf 2885902347) (lf 2885902347)) (node (lf 1974447) (lf 16643981388) (lf 1974447) (lf 1974447)) (node (lf 119311441649815) (lf 14093639762) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 990907372917112868) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 109960827043856) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393267) (lf 8855446061760190873654) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605901) (lf 11408850952) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 14764703800) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 113254932774936) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1008926171620704346) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 846753699786588172) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 1098986069003403332) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 11677630510) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 115461539381284) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 7748515297854340235284) (lf 7584211023) (lf 7584211023)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 8191210140627507527822) (lf 136351119769646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 129755190755364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 9002893894868871446548) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3539313) (lf 11476770955) (lf 11476770955)) (node (lf 1974417) (lf 14362001492) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571222) (lf 14764728412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 1098997064119549988) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 119856431841296) (lf 14161191059) (lf 14161191059)) (node (lf 138001260044443) (lf 8265042170506912530496) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 458760) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105591) (lf 990907372917112888) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 136347495530520) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 12818087944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 76972793724940) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 120959567364166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 105565330604086) (lf 15100813457) (lf 15100813457)) (node (lf 102157552558725185994768402) (lf 11946156082) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200706664) (lf 972858890352525332) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1089973376620331187) (lf 136355548954736) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 66526426865737) (lf 1098993770618060882) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943320) (lf 120957688315946) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981044251920580612) (lf 927827290380009496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399665309) (lf 981890280205271104) (lf 103916399665309) (lf 103916399665309)) (node (lf 14832844956) (lf 1062957271447273480) (lf 14832844956) (lf 14832844956)) (node (lf 8658034801) (lf 8707746011679214305340) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 100066027552796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48933166964745) (lf 134153237331976) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 115458116829196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 118761349382226) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 126456052433030) (lf 136351925076026) (lf 126456052433030) (lf 126456052433030)) (node (lf 51132995624981) (lf 105015977771068) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 458788) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 1474595) (lf 5301723147) (lf 5301723147)) (node (lf 65424767508531) (lf 105565196550208) (lf 65424767508531) (lf 65424767508531)) (node (lf 136354006221000) (lf 1062926485121237000) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 118759201898546) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 16643981336) (lf 5838921751) (lf 5838921751)) (node (lf 11806208975238779568160) (lf 963883575726948428) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345474265) (lf 990907372917112840) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227907) (lf 8707836083671761879100) (lf 3227907) (lf 3227907))) (node (node (lf 103914386137229) (lf 7379562406379015110684) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829174317131) (lf 1004421473555382284) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906726059) (lf 882786895388770324) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 9003002015344788996178) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 40133852274697) (lf 40133852274697)) (node (lf 1360147564766552106) (lf 119860189937736) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 102762974726248130400632852) (lf 945864786217418822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136355885498596) (lf 1098986069003108388) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1224988445433233416) (lf 927820693310210064) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1405189058732695576) (lf 117659824783446) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029675162) (lf 107756703219720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 990899676335603768) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338296188937) (lf 900819985864507416) (lf 31338296188937) (lf 31338296188937)) (node (lf 1613893) (lf 1117005965339295822) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 7748299120674179547148) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 945863680867319876) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 85770229153820) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 12818251812) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590604) (lf 972858889278521364) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3547567)))) (node (node (node (node (lf 155655) (lf 3359055) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 12886376512) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717199) (lf 891817740988891178) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 111060607123476) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 11289668611578869858322) (lf 16643981396) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348821) (lf 1826920) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 1099008059235991588) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 9664692240) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 927847081589702720) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 12616957960) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056439) (lf 118754235842616) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 119852807913496) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 107764957872136) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 103363488743436) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 8117513257211776352326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 117659958689846) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 1098983324385181746) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1062930883168501780) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 3539325) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915996995733) (lf 8855274920576303972398) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287234073) (lf 129755190755432) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955257345633878072) (lf 1098971775352242218) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99516339626117) (lf 1474584) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565801365660) (lf 963880277192048712) (lf 105565801365660) (lf 105565801365660)) (node (lf 778327) (lf 972886377069330440) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 111063291478076) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 10469605404) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 122604942032908) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 129751768203276) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440943) (lf 134154512400466) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380318601250) (lf 113262583201856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51133264076869) (lf 13154115652) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 129749620293668) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 13423370312) (lf 9731956875) (lf 9731956875)) (node (lf 11437512784544570728470) (lf 109963243061320) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 104576584825608357357961290) (lf 846758097832804360) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 134152364916786) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 1080959575597105176) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 123151745450060) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9445746397716005191840) (lf 1062968266563715080) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3318163) (lf 9003074060844199149628) (lf 3318163) (lf 3318163))) (node (node (lf 6936696433977169445004) (lf 900805695703154716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979607051) (lf 1062972117002059788) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250155) (lf 990873288056274964) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 1062968266563846232) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143287027277830) (lf 3342697) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452175) (lf 13422788680) (lf 11745452175) (lf 11745452175)) (node (lf 103366625961301253300994070) (lf 1098987173548294214) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136355885383860) (lf 13556596772) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 9731956877) (lf 7084252365015470014480) (lf 9731956877) (lf 9731956877)) (node (lf 33539064422427) (lf 7379562420672666271798) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817045) (lf 115454224138248) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 13288128568) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 963875879145439256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681115941660810297348) (lf 1008926169741606996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 76969572335628) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 972885278631592004) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 981870488995971100) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 42336231399437) (lf 122608700391460) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302051044) (lf 1098959680723943444) (lf 131957302051044) (lf 131957302051044)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1474644) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998018190) (lf 14966669354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 120956211920916) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 100617462112403) (lf 136353804124246) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769431) (lf 15839518828) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393785) (lf 8117414162626811232298) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496403) (lf 79173159321616) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311931) (lf 1008911876090331200) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121531399715726983244) (lf 103361072824328) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023615) (lf 129749620686904) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 1008923970718318616) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 778248) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 107761535320076) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 9003074066341757288518) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 12214829110) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970752647314) (lf 1564728) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 11408850980) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 3441023) (lf 85771370446980) (lf 85771370446980)) (node (lf 103366241173652) (lf 9150593962542034059310) (lf 103366241173652) (lf 103366241173652)) (node (lf 103971162662587912732344344) (lf 76968229961736) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140754200477940) (lf 8707746006181656166450) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 98966046916740) (lf 13422362648) (lf 98966046916740) (lf 98966046916740)) (node (lf 516155) (lf 981894675970031688) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 13556596744) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 120958896275516) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502125765) (lf 891817738975625228) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 9002956940865608237068) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 134154915053656) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 129205167055019) (lf 123158187999296) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933972254741) (lf 107764958167108) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389332) (lf 1062952873400696868) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 1080959575597105187) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161174) (lf 113261777944654) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139091) (lf 945837291111350280) (lf 138003542139091) (lf 138003542139091)) (node (lf 1130536563082215610) (lf 945859281344233528) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 31337759301653) (lf 109963242962968) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 1008926169741606988) (lf 565315) (lf 565315)) (node (lf 876645) (lf 1098999263142838280) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 111063828348996) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 1008892084881031196) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233316286277107722) (lf 909832138022010900) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930667) (lf 7231889370199221420052) (lf 68727060930667) (lf 68727060930667)) (lf 3277117))) (node (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 16040452239) (lf 14630469708) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415315) (lf 1004421477716131914) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 852004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 100065222246416) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 1116992771199696950) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 129749620129800) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 1062960569982206008) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 109956800512024) (lf 3959660571) (lf 3959660571)) (node (lf 109964384813188) (lf 123153624596564) (lf 109964384813188) (lf 109964384813188)) (node (lf 1876069) (lf 93467883945996) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 8707854102468317904964) (lf 3293461) (lf 3293461))) (node (node (lf 1564833) (lf 105564793733166) (lf 1564833) (lf 1564833)) (node (lf 59929625468997) (lf 1564708) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 9002857866071852417044) (lf 1957999) (lf 1957999)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 16107602032) (lf 10805813393) (lf 10805813393)) (node (lf 63227757764691) (lf 882810542271004722) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084186217) (lf 8117513229723985657876) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 14630748250) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 16376389748) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077753) (lf 111062083518506) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46730922074117) (lf 10469212184) (lf 46730922074117) (lf 46730922074117)) (node (lf 1423205656064114716) (lf 1116998268757901376) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15034196186) (lf 13153894408) (lf 15034196186) (lf 15034196186)) (node (lf 8658067577) (lf 107764756545596) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 1117015860944044056) (lf 51131384569877) (lf 51131384569877)) (node (lf 48933166964805) (lf 120959097602056) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958119) (lf 9002893890470824935436) (lf 1958119) (lf 1958119)) (node (lf 3260709) (lf 13556842570) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 1433735) (lf 113262180548666) (lf 1433735) (lf 1433735)) (node (lf 64327403610195) (lf 129755190755384) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662547) (lf 990889780730806308) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 548888) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675319574676) (lf 1116992775226589238) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136903762043081) (lf 909804095508938760) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200461528) (lf 111062620389426) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1677910023) (lf 14362001432) (lf 1677910023) (lf 1677910023)) (node (lf 1564859) (lf 9150548940839411433544) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 14764703752) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 945859282820808764) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 10469998620) (lf 121506840682645) (lf 121506840682645)) (node (lf 14497161414) (lf 9395757068) (lf 14497161414) (lf 14497161414)) (node (lf 109412288176133265261412394) (lf 9003001976861882023948) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309875) (lf 15838576744) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1630343) (lf 3260771) (lf 1630343) (lf 1630343)) (node (lf 128654538793098) (lf 13422395464) (lf 128654538793098) (lf 128654538793098)) (node (lf 64327672045589) (lf 909835982755938374) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 972885277557686308) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7600842263877932630150) (lf 702640708586242064) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524816023577) (lf 131953475846228) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 1062930883167813640) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 909834881834975288) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338296188949) (lf 117659824472088) (lf 31338296188949) (lf 31338296188949)) (node (lf 1614019) (lf 136347764326476) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 666609713080860684) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 13154189380) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 8265069172313467502620) (lf 778273) (lf 778273)) (node (lf 129206509461643) (lf 105013293416468) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630630988) (lf 846758097833099284) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440961))) (node (node (node (lf 5033517067) (lf 3441009) (lf 5033517067) (lf 5033517067)) (node (lf 12953444497) (lf 1015884) (lf 12953444497) (lf 12953444497)) (node (lf 135804116164807) (lf 14966997074) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 115455700910116) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 9664299024) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 102260219150394) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 972870983906312200) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 852024) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 5637767192) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 1080987064193646688) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 882782497342423052) (lf 7047258149) (lf 7047258149)) (node (lf 3473689) (lf 9003074065242245660740) (lf 3473689) (lf 3473689))) (node (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 12249052438445024641036) (lf 122609640030244) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584210991) (lf 7969876226739257507860) (lf 7584210991) (lf 7584210991)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 11677958190) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 129757338239012) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3424627) (lf 13624254603) (lf 13624254603)) (node (lf 131954281660560) (lf 14630469716) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061472918) (lf 14967079004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 1098999263142838308) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 123154966773776) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 8855337980866691924032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057741) (lf 129749620293640) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105583) (lf 115455700910136) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 8322121752) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 105014769303560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 1062926485121597452) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 13288407110) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 109963377180726) (lf 15101075617) (lf 15101075617)) (node (lf 102158438002440724053245970) (lf 945860937054306354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 8707836061681529323540) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1089971177462849682) (lf 16107143280) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972287513) (lf 1099000918718709842) (lf 48933972287513) (lf 48933972287513)) (node (lf 113643749955258445950812216) (lf 11409358890) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 1008892084880637976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115557138589) (lf 1008911877969543232) (lf 106115557138589) (lf 106115557138589)) (node (lf 15034196124) (lf 1098986069003108360) (lf 15034196124) (lf 15034196124)) (node (lf 8658034785) (lf 9002893916859104002108) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 102265050841116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 860268902083624972) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 118756651761676) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244331) (lf 120960372670546) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 12483264570) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 891820491177246788) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 115454224302116) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 1474627) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508503) (lf 1080969475765698624) (lf 65424767508503) (lf 65424767508503)) (node (lf 136354476007624) (lf 81366276538376) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255266875) (lf 120958225186866) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159251) (lf 1015832) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601592) (lf 1117005965339246668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709890961569) (lf 1098993765584617480) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260675) (lf 9002983988851651575868) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 8265006121918684200988) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 1004423672578670604) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 9932406804) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 1062964968028962898) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 123158724870216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400518164) (lf 990900782491205702) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136355885498548) (lf 13288128548) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1224996691971784716) (lf 79170474541072) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1531963) (lf 1008926175378800730) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 108856349065224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 107759119401016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 100060658843672) (lf 48932092846089) (lf 48932092846089)) (node (lf 46734412161093) (lf 981902372551442516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 7969660049559096819724) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 8707809066472044118084) (lf 3440913) (lf 3440913))) (node (node (lf 516119) (lf 8043744272225569259548) (lf 516119) (lf 516119)) (node (lf 8634058124478159274122) (lf 105015977410596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358860) (lf 990873288056438804) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178821)))) (node (node (node (node (lf 286727) (lf 3408207) (lf 286727) (lf 286727)) (node (lf 6509830173) (lf 13423247432) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998051014) (lf 891806191083634730) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 909808495569223700) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (node (lf 11289920813158002606098) (lf 1015892) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106603593) (lf 15838576703) (lf 48934106603593) (lf 48934106603593)) (node (lf 9150697582724241866934) (lf 882798990016839722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 8265006115321614434320) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 105558754033728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 945859281344233480) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056431) (lf 1098997064119550008) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 123151745450008) (lf 15944730714125) (lf 15944730714125)) (node (lf 113812943986823) (lf 108864469516296) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 7969840193544191967244) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 972886378143219782) (lf 3359007) (lf 3359007)))) (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 123157516910646) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 107764957872184) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679251) (lf 1098959680724336660) (lf 7852679251) (lf 7852679251))) (node (node (lf 702640716170477700) (lf 3359103) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702859460787) (lf 864786791067549742) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769369) (lf 134153237332072) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905775554777) (lf 11945836594) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 810733704834072708) (lf 12214255640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916332548252) (lf 1008916274136842312) (lf 103916332548252) (lf 103916332548252)) (node (lf 778319) (lf 990900775847247880) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 9002920938456868274236) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386186389) (lf 113260167282716) (lf 103914386186389) (lf 103914386186389)) (node (lf 57730333745161) (lf 860280996711710732) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 134149814779916) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457327) (lf 120960775323736) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1543577607) (lf 1543577607)) (node (lf 10994736874783047434250) (lf 12885590080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672078421) (lf 14966882372) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867123) (lf 134148203675684) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 688195) (lf 9731956871) (lf 9731956871)) (node (lf 12282388631) (lf 12080283724) (lf 12282388631) (lf 12282388631)) (node (lf 104576584825608357357961242) (lf 882786895388639240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 8117540267814424346674) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 100067638165528) (lf 14429905047) (lf 14429905047)) (node (lf 12953559201) (lf 136347495596108) (lf 12953559201) (lf 12953559201)) (node (lf 1153045214564941984) (lf 1098997064119549960) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 85767544733724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385855918146) (lf 105013292859412) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15772246187) (lf 81370840072212) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 9003074076237361938520) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143287027277828) (lf 3539307) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433743) (lf 13825065036) (lf 1433743) (lf 1433743)) (node (lf 103367511432038939215151126) (lf 13556768842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 14093533220) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 8264843985735028801552) (lf 10805715085) (lf 10805715085)) (node (lf 67624059232299) (lf 864791189114060854) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555817037) (lf 118753161674760) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672121417788) (lf 1062958370958917688) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107194376) (lf 1008911876090232856) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97926681115943859833552900) (lf 1117012562409111636) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 882782497342259212) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 8707836088069808390212) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 12081020974) (lf 1319067) (lf 1319067)) (node (lf 59929625469003) (lf 108864469516324) (lf 59929625469003) (lf 59929625469003)) (node (lf 16108069098) (lf 7231970434992514236436) (lf 16108069098) (lf 16108069098)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1106053) (lf 1106053)) (node (lf 4362346513) (lf 14362771542) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092016033906830) (lf 105014769811498) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 9932963860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 3424633) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945179827) (lf 123159932829786) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348761) (lf 16375513151) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528440295481) (lf 107763548586026) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46730922074131) (lf 8265123208911926280208) (lf 46730922074131) (lf 46730922074131)) (node (lf 68723570860061) (lf 1116998268757835840) (lf 68723570860061) (lf 68723570860061)) (node (lf 105180088500219139439820828) (lf 1062952873400696840) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1958079) (lf 134148204068920) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 1117010363385823256) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 1826824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 7748515293456293724172) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 115462277578826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 105565599039546) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929206034056095482002) (lf 778296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111830139851395719213236274) (lf 1062942977795899428) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 85771571798148) (lf 3473791) (lf 85771571798148) (lf 85771571798148)) (node (lf 134153036538034) (lf 837769598329110582) (lf 134153036538034) (lf 134153036538034)) (node (lf 103972048137830297584173080) (lf 846753699786227720) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1153058410315284696) (lf 7453376416366379712562) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 810733704834072708) (lf 622616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 1008916274136907848) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 111057654333448) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 12617318460) (lf 17248952545) (lf 17248952545))) (node (node (lf 121508719730843) (lf 123155772080156) (lf 121508719730843) (lf 121508719730843)) (node (lf 118760746303684) (lf 1004411577950584844) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 8117540246923703418892) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 14764802140) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 131954281152576) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327403610133) (lf 1098986074036666436) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250681444) (lf 891820483057057828) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 1080959575597277230) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558553) (lf 117659824472148) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 972858889278226440) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 972880879511109688) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48929945346069) (lf 12080218136) (lf 48929945346069) (lf 48929945346069)) (node (lf 581699) (lf 119855089664076) (lf 581699) (lf 581699)) (node (lf 942181) (lf 129749620686856) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 115461874925636) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 85770229088284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99740291233317385788735498) (lf 12819005460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722712141) (lf 93468420816916) (lf 62129722712141) (lf 62129722712141)) (lf 3350935))) (node (node (node (lf 5033271307) (lf 3342701) (lf 5033271307) (lf 5033271307)) (node (lf 1581231) (lf 15033172044) (lf 1581231) (lf 1581231)) (node (lf 119311441748119) (lf 111063493050442) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 15838576676) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 102264245534736) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 963870381587464246) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 93462246801416) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 14093533240) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 963880277192015896) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 136347764326484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 6936777489418304241676) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 9003002007648207601732) (lf 3326229) (lf 3326229))) (node (node (lf 1826977) (lf 109962840309806) (lf 1826977) (lf 1826977)) (node (lf 51132458639373) (lf 778276) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211051) (lf 7305793440084505690132) (lf 7584211051) (lf 7584211051)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 16644472952) (lf 12953329821) (lf 12953329821)) (node (lf 63228026200147) (lf 891817741525762098) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657386792662171752) (lf 945837292588253204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 131956428636256) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287332425) (lf 1004421478253002834) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528305946681) (lf 8117477213021594533930) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182728842672787832836) (lf 98966515712024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656265465884) (lf 105561438453824) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 123160135155868) (lf 945863679390810120) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067569) (lf 7748515319844572790844) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569869) (lf 136347764326424) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259987013) (lf 120952655151112) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 108861046964236) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 129755928952906) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 1892527) (lf 12482936890) (lf 1892527) (lf 1892527)) (node (lf 48933972369429) (lf 891817742196850748) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 103358120001572) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 123151745310744) (lf 3154255887) (lf 3154255887)) (node (lf 134153036538004) (lf 864793395116638266) (lf 134153036538004) (lf 134153036538004)) (node (lf 136904298930377) (lf 9395339272) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056315) (lf 7969903264829696196658) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 14630469656) (lf 3691192343) (lf 3691192343)) (node (lf 1564855) (lf 8855446071655795523656) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 851976) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 9002956967253887303740) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638221) (lf 98966516105244) (lf 103914654638221) (lf 103914654638221)) (node (lf 14497161412) (lf 9396019212) (lf 14497161412) (lf 14497161412)) (node (lf 16040960235) (lf 1062926485121990668) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 16375513192) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 13745036271623) (lf 13745036271623)) (node (lf 128655344099466) (lf 113263120072776) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327135043605) (lf 13289119814) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 990899676335603748) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1187857) (lf 9663873040) (lf 1187857) (lf 1187857)) (node (lf 1405158271937331224) (lf 12080611412) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 138003407790235) (lf 1098959680723648520) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 13153894456) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31337759285257) (lf 131953475846168) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 963883575726997582) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 6936642381429482881036) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 981870486714220572) (lf 221207) (lf 221207)) (node (lf 1053962173398212802) (lf 1062954525352886292) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 882786895388934164) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 80396297311661228071944203) (lf 3457393) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 16174817455) (lf 131955220676686) (lf 16174817455) (lf 16174817455)) (node (lf 118211661586583) (lf 14496235583) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 1098993765584617508) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 1116994970222952506) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 990885382684229640) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 15838576696) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 117653516156952) (lf 12550643867) (lf 12550643867)) (node (lf 56630687948871) (lf 1117024657305698416) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852630117) (lf 909804095509299212) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 111063962566726) (lf 3490073) (lf 3490073))) (node (node (lf 1826971) (lf 119858445107246) (lf 1826971) (lf 1826971)) (node (lf 12249124504285601153036) (lf 120959097602084) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960527) (lf 8117450179329202356244) (lf 7449960527) (lf 7449960527)) (lf 3424585))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 12215287862) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717255) (lf 134153237332004) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 8117459186528457113620) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 15033172052) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1564776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 129749620686884) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 131951059927056) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 9150485886046581620800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 882808885621522440) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105567) (lf 1062964968028782648) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1008919572671741976) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 105015306240008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 1098955282677432332) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 129755660517446) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 1008911880453062800) (lf 12214435894) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102158438020455122562727954) (lf 105015306682418) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 990873288862040084) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720907) (lf 3441021) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376486105234) (lf 16644014200) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 66526426865689) (lf 1099000919121363032) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 129753781469226) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182981046451145187332) (lf 85770228695064) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105565801365684) (lf 1116998269026631744) (lf 105565801365684) (lf 105565801365684)) (node (lf 794719) (lf 909835981346619400) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 108864268189756) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663780156267462668) (lf 105563585773596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745221) (lf 1004384090159480844) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642313) (lf 120955675049996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309867) (lf 14093713490) (lf 3309867) (lf 3309867)))) (node (node (node (lf 107762072780933) (lf 3318163) (lf 107762072780933) (lf 107762072780933)) (node (lf 58827831861259) (lf 109964048269376) (lf 58827831861259) (lf 58827831861259)) (node (lf 46734814781461) (lf 13153894463) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 118753161838628) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 12885426211) (lf 5301723143) (lf 5301723143)) (node (lf 11437260579666835947542) (lf 1116998272784728128) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1794139) (lf 765693303332175880) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 11946229810) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 819750793317302296) (lf 14429642899) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 117653516222540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564942040) (lf 990910671452045320) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3285391) (lf 1062952873401057340) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 900805692481929244) (lf 121508719730837) (lf 121508719730837)) (node (lf 50033081278475) (lf 105012756545548) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 945837291111481364) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 1098993765584797778) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205138888510980100) (lf 3260777) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1360147564766552078) (lf 131954818023496) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 1761367) (lf 990900776048754758) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 945864778902454308) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784712) (lf 1008885487810838544) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064487979) (lf 119858848039002) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 111055640756232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1062957271447273528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054144109948558278664) (lf 900825483422728216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97926681115943860034904130) (lf 1008923970718318676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 8117234002149041668108) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 9002956971651933814852) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 8265105201110486532124) (lf 778263) (lf 778263)) (node (lf 51132458688581) (lf 122608163455012) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957302051044) (lf 81370840236052) (lf 131957302051044) (lf 131957302051044)) (lf 3195205)))) (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 2214797329) (lf 1474636) (lf 2214797329) (lf 2214797329)) (node (lf 999912930287337614) (lf 909832139498405930) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 115458653700116) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357025861650) (lf 123159664394326) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526426882133) (lf 15839256684) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 11408965674) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 981863889644388368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 963875879145537600) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 972880879511109640) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 1062970465587003448) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025429) (lf 136347495596056) (lf 33537051025429) (lf 33537051025429)) (node (lf 118211393151111) (lf 111063492804616) (lf 118211393151111) (lf 118211393151111)) (node (lf 134156258156740) (lf 846753702739410956) (lf 134156258156740) (lf 134156258156740)) (node (lf 3473695) (lf 1062958370959196230) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 160531180961796) (lf 131953610063926) (lf 160531180961796) (lf 160531180961796)) (node (lf 981902380672499858) (lf 122608700391480) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679219) (lf 9003074038853966594068) (lf 7852679219) (lf 7852679219))) (node (node (lf 79174300680324) (lf 3383707) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702322573461) (lf 963865983540887598) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426767385) (lf 1099008064269221996) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956283609) (lf 103366038880306) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 12482723864) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801316508) (lf 109959484899400) (lf 105565801316508) (lf 105565801316508)) (node (lf 1843423) (lf 108858631045128) (lf 1843423) (lf 1843423)) (node (lf 17249018097) (lf 115461338054716) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230805) (lf 10469670940) (lf 121506572230805) (lf 121506572230805)) (node (lf 12101532535098123534404) (lf 860285394758287372) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196226605860044872) (lf 8117513225325939146764) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506479) (lf 14496366680) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 117660629778496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133264076821) (lf 1004418178778546244) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306159701) (lf 12616957988) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892722831) (lf 15033172003) (lf 13892722831) (lf 13892722831)) (node (lf 16577388723) (lf 123157382692940) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608357357895706) (lf 891794094777597960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 882808885621522488) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 102266661453848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559293) (lf 8322187340) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564909216) (lf 120953259130888) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 963856087936237596) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99739700883462732043010058) (lf 882810540257738772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224444023324234301610) (lf 1098959680723779604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 1098999263142936668) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3178861) (lf 1138699) (lf 1138699)) (node (lf 1958063) (lf 688204) (lf 1958063) (lf 1958063)) (node (lf 103367511432038939215052822) (lf 14966931530) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 14496235556) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662170764) (lf 95667175669776) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439015923739) (lf 7896107283534492270646) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 120952453365768) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 13556596792) (lf 1056891) (lf 1056891))) (node (node (lf 1269787) (lf 1116998268757737496) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 119855089664084) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 9395535884) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 9002983993249698086980) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 100067235512366) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 111063492804644) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906717924) (lf 103364025614356) (lf 15906717924) (lf 15906717924)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 1138821) (lf 1138821)) (node (lf 6509830161) (lf 14631207002) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 1062954526829281322) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 129752305074196) (lf 1974385) (lf 1974385))) (node (node (lf 42332338626571) (lf 3449251) (lf 42332338626571) (lf 42332338626571)) (node (lf 102816485367955) (lf 131956025983066) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882121) (lf 16376127604) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926621122617) (lf 8707746001783609655338) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 15944596496389) (lf 981863891926204432) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311901) (lf 105561438388288) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726917660) (lf 891820483057057800) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 9445859000902036996286) (lf 1099008059235991608) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 1008926169741606936) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489704943750) (lf 115461539381256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 882782499758440460) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 118760812511306) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 109963645616186) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51133264076883) (lf 1826872) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 909824986230177828) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 864791196093382710) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709622509769) (lf 882782497342062600) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905708437720) (lf 108863597101106) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 98966516703364) (lf 13825064984) (lf 98966516703364) (lf 98966516703364)) (node (lf 516143) (lf 1117002666804412488) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 14093533192) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 129754989428796) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490503876) (lf 909832137485139980) (lf 13490503876) (lf 13490503876)) (node (lf 7315742763) (lf 972854492306014220) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 129757136912476) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1237127) (lf 3162467) (lf 1237127) (lf 1237127)) (node (lf 102266259726474) (lf 136352327729216) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327672045637) (lf 1099000917779185732) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 13153894436) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892706439) (lf 119858847760419) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 119858847760468) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 990873288056143880) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084797) (lf 103361072824376) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759301641) (lf 113261777895448) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 1117015860944044108) (lf 614467) (lf 614467)) (node (lf 876647) (lf 134148204068872) (lf 876647) (lf 876647)) (node (lf 3522827) (lf 118760409858116) (lf 3522827) (lf 3522827))) (node (node (lf 270363) (lf 7896134290838605381660) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 9932890132) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 7969759133148945661972) (lf 68727060930661) (lf 68727060930661)) (lf 3375425))) (node (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 1433745) (lf 16107044940) (lf 1433745) (lf 1433745)) (node (lf 135804250415303) (lf 1062960575552520266) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 16375513124) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 8265105215404137693238) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294557) (lf 882798990016725000) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 14496235576) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 1117002666804314136) (lf 6107389979) (lf 6107389979)) (node (lf 125357547602052) (lf 9150593984532266614870) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852597349) (lf 97865930522636) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 1062957271447568452) (lf 3375385) (lf 3375385))) (node (node (lf 1269911) (lf 11677564974) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 1826852) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 1474684) (lf 15100813469) (lf 15100813469)) (node (lf 50033618214931) (lf 891810589130145842) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200723052) (lf 9002956945263654748180) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133602945163411) (lf 136354475212896) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769429) (lf 1004423677276291154) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621024313) (lf 115460130095146) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 83418980732527781374738436) (lf 864776894657298456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115557187765) (lf 9150548936441364922432) (lf 106115557187765) (lf 106115557187765)) (node (lf 123160135155868) (lf 972885277557686280) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067553) (lf 7969876248729490063420) (lf 8658067553) (lf 8658067553))) (node (node (lf 85835946946058649289785356) (lf 95667980976156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 40136939708425) (lf 12818645000) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 8707754992490189996044) (lf 2023655) (lf 2023655)) (node (lf 3326245) (lf 134153975529546) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 1499271) (lf 123157785346106) (lf 1499271) (lf 1499271)) (node (lf 51132995625029) (lf 891816086688284732) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880275) (lf 107756703383588) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 11677319203) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 900825490670551104) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 990868890009567240) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615731) (lf 909824988243640370) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838675991) (lf 15033171992) (lf 5838675991) (lf 5838675991)) (node (lf 1564847) (lf 1008916276016054344) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 15838576648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195139) (lf 8117540273311982485564) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 98966516170780) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663051) (lf 14966423564) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1098955282677825548) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 134156257230956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209159) (lf 3342691) (lf 40133852209159) (lf 40133852209159)) (node (lf 1053944579064422538) (lf 13422461000) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102762974726248130400632900) (lf 13288333382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320629) (lf 107759119400996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9346855575561) (lf 864770297587499024) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405189058732695606) (lf 981902378591273046) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675210) (lf 93461307228168) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492541) (lf 945863679390810168) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 48929945329673) (lf 136351522422808) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 981897974504915022) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 7231790286609372577804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 134153572876356) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 1008892084881096732) (lf 221199) (lf 221199)) (node (lf 981897982089117834) (lf 105015306240036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144652) (lf 9932570644) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506497))) (node (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 1581201) (lf 136353267253326) (lf 1581201) (lf 1581201)) (node (lf 9076798002144061571270) (lf 14496292952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 118754235842596) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 9664364560) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 900825483691229248) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 11945787400) (lf 53332555767885) (lf 53332555767885)) (node (lf 115457138689183988937637950) (lf 16375513144) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 123151745384472) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 105012755791880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 9395699724) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 115462009143366) (lf 3522841) (lf 3522841))) (node (node (lf 1237135) (lf 123156980039726) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 122610311200804) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 882786897804951572) (lf 7449927727) (lf 7449927727)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p30950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152629785488a8f14bc2a3454d8a5e153206ac35d01a9432e1b090caa03714cc80d502b867a40aa87bc0451fe943d60e38130a1e705a4878c84d0ef3225c3bc50ef9c7e117472650ed8a024342722ce45007a03dc09290b106d520be429882e8f7f225c3df50eb84d6021c12d50e98ee62232873c59f0d6543962c5837684e71c5c139820281ab016c2d0839681a30354068802886d70d4c1b550e38a4e1cb429e50e1a1b218a2218c3610861437e0b981a29ec311247b050dd841a21540d1878b8fc61e2a868c21921a1436e0bb86c708321332861d0c31cb2370c2218e5c8a83149c2a04993894e127c2478992a1b318143018570a1af213444ac89711293446293820d0a0614f265accb51a22066c0ce8cb09a23335c0cb8cbe996b332c65a81991a2143561348258a1a71ecc3f24fc39c523dd42238fc2a19f0d4c01e812321620daa218c64708613cf686789b89be737cc79e84471e4910c60868430a1a3149c396853d20b20d22867ca570622290a806c04120190c2619d8308a19b040c21942518a6614bc2604185855200a412881850615432e2988533085943262cf859b0e2d0a36116828ca18f2a4c20c8a98a18b0d840818430a187430c6e3843f1b95430e22c84471cf143061b084309ff7165c02785ad00d23e364348753908e1d4a3d4cffb0f513dae05e826686170cec1854f4f82fa07426e8c5cd011e097267ac5790b590926115807304912b1e308860d0ae12aee1158073049d153e39a854e956f2adc7b583a51e9d2ade1d5839f1f19257e1d5857906d5254667a8dd102be3a424a6c94d12a22adc16d8aba92a30b5416c8ac6929b257c4a682d712a142fe38587010d7142f638e86ea900b0d5c2dc8805217142ee01c90b6a17308ac03d824ea16f15fc1b647ed908e1fb285ac0f70076112480e90b3a02a048a3b9c8470ee542c63f787758faa1dd26a9cd5308b6110c6a24d539a8611246a950af8ac6159436950ad893e14f2208c52f019e1042855c3390e7208941a850a98e721532853c5fb214b0cdc05e8849115e1ea413350a38bf60cdc05e8264a1431c841a3509f8a4e1ca429f509d86d217642d5509b8afa1b8c2f150998b0216dc11580732072093484bc7a10f29423639c908ca12b05940af8ddca127057c22a8122a12301ec12647b3913a1eca847ca750bb22a82846c52f044a153a845c0cf01dd42268448f5d0b063efa844c57d0afe3d7a843c10d08690b2619a82c8a10b1d443f3497b891612544bd50578662415a841c03306d10a7e0148fef053e0b4a840cf5707ee369283fc08507bd41f60bf817b07bd41ee2158b5ea0f314cc2f8802902f2080a83bc7d720eb22bc3d450738a4e14fc0d0884b0f0722943c150719ff6202a05ac5c50c2902c60588017016941be04283e0a0cf41b47ae90671ea541b683683eb07d236aa836cf9d07ee3682835cd1b1a7e0fa4699506983be0392833c3f107d2364a800c53501b24002832c08507c5418e68d8d3f07ee32f2830d0611eba0fd46d5506187e60fe46c9505f9b4e3edc1fb8f58a0bb17042f5505b8a4e086482b853f20b31f7c428c85310a1415e10c834aa0ab0cec36786030e2d414e298833b0da21c5a828c647021a0a920eac6370ae219f433341d383a607b40ea504f88ba03d409242358af608d2826c2332097019c824c7970ea3227c3a850478316411626385228d7708a43ca82348d6f1aec38186b6a0870714059504190e61e6281fc6e107f2178a81ec73d0fc940ee370845b0cb540e61148037046d40de2da85dea06b16dc2ef50338fd221ce4488872a0631b8c32d502f8baa16aa3a5c7ed0e9640b63ce82328e8f1d1c445865aa0571a2c0a682d29003200444e87e4a05306640515027900222743ca5025838a04ba811c583007a11741b650218ade15941bb501f889203dc092501d8b0a08da80dc68b029a120a80cc20d03d614f43c688af1091405e09290158f361dc643b8770a0271aa4808c77d10a6226209bc335027a19d416586a90f7a22bc4494131826e0064098500d810602aa2f2c52f0a9d17861af900c8aa717942a985e0a01f16d41f685e2a01b173404783e0a017155c2d550098106401e134825aa00b04b4011900301da02aa801c0ff01fa080a800c61308210dce1ad83729fd30abc7f44fff8a6a10423fcc8470ff13ff637f8621115a3fee45788789ff3227440047f186b60dda39ec73d0fe13fde3f8889d10c13fd61ad8ff48f4322743d048198e8e2062003c0070002218e2cb83828e831d0443146538b5a156432947b98e8e1ee23f9c7410fe50dd61ad8374900b0f4440287a69feb16341bb4ff3806200b46b74135820204d2402c74b10091ede3db87a591221e927f8c84f0ecf21fc3b345f1828e052c01445ed8be2158c2f64fef829205140144fed817a039a1a4c331069119ae043826b04bd199633585650cc92656250849f091626527f5c3f31a753fa6080863d05493f9e0f781f703a13f960bd817f07c53f8e7f18ef307ee3b6a7f1c3f107d63b9a2b5c0210ad6090a7f0c1f103f207427efc457087e3c22695c39d07560e9c6954233845208ca14ec569053a090a7eec6a102ca260a7edc7090e0205f41844fd980a6015c1014fd780860dda7eac0410269356e7e98fd5005a00c46ad4fd59fa6331401b8cb09fa700bc01a803b1965) (ReplayFast.packedGroup 6 0x461e2f191858ebe21d2341c6830e2d460e1e091818c02100a8bfc6cb06121906320871684cb18041324f4f843a3d3a8bec5ad22f71d043cb51798fbe45de4288540a2eb00e405151738d9e0c2a8b8c0bd0bf6424289ac3172269440688080e48cef0c5433b516f817a03928b6c5090e3e14fa179c6c305e545ae39a854ca2d3170c12c51678b1a0dd28b2c72106921bb48b1c8850fb1458603180e68eb31d043ac515f8432445a886d10d0c3d457610b80630956456e2a090f102d5450e2fd9142a2b31d04438515780860dca8a1c72b228545563bc8764a28b077c8a251538f3e1fba8a8cff10a81453e36383c1099d45360648404a2971b4427351498a4a139281fc679028611ba33bc6c302e60ccc284871f041a149c424884b0f921e0c44282f305e2068c0d286ed0dd640fc03985b70c5e03d404d85df10de1e843d98793049a0a3433b85ff10b1451e02080aca28b0d2488e80e4a287448c441861e91571e2c455514182ee1b1c179513f82ee133a85bd0b70a7d44f683481a4a277182431451398b160dc289bc13f02d544d63908348a26705fc27251318bf2100a897c5a1072944b60fc80eea2571b0426751298b0243e482085e2a24f062436884e4a24b0e2420746238232068a30ec6230de61872891c20b22431cac1a4511f8dda1be430f511d8ed21f7a88dc72d0691446642887aea22f1cb41a490590a7d44563b380e6a22721f43105111810a02ca887c5f906f61012441c7e1110544368828540a2171df43ef510982ea1b0420c84cca20f14fc882c8511101440e3b580e6a203202c3b050ff8c02099a86dc8190fd542ee36084cca16f1bb485ac885109542b687d90a99fe2039a850c087011e3ffa84ec7490f1d424e0f5885ca123039430f876b8ed6220a841c6070c5141ce1c48484a0c302fc073505f8e3e142429e505b90fa187a827c7cf10a941360868647054d40fe375857d0dd940ee2ba909c8d77160c35d500580824012139c33f04e50a7e19e829ea033149c80c46538aee194a7fdc3a51ff540c61069072a03b00c48264f6b805e424a4afc725215904de16c8136917315f481d48b78b0a40c245ac57d207d22ce198905a9163418482f48af8a52436a456c3f721752296019895e900b01ec402437786be0dda451c3371ed5227e29790a8913b0cc48504897845242d2448c353216d222e1a9908290ff16e4848486386aa218a429c03b2039211e2c28232846b08a411a483f807a413a145c22d051508be114822e86970cc41a54265866e0992125c22b0495093e115824e849b08ac12643d586ae0f523f1c2151fd914fe293853e86ff0d541bf438586aa0e12165c3350595099e19b826687a30d5c1e842c7866a0b1a131c33704c508c61148230851f08b4147434786620d1a1a2c33106890d0e198834286d30d4c1b4436786a60d9a1b6c35306d910961ac842487030d541c0438386aa0e0a1c3c355070d10861ac842088530d64214442386b2108a267c529099d100e2968402899714a426547578fc61d5a03ec7e300f91f863f187e08f9f1f8c3e747c38fc61f0a3d8c7e30f611dfe3f1877e8ed71f8c3b541eb90a607aa3c4c8530f11204e42988128fff214c41f476990a61da23eac8530ffd1df6429877c80271f54009479f8faa1e7a3afc7d50ebd1d563ea87548e93211c3a44839908e20e23aec8470eb9206e423881a90fb21fc43e481190fe20423d6c87f0f5918d644b86349047225c411482b912e20aa3fec8970ff9221645288a2907b229441e4821914a2082404c8a510111f2e45287ca90b322bc42c474d915e1d3241dc8af1075209e4578826901722bc40547c9915e1f223dec8af0f7921de43b888a908721dc421483790ee20da3e9c8770fa51f1e43b87c69083224442048039122200a3e8c8910fa11d6e448875a906b227c41a47c5913e1f123c9c89d0f251cee44e873a902b227440a46ff916a1bfa436c8b90dfd217e45886fe90bb22dc37f485b91661bfa42cc8ad0dfd18d644286348b7721b42dd455f90b6157a42bc8590abd1e4e42b855e8f23217c2af478f90ba157a0f5c79103d51e363c781ea8eaf1e4c0f5474d8f1a07aa03ec75700f9004e3a680128e931d2400947458e8a004a3a1c74300251cfe39f80128e771cec0094237845215f411b50fd808a1fc2178c33305e10bce19982f2899b14a4266446d8a5611b2235c52b08d511be295846e880b14b420243cf86ae0f3a1e9c35707a50f361ab83cc884f0d64213453d8a4e14f229cc5270a7114ee293853aa1cb0d6c87250e38432438a2a7c52f0a9d3f5e1ad8fd6a19b0d8486650fb842e427a82bc72d20ad42e62dc90b8a0fb0d7c83e507f86be41fa843c647210d41961af9064a0470d4c81150f98b0240e2837c35f20dd40860219020882b14d420a44df8a62137a1b8c35b06e10f961af83e487bf0d7c1ef43dd86be0f72207c535081d103629a840c882714d4209442d86c210b2186c33b06190c1e19d8306860b0cec182443586c210d2217c361085d0e561ae8394890f14cc24344858a661212241c53309050b4e19e82d2872f0d741cb439386ba0e4a1c8c35d07210f861af83e087c70d7c1f1443386c210ca23fc53308fd1206299848086a30ce41a8454b8a5e152a273c53109cd138e29884e289c314c427044e58a6213927f2c35f1fc9)) (q (ReplayFast.packedGroup 6 0x2fca624c4d1010a10cc1f1801f0ace090a60bc033074a1e743f6888b07ee0fa460b4c19989231641d28c19111531660188597074a013c19f83390fde1f9c3aa874100ce16ac06e8617050930660188c8f07ee0fa41198c178b2e0e9402787950f3a1e5c39e87530e82218c03480670b56083c05f86192201303e19d833f18131734047825e976720bc42e4201a5160cec19e833f040215842b985630aca16342c582430092007400f825f055231648bb8399176631ac6568c2b180e32bc60c83550b2e08b401885b704661e5439e8793070a18cc23390c119452ece1cc833b067a0aa419f825f181e30745ef8c27181230a41aa8597045200c42db82330f2a1cf43c983850c5a2eca607cc5d190e0d54317822d07320cec19f825f0b2e4a3c39e879318ee218c60b83ff0b6a0f84607528f8f2a2fcc8bec031046931de2cb835518ed45de100833f067a1584121801506e531de39e879310c616e42db83ff07c231da62ccba317422e345cf8b83170a2e1c2db83550b2e08a431787930f2a08c242bc8570b5930962db87929307260c5dbcbb715e5308600c87f097a745dc3e04bb785aa0b6458a4baf8af645f411a4ba58a5a03240f540998f2a1e7439d877301320492100d28b06761c54100833d067e1fc41b88015002e006401580450086090c2b385690b22097c5d2841307c12eb640d879c974b0cec19e82a9174a2eb41ab807517aa2e4462e839917e6013c19d833d055208a45d7873d0e760e1407b80f51767119c8608c24975f1e549124bad97a631646078b8f17de30841aa822b00e6013c07a928d24492e965e38ba517662ebc5db8b7f17522eb41aa822d01ea013c03d8235251b1d243ce528b867a0cfc944c5a100b6090a920c03b02ba4902943c567003a090a942c5c120c9403e2c082332082403a941c74b06d94a063cf8232a4ff177c43a927d8f3e08c293dc07524f31e743ae80a2a4ef165c1bf527589a24192939c07b0b720f4a938c69908aa1962937c58d1fad49b618a8a34a4d71f043be816895531e6c43b865492930cf419f833915520b644a452698c76198a933c33b067a499608686470551498e43985dca4c3491c04f525f8006001412787b7051d49762688522a4b721e431052598f6221b292bc15d1ff528c652b82d51461495619d833f22d1494e09190e90cb1494631e82a2a49f4614051524d80e6028a925c2e7249316dc55d52478eb61e627eac1c51fa9491619d8339064d490e0418256a483048c80a8234a47f0e942cb804f070948f601d8123247740541195239873a165c67a523788e2431255fc10302652ae619e83391572254c16a8abea46b08cc919c65910ee1e6a918c0a303160ca2917c62f0cb148b631d90cca45717ec30f520b8936482a914c3330d862162322c7bd0fad19063228640a44f1b0c3765225807608ba911c09b041206928c0c0c92301473610b80bf239a1502910c0310b0a487e034921da09208ca90dc379076d48660c486d109c542d638f90b482db084c031816ca42f032c0668028a23b44741a5521582e61b0c178489f844a227a909c21f0a95484611185e4a337085c8cd520f842e1502906c67902860b2a905c13f0ce611b2904c2870c960aea903c58706d51f0e3e18854a40b3fbc014829305a5480e2fc861ea11f423c54e51e985b247a2900c2d9027a19d41654f179e2e3c4c34e8fd09e2f1a643508f16a3ff126c2538b66a3fb2a7c53284af127d47b68f6898f093a25da8fdc19b033a35928fcc14d090d456e109915aa3ef19cc3524a2b827a04fc51551e9827a47a20bcc179039547d60858107040547ce2ec8aa6a3e3141428384ed13d5249e4a285d91281248649385050a122482493c9850a0e249a8f7c4ab09422cda8f6c4a9093e25ca8f5c5050a0e13fc4f151e98e4a084c256915aa3cf05f419181caa3cb0cec0be8202a3c714642a6438d81ae181c1c651e182fa0c2a8c9c0632325463628084a121a10a7614e918ca36b096c30591b481b3184c06c8412a17b050c85e51df8372400a8eec0450265476e04191d98b86096a88dc219223544fe363913ea0b714442ec871d041a45b482d90b6a3af082438e809b22e1462642c9188a27b08243b487892279475604d820922da3fc67f880e4a317462c0724155842e149c07387610ece1d3442781550a81474e031816aa3a3172c12e51cf82d61df43e051c3a386068a8e6c4032397204442751c982020a828e3c14d090942d629e90b50dd5465e1079196a16f1c7c85b50bd8cf20b22450c8a12179471645581a4a3871e243e6505b909e1be482d48578e82215a8e0c09f237f1d7c3f747a78e921e9a8dec7410fcd46ee10f916aa373010c872517f867645fa8dbc7790fb60d2a8dac5cd1ffd46ce0bf851903a146c60c48308a35f158c8d6c56d0ccd46ae14185eca35320ac4265101a202100a1c6c38d0825469e70b8fbf08ba11247ae8fa9008640841b984b7085946960f68350a34704640d051a1907a212a8cfc349034a46763c487dea33702fc0725199a2a60daa8cbc5f9017e42428b8c5d922e141e641388490a811d160549078827304ec09c828d0f721d12179c17305e546560bc817b00510bce18a82f2a32704f40b5519182fe07428c7c63b2189463616682a4a3171d9c3c6480d907a20328c4c8790c3d05b62a090f102d9) (ReplayFast.packedGroup 6 0x8c0594bdfa502223a1e4c56507912f6e34d865897a31e7c11a48b58b6e22d25e6d0410bbd2f1e1d28b9e97534a0443a4ba38d4216b25d0d15304692e6e0b08122972300c41194b8d85ce497a5c4c5970b552e1e31d90c0960f1b9c8074aeb803e00541588132957b0b54479478f838602ca2fecaeb05b22c1a12fc56d04bd17563fc878e85d30b6416d8a228547159c2f7420184b24a1c12b40078402001c151857b0af22fa2151cc530b0e3002003cc870402001c2ea928b05461a3c1748c4517b62e22174c03f04662e143cb874105d20eac5c185b085d34a2c5c642a38402001c15182e90bfa0d4c01f82330f3a1e5c3f68741157a229422e8457088a2e1a5c5c81110592e1e325928b067a0cfc5c385910b2e090c5e88c6518c6005400f9267056a071c0974b87875633d434d8c32957b001c325928b171a2af45c245fd840217f43cb8741251608046228597170e2f6c2d642e984024a2c5e382e897134a2c1008c450b2e17f43cb87410b562e0e30b85ec8bfb17f411942e98402001c1748949a4fa21aa174c20125160ba462285970b5608042ea8c550c2e21ea4a3c0fb0e7521ee2c486630ada179a2fec03117150ba610085d525160ba42fe8c6a85d30804003803f04661e743f6836b0f2a1cf42cb8b850b560ba422384530e46185c10085d50ba20cf419f807d048601241c183850bf219cc30f887b10f220ac83a846d2416078c0a18267128d01f62b0807c85d308042ea8007170a165c01f82330f3a1fb41b587530f2a1cf42e882e917211c2608082a885d31c8c0278b9f00ce0e0c1c28491041e17e4174856b05b625222b5c13f23ee0f0e808816885d348ac3d488a280fb159c2f340078baa0a8c5f4807d1802001c9458bed17c617f4603869b2471001e9458bed18020e7443088690e7a1fb41748bcd07862ff42b58c0708ae0dac1b38039000e0f9c5d483ff17de1b162e0906e8ad74a2c5f6833d067e15ac2c486c506d60da421f83e707ea2fe45f78ba90c76040c2e08085008215c4014804917351b160198b8287874a2c5f68c01073a21a43f682e9179a21841e18c070bfb16242dd43c3a5162fb41ce859706a60f0c4528b8287871cf41a9844517f2499c0818bdf045a18bc3c983c306d200ac01c902517510f0e9458bed067a0cfc2fe82430ad24314866846709a20dfc1e18bee8bfb16cc024801d07060ffc1e183e117dd16ee33183c98ada17ba174c03d06d6111c22e8bf9180e18ec123c5890cc501f6347928b17da30042e887090e262f8c359865f17060e742cb83530066013c7fd923902ba21844348bcd0e7a1ecc3a987ed055e0ac41c1838500ce0da45ef8be5017e119c11690c517f218cc07d8793051e1cec2fe824707921b14174809700fa16ea55cc4d108590a8e151928b17da2fa4600839d17c60edc55c42a385462e225c2c03f170a08ca5cfc04f00d12e26384833d0e260ce4359894d18652af65d1869b17112ad634d8a1c929f00ec0ae921e8547192c2ea8c0305462e7c55a8abd1872253c92a8c14929f253c9228c42957b00fc5f94ab58c960a8c945925518164a2c618894f248a30f24a7c33b067a0ce41738abd156a0b544a74b9fa5162e7c5c68ba118074a2c6228c531716165c19e833900620e9411987970e8216b4347894d18592fce2cb8589074a08cc3cb87410b5616b430b868f17bb46b42f34bcf802a007c09942a385464a2c6158c19184e2e8601f82330f2e1d0491c8b7f8d1e19922eacb7f251617546228c5317d2165c5c583a5006208cc3cb87410b5a2e1e34d8c2c8d7745ec2d445d596fe316435d85d5180600fc61d82330d362e163cb87412471175635d85d517e51aee9458ba08c9f466411945d5807e08a41ce859706a608cc35d879d0f2e1fb43a0836b06d248e42d5864f0baa1e4a5bfd28b06760cf45c28c87181e2e1c5bf801f055218f462a8c6b1746301c657803318912dfe5c3928b06760cf419f82430ad20aa40808b7f188a2fa45e78231007630b43ce875317162e3e027815d00d12dfe19d833d067e090c2b482a90202499c9458bdd16fe2fb46318b8f17a12f766018ca117ba2e3e01f8235088e46625bfc33b067a0cfc12185690552040401180f10b22159c9338b7f17f22f3422390cf17c605745c14b7f86a608a401f82350f2a1e743cb8c170e7a1fb43a08c7706d60da42d58b8f0baa0f845bf879307fe106c1bf4b87a516306c60e8bdf185200fc1198c17170d312660b823285470cec19e833f05460a842b4801f0485306619d833d183a49446354c0fa5162f1e5e38c4517b70e945c54bc7a5160e741d58b8c970b4a2c5c28c53174331a46008cab007e2e7c1cf8ba1178e0fdc5ed4ba1a51631a41cf803f174231d41f48bdb8e96222a5d0d28b18d20e7c027803f067a0cfc5d08233002a1e54121873d17352e86042928b18d20e7c027803f046630e43ce87530fda019c034888b01ba05741f980ad17b607146544b9b8ace164483783ff07052e5e039809e970b306462e8b8b174231dc5c78c0f172e16dc5c24b9798ee2e3c647862b0c662dfe01f928b067a0cfc5c68b97073a08cc3ce87ed06d20fcc1fb8b9b18922dfa647c03f06a6323c1168ca3a5021e42647d28b0b2e2e3263bc3e9007e4a2c119879d0fda0da41ce8b8c98bb2e0c60ccc1918b34a2c62e4c199832))) (q (q (ReplayFast.packedGroup 6 0x14c429a8cc18b820f7265dc52f0a62146a5c0c3ab17012ed62998535247203545da4bb987ce0fd45dc4cb98a22026c104871d062e45148cf4caf8da206241854be58afe2f92656c05b225d257e29385010ca2257c86b86a499571cbc35c4ca1a37a16aa63bd1f521812e760f6912c903715dc93844258ee6206c091849b08492e663ae902c8ee3405c87c4051808a0144668437f8e1e18a2028c37f1a820144674414189922d22028c02b04521dc463b85850452112431685d101ee02641b8802b06b2065c0c9818d03322e745cc8c9719fa01cc44b88530f2a1e6c40a873b10ee109421381410cb61964360871b09361bb46a388a9076607ac0288d2c992f170c2f74c778056211c224862d01ee31da634c5c107c10dfe0158d4119d2112431680f706fe355487c87950f3a1e6c40a877310ee109c80f88b9098e062c2918d4e86ff112431680f706fe31a46a8823518ef1e543ce88150ee6109c823901e98d308a40cc8771a03e1dc43cd8852880317341f1437f8b0a112431680f721f2318c63b87950f3a1e6c21284271ff21dcc43b852b027e131c80f92711172196c32c818b0326063436d86d50d361a440b585230eee2e6441d88590e9a133c200886286df45ec1194099808601140158017002a16342c5836f00be02642248d41002a005c015809906fe11246d6437f802a005c0158099089239dc00a8017005602642248fbf002a005c0158099088610f42248c69045203dc2b9856106b208cc3ca87970e7a1d041bf8c970b2e0e940278c75070a1cec347846700ea130c7d04c97805608cc3ca8ff9002a3e7c4318f8907fe0e4a1bfc02b0ae608cc3ce87730f2a1cf4224843d0886158c2b08017002a0f8c1f083ff111a328429880f71f72325c7d98f8909b20e542048479040615141bf811c995315142924ca182ba3bfa634c5730ac23f447448dbf18d2355a04fc07507e2027a634c01521f21e6c3e3879d0ee61e5440a822901ee00ac1ac8c6904860afc78a815d05ba0474170820b0e4e065c0c683490fb61f7c44a87ff0d461bdc339866f0ce210a43c985b5099d31a6130826921323aaa04cc0991c29157e1ac80f900e21cea04cccd10ae6358404c8e171c32158c2b985611b8a157c7054c658a3605fc2924bd58a3614942d2c17f09cd157e1f183e104661e5439e83ff111a110421d862d0abe381225fc4c50cfe12fa2afc2330a621e6c43b839508122f547098e1109b211e410185450a4a07046f784c50dc61a3c32a437f8316149204cce171b8a0fc42da807504661e543ce87991ff21d7443983d30146178c26384f50316148c709405f8056005c00a837f00be157c6b08e170ac615cc2b08dc51c3208cc3cc88730f2a08a41ac862d0132382c2da83f10f26177c2d28b28813318b41198795102a1cf41f183e1098e0ffc21384210016119c1ca80991c09218e03a85b510c5157e2b98cdb198a3374658862d21f21e6c43b86590d36332202fc5630ae615840158017002a31a402f8ce90c5a03dc1ac822918ca330c63b8425084e119c263839507c632e465d85970b6a13242af8cbf0ee2407c0c5852298ef2f4440e4c659a7e18b407b8c6521f21e543ce879b102a1dcc43b8427203e49c445c84c70316148c6a3405f8ae6017c63b488d8b2e0e94027838280bf15842b9805f0c5a03dc6508887111a20543b984250246119c52f815d072a0e947204ca18ae6017c31686590d36390a647c3a51651017e07b805e98ef18b407b8c7704661e543ce879b102a1dcc43b8425084e3dac80f865b0cb2119c263818b09fa1a3c29184c31b6931de63b862d111e196434d8d6a98ef03dc3ba812302ba35aa634cc691b5931d62cb83a50b5931a66a085731cee03dc015805f86b208a402f823290c70fc41e84099874a218a02fc79d0ee6048c04c805f14bd026604c8a6e86ff158c2b0802b002e005470a837f1f7a03dc2b9802b0c5a31a47e58e7f045231ac42984270f3a1e6c263877310ee407c45c818b0a463f22634c57318d131ae940881c98d339cc632c62d01ee08a442987950f36205443b8c5d884a1964233868f098512062db8233212e2aea1bfc37f072a119c63284811aaa31747e84c659b7e330462ec15f18b9120607b8c6502be1202632c0f718ba3a24631d0b321f1317607b862d084a207446cc77502450dfe1bf8e691f2234bc0af889686ff03dc234837f074612066ab8cf10c5a08a42128bad10a50dfe2348489082e23645948b3112e6057c6aa8d5719e233041f8837f0f3a214a1bfc46908fe120438781ff06fe0f844b98e0d02be34d21bfc81b0ff20ffc20a838106fe0f8c0058559098e10a262cc3f706d1315634591f88fa30ef41c8431b84660c6c3e8879898a700dc0188cb6989303ec1478c3b0465311631d8c4389a2433261ec5850c5e08cc1468c3b8f661e5261cc20b233d30ce91d8124974b03ec5d24c318b0e30b601f8232974b18cc213485d974a2172615c5890cd130a60af8068984f003c1474c1d8b12306e2e085ee98330eac0344c178626282a44dc7e11135305639386a511361f841a54c0f8e4e0d2a605c3171489301e26880ad0865300e1f98890980301045fec103025d2fe62b1856d0cc52fce264842697df05741d590ce97db006401180ae97d3007405740ad8032008c0564be586da40cc2ef4be38032) (ReplayFast.packedGroup 6 0x18f43314b81811a13641f14adf8106097255ac21d06a114c639291f688d310bc2b28c2083eb18bc14640c78e4a084c83c920a801b00346408d5718f614c40fa8c61001a0e8423483790a662f6406383bb166107d608881f48a6349bc29848d781ee2fca298cc6106f200342988bd91aa20ee438887070d72324c6408533186e1a8459d846918f514c6063800d18c2324c1bc852f0a660ee429888d71662125459a48d7801a3202298c00d18c20de41dc80c7192625ca20ec0f724790f9601d8c32801b00341f28c4c8837070c80643e598c22e541d29017018e2fdc8df8c36801b10741f2800d03ea31841ce8579018e00f407b836b0fde1dd43cf823317ce106c5d541f583ea2efa20ec3e5001a31841ce841d17b20ac4298441d87ca0034630839d0af2031c01e80f706d61fbc3ba879f04661074092453183ea2f645c08bcb194a2f1421f83f31599107629785310316147c5d5819917fd106e0cb812487cb00346ab8bc103ea00d4630839d0af2031c1b587ef0f3e00d420d400d98c20e742bc8d57001a0f94063803d06d61fbc3cf841b84662fea1f2c5790a5e14cc5ec8d5117862fea006cc61001a106c1f2800d007a31841ce8579018e0dac3f38741197616b42d5868f0c2e1074630839d0af200f4063836b0fde1e7c1198c04883b16245ee43e5801a31841ce85790a62106c063803d01ee0dac3f287ef102a1dd43cf81250466062c602928522020f9220dc39d0af214bc2998b81178630121f2cbf117fe0f9489782ad17c10f965ff819b17cd0036630800d17ee0e742bc8cbb007e0dac3f387411a5a16b2006cc61018e10fc5ec800d0a5e14c401f8bea801b10fc1ce857906aa32ec29883e5185e1cf420d8793001a08a4116838517c2106415788d6883715e42998531083610743198adf055e2ad45f04c2f8a5e14c43ca823317d7438c5ff43e58af216cc2da83e517e22ad66968b8484a300641ba40c7956a355c128857b18c214bc29980c708a6111c5e18c9c818f031c6264ab5818e0444299853117d6315c2248c4f06c2421c62b87070e220ae43598ab5185d2fae128857b18c214bc299845d08a6329c5e1cd4f1709094606382511786315c22a8c9f18a12f0e22e8453193e329a128c2511aae2fea128c0c7088e2faa063c0c70aca432c2c68c7b0892326a063cc611fae2e540888d5b018e2fdc02783a506aa15ec128921d173d09462bd82291976057c08a82330f2a1e5c39d87410b5a1a3c1288c7300ea2f0a8fcc88d0ff31fe43ce4b8f805e2e3a630c5350a66035463051bf8af64904005894ea37b070c8a34b9b81ee10f45cd51ad889219628cfc1c30261048e01d8122a2ef1fa48a9c8730bb5438e0e2851c8c9f00fc1d3864e997732ec2cb8c60997714cc29a80d4993f1c1c29785330e221acc2604c71808204ca5c0cbd903ea322c2988d5117022fec5d5928521ee32ec5f88beb17fe15e41f3843f06ce1f9440a912f18e22f82642c08304b531c66378bd8828310fc1f381409703322c2bd8bd91aa207d42988c9f007e2e0411992850f3a1fb41b4836b197631c421f8c84993f2f6487b8c4c98e3327c1f38c70a02f43dc5ec43e58a6214d404283e49993010c1ba4c9387420e746284c25845615d46124c138046005c09741f583ea2fda5d4c62d0cb107d66648c93182607d46458ba907ee031c6264ba9806e14bc29890e30f3a1d74926818b0a4200dc2bd8c85175216dc29785310bc613f4284850f16d5304e0fa90171825438e01b90e2999333240fa514581f60a3a871c575046534be1d5888a994b14bc2988d2e83eb32ec0fa4c6f8c7a0abc6154b6d84321cb41a5905921c5265e8df836883eb2f646a88c7b03ea32144cb84411935265e0fa8c8518de13244cb87070e2214c43598b6c932f32140fa8c6f1aa234b429785330a62265c6538ca5086e45124cbcc8b0d323274220899697672ecc9055151817e085c8a880e6a28b13245b5849316c92b9e08082a683eb07d45ec4ae58b8617a24cbc4c90a5e14c45b5853316ca320424a899683eb31bc6428d5703ea132463d41f5812607d40fe853115ce451457281d1136545162988a8495cf14c4542852f0a624512572c52f0a620ac457285310a022b9a8a2c503152944be2648ba4a25b0b9c85c51138c7a040415782a6a20314bc2988520a1d3435c35450b3895a47fa3a3c7470fd50a8e2b082a2a12f162c87e502d87d60db2812c019085d236646c87eea02f14c429a808f0b9a0f92808c63d054d403e00e80aa932f14bc29889970916262a063c5310a6a0f7c1ee80170ac61fc2061c0c3018e1cea7e4c2f5064d3e8601f92829f230fd41b64f6b820204ca78ad0e90cb53aae1698295048215c2720c63d0cd1099606482649c1b0fbc0cc89ce99fb08345dc853e979312cc41a87e6976b2ed41a54bb9a20a18823a1c75b0e852ed688987dc9763458c3754ba7a43a01b25c0cbc917722f0c5d88bb917862e9c5da8b8117912ed621c8d5117812e065c08579176a21a43f68cfd06d52e9e5e48bb9174e00f45c085791786114c1b587e70e822ed45e18bb18d422ec25dccbb91791354629985311aa1355e31d90ca9aa3040c2174d4f8d1e13026a3c361210d34be0e3851e97732ee45c08cfd0af20da43f38741176a34b6347825099fb00fc5d54bb999922ee465d8bc49993)) (q (ReplayFast.packedGroup 6 0x80a988c05507254c3e2e3825aa61b022c101530b835602ca4c4c49313114c260fb82d2a60f005400e80b29a931a6c6a4530580824c0e0598023025d4c0614c9280a5eb0b6497a52ff8e3612b4282853ca5fb0b6c253889ca5f707bc16952f9905e1f7a97bc3c11f394bd638d8207094e046432883c28fa30c8c14c916c876b1f441da52c189421274499480f90261f7a235c37b027e12948a6880f0ef21ff441581670762111c2354fd582023f5230ac5690ada1852947ca110782285a44ec11904220c5c287889d0fb61f7c3bc8789251d0f0e09e8675078546c60f78482a1e70a648d85087860e421c18442f18f9a0bc27f1c50f25811aae35589431fc62a7a355c6ab21e62a1a979c4bd24214bc6109895ea5df16f42f452ed82fa0c8c1488308a5d7171c642528fa51e05a2974c52b19761b0441e885ea387329c18a817323852f0e3078bc2a5cf33a40ae8dc4a5cb26dc18b8aa4a5c71c6c32886a4a5c3140c08c853b25bf43c40b3448d9272123449d52dd85aa28ca96dc1890655128e2518a691286129454544a3894612bc2538a5e894724cc2518938a5b301040974a318e0a1c3c32f86b288ff291c16a8a2486c30d841ae847e85d30ba451852d786c2191c2b852d58096019a879c6ab1fc624e2688c1b301652a4e14a82d28d8f1284109811921e63442266c6c702ee133224bca93092e12345454a939506128c5494e699cd20e7c72f52d389562a1a968d10f12554b3e2f884848d57129c24f893e8d4f1aac37886a6a59b005412152c78e3e4b1a965c6510dd54b2606d8202a58f141429c52c589fe140453d4d51a182139a406cd4f101a3542961c65112b14b0637588ab9156068a95fca0b05b624aa1f2c0f707c94af608c81a68e871d0c05143c387861a9295dc7250a814ae604d89a8a56f008c00f80daa56b12dc2a752b3852240aa958cea507563a52957c14308d927064e0811915b5443e4d081191425437654f82d9145920c686e853e905b36a434d8dac902332f46d483ab1b251dfe382870f0d6505ae09e837b0cf211bc416883110221dfc88781d902d50b2609e82c88e7f019c3a8873e97a71c945e952ad8ce611ba5e9c21317a54aae39485409a5703541db42cb8f7e0b2a5e9d201095a2f4a55bcab71a5539561d583a51ca94aa66748e57075639ca953c597175d4a9601f836ca547400c0a752a1951a14145374fe3894212b45454ba780622e9a6bec0cf1af9281e16a8a069afb0204042853523da103a6bdcfe31b0a35ec1f48d7ca53f1b5442c529d93e60b6c494418183120604219504b806245f41d2804f20954a6e25c86b88fab1f544404cc3806200dc66152999a7e3eec1d28f86a52f12ac90752959aaa3ddc1cf8f8ea5270b54517474b807e1d2a931d2630f314a460f78484a04f3a5474c839f19f104de257813697330e8c7c2474b8e9631ea0ebc03717322e5a001c0371732000a0d4d02707a5069e0d381d703514a3e0ee81a2a51711747d0528785ea0caa941cf131a0a0eac7735271810249c2940c18906194216842806ca02719d48098c369a5735246958d1ea3db016423c8394a02f405c8f6527f8e4a084c2568540a01f00548075271836202aa933c3e91115339e1f48ce6a4bf0fc42015137893644da92ac081036202ca922ca6905b6291a91dca8b05b62932496c2d712594876382870f0cc21aca90ac02f19c547fe17d825ca3df287c2ec8a0ea3c743cc2a051cb86f611ba8e3c1c9016146ce1d283ab1ea143a634d8fcc818f031c50a40a5a1d21502050c75d013d000e05280030141464e019806723074214445516fa1ae15028b6c17d0611456e1388614a29f020c057513594f628e41898a48a22f086c0e55109827e456a880c62f01ea0a3a650cca106d1438e092800f0145432e07a81f49127224c35250878116096a6abc8e911ea0c544854bcb80622f2a63bc58124fd31263198c488ee300dc3b84c63806e318a5f7c57917dd15be6ab8c768ad7126c2b5429f8ade0a7a5edc57717b50d0e10a83428c9f15e4327495f8e36257a0b6c4ab02d92e162bc8b84853b015c14e4c37841e464a5ecc451186d26565ee8bd89327264c4ca4bc1842e2f027d0c5871f41031e24980c6a0f300ec11950778b1217a2816c0392059235e22188d69f2300e47c85017895a47ba6a8c0c92305353e0bb914e9a5f08548b74d2d842e445a65dc4f7221131ee2c38c7a98a700fc6294ca7862a4852652c21f23c5327610591349937087c8d94c93841a45b2456c353115922961a988a490ff08ac43f48538452214a63dc03f06d131ce193832f02fa0c32630c5791a5d315e021911098a301cc627c5b7049931361d4845306d530de2c183a906d530ce26883e2985b15e46164c2f8d16471a4afc49f12bd0b2633a82c8984314648dd4c058a7e472c2024bff82fe138a5fdc21f0a912fde0fb81ef03992fce02a820286870d0c5f8d07711452fae10d80cd04052f9e5f38beb17ba0e947ad4beb97b2346a5f3cbe717b2345a5f3cbdd1e992f8667c8cbd1a7e42646744bdd87560e7c7c24bd99a7a0e746944bcba43a01925e2c641054d14d629a80cf04052dde10881689337082c10a821111b514c62498530932b26544cd899509222dda5e1c60b0ae12f0605e8ff121f522ce39688b2977f02fc2fc84049757089439c854a972b) (ReplayFast.packedGroup 6 0x1fc0428ffe879b14b429485b5079949de296852b24ed0f3e03a83cea763436c9d7c5290a5603dc21153ad8e7a48fa9d5c7350a8d4ea639a9082a74f070c88853a58c660a329d1c6a1075a16c29d0c79522f94e7e3fd939d8f3e45f28d4d2ab235211ba850c607214247629cdc6e30afa1772645c0c919154e6606e861706820a1219ec33d0d021c5a809c4af202510060478400a72f016c9cb53958cfe1aca7ecc7350c0e15340f884129cd33f641214e55a72a395473453978b420e4a9caccf119c60e7467251d185fa474291ac58524694e4e3288a1c8c7f190c31f87169cb3110472c4e79888a39e29c8c6390c6e1c5a9a2c2150e4e4d141a5538f8d8213d437440d1825204ac06850ff819243fa88dc72d2235483e3ef8851241d446e10c911aa71b19f433d8570a7170d2c0f187db0ef2474a61bc21505aa46dc61b44bf897e1aca56fc5c315bd4e263999382a23b085488e4f0d9e023c342228ee0a70f19cc24d86a8a0e70e2483981ff0825447688e80e6a70b04fc339872706961f6c3bc882b112a2ddc90584490d494ab609f849b25594e0e1928ab4a3a7083c8e9510ba216441282bc729241d1a8e391920f109a213c44a887d0d46121637d862080db0b6c82b406b8cfe1212000c06d000201aa78ac583107e18bc78a5381864647829bfc731097a151a9bec59d0e2d496621f84571f8d468e10a83488f5317ec30f87a904cd460639191a2991718048c08c8b04cd3cee29683370c0249641334d0d9e3a3cec1d58d0ca02b00ec119901502391a9e10a86a6a6f718ec21648cb919600a29bcc63d0551305e5048c17143d4dde0228372a6eb16fc2f451fd8e4647f2645c8130f5d00360068c8a883b1cc42f241278b0e111c20e4121824e0014090528da51a08ba67ec72919f9456e22e9198989b00bc626429d820a0a722e3c5c722b54d762c3935c980307146004b258e4a2c92475c20f11d52a4e3428a9285930b6416453018d964c02879c6d121e54536300914c97b300cc5ec52f38e624bca3e8c6cb0fa140ee1a9903a884b03dc2124139827a04e25dccbb925554dce77e92df9afe0fdc76e50b38e4a14f21b3c5db20660d9a5b8c21325bd264e1fa8d7e931b07149824989932626244c68b70931342cc4c452d392724b4c52f537192722a1c24a8a82a6df122c250893a87370e6c7a683a11eb50e6e1d3839b1f0930be1c48c2e9083144c3f4c8410fd136861f38da0a6db13ec2838b6a9b2b11246ca4e2d9f8e111c7165357a6da4d5c6e7536d888a11746e3536b807a00fc6e253699f4e3dfc1d28d36a6cb088c8454af7827a04fc57b51078e52441c30f5321a6ca44128adc59b22b512362468499094a2a0a98fd321263d4d9e89093659106324a9b1c2e71891372e73c8dcb08923a128cccc310b0e00fc8cc53618b063a226f5cddd1bd611146f050cf81ee111c867535f857a443415a535d8afe15e4743535b8af616042c38f76a6b339d41f48e6a9a3b347422e84471e11347677484491dbd337668e8ccd19a6111466e4d1d9a3a11742238d449a3b34942248d1ca6af111c73e465b8c5a196a9aace591b861124731534b86224d2a9a9c60b20ca4ca29a8cedd1a060eac77d52b1a56233e2987cd0b1e6a0eac78d427184e24c3a723cdc902ba391a05ac40701694ce66fd815d1dc14216445803321093d1e31686549e47191c99c4e53a48e08ba68ac03b19992e862c08232966315ec4a749c59a2a3d1c7298f2300662e846304497892e2cc2455c8ab13894d3e16d897ea69b0ba44984bb98e522ee2278c4f116914d2e0b98c38925b0ba44968942a69329e42568934a647084416d9104938b4c8c4e246a78e4e1a9c1a5531d88323ea2922d1f5085d47f695585a71771468e2d386209677088c0774b31a63a2cc459b8491167545e692289329c37386c2228dfc83af15ec0eb5017a02e47f2882c72b06951d2e2c3874a92cb0b5c16d896495f3441430e499995f20b544cc511ba2f2415a886c101025d4166394910c9bb7081c8d14b6984321cb42a090592235263e0af8dda931b2da424a898e931326244c6516f829a3aaa827c1ef03fe03ba649c72b0c3d2496499811914bd22ae991821104162492376c6c302e622ac37642f39926413c179489b87d63bba22fc3e908bd14c6392849322de14c224fc651093e140485a46a791361a9a311c50f0c454d1e2ec9226964b1c9c5924b6f8a2213ec2868b6ea68b226c8fb48eb8422081c47553439df61a6477f53419dee4cfe7d9869b1f5d4cf627f8462a677221437440a58e4a19cc24980a4a673043421953379ebe3e241cf8d40a6130a449848308a5234a442f25335843e179298ccd3926323bda8a2c62f22894cce1ce8b88964b1c6c5925331898a3bda1a3c727068d0b1e09e82c6a65f11c41db532d8b320e5a995c389098142de2ec90b6a653033c207480585ce2012993c03118794c96027901c9f0334e47c083a51f5d4c8e10c820d0426247a902c23f24094c8699083a7075a341a990cf210752344a98fcf411e3e0eac6874b31894e126c598531d92e625d42478976a63734e47ab83ab1f5d4c660ae8e10872316641c852cf9c16385c1f48df695df04fc09e8aee853f08fc14f436186c24b3a4e2c96d040e271298bc581174d05067cb8f571f4605047d653158b8a0f82989c08100fe)))) (q (q (q (ReplayFast.packedGroup 6 0xc54913546b9c26111c7d254698c0e1032a33c2912831519613c825aa8c7190c21643c38ca2129c1e154618bb2441aa2fc50f13a55176189849e9e0b1c5c26d811e9bcf379c77284471e09516e33086b6a8b33d5c7d9845d1c21515e70c84471f55515626986d287630d941d854538b7a16fc38b4c058192180460252c9a6264b22a28c6610b1d4d269a48a74a89f043480d544d87d23bbaa25c731266951262299198a88f18ec21954458e1e1c1435c43db81a60f6a9add35b26ba39842ba8e5ea1d343a47e553a18e6650ba9cfc14709053f3676f843b1dd137f6701844d1bf938be7e68e2508a238ba7e6c45308ba3f322cec59d0cfe0e5a996c00904994aeea108da8a57319fc241502f972a0aca741c03d06d1032e06780cb07c104967418e5105623722079c18f01e60492212c43d0849309e1738c27049d0f6e1ed8ffe9d9b181c996409986e602641b84ebb8e6212e49084eb9842e4aea5c5c673093604fc2fc80bf08062e2c2364eb589a23c8a71dc165173d38de2d0902b0485017e1fb805f1d61376695c88f88ee3172426b83e28e77023c2e6825a823f18fc219405f80be047c39d835500be0fc41fc83991d8a376475d90fd21ee15cc2b28ecb1d8e310c71c85971d8208a43168cff22fa4e843cb87930e8240ba39dc3f907e2017c08f8ec70aea0e647628dd91d763adc87e90f7076615947658ec31c721a6487c879b0f2e21dc3a085b10bb2194c21d8c431d81047e9bb8dd880bf0fc41fc805f0032008c3f88563023e105ca24411f80be00641b9839919fe1cec71c8ec31d823b1c0af843d023d1cee02f801906e603c467f83b31c723b1c75b8e3b2096026c3b8405fa88a33fc08883f107f217440498eb51d72122471b873b06e24f3c1b9805f1d811cee1fc83f119fe511475c84891c6e00d439d4eb99d6a33fc75c8e391d863b040af8ebf81ee318a75ec58d0cd13ae675c944507e24e7a75cc3f91d893ad6a228cff07e20fe4a238e371d8638ee67f80351c760dc439dcec7076638e47608eb7045245f41ac80f7009e412c3ca80970e7538ee2c68ecb08923b0271bd0c11c7611c471b8ec528823afa71dcebd28823b3271bd0c108ce38dca208eb91c7538de75a8e36a88f51141f883f9087a3b04762939fa8823aea75ad39f1d693ae675c939fa73e48faa22ccff07e20fe42b685650fe20dc400b9447288a10f4a24cec51d7630cc760544787e23b1c71c8ebb1d8645f41f083b30f2a0ffc75b873d111951167638cff02be15941b883991c72047e2ba803522fa1e745d387730ea6026c034800b023d510e31d944189a210ca0d2c173062a0692a1fc5630ada19a2a1ec39906e150ee93781caa4a7115c7c8524ba4961e843ca90f88d0714cc3414d7d8c820aa238ac62d01ee494a354d0030265104617b82a881d3088c04284110e0a1c543078d7d2421038e07181d901d1121639187db0fba225443e84850d5150e629e84651042212aa1bc72102ea13f461c5435897a42329a3c71d268d50ce2b085690cd12be657c90faa8631ccc55a530d84ae021c986542f8d021ae2a16c4ab0a8137ae269842c9bd337a42238ee69a3b34746f55423a84636b2a15cf2318a950a650e82db12a946de10891b6a84f1a2c26153a581f64e9261dc0fb18764e92a12c57b0461508e7af83f71f7d50867ad83f71f754d362e083e2a5474a8c101489b9afe226c76e522d9e4648b415a492d925a4d329b0c57926c1491e1fb8e749e0300dc119924701393b867708f01088e378aa0fcfb11f2e0fc46d251f3a3e62a8aa0ed33f26e5506e5248a7905b624d2a0cc68105a5505e8ca81caa82b00d40cb80a2979b16045e690f8814302843ce541385aa2502496c341125950461b188b0a81f084410a88e6a41f12b4392920ea81b16dc2f1540b939a2d3c2848b4aa81346149265407845601cc39d51c1a382222aa02c2b102612f7e2c28bdf0cb5500e07b84490c5a109a82ec58b20b950062bd917d22f631d29ffc509041a42d29fec17f043e14640e753fb89ea22ba9fcc06302cd4fde41e8828a7eb0ab481541878b1a15242a381ed0e6249a40c353f38a322fea0c3c4e30e02151a0c1c18703054fc69f786288fd31fa428a51c5a38a1baa9f7c72f0cc54fb623884c0a7bb1314260838927b9458e1118548868f1bac8b18346a7d70ecc9e753dda7ba104a9f4c6390c762ffa9f2c189229610c49f253e783124f963688308a7c7162431453e1835e04ba9e7c58d06e10d7e1af8589279d41ce382870320e5060e0c18028a7bf086c845501385b2404a8d8c41d0cfe46c29eec1ff090d452e0c4914a8d9b1e7c5d046c98d921b342b853db8c0e3ffa9ecc58508821b9432d53d7819e104a9eac04506e92d7e296852916bd4f4e23884d1186615b421653d1908614525b1c69916c54f3e2e08570a79b00e41e7880106d14f2e31287168b7314b4294807b0b720f529e4c607278f1cbc31446b18cfe1ac29e2c01f025d4c462049310908b21149e1c79f21f14f060e382ab02614e9e02093a68ff31fe493b53bf810a4ef602080aea777021405753b9808202b409753b7896e42321e7c52d0a520f3a289c5290a4e144a9dac5290a5618b421050db8a5214ac222862d21b62242289c6e10a25436e86d842087031cf41c044b38a56149c0af843d09664ebc40a8832a767) (ReplayFast.packedGroup 6 0x209e148831f104d4ffe1d9949aa54b161c95253cb84d21cea858c05700a6080a70fc3ab2331386e02783a502ba00bc034483f88ba20fc858948a9c0706ac1014df99c36380c70f84571bf1380e21f84411c05386e70d8e28a7231a0435953138d860c549ff530d843a05f419081caa597299c52d85d914d50f7e1f083df0b92138a723c589185650fc31b8639259217a26e0c67f09761ae2670ce4719c205940af8dc099c333840b08cc49c8f391c6764bf38b0208c2006c00d17e522be00688aea59300349e552a3801a5252930c00d2591491600694529e0b0034782411f801a047a8fac00d25451aa600686a8a3e300349864d7d801a35f28f2c00d24892f160068bc4a3bf0034989463f801a18fa8e2c00d272139a60068e68867b003419e4beb801a2faa320c00d0c8145fe00691dea19300348f25055801a47d2802c00d22fd09ce0068272a00700348644c9f801a4152640c00d20051c5e00690048e23003438b4203801a080a383c71b25951ad60b986c3238913c68f884f08d631cc425c86b08a67065c780452fa1f200dc930400d8a5e003464f452f8e221c1c00686b50a5e14cc64054bd8f2e52ee3a08b88a97318cc14754b780622ebaa5ac3f70e9551fe21c83a923312e361738b8c89df285c50c84ef143d2366811803d11b132064c48c80a853005c011813295372a342778a8489d714042758a9a96ab213c3b391a096a7020c13c8256968f0a041934913a8522b02487c91309de243a4e9cb1109de2c5a4bec9cd13a62d4a4bdc97b12fa12845a349d396b213d45a549cd939a14042758b5493a313c45ac8b5309fa274a4e6cb4f09de2d22278c9cd0a0613c24e6c9d109d627325f4c01517d1107e20f8628a58f0dcc1b880150ac20e4a8e5c5051165457638f915c914f22a43ff88a7105651fa6a7cd4f107621249634827904e4c24169870123954f2e31393caa967198432f8570a963040415781329fef3fdc91f471582ba1c523a3c58308ae0fcc370874711214dc615482a5055a32ba915c71d0bb248aa9b7c5d926412f062838bc0951f4dc49b7893f09222a3a5f9c05917e544f604d913c86130624368921908620c22407c80f264552be42a87e100d951ce06b8028a8c3085c24f537d8152445a856c32328e52f6e10b90ac911f16144478bda8bd7021402180af0b1617042f545d58baa0e0a213c0f7084d4c2e040930aa51b1b042778859109214f2881c22925192afe28294608b63083c0319103230116be0228abe8aa316c42a885ae985300bc61448af8b324df2364c8af255d006e00d86c88307006c0c154178036505a3a2c01b0e89465600d9194a71b006c9c640d180360342755c01b1d5545be00d916ea40b006c9024bc380362f0a90bc01b242d2b1e00d8ac6a1b3006c86c4185803606120eac01b03a93fbe00d8fee8be3006c2f84029803600a22b8c01b0ae148d601d862f246952b633f84bb195507f60fd81fca5c3128497051718e3a45c2a55c2150695468e39091a2a85b084ca164e3780b638da9e6c3eb279952a615890f49bd7190c6f5441182121042423c037108d494e2c19252a6c3161c9b0540f8af641e210cc219281d46c625c91b08c03020c8e843db8c160f6a235c60108d51bb618a86ec9063083441852e1840e4b820b5c49902d504e61168138a6a74d4c9eb4623840e188a14fc685053d15be31d856ea6db14349b642cb85961f6aa53c57f0bb552960678ffea9471cc42a653f7807249325c6c633171a31228e5c1ef06a1464610e9190a34b085488251a38626468a457d3f7115d17ae14185ea904f1c2c381831f234a0c221bdc37b1016209c20286fb2395528600d8b9d01524652a4fc111241152763099314a93711c4656549986120c14a4bc5cb1909438600d872f21c1525635686af0e2d45de0e28085228d2ec62ab9176956f11642238f02868b1c845d8834487370e6c55b54939b163ccc0cc8deea92314942704bb58e562ed2689cd131a0e0e947904d13873e0e74689548f973a072aa46c21122162ddaa45c58306d54abe33c92aea91302dc20a54878f8a1e5aa42c7330e5e0a12a41c731097a1ae20cfc74d0f02067a29ec71f0a7952061908ab4804300cc010547f883211b40ee90baa5e319d4978547d861e42aaa3dc5f30ba218a2978c2d925e15176361821928b9137e26f81ed28f31c042a6485d8a5a2172809c7230b4e404aa3bc211220942766c9909d1b454abe20c92ae9fef3fdc63a509d888a36b220fc5d122c90df61be841f2139478e10991e2a1e343c485952ff84264bfa854c217215151d639b9382a8e70a4415b50df862a437aa1bc305060e07b4380835090bb180442e533ba676212a7e6c317286d3c267e6845108723c22a38c721223951be1bd914c9e5b0fac796546d8912512a5e0c09b178149f636087210dd507f60fe87168f6f0b9c14787b72171499e0be8304a30703dc80a4ca38a5614a4214488fa4fa223a465c2290b0216d4651435d8b6a0fa42ef435b8d0232aa013c57f24cd00962bf85df2066222a010d18300d1006ea36835b06ba2f9c0138021004a006c465546d86ba0d6c1db51a1842e03927f8c72f0d6532ee10b8ff10a7d122e284820d0e3e122c65d91a10a79480e7db8f5923fb0fa47cc513185220ad2838c0bf07d60fdc8989071240512a625491fca44f)) (q (ReplayFast.packedGroup 6 0xfc90352db89a2158c1f180230aca10ca8e0c0332381217619b885c87870b641e140258b6e0092840c48f270933f62838cfc9f874b6c5db4f6f962a2c5c3288b0c9ed327547e189de852b0a541594e29a1023ec26fed44d1df937ee2258e2899b337ec66c8dfc9bf73da47b7845b1bf537866f08ddd087a3b7a714c4511c51378621c84531bc12c9e79c8f1b08ba37ba208c2b908220af2592cb250e3e2c9aab8cfef05a5540e7cc8da707d63d627b3c4432a063d9aab7ce4323323b721a3c71b068d55b686284e6aad73bf476e83f31df13bc61f48ef0aa03042410151eb9c2611747dc4fc38a1a14445b941a7a33a069a2f8c5f109053d867e195011ec237e24eac53723d6502c280850313a94cee38f933b0a7d55a669d8f5907563ed295fd2bf1439559e49f8a9f05b6294aab2cd3b02ba384a341c6830e21555e50f95571415558e553831314855546aa889308f1f01043c7556194ca446c523555f8dc63502aaec0a7015200a2063ca19143a031c495555b8696294aaa4d2a1150d546ea8d893083f705fc0fd52d3aa922a2a960d2d3258224fc2528a64aab326e418b8aa698170c446055557862e2682aaad11b153d554e4a28505126955464a28313125d553e094812b0051546e4a28317123507ee0fd81fd02fa546aaa6ca6b062e26a2aa5c4eb09da2a1278ec45d08923c72aa4c943023226e2aa3c0431a21551653a8b691491550e4998a65092a2982931d263046555065238b6914c91816301860529661dfa801c0072005431e8638a8aaa1f06c4a6b4a63915e543a465ca6b148e26a47e68a6286af0d5c46552c589ae146a950d2c525412a5627a8a949bdb1c0438686289a0f341c767815d1bd954fe1d28ce8aa7b060c27051f5a32a47d2a50d4a1039d52661489498aa770a4418246d18da23542a9cc5892a593cee0648f3a85770aec8f382a88d771aec11a5537854a31ca680c4111a0154d6640812e96972c345b48b4aaa671c9c9a55531a1424764a97c01d072d54b68e286629327264c77c437f8e060dfaa95c567072d2ede195832f05220c32578cc8125b10bde0d882f7065525de2b085690cc51c5601787148a3b136428e43678afe115c370836692cf18bc73b45fd965a2cbc4e38509165a457c57f42d78bfa25dc4b182d712cd2bb62df85ee8bfb17f416a82db15e1260e151824292cb260c576896512d12bb65768bb691db083c4764cc782c2059466355298d0a0b4a935c13d24d648028ffc08b23fd236622e88d8aa4f11ec3884b7b8e4a1c6c5bd46cb861a1b2c82a4e2999b238a2985c041261554960ae8126aa47057470b552185220caaa8fc68b2409513ea27902a8d0f327c3434d059dce34141cf8eecaa3b3b7434d8f5e9e8316247a050e7a1ce1acc34082428e8b029c3a252818da24a02a8dd2450da5546633e8242aa2f1ccc6e05515a3be02ca6dcd02b195936de6db869b1b71544e3999390aa231ccc873550f801a0e52a86c70b05f20b4aa85d4b30d6554264bd8b4aaa0f0bd481555059a963db41d58fcaaa0711646fc55019bf211747e154ff8b7e1a1e36585708d071a0c3438570a9fb11746dc44bf897e1312874c21311bd353e2828d4ea0ab1b3c2b84d0f9f7e1a6c7dd4cdb9a1e336c0b08d4a9eeb3c5c8744e099c5638041d58cda9b03111c22e8db29ad341548604d5f9abe35a42228d6295e7360434c8d8295db2bcc16c8aec9beb07042a2822699b3114c22a844f1ee9333e6678dff19b20e7c7044ccf9bea0eac1ce8cce9beb33341d28df4a9f71a6c7c483a51a811a266818efb074a3baa342c6890d0a15c2a7cc01b29cf060c27254df88ee03522e4c5c90e21534e25392e296e32dc4a1653ed9c5e3db272dcced1cfe0eac72d4f498b8615c27a2d17f037206b4a734d01a9a6080a665cccb02ca34027a0d2450bd13b5e76b8f451e921a747a04f458d361a847a25295807232828d9c69b1e49344e94a91b31a460e746984d099a26342478c482d905a35fa869cfff272e2f9a76bced91dae1a6476a4e8da48a17ba712c3b708f20ef26e9c3b727da0ef26c4cdd302ba3a326bac0832932095a6aecd5d1b1236446ba90cb08ba434ca454d8fa9be363a6ebc0331941343e0b2815d1c49332e66581611a1d34060ae8df0931f34044c78ed499f733ec0ae8dd68c83001c32082cf248a15c283ec08507c202cc2b3907d29e934460408d10a9ef11d4a48851ca9eb001c1018fef1cd153ce0fc81f1039d53c638587010d6553be0df81b3040553b6829851aa9d715642d554e987fe1782a73c14f04053ca62c485ee9a133ca41d58d08a9cb1a6c8bdc23522f61542a71c5971941343665684711a19538602180ae994315e465054df8d363642a6ed1df015d0d6e39790bf06b6400c12154db99561adc2c4938ca9b3040401454d781da03ac1014255853609540145287865e4a1c15c4035806a1e72a6ac18309c5438e0488028806b00d43b9875d21c5534e082814ea4f349e411754d18dce1b947df40a1806e028487c41a98b6a06a275fce111f4636947d88ebf1cdd533e32082a486070c4c4d2425d86060972a66ce751ce21b9c72754cb8c5a235aa64c5590c9a16a2a63c08d07c52bce16a82db15e52fae5f59306a98b12ac88d54c3a42e03baa57d4af24fd53066578f22a97f09fc478549586f6496aa29c4491a81) (ReplayFast.packedGroup 6 0x574ca4955c9a6c23e942248e12a6c338647d584431f713dfe69b8e6d1efe50047d34e639f5a3ecc2208fa29cbb39749b08e630aee397a7b8d473082536466c88f1b088a3cba19dcf7114390a8619d82a08be3304c5fe85f09a6b022cae44d278c5e2aa655482308bcb07c42f24d199a4e34d41ce8d18abaf37dcaeace1507563342ae9c19b033a3582a0bc6f9220d47d610e941696ab35841f58e0a8a732d5429c4f25825647d2352c7230c3d18fe39286a489a718fc2694d919b223c92ac4c1f1083955de2a1957693d356241db496f995a406c94444f189e227a44b755d188e210c2ae7c47101a906060c08df8ab9b07e40f881ca98d30224634531ba63657341d383ad1a3557367ad83a91a79549e79a8d0b1c9e50047934b7b96f61c7c3948b7ca8e7034ca3954c780a6104aa2acfbd1ebe0eac6a04f2d8826034c9a64d919e5a36429f3c1bb035e080a97cc64328a9134e86684d32a4e3d8a92cc585155208ca1a2c313068944167cd83ab1a653f3e7ad8fa7088a3ef27bcc35306b23d527b8c48f094e256a4dfc4712b4513ee4df8acd09f62b5a242c48528ed39769b085850af63de272cce5d27ce39627b1c63f21893a1697c92ac9cf3496473c4e599cb2398a73ccf6308823de24f5c50b0a1a13cc4f54e5d9d0a39e472e4afb9f9e3dc42228fc093a3304c1f14883910644124b7c4f112de2742183cb4f161a0c4c57d4181995e3c8c18383050c8606024f4c9d109e614344f4540b9f4a3ee42228f589ed33da4a0554c19e4632bc82653e788ae10fc73e488391061872389c7010a951a0e385870f0e261a0a930c5c1298d48eea6092649633083c1e149c798d22c622fec9c70bf928ee5408a4b062628ea879c1b729b93c360df81b324c1366e91d85de9b2b0c4c5b4425d811609726c0c01b09cd357e6af8d811b2a366a6dfc9f3229a292a0c4ccaf21e617840c446d19e1a36fa0c4c18927ce0a5c368545f9dba111477a4dbf920a026c4da4b598d3a1a846df49d593aa517c5ac55cb970e139aae4c00d0406021c01455c786560aac940557d8a062db2802d0052af9454e8a98798ab8b37bc7278f1b024e3cbaae1c10117895706940873b229556fe6c595bd9bb2296a94dc67f253556eead389a68e2b1a6c2bb8714ab73292449a89ab14f629bc97e8a78aa5f291c51b831314d50f6e1ed952eab6f02146d0489188ae1b8444855b59f52111c70b55b39b46111c6b055b194920b6c53c55af857a305aad6d0c11a3956ae0e08524ab533ffc4bc80d707294b764a292dd14b1569e48d82d513452af655e88dc944f292416a8a26a9fb296488d8aa0a28f451c49f54a78c0a4f1a8a3ca5305aa28b255ecabd11ed11fe23f89329a9b085c29e4cd599aa11746a64d65a9fa3592448d4a711212cde0e291469603141499d4973966e25cc16d8b00a69f23dc88d890497cb16dc5f2523ba0660da2787c08904053c365b48f0c84cb099488c927e9e1b269c04d88f696af2c4c9a78b569de72edc0a74ef1a47624e2650cca11e1a0fcc7784ca19dce3c3c1f38ef297630da45d88ca091cf082447348db842e083446d54a7a066529a6f4cde91e0d56963a58e42a73f0aa4932939e9e1b3b8c1f68eda9e133c2478655a38c7e10b2384c2b50e120af2ad0cfb11b4a0fe47d6559f87f235fa6fecdfd1db935266a48d4c85970b2ca3b559d926629842488a5eab370fc477754879a06057c6ef42e385c6521c11955998b2e52da89dc7352275565e0e280b0ab2b4664767505f8562199233bc67720bd564e77e8e8f213235faac8c1c30161563e86282b8aafb45cc2b848af8e2222bc34653c5802a4f12a81d2d9182603fc07e94d7228d361e7b082a88cbb020c05946578cba155432b4af395e6361a38bc0eb0e2d53260418270a6db17ec67e53578cfe32aa9aac73715690a9e7b082a69bf7088439983509327264c76e497997861032491c9790136248a66ccdfb19b14c562b694c8938f2cbc57f8317138d3686314908326292c7e9ab93549633540c6d0957c95eb3d643a58e7093bf04f457a496fa6da277a4b5c96b12de123c24d893892df25bc2488b1a92d72c7c4b584a7163156364da8173147d542673583f11ce9259e4b38e389d9b39b42228e7695833b34314497b92f654224decac1137a0c5c56841859ec206124bdc97b16a212444bf558b951a293418b89ae9b430fd46d05589a00203520e0c1c1036a080a0c1c18309cd561e00d84e2aa0306f40d882029ecf50ac2604f61820a54026fccf611bf2116c7b355858e621992a17c731285d5106619856d2881560e2e283e28c2b395c9238d6e8b9318548e245c58b8a1722ac0c42b257155fe268842eaafb364c1f78f52aaf750fc83b557985b62872abad5750e75272e28389caa2cb1be48b2554daa9a291a871d19521c538867998da7032e384a6dacdb5032e3882abbc7710e21097e17f825f055155d606c85e0aa430af4a9082b89813250454884911511100620093e7181155ce53c8935149252bc53a46498e1e1c343248bc2800715ec00154c98aca17a2a26cbc308254e1638684129c77081c08c850f0dd9229e2bb94c887470e8c71d471588921c5227ac4f5114d0f0e38d83c2804b0fdc01250818422420241fc03d107d4dc631e93709e2b117478a516f8d1645ba5bdc72316f5417e106905ea40f))) (q (q (ReplayFast.packedGroup 6 0x184c4da96052c0223a4181891aac0b26e448d87598eb226ba309c91b0c0e26dc4d886132bb226e25dfcf4f177d57662f989af1e9e2282309c6070c265762b01c38925212286339852b0e46269c44f84e9135e2684855830f063e26ec4d286510d8648a44505601923626b4309899f0be6429493f55f9abf23ae44249075123652bc4d385f304ea3536451899e8eb3128429b85f30eb226dc141860911d2267c4dd90c7214a35328a8d07511451d66250868f0eb223a4181c30320b312844d743038a6e1c34387827f134e1f5488d830f2b4e2684984830313752efe13f89a68eb3084c39485f320ae4164424884f20ea202c3b3887d0c4215d4451899f0c2626b48a891cd177e466c03083f100ea31d43ac80a2abff267c30989acabfb0a044d352918e0a1c3c25b9290abb34bcca1a8284a41f483c03654c7850226daa49c275133d504e2e09076a1e312b410990f102d11c5e0e28716a3a34744a4951758b6e093a4cbc039132e45d2950d21f14a92aa62c28aa8a43f0a0ca098a2e9d831614118879b10ee1964917862d1d81437686e893e9ca700dc729809ca4273d747a983ed1eb147f61f991fc9e1f1464909440d881a104c0ff8f0ea3f70aac09a516d8062487a809c1c717f5016623c80589a874a24a638242997f07e495040519a86014465f4a33a02628ca69ad59508f234d20d0c209013606827c6c0671f1a31d279fc25b04ae172c8b64df1aa560eda5efc6e317bd33fe67f8ec707563ac26dacdf123f636d26f8cdf11b1a066479f49dd89f22dbc4ee55c98bf64d9aaaac66d08dd547697991568a43020c8da44f18a4213c47994ae5abb23eb203ec07d15ca5472a47c21b291d54ae1c984b7072d1bde38385998dee4b8a05ac59901694d866a08fbd074a3e22997d3612b91016602c814ea5cb0e946ce47d5936a2da44d343af8b4e46043ea83ae94e7555452b44f7935629bc27b8a72a4db4b9452a40cb819a033ca9580ca95df130499784c492db25b43ed497588ea35a24b1d26d14b11cfe1aa804f0e7d050e57789750286258aafdcadb15ba17645664ee1a42e4f9a21bc437089a3eaa6f0cde11dc12dce5b99548abd70ea41d38cf0a6b34d6472b44dd89e23f320fec5811d0d023604684dd03f940ce2db9032ab0310c415c542ba85640aa901d393143d431eac085030a0226ea7e6cfb51a763e0c8258e7095eb480c57a4a85951a29345428fcd135d3b668638f7e9da73b4c76c84451d9d565602d8028ab032a8428789b4aadb3e1c69f8e7520963eeaa67ca31243a2f0a6f2c58d27a92cf67718ab71bc92c165828b6916792c2659f8b691611137626e83e2a8bb2a1c5b48a4c938727245b489c28d071a0c24350338afa178c8199022a53f0fcc7d04ce799ce33ca8b9c1f722e5486e88d89a69e8354841974e5f99c60eb472f4e898e161c047a04e879d163a1c2be8e889d1715ec2bb85751d1539e630c929e92db20ac90d92ac8433086473c490d843225b4107890ca54307fc087947291cf081c47350f397da57324b6c2191cf225b2874c71f0a81400e5118b6d145929464da8aa1062a28fa3b7c7f30edd28d605881bf29b9274e1c489788d93293c5118a510d9228d2276c9d30a0a13b2472c211042a239273cc21721d120fe7098ec51eb220fc7dc42a18542533a406ca11141e27b450b880d14112dce950850b15412c8e5b984f916d52c86af58938962702c402090f287bf0f7c270412d835a04b247ec0bd019223f2574c8f5120a23dc485945d1211266e47f88e911e6242c48492f511b9247e4cd891e95b3110c76f46ed8a221bb2567d003048524661d9840e922f1c6c3744915964213e458944ed93a613b4591491192ee49a46c0490f921e245448c8910921f245c487491989f2246248bc50509da245a27fc4ff15b22ba42858ace89ff13fc566850115a113fe27f850515b92bee73c8afaa05f40bc15e50e38ea6002c03449498af625242d64fe183a63f8409490e2a7c321ec83b86af0d5a491299fc04526bd2de67c18d3b1ce250047da44f389fe13cc2858b7897d72fac5f45081ab2a4cfa12fc0ff27c1022e045825e9e9f0b6c840432186423d3a97cc5bf25f12dee29b8b7aa5371cc494d4147828e56021bec35906f9336666c9458a92b17e4a4a550b803655b283ec04320f9434e1cc90d2a9ef07dca7b528d8a524a322eac3550ba9528610d94a096e312ac5b845f78d02542a1b3c3f306cd17d62fa85f70f2557e6256891aa9ff53fc8f04dbb8a122a1a6d7d22d090d359e6b38dbb089236ba96bd23b0b864b5a93cc03724f1363e4f9911b13fd35e66c78d78abef46540e8549384e21c42710d4931c4157d67ef8ee8a36740ac2604f21a3663c82af9c09b11fd0aee15d926b2be324c488d893e8577288c88d8a2c82f305e415d55ef82c2059466855ed82ba342a46dc21311b557ae5438a2917a62a2a9a6c23905093c3e9308f0f269957a60208bed0265579e50e892b143252bc505556f888a196aa2fd56f28be3bfa341c7030d05579650e9341a6824d0e9a195958d3a1a847de4e3dab2a38f2af1c58b07795476a7f830a9d5754747ad46858d0a3aaaaf0d289076d577e25e944aabbb32f40288d3682f70e947c1409182f60242aedcfff081e183c1ca5589897a56247ff5361a6c2116c2208e0eabb33ee434c8fb4a927) (ReplayFast.packedGroup 6 0xd1e06489b503ca26dc13d88e924fe21543f09323134e212483a82750673267c181c5fb114509ee0f289b7137603244da821313562afc2fd8277133d05b60649059136905ae4d080c9136a26ec38f81e5136e50b442a87e102da269c0b5947682db09fc0b6416b819226d44dd871f285a21543f084ab134e1f540b595a7061e0c4c4dc8681134a094e98486cf04821c042fb416d819226d44dd871f285a213c3b3821311d2018c304827502aa18344d341558e3e45740aa816c83cb07944dc82531362032414188e9136a26ec38f8213295a26a4a168063109e1d9c141827b11d1094e06489b5092a094c140921a84a7268406489b5092a26ec38f82130a8221543f0825284f709e4304425383ca26e4397828311d226ec14089a70932569a0f2c281134e0b6c06489b5095a446a0eec84f03c644520aac1e303ba07940aa416b934e032403689b4819305ac474827f019105ae06494c702d626a40318253133e02f410780e70ed222044dd922b135505ae064834102d6094c4cf827b13620c0ca1a83390b6226e219cc73906724f8ca9640c982d6192c129899f04f626c409f89a706f626e406488e908d60d1c30889a900c6474c3bd87670fc518464d3846b04f626c40b5864b06f626e406488e90c2252ac39089ba8c2309ec4d8816b0c96269c1bd89b9097a0d1c308813f0fb620ac2378379077518462358253133e09ec4d8816b0c960dec4dc80c911d21bc437d8bf1295511ae13d89b102d6192c1bd89b9019223a43988253133e569c34089a1290626a44dd846b09330c0c19e91a3134a1b3c12085f688d7018c3ef87690fc50dee108849b0ce60b6c60a40c982d60a0c4db827b13624bcc4d489bb135e192c129899f060618443ac89ad027e1cac24c80c9292a17ec108846b06f605741d587d7103e21e41a484650dce324a3acd2f3195a4f5a308d2f3135209ec4d88283136e1cac129899f04220d2c3ef881328de1d920b5c27b136205ac4dc89af04a6267c7a789a7050216c64db85fb114105ae2d888e925e626a414189b70e6209ec4d883030c2253c419e89a30eb205ac3b2c9ad26ca54749a8475984fe56ea308c5b111d21cc413f89a70c224e44ad346118b6223a497989a904fe269c1088253133e0a0c4db85fb0e6209ec4d889af092204fca3b87db10562ed41d295550d6516c62d885f3897a1ada2d8c9af04a6267c13d89b11352018c05e820f0e62124409f80e70eca1de441581670d6619b4a29846c859702f42fd85b084a709ec4d88275134e094c7a789ae84a717cc4dc84bd0c220e6413a827b1362520c35b942f0cda19f44d18253135e443c09884911bc5094e4dc89a704c204fca5989af0b661244785875905ca094c748824b0f461d0416585508eb326ec4d389a506560c4c76a46118be609d44d382db2b4e26e4307c681290517ce13a89a70be6183611c95a68be709ec4d889a9093209dc4748275134e04fc8e987790fb6469413c89b6868f09ec4d88491135d09ee13d89b9060612e433f8731083a07cc85f871084f70d1c4db873504f626a425b921111d2083c18185e5135a42344d3872705b60d2c3ef8813068e26dc2f98379229a09e44cf45f384f626a425b83ba8bcb12dc1c490730bca104a1a3c5f3134619d41a389a705b651dc3ed88951376534c4d745f3868e269c16d821104f626a425b8c2f135a26ec4d584858bf24dba1a3c27b276e26a213dc5f304f623a41a389a7298e17eca49427b895e0a0c4db85a70bf6267c242827b134d121616d84848be717cc4748283136e169c30646099fda267a2f9c347134e17cc05e94928be70d1c4d3820f00c616c407389b70ec209f483a8d4c868f083c03184af0e4e0b6c9c5911c860717cc1a389a9060626dc14186070c1223a44d6899f1236018c107906122a21d82181c91b0c1e23a418189b90be60d1c4d4918111021da4031820f0b62418405e95fe8c1f0c0c4dc83471352169c2f9891b0c1b09fc4d3821105b62ed2181c91b0c1e18344cf860b135a03243ac89b7060626d41a389a90be6203a307c91b0eb226dc18189b5068e26a42f989b30c22183c4cf89ad0192203e94d9445136212244dd813f06f61c7443c880f0c3d26ce3ac877f123626dca5989bb221e04c4abd8e17101f17644d54759860626d41a389a90be60a0c303860911d226b44cf80bf1236018c10790610ec2202ca37840513620de425c806b03de1072309d0c7135d0c0e29b830312350d1e382891b06061d644d7834711d2484425b8bbf1361078633986c10832482c414882b107a216c0f090ba868f0d1c4db875912360c0c30989ad0be602fc4d989b1096e4a448468379134e203c20249b392360c0c3ac83472bb226da301c0bf041e0b6c9918483a6421f7c3b4881324be03921a3c9af0506246c18186030eb21c3c25395f9135602c41a389bb0ca226cc4d884b7256a3ecc0f78f2909061344a0f49b39e9e57f21a3c9b312360c0cafc84e90eb2129c304899f066e184c4d6852d0be626ec38d86510d820d1c4d38225256a26c4339841917650d1e4dd828311d2083c30486030e1a0d0416d8c15068e19d418783132aae268c4d28291210d57e63ac891b06061c1444f8547134e12dc7a789b08eb326e4387891b29060c0a309d6030c250c0e4da83030eb226e2181c9b5060657e4474461387fe)) (q (ReplayFast.packedGroup 6 0x82c6074ddd9f3e3efc1f88dac9b9f0e940278f8c946b3444a6b8a3497170d542cb8c24805f2e2c6e2802f19d1372e2508a6e9b772a046458a04939b552c4e64c6b814e06ac7f794d698c717ec1334ba58b2e0e842d648b79f0a26d46d488b721ee38541fc93eb1f6a3ebc7fa8019288634f47398fa702be160407b843d247922de6d483f9136a3ef46318e15008a3e147da90fd26ee4b6c1d98e731f4e3ebc316843b18d61e543cd881510ee22dc5d28f3498d715f481c4ba5838e47ec02f90451749318e69e83f9136a31ac6318f851f6a3ebc7d383b325b60dc2631cc6b08aa057c1fc89b51f6a3e9c2688e731e46318c07a805e98d731ac04c8f8507663eba635c44901ee057c6318e7296274b6c3f880170032510245cc58118d50e1e3ca879b0e7a21dc1c38559117126d64da8f9b07d22c4c7ad4c87855a4042589cdbb1ce6010c6438dcb1f5e455c1cc83b31b9e38540e292d904be03f45894dcf9a7a3e140278581129e3bea6e5cdbb24de3ef4739858122ae0e646e58e1508aa34f40af803b10a648f4871879c9b97071464395029b8f0afc1214dbb9f360fb47da47b781ea18bc3db4db5837e25d4a774db38e02060a589d4d7015910963cd88770f3a00ec3168425101d249e1418926936b26d46d4494786b2251a0d4c58103510d762bf835c921b15e499948e7800e2c4a29ec5010a79086648685370431083610688e6811704240454d9b8b8643aa055c04101560cfe0db80071c05061619f8184976315d45d84d89978656a26b3d5c7065d358e2bf8d9a9a9b0fdcada4d2787ee56ca3a2c21b0e8933de25b94f699a71c7c9464cc98b0a349a660c2d924d522461f9889097e31cc435c942f2a3114f610984a10a79237e10382090416237a5e8ce732a7e39925dfcd67177e38642218db2977f110422d8d62976b11046694bb39b962ecc6e784431cf92ece220845b1b8d2eae35b95e486eb516c1ba4ba38192431c6dd8a8c9723162c60d4b8b806200ec6684b3f875a34ca560d4a505092a5654a8e730af2395a54ac57b0b0e3d6a4eac9d51ed12a1639a8ac0944742341424a17a17e51142e749c9875615e44e444fd8d3e41c20d4c3f100ea43e40d485b507e2029427e9128942b2f444034a09874a15aa4e5c6a102ca3fea4e4d193001247022b5c04f006245b4119901d2802184c10787950e4615ac9d649bb82ca45b24dcc69f212126de65e92e51b5126d61f88f9a80a301447e083a51f1526ce4d985110a0a27224d9c9cb167d07360fc81f1039926c66bf81991bbd26be320902a935b0c3cae981d3019126ae31d8974928f08b44a349a99f4e269e1d58d36934b1cbc87349a3934657d478849a393463c0c2228ee293473f7c2208ede8e1f1e8499641d58e061c2c38781d489d713ac54a8aa093430eb42ac85551745267e38e872b0631246e81b8075249d04b607f812c91d33ed469d8e711c3e3d62462cf211d9d230e7688f350d363ce21e3cf611b0e0f1c16691de91673c94a9a48a1806e2e5a198c3350662288a443c2bd1439004e50e8a1900262852417cefd2b3635fa407c62d2359202e79483c90b7a1f5412345e58b0200dc2f2879904651fde15e87e3856a01040e2910c8fab162457692a28f4b2fa478680b08f473cb4660477b8016017480a476d8b1a33223b4ce3719591d66a07815d0eb11d960cb80c88eb716145c84759a09200023a7cc751712223491f8b8b173d1bc60e2889e8abf20bc0f5855f08d9184e2bd917d074a52f2308c57b297a41e2306c57b074a013c8b64609874a2e22301d1ab238d179603987a50eb621cc92480a3062a50322eac5750b56456481a45b185064a8208fd5830046047a0eac711254646bc0ea4541a232428a298c939143a0b6c56144279bba0f9476f4403a8e644921e5c0e5234224321e3c029047e0aa21e2d01726610df62c09262860708ec142417184da0a12063c9750405030e8c293f6814b00dc93d903880cf17e43014013925612b410987250a6e1a3c46288c308ce19cc09f854114360c0c93f80c7235214c488480a523c621242cb8577089218b41d2804f005e03dc405883b01861d3c3b6888700ce407c32d850906fa22342ea87fb0fee004c40c8171084e0f2c895437d882e149c46185f9239a48a41df8a092296285c1e383c506f9030e07b802f0b2e1cf440a85f50f26223421383c50186100a181c54114361a3c95f892b04ea27b493f884920ea0c0ca5f45418a6e0a0450c892b050623c49078a0a893357cc537446b9b1233da1a3c12b008d0ce6aab8ed684f7074c6da80c883e70eec1b8416dac0617920b5c4bd2906516c9c64147838a2bc2035c1470732128c960848d09120e6420e81ef00d64b1c98d414782d603241cc84a325821cc4246867f09123aec0a384a511ba05b4303854f03e207cc9d591b127b61c4426d852282db251404d8209128232e48b8893104ea24a20a3c16b0732128c960848d0192122449c820701923aec47f809b0e6219fc0b6814704f6181c2a781f103e646c47828ffe84f72a3404d8a89197245c452681e584ea27e20b6c52317562a120b5c399094651b496040c9923603240b6823903c9032606489b502d6269cad38613116505ae0b589a9068e26e406489b50e6637044d8849504ea079606489b5042607944db827b11d24aac42490750671) (q (ReplayFast.packedGroup 6 0x79c63c86f518be0ecc48f45b9889a21142dc46f58a5a32244208b92826f32640f48c9103ce31e437a8c7f17ea1fe462583f7026e2f5c081921b18da55fc2388c5f250a1d2a3fcc1e718f22c4c90d8c6c826f079c63c86f518fe15f404985290a56149c1b183f72046117481687e50fd6134475a873d0f6621dc5b28b5f16d6308c238816d219648bc62f8b33026e262a37acbf50dea312c22880390afa0fdc1b693c30fdd1bd60f38c7916261fe463641e783ce312c37a8c7f08764ed440e879f21f22fd23fcc52d241e2fd237acc8901322e4c5fa8399076645f43fc8c5e83cf00e460841db89a22d2209bc2d9095e076c0f386f50a5604dc900923f239d30461fb90da908347e48be45b987f2144a269d03d18b107a664c81e909a616e46258bbd0732160c9e6884118d916e626983990b720ecc419cc891726317c93b87fb0f3e45f45fa45b998fe162c2698c99172231b462185b90d3a30d22dcc3990a56149c25888331ff216e464b8c109887115484b8bd689a744e46258c431932160c93583cf08ae320c92d8bd7188649ac64c8583079e11149e6926318f2134c93d9315246d4a161ce8c8889a7189c31284d324f732241ce8c5ea4d707a45de5263988644e40f48c99177a312c63f858308a20f3a621cc4318d9496e89c8c4303d240b464c52538fd606649e8502d977a31b4625858308ba0f3a621c1e919322ef4420913918952106644884119060f245fa902d08ba11145eb8c4318f140b601c925b18be40b43cd8234a05b14ac2938819106e4ed463c8e9118fe1a641d384b0908300e492987ef0f3e08d45fa48018a52149c92983f508ae21021e7c3eb079e20048164ed58b063b5292fcbbd19060fd4625525b873a522c81ed03d24ed10962c2842483d307a42f6524f98022f5a922d2a517e92ace1ce927683d346e45fa8c4b19124914608803f03d21bf46368a150b711bf61419285184202c20f4c2830a4e2414049827903d2076c072876120ea312c3138c351932322437e85270d362e1462f88a300b6439c55952458bda09e48ed4c598afe31621e6c3e90799486e296920f90c64f0c40351fd819e1d149ef442d885a430428c80aca2ab018c605915502cd25ee4bd94ad269147c68f78a1aa1934324153446988d210b28f2c9b51f75477e06c8284a04b2f9c8e9902506e5474e5f3809926d1474634d86baa39b1c343b88ffea38b078c60551c18b96446215bca2905aa24e210dc21b2a9e4df415b8f61005146de25b92109aa709bc1424c6b847a0a125dacd531c322ed466b419f82ae05740cf4007800e31aa51ac007146936d60038db49b0f001c6c349ab800e26aa0eac00703a922ce00388b2a363001ca9a43c7800e0f1a38bc0070e2d051e00381468f4b001c3d2480b800e202a3eac0070fa9047e003811ea35b001c8e8440d800e1032578c00715e134d60038d349dc3001c7704975800e25d28d4c0072a713d8e0038f629e4b001c7925193800e55da4dfc007137d134e00384d2a30b001cad55181800e4f9a8bfc0072b8545c600395a2a2c3001ca77515d800e5372457c007115d0a9e00382a69ec3001c7b041c1800e07023a2c0070e893a260038e889ad3001c6b45159800e54022e2c0070b89172600385c8a2a3001ca964d01800e3402531c00714c54536003950ea257001ca8a4f45800e3d121adc00706b542c600390b09d1b001c7465125800e535a723c0071c8d0036003800ca23b001c9645119800e4a8a88ac00724891aa600386a8a217001c8f84d7d800e35f2875c00723c92f160038bc4a01f001c8ef4fa7800e4712734c0071cd114d600385348adf001c2b74c81800e45fa5f5c00719011c4600387108407001c1014b99875a2e62063c007018d094e00381ab2a9e06dc006408b800e020c8758269190a095c2b3943f1f4e094c1218057011605f45f5408b990a159c982900f01160aca7d3cc850ace020c12b949704e20bec191900f067a519ca4281ef03fe3e9a807c007048639a4076900ea2134c64af7948684b7096c11e94b2a1d7020c5fc9006a1c7297464589f49fbf11647ef50c79286169c4a04c0b841e4582241c2150bf202fc24191a492c703246058962a17757bc98c50b39df23ee45bc869b1f691a1e3858686a147001c65587d51fe141ce8399091826237ba839c95502322b3214dc019053655c2830c45108a6386282cd19528750c6e01d831aa0374a2480d80d4a08b47f47ce83e71f6d4046130887e9fdb223492d4fdf88ae38627e0c39f264931d691f8bc7093631d2129c68104a53e9e00391ab0e76080c077900925d6020c290856729ea39a4021814d21a634ac06a828301ba4b2cab64f8dab0a153262ec62d089203dc62e4f43841e442c8e944998932032278fcf1f1e8652d47284f8b94420b645214f69a89e5652796c00727c13c86a07879b10ee1a6c22d86e10cad3c7634d8e1896ef1e6c43b880e923f4f542b2923691d746dc5bb48df91be23ac48f463f8cea18fa061c57f018640d2788c0f502393c3631d92369e1711c45c34f058d3631d2207d473081d3c0e1d68c289cfb0fc473e4e9188e23a42771c49321653b7e1f890369dab0dac3f387410fd621dc32c855919e93a46abf802327a539f62da807521364614a0a49df827e277a6f9cf1d1be5072e10e81ca9c07364c0cb8f1a9bc7) (ReplayFast.packedGroup 6 0x2e4c02a8c7f17ea322461a814b18960eac055810718f210fc0f4410780aa31fc0a58c4b020e3c347858bd701e2116492040ab99122e4c02a8c7f0296312c1d58bf50af630d40ce8107015631e47868f0b17ae03c40ae8759202a03740edc18b015902ae0558bd7070230c45d681da829706740838043026f0ecc8b340ab888e4ec4452405580aa32240a580550156114c01e852b0a4e0e9c5e481368297058461a405580aa02ae0ce810724de312a02ac489000a0674083836d0c762f5c02090c500aa02ac1ce900f029611f461f81c317f90e760ce81070c764314081804100522f3c0558c0117fa152c129870306c1052e0ce81070c76431402080050a5a021404194b1201e11f46008c1f18ce303462d83e7100902ae10f8bfc80ab06740208055015606dc5fe4055833a040c020800500fe00a402a8c5e81570674083863b218a052c1ce81f7010202aa1cec19d020e18ec86280050a4e080c23e8c0118ce112c543414b820601045fe81ab036e557490b814b04050db66448bf5074e14ac2938c790872481c3f5883709621a8461a41e98af200cc1b5939d0fdd00161b68005033a041c6258c7903d2158c2c48c9119122fd41ce8ab30fea1cf440187e5079a31ec63683f324ea320a0f4c36d18964a140f4873d10c2041c0028c7906da312c644859719ea1a3c93441e986da07a4625400586da0014625436d820e49bc0ce4005800a10fc22383cf06da076a1e7cbd7070306740838c2319060abc7ea4005800a1f9439e81e8800b14a4295836d084610840028555250a0daa1b6c8170fe607a65598c88833b0db40ce8403191106760ce8c91177a0db41fb874b17e906760ce81e918f106760ce83ef191107a61e7810717ae31bc611836d0a5214ac07d8633085220743cf8c3117e906761e78bd706da0d8c08385290a56497c0f48c910702067462082b107d22fd463c92a50fca2054210862b185506761c08c8306da0d8c92f8bbd0a52149c0ce85b90a290fa631d83e8870307a46488c83079e2f5c1b68107087e31e431d838107d30ac461543819882320c5de819d06da10fc63c844b18fe0f3c5eb81070c7648dc62f836324be4a145fa836d177a14b4295858718f6265c3f28009070107a6641836d079e2f5c08381e9089610fc63f8c790c7648dc62f842d191107a61b683631906497c1e78bd7177a041c2948527115a1fac421851503d2062ca028c40879f2ef41b680390a52149c2158c9107ee0f3c641845924a6300a1e7c36d085632442bf810707d231e431d8bbd0a5a14a4644842d18be113463f8453074e0f3c63694431572134483d8389166511362158c91191210b462f810707d231e45de836d07ee15fc31d852b0a4e3c2c238810b157237ac63693cd16a20e642a1854514c510b65de836d00720e74269442b99120fa463c836d06c62ef429485270af20fbc92f8c8308b206643f48f9087df0db42bc8107177a0fbc63693cd08070eac5c943ef8b8230cc011944287d32ef41b68107088e4ebc40c87eb115a324492283eb183a31b21b6c10718961634a1e836c870f4464123436d86da2ef40838c4b17ae0fa41c393cf177a320c0cc81070a5a14a429583ef080627644eb84b7030d100e5de8c830332041c294852b02da38344e789e518da0fe40c38c9127d63f6482e43ef833214b4295852713b6279c1c48832870f041c2c68bd70a5a3fd41c393cf003231fc5c9815f096631e431d8b13170e274c29292691d76248c47143e9820e16345eb852d0a4e0fa47fa8387279e006463f8b9302be12cc63c863b1626511c5c393f313a6261a1f4cbbd19060fa4296852b0a4e29d45368a5b02da29c21f4c3ef07f231b45c88c90870f041c5c98bd727d62fd46448c5f0af6013c4a78c3486db041c87b8c4a83d314a4293819d0dce145a0edc63301f6328a09bc3a70af20daa083c13719322ef41c3810703b631e40f48c4b08ba493a0f4cc99026e2ef4083804306e62fd4644836d03d22f5a1b6c52d08aa31fc1d98b931082317a0f4c137177a041c1c38c9903b6300463c41db889226345eb41079932041c63c93b5103a1e7c5fa8c8922fa2e4a083c387026e2ef40ed8c4b008614b4294852b0a4e2c4c1b9810716c22dac5b3842b0805041e0ed8c4b070e04dc5de804319120dcc64c852d0a56041c5ae84b70d622d8c63f4107a042010c1b9816d08d2430421684d5020e088c29a41db870e32640f48c910afa04dc5de852917ea00fc2898c7907d20db43f28ff9079a076c63643e98a2631e41f48c6d09a249d42b690cd17ae214c3ce87ed0ca611341f48c6d24ea15b4603465387d231b4268907f26a63a4463f8bd91725144e01f88b9276911360c581c503922f5c62086e31e2a308c75a8b4f07d231b21c3cc9903d23244641844d070e312c1f985130b73210c3f59244870f320c22681e9192232643708137177a14b429580430b722f5c1b98bf51912194c63f83b31726317c8be804f070d16e6641844d03d2324464c85b918fe1b84644865397261a642958527075a12c441b883510ce222432945b983d216e4648444d83d2324464c8457089a116c6258c7f17ae16e65fa8b93191200c49bb83990766317c93b86cd0ff5079e0e19304826f07a464c8c91026e320c5fa83f903ce2f5c22d8035833200d442941e78b7231fc37088011896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97e0e481c50729053e021803506363fd48dc814f038a072412f839581ba0a0c15e91f12ad9097e18d804304be0a9e0ff8a3484bf20d418d814f039207140218ff5204206fc8a78caf057a36d48dc85a51bda0a9c8f88f371d923a9c70b8fbf0f6e3e720a7c0b100860c6c688831b00863fd412f8be301da03ac14190212372455c89280c7216200a40429491229633dc0a782cd05720cb4855955723e23cda12fc12f04be4ee407e91248637010c18d839526050f3689280ac872b0c6c87e8565006a06dc1ca804322ba20d45f481ff12ea54f218dd157063605fc02180351fae3fd42b28395106a02bc5f48bed224e54f403f90c1018e12dc0de821d057a305c27f8f32872b05fc07580ed014e031c5ff938507bd0c6e02180b101664c1c62b80eb01da0204a73953d0c86031a183d44d07bd08de1e68f9880ab45340de915c806b0ecc89c93ff006a3ea41d98098806b01541d9809906e215841b98015072a11c473693eb0766455c04c92c707fe0dc42b08373002a0e542388fab08ee47b400b93771ab6368c11b8f952622101c01a9193230900d66d18837265e00d47d2423790c6201c3cf8a1510a6387202ac3b306e215841b98015072a11c404c93eb1f560ecc04c83710ac20dcc00a839508e23cbc1d9809926ee0dc42b08373002a0e542388e0f0766455c04c937706e215841b98015072a11c47368d5b046e1e6c3e986e308ee005c2b992c71b4634dc73e81971f2a0c6c18e840705ca0d041838fa523261494a478054860f0fe422d8306806b383c73680351f5520de7d283f91b450ce615e83391439153e1dd95e3077a17b42a781f10e6a3a3413c8b9127b6035423d901a89d713ac54d8a86886f10dc7d2843b1f7120d602193ba8afb15f432b86590dc218b47d248339e6e20763708f3289ab40945f391d306e60dc496d84d5003215946a848199ac237dc1fb8e16902f502481a40a58b0202923d8c7b1083d200e0988e18834f14440d38c9c900300e4019803f19651fee0208beb2b29145e576911c881b010c042805b0b42315c0578517232a03b4065827729e9078615e90fd212e15842b185651bda09e40f087090486478400e946483c30af484b837f26ee0ecc0229131056a4d541419205059a239c3fd91810112200439a8ca5096e11a440181e1081a24d2401c803105d201653f893705b6292a401cddd23ca1a6c76c4801aae637748f2882f0d36295cab195268ff74d548dd957316e642ca3fcc241135d1fd610a820f12611ae67db86e31f7113d67d18fb30892384226dc1b30152029c7f79124881b1cd427a84db043e308499a92b50d72181c841840d076629c453c86e984220b6c4b68c0e8d732d145a08f4f1685136e27a84db14d913d613c84f5043e4ad453c821105b6303c3eb907521fe27e47a78aae89eb09e406484f505b62ac487f90750fae32745ad44f5819213d46f18a7889eb1f5c83a90ff13ed078610f8969162a308439a854d256a2c44274896b161a3dbc5878b170d8219cc38d84f503c251ec374452da3ce0c8ca4c44db941e1ae426d8a790c0e0a049e4852d2b1217040b5452d92f614b235cc4db0502289c53c86070e5e4f243408ff10faa1ae226dc68f050256e208fc4db023d1fce34c803b10a62ebc3cd855910ee206a3f5c441175109ce2b4863904e6090a3f4c63d055e3af23c6ca9d16d229523abc33d159d1d363a683a9074e35523a6cf77075a348a37fd5eb1cbd1bd615e8a0e8d9b160442986e122a5052e48488f302962412362c3f31ce11a367ef929e8cfb00c468a467b85720c8c6be4667864e1a1c6394653902a532a2dcc441088638622bfc2cf0e21157e82292128aab24cc5348a2517a629922a5c041047e0534815900f29b114d661d8bf28a5b03245378a492afa29d2295c63d055a199a294c9b11df1149e7d48e751dfa385c7ae95251a7d145e07587448a2b3fd400c8b86833f4f5c8ef4005800a067a0f0c00503c1144e002855e89db001473c44d3800a424a259c005231112c60028ffc88fb0014914444d800a462a21ac00510b510b6002878c83d700140f5442b800a1d32211c0050ead108600286fe883f00144364403800a217a1f7c00510b10fa69608dc1151d0f9e4968f08879f5364ab843cda51e283a1dac9351b9629d21c0c4890d6e405a1b6cb910b8217bc15183c91e52189418783b7077a016c313828107020db42748b811d220ed488e86bd09ae42bc29181c706464afc1418d1d15862b74472841e876b11dca6f868d08120b4410181c119510e0613c89a486db2e442e083b70c4a0f241408627077a3ca41b68381237612dc197832b0572548417c88ae87032e441de8aef172217041b68f291bf25524474436d97220edc1e48281077a48dc1b68381237606e42608e25071231a4101439d89da24521c0c5c1065648644e8436d8b823f9493091ff1acd07a65c883b7077a050436286fd2655067604d80c882972374485867505b2084c4af88fe828302ac2c48283029632ac85f94db0cf619f433f85c101622fb40ce843503d246e40a083bd1b110506a2583b52636550c0a041e9829632ac33f867b0506536c5f680ab217e1704058819d086a512c5ea419d82fe572a0a5c0ab0b121cbc3568e8c820f456419540ab84f21cbc1418be921cd0156535890b00c62512002c00518be) (ReplayFast.packedGroup 6 0x3bda396c72d16491d1e4f88a05062627ca2adc3670ab61d1a414ca7711f6296c4fb82cb14f102961f880a481870fdc06148218b0240d2343c7010d0d1f562bb8f04811b171404641b18e5606c233ec03f0cf90a6e011829a8cf707fc33d44f589ea3afa354c8b30d511bfe27489ac89db186c27646fd8dfe396a37ad0611ac91ace0ff89aa8cf707bc4ba45d7865e0cac17c82b88b3715ec17144738b1217bc3ea8bf883a311cc88e41cf83a2073c9d993bc8a8b06744844529833a23c2236c31f215510462ec850b07af45949b343b58a0a42da153c06328e2078c7a1426593d627744f14189993a0c5c8ce862282f341cc064416b96ae2da458a8969161609945564143809e4882099d3411e79014670394011c4d000e028800302861adc5078035097a12ec244868f0a4a146c9c4816b008a04a40e381332a4e062489a416b82f20af2028c00302861adc25e84bb006a015c24494f1141e0e6434780510aca0a9c4be89d517fe4e24862816a854f39c47da86fd254e3e0a0b5c2b9057a10c4187816a80a3050c4c3877f278e000c35b84bd0976015c2448a0f0fe243f401582b9057a0144218830f271205ae9978b4a8287000c507858d21ee3f5c0a193892bbe05ac0e9830f076a55120b5c0030286577c50793891fea006487b858d0a3631940b5848909761ab43578b8703e652cc2cd824120a635f40bc82b283e7159c2e28d8082d7442449a41438b1a261c0018a0f1fea197c870802b002a43dc7eb80510a4a148c25e948317e205ac0f9859d07ae4002028c0c907321a3c9bf85291c420c3c4ea8e711c263ed469d95650eb203744c0897f11c226144908d2d1f6e39c42eb82e28007262c9e7800326ee00d4244837106e6159400c805102861ccc37a8179861e55120a1d3952182474a028cac916522cb424482bd061e12fc3998b2f21da2bfa001c98b279e4ddc01a805709120d8c25c873106e202641b986b30aca1dfca7880190cda1a0400184e90a8a13544b8814316562ca423688291042118408c80c9159219ec0bc4003931612e41b9801906e2159486093cf0e621acc34094f10efe026402b9377006a26bc52d805100060af4208867b09c613da001c955159a2b445df8bb50a1e0a9c0318002935f399c73d8ceb1766323a4c5d3cf0d6d167e2c58aed223a189c312828104f2167c2c58aed192e425c3f8801504861d5c16791a9057231ca4c3c5ed0c4e18942c58279212e1fc400a85ef07920a8c2df82430c820cf433182b9141d25ee5248a7914e229bc7a7893492db16144b5c5811f7d248e8cc8ef708a6377a12cc5c3210e096248fc0bd1229246685390fa922b415c424907518c523961d58f5891c7502c47446b58e36194435a48b98b0e3f02457c70b2a1a0b4c155917e9127242c4a28a6b154a28cc55348898e72089487a854c910f00c4624486da7da38bc70084551ef5219e5ff93c529a920064008c5319c600b46b641338266533c7b846fd9ce200dc6d345eb8e5e19920f4c603183a4e9c2f585ed03d21bf4433886d19b22ce45948b350a0a23a2436c5ed0dfa07a40a084c490cf306c2b0839926362f9c98891ed22b246ac0584397872612ec1cb43619ed20d821efc3df0f25218e263927290bf295414188f690074b44401485b945a330454f47278e4e1c8c52a46ed8e3a17643764859a406284a135d00d010606ac0db94d9005235d41358bea908b40bc33248439292393a420c6b71dae221a41bc8c3143920369af8130900f1b8489447b796ee214a3b5d59f1df91afe76886a11e6919be35092a68cbb0ab47204643a08250922dcc5850d3a48cc3ad45a58d364a9a27dc5930b2a12ca27cc2d918751386ae7847125122ae480044df8096013422644dd83a632d4064447583de07fc7f391b088d30edc4f492888867057449543df8cde1afc326871b07de224a1e3cb3d156e2b621cac1ad0372080a11bc03d0076485210dc9c1212107863b58c0a837b4a7450141b18e4e1c845be417b89be13820a7c7050a99042e56d8ac512ba3d3c57040ad9a7605ec7da40578362010c7fa810b015a010c01a82bd056a425c87e9377038a06dc2b2814f073206f402b914f2166273410d80af00fe078210dcefd1f0e39d47dd8d3f1a1e56620f0d08f078e153438091e080af0af40d580eb014e449402b821a837b07841bf8ff0836302b402181c3037a01540ff8fd71fea1594085832305723d8415482cd057102b60d880431fea02b20d8c0430cba02c407681b122ae097c25b889f0a9a1c047fa935f24aa4c1c5f18ef3225506c612f814f006a037426e410b808602b408581b718e21aa407e80eb11cd042e056814f1fae159412f80430362042c2198023003e5284057410b829e3f5c2b1906522ae097c05681b129e6246408541b1815a053c7eb856320ca159412f9157008606c40de805503fe031c48c8236854f16e47e3845b1c3908de832810ba65e08dc56b8acd09f22b72056c25f029e00d405681310162037499784fb1f9902b67eb856508d210cc23a80ad0216449212fc14f0a46010c153825e86370c6c70b425f808600d48ab814f1fea46e47eb856304be419448c851b229e0724274839507be44ec6f691e110190f7e0e283df23e2469a27fd3931dfd0f7e5668ad32bf64bdc56b4395838a072415e431b9c3237146f78bdf1c1d)) (q (ReplayFast.packedGroup 6 0x95ca8392888397332c4c741a184de4a220c4c9632a76555a0bbcb6f04c905a608091dc80db01b40b4820b1522250454481a114aa05dc2489483097a1a049498ef680db01b40c58189120e26ac05889411512046453b8a6706ca018c65b93771961062650d8a8903422954036894104162a4424881890b622274552418994ee2a240b4817725e6299c1b28277154a068452a8a7700da2a2428689410232082c5488491193a06243ed87d702e6208c3e48a4108c227044d641a1939e082c5488941027e01b45448119040e12440b4817703422a9453b850d21560c7c52090df0f0a1de40b38063286a299a0d0c06d12822a2408c818b026209fc48380b1135635820bbca7700da2a24286818b153a139c13f8a9d14ee01b4544850d128204641058a910922081c0c58907135614ec425884f0f061d9c83481a082d329dc0368a890a1a250408c820704162a4409f8aa31e9e29540b48a9d16f63b8c363884b05b2286c3c18a2f104e290486f8aa482d32a8c50d89411512082c548867300da04642488207027e05dc0b4877d1132534c552417792822a241058a911e9e295453b806d0a1a081c0c581772156241c187831f13562a9435a8a4082ef250416d850e80db03240368aa302ee26bc52a417794ee2a940bb8a890192072c552806d1546250450d82d5145e0d1452083130e4208441a487df0ffe082c548849121a22a7439893fb194a2a5a1a2c32305224bb41208fdb0d9e17da0e5c9410422032453b820b152204fc55287210786072c1a58a9d0fb61f7c3ec88230ffe22145448c090a1623ac0888a1b068a290419193fd152e1b0420c938f08be132a1a2c6c30689072e3258941042203241058a91027e1c841a587db0fbe20ac3ff83c3153a072c5448c0909d214644758a971436044422484cd255e29048568a2e878729dc28287c2839701b455180c9043e528a036c20b15222504036841c82ef142c544406d819201b41e18a9c80db2a9439289410426082c5488a77027e4bfc28288550fc201b450d8a55064a05dc51782d90a7243c4a4f849282ef250453b92ff10aa1f840368a5504162a4424d884d143620ac9568379109220ec2828213027e209c9c18a410e0a0ccc0e58a971a9e44fc0bb8a7d077e522421541cb84162a444a08a7725fe213450d88550fc201b452a93830e0220ac905841717fe2a240e589ce89cf29541058a911282125493690d0883b29547a78a888437144489e420b9282086c54e841d154649fc424907509ce241c1098aa504162a24978895f145e1bec11c89d28417086c54e841d154652bc52a820b24fe213c3b3884920ea14f4273890705b2286c5178325205608e450080bd21fe468453e8093071230bc7b38a890396464229ec4e7120e086c54e841d16f62a8c1098a6700c64a5c8f4884f145e1d9c11c80e7017a2802273c4e70a1f09fc52a44e784362a7420e94af1545107610d841d153a143c13f8a550a7a487c552814d1436139c5208313231a2a2229eca9d298a299a287c21b083a241c54e8a670956084c1058aa50e3e43a44278a1b0ece4e246058a55017a30dc517823914011076544867f04362a742508dc10e021ccc5528a550f1a446c187831305aa26c210dc20b04360f0e39c93831435086e52a8211154a2a2410d8313143629041e18aa305b6129c3288c150cea27321e1c20b043e12e420e421b84162a94390821106921f6c3ec8895110a086c1e1850f15461cc47878a9724fa192c358450f85b61c1c25385988787086c552872104220d243ec88850fb6225424484b915460b6c37b421b954a142c53b420b81922a941e18a5524da32743ef8789041628bc16a821b153a2a2497e889d154612943988a67236e241c28780c913564af210dc5090f85082e55280c90786295464e87d9110a1f5c3e487df0f1249b4544820b25660cbc10d43c394360f0c55280c921560c3c18f8a4102e61bcc517853d0f9a1e243118a888de703241e190ab063e29040b98aa50d860c3c10389d115461ac4544827f0c96046431189071fc61e04379827520ea274e4518a0093a32a9406492f515110f0e54e83c31511273e13f89068a7b270481543c381922a9428482070a7a128408c884d10961de43c190df1482286c0648119154a081c413831f145e04f41e18167154637ec399890700c6370453349cda56628ba105c0c9154a143c52a872124da082c520832b0d86437c65386eb0222482450d49c1850e0a446538a40936328bc50d9309148126b620b84192b822a5a3e1cb6d151212844a04539a17a1f0c77144e785b60b545519467145d072e552871f042e14dc2748a770a4a146c632853f109a213c4118767128212844d78aa325e219445178a1b064a209c9c18a410e061c043618b0109ce072c04989ad0a71139e2508217022204aca1c933d07ee105c8cd84e7240a0f6453e49afa712286a4d6c0bd04ea28024d5c19d14ed14a62948a0e930f39d43a58f5c930b17b44584981808e32fa4bfc97f0d3635540ae8e2a92ff38640ae8d5892fb47cc53c497595122a342ec8a6e92e34b840f18bda92d3015c1db43db8ace0f6a1e5c219269e29cc6c780bd07961d9c42787dd1d72303c529483390663ce221bc4371cc5124e24991f721ae3b8a4aac63d1b0d24867df8f9f1cee02946d648e19e3e3632459cf171eea) (ReplayFast.packedGroup 6 0x64c788818b0a2602c20c9c6751db906360118d9305ce079c78d413b8bea064a011c2e50b6e395c01b807302763d7c76e90f90f2a1e743cd87a10eba1f1c12682610962008c158818d06822dfc2f2418d856201cc01b80930ba248c4a5488b0804712c472b85b700e604ec7af8edd21f21e543d0824d04c21e743ae8773006e024c17285d11bee0634144855d249a027483380dd017a0bbc7588c87055a49448268023028a0ca47aa877103822e6c95b8f570cca102c88c42ef988e0bbc7888449041e0574216455d851212c409d8f5f0ba2395c0398f5b1dba43e43ce875d1bee06342db87950f42093413087531ff21ecc01b809305ca062c19482ad1d6203d43108eb104c2395c2e88535051a3d542ae862b0a4a440c02485ff20564a6c4bb82428bff4dec55c85fe8c430afc9448f4d1c36346a2f2ce5705be1524269c2bf25110a2672b82e502763d7c7ad90f9096201cc26983410b6e1e543d0824d04c21e6c3e3832d055a3ac42f282bf05124a245c58f4c8bcb3b7433a82dc8a6701b40ce85d904fe242a269c325168e47c2258ce5702763d7c87c879b0fa6024c1728f1b05ce179475891131bee380c3b284b106824d5418e85d900d912c678d8edd0cea55420c6ce57006e024c7ac88b1205104ee0c68eb1027637dc72b8037012616dc2c085d1188e3b7411990990f2a1e6c3cc8ff910ee21cc45a8f5927823c6c17686e3273617ec0c98f470cb63d520c9c6930d2e1a6c258418d80e6395c01b85b70b0208a4317823321321e543cf82610f6606347bc8f550f22251c9d285910092371a0c6ce5724963c6c09d8df7006e1604119879910e622d47ac81c701921e743ae82ef0126174476e818d0346082426988a0831b00dc2c082330f3221cc45a879d0eba4264317924b012616dc2e887810f0e1e2483a887d115206340c985df09a7497483341938bf64d1c4518b96831b1604119879b10ee0df432a869b0c4104ee0398e57006e024c2db85810ba2214c84c87950f321ecc7fc8873116a3d64299818d032604ec26981130232196c75881f5246a0b6476e44d39cae16042db803700e64264299818d032604ec13088530f3221cc45a8f590f2a3fe404985d109a63ac432dceb51e4617fe7a9906710c5134e72b88530f3e1e743ca88bb1cae1ecc07a81f5057e18bc11487490f2201242c882428893054c76e413b9cae214c3cd88770f2a20543cf879d0452311c7bc8f550c5a225c07b84492806203c3c887490cb61b0438d86710bfe04ec06284d28c233aac40745339cae16dc039909904c214cc78d88530f3221cc45a8f590f3a1d743b98037012616042e88f01203e493406e8f5520ce395c42987970e821e64439879b10ee160406487a70bba3d6c453881b1eae3a445f386111e991e9e30b8285064a47ba299c8530f3221cc3cd87d30b021b8c299819727364e6418e464180e61e9c62845bd9ebe18b475880fb051915267a68f5b17ce4a9a002c163000904ce35b81328a73151c2a4870325f5144e49389348787144c44041d180ae0f0c87281d12bb90f0e84b83c303a239cc73b8e6d1c861c546e243c39046425c244858b0fe200548d585390bda0a8c2de828104f2189c4d282430c820ae495f83c2904700d489c8399170600c42bd82350f2e1d045c485511dd61a6c7c441d18b161fc400c85ed0792430457681d08cb315eca5b85590cb1200e0ae88968fff0af415c831f24c91f7e13b92888fb3463c21882b48f9b51642cc8f5f08aa37da3e1cd0b19a21d9465e478d84c22f823c2c1c9038a0aca3bed49d01691dd66ce8f8707e23df2390cdfd010a4dca267c1bd0bf6559c67e95b1099d1c1e6638cfa8dfb35fc0cb8ed08df7010c82c46f78d061302271c1f903e251e427143c7878e377a11bc2371b851bce2238d368ddf37bcaf695c48d6b3fac69f46a7aa4634fa33acd1b02ba37da328c1191bbd18862fd87230c41188e6748e65171e37120f0c8ff03c2188c036873304ea27e42fd83e9214a415a311ca8703c32a3447f806d14de50d449c8a5f04ea27e405e81e12455077610b942d03ba2dc20a3c0cf0446051c9b245f7896e458a2e5d21d158d06064b181812b1516c649280c8845b08a41168e388b334184a2c453d9b8a358470a81d71ba914ee98795be815b3ed40568b891f0514e62c585ee860b32bc93083048a1f083446d88ec882b25a41dd4087810e023c20a450d91ca34ea282c2f9064d139e42c880289bf0ab433243858f3e30c401e8775023a002c09084530eaa0e1426f806919d9137e1b186fc870b1e7c618803d0eea0474078800b0242111c26f8f110eaa0d8c27383851caa3c2c67583ab1cf50e1601e806919e233bc675857928862e1c785846719ca165c1c2873d0fca218474185ab19ce185c79644e7888e117401e81111d96139c7168c191a89139e01e8363086211c499b80691a81137e22c8120899f24d449f936d1251133634a8595175d132e614815f09be2e9a02fcd7700be3b22108c2111d0a303a0bac1750136488c61c87810dde20ec2674493a1f245f47dd410f8526043a216c0e70ece10b2248c5630ada17044bc445f856e293220ed425186248946ff4419861e09fcaa24417898a33621e1ca0b143a23c442c86a684bb172c12e4349970e56021a2c829126909960b986c309a5095e39993948417))) (q (q (ReplayFast.packedGroup 6 0xc7c7ad8a950f2e1d0402a8617003a16442d44055800a3a548d58269050900ee0028e950b864352011c011000a3a540118eab143a015456f8f5b1cae3b740118eab000a3a547af8a950076158440082350f2e1d0400e85ec80ab0c0417e82b4803b170c30b946504f2154400e90a107320e4c5f3403b807620049ba861704f247448b485910d0d00ee12e85c301062b7c300946500f9008e3868701235200467ad8e57000a3a5454a868f00460044a788e890c72162430b81411e9220042c886ba804718943bf858925dd00467ad8e571dba001474a8d9b0b8646ac008948523b6476439d8711100200747ff938d0b3a16247a68be70b4a3d7a008c00504d23a52002cedd1cae3d6c032868f00f237dca07879b0f8e00ec0028f5b1cae01e46fb940f0f3621dc3ca87b300ca1a3c54a80111ebe1edc7aa80231e3641447589101245e0b9422d832d064e3d6410e9511036a09d47344005800a3b747ad8e5700f237dca07879b0f8e0194347803b857e01ea002ce5700ca1a3c54a80111ebe01e46fb87b71eaa0ae4323810d000a4e54860400580463c6c00880790572395c032868f152a3d7c6fb87b71eaa499419187ff0e5e1cc445580051dba3d6c72b80791bee503c3cb87410f3a1d4c032868f152a00447af87b71eaa1e5401d86b70912008c1148d1b0cea386c1718f4d16d2266402a88bd0bea4d9a03cc065000a3d7400894f100463c6c1228105057e01e408181350e5e0d3c98a813b2a6d01e67aa80650022064c72b8f5b0d1e008c78d8f5f152a08d43cd88770fd63d642a481c70f2a1ecc08282bf27823ac48a2928905ca01e20c9c0231e36079c400410580ca00147ae80111ebe395c0118f1b048a04141558eb102763d5407d8c3d031b00c468d413b8d6e040c09a872f069e4c54866867b1ace0e54095921702e104d63bf93951ec50416032801129e21dfc3478edd00463c6c12281351d6231cc082834f04ae3d8c7aa413580ca00147ae80110d6e1dfc3478e5700463c6c080813b026a467cae888010a9104ee15282a10e5e4c5209ac01100ca53c43bf80231e36544c19e832f21ea1cc45ff84ef1eb104161438c73274a0d043da87c505bd02ae9cb90010ed101960028f5d1dba395c7ad80231e3601940558a1d056237dc33a940f0f3a1e6c3a987c710f60b8413c8620815700147ae8edd1cae008c78d80650b1214ac7588f5b152a49a47aa863301f6417c6fb940f0f2a1e743d98753274a0a3c16c82e52306062c195887b04fa1882032cedd1cae3d6c7558f5f143a2a540118f1b1a3645f43ca879b0f2e1ecc43b87410faa3d3402d85a100ca3d5440787eb1bee3d6415581c71d6216f48a282bf05ca090c03cc275065501960028f5d1dba3d7c7558e571eb6346c8be87970e821f547a68a1d00ca0e641de855108e2185c21893152b1d0196a4d931b14d101567ad8a950ab226842d68f570732526a011c0051eba008c6c980111ebe0c3c75585ed050602ac5538a1d0dca0af4acb8f588047008c00285ed1eb9008e72b80111ebe211c3cb87410f3621dc3ca87a1006e16140028f5d0c2e189c7ad8eab0a9216a42a885570ab20e6455d8cad0caa4e54189828114ad00460028e571eba3d6ca1287970e82346c54a8f5b1dba202c2f68f570c2e4e8a002cd1b004600442db8e570b02311c01881051b263b7411987950f3a1e843a9824f001201bc03b807900aa3c6c0e191bd01920374002806480ab395c00880310b023b7411987950f4242e402a85b7049617ec127807700de1e6c3e987b30e7a008c0828d930082311c4cf81351d62040464582672b2a41d47f68f4c826b093c03b800f0496309c14582c30c6204263d88266820b395c01880110b02120202ace570062008c00885b70b0208cc1be87950f4249241278d9300de0154060c28300d90156ac88b371e361b9c7ac4023802216dc72b85811bee00ec68d8edd0cea08cc3ca879d0f321e843b9875310e64924127824b2172002400780c100ca48f408e820901ca1d843b190751012318c2ef85dd0a160fea008ce570b020b940c68011004601547aa9265057e395c7af8df710a61e6c3e38edd1d5601ee33a82e080ab395c7af8df710a61e6c43b8610804700447af8e571dba063417285b70b0208a462381010046472493282a905563de43158f1b05da1b8c5f98aa90f2a1e64439813b2735008e0c680231b26010400882e50b6e174402a8ae7053e04d404281c50abe283a02acf5f1cae2fcc3cc88730f3621dc02085d105563c6c84d8055038a3d642af93d9010a3d54a8f87d880ab3c6c0208f5f1cae1f8c5fe8f5927b23d52008cedd1cae063417291131bee3d6c31e80231b26503c3cd87c700aa00440c583110cea0b7415f82a9020a04241e64011831a0b948898e570b02064c7ad8e57031a0b948898df70b6e00ec03d837d0c32186c2c080231b260154176940f0f361f1c3ca864b050e311c7aa9265057e19d480a82e100221a542d184350c6a309203dce570b02008c6c9818d00aa0bac17682e5222637dc7ad940f0f361f1c3ca8ff90f4216dc37386df06263d640c98f5524ca3ad479182bf1ea6131c16e82df00f621fc1ea815b02a61a5442e41939bee395c33a918280ab0b9478d8c87055a00640828055065906360118d931cae1604758818d1bee00ec119879d0ee6) (ReplayFast.packedGroup 6 0x52e2006d097035206b41dd8147032615d41cc804500aa02941bb8b130ac62e0406481bb001a03f43718e771f5636b401884930f2a1e5c3d9874103823daca2d93411dfe15442ec8fdc838339dc765924b18924e9475482e5057e178433583890d5103f679c8f2f087603f202ac193008a062c5fe910d00aa1b8c18a8e771f56221c76540559dae393c79c80551e5d029649086e31b163cac0528e4e830714942918bfd278a36cc9084147808a43f40e285630a4a148cacb9211028e30049e2870120de060a0d6d09721ee00ea0d4d0971f7643dc79a86e31f79064e79886e31f6505a600290f702d106362db8e9a82eb15d48be904b0c1a4a9c2b587950f3a1e5c16c873d0ea61d0429a874e82d30014007813b02d205d43718fbd0aea0ecc7c48c95212e00ec36f86d9091213a41cc81111cee00c4953856b0c261a542ec861907de29bc40f846482eb0ecc1cc8f351e4e165c87b8f351186210a0b4d0971e6e0ecc84b8f8706aa34fc7dd8c8d073243dc02b8e751f7e3a2c114823119864a9c30986d70dba193434887950bea12ca09dd377000904b61728dd0820b534435c40fd9a16393c7688f311e723cbc31685b8801f0014007937680fb34f434d8d02801f001407f800f020a0742007c00501fe04141d98399008a03f415581e7001e350477f8f891cee3ef44b58fbf1d9636b4096803122fa412c2cb894905b21e543ce87970a6a1cf43a987411f561d3c5fe818b0149003e07e82ab045a04141d98399001e3a1c72189671cca39cc6748e750d361f541aa859710ae218461285b302d238ca007c10501fa079c15583b3073201f40228111001e04ea0b4d00721aa0c8c609413b92da08c43ca879d0f2e1cf43d987530e8204ec4a4882d0d3600dc77e8d031d5a3bac5e3904b0c5e083c6608357274a1d3a09dc22d1f7634f47c28ec71fe60d54317879306ae16dc7cd93cb1d49003e4b682ab0b221564007823121661e540e387b3025e03c40b485971df604ec7634169825e03c475b8eeb02770a3415f8174801f155c4b682310f2a1e5c3d9874102d2003c078812f031606e419294c3031a04ec93c8da9197a1f546ce418d89d21dac5b984bd23764d3449641698ab2164415581690ed6017c14682bf02ea0c9449684bd16e505a62c88557055604ec0b482bf02ea06b40dc8325216239a4496826d09763d120bad3c5048609b413b8275236224b425e822682d305a469f8e75264e3b220b4c1fd0dc2178c43788750f661e7c0fa8bf31c7104ee77e8eff1afe201c721413584da090a096cd411f1239dc3068fbc81fb04141d9812d008a05a42d7807d022204c48ee9429179e43d40dc80fd190204d4260889f237615343819571129a3bf477f8ef91dea1104370806d13222c744ef948c826b315424387030e1609b4567412d820a0ecc25e804521ea16bca78886709de42ca082c0450b1a0ac432e81d520be1abc09891dd025a50a457581b901fa55c4139866881ff001484b800500fa3ec407f858d05621974761807d0b5e3e8c1dd8d391f5e39bc01882350f2a1ecc9d282bf25120984134919f1d4242646d240ff800a01f47d78fb10aea0eec69c8ef718fa0e6418781111f664d0435b8e6f00621d6c5d784cd143a1e543cd87970b260aac3d087b3102a21dc3a08ec30aa203fc2ac86590caa13b4370881f08c103fe1bc862d24b21b8436a86db086a100c8a293a510561f2c41e80fb057e40fc2149289227e40448a0408b80b60eea03ec07d0d1e417c9a1807d80fa0e649bb407da12e122403e905f0116125c1dd804509122624809812f01fe304c5fe93c5211a035454281050ac6401c09a90011ace0f8a09ac0d50912262480991fb251214e40a38a22820b01148fd8649020a09a439d8ac0820b1684365832a811743f4244804501160eec1b9408b89120c3c022805b0d56404c8fd8bfd182617c481587030e161f7c534854709d242342b1804507120f840c18a9914f203244848a5714fe0f040ba407da1ee122435b407b82ca267203cc57724665092032c5751ce9015621d8ec0807734fcaaf8d0a803b3a9475486991d41004639b82710c5100160088f5d1cae00746c990f90f2a3fe40028f5320ce16d40d48075014a0f4c8238f58800b00149e58e94803b001474a808b000a3a5401d85cd003a01540e48065131a37da032c1111cae346c0188a95000a3a5476e8eab250e19d41a082e280ab001474a8e571eb600ec2e6801d010600447ae8f590f1e37dc02a8f5f1e423b7202ac00501163a5200ece5700223d7478d8d1b00623d4c00e8b071eb100760088f5d000a3a5400e91f101161fda01dc00520123a5200ecf5b000a3a5472b86170506346c01d82e504f21cec00e805505ea106c7588df701ea45f43ca879d0f661d4c14586211db9015600880051d2a185c72b8f5b1a3609e439d801d29924f1c6428f5d1ea616d401d80311bda0a0c78d861306fa3d3437180b11ebe46bc97692888077185c0028e951ba22d4c00e4023a99232149e38bf8803b00447ae8f530b6a395c6c99067179900467ad8edd00221a847ab8eab0046001474a85c320ee18943138fa7070d004602a80230022395c0028e950076287400e854904d20964148928880ab063472b401d9cae001474a91ab152a007483c82331bee106c400401d800a3a5401d8011143a)) (q (ReplayFast.packedGroup 6 0xe5c1e48247034e13a406a852528ea0a0c10c945f04f22014ab381bd0e5a30120d3c1330792047c00982a30766016c1cb82472a56573c14088e316e655ca06ac11f01aa0ecc09940d59c8e004c08f85a100b6537c06a95cf072e54ac23c83c904f218943138281223a4a2471b81ad034e28744618c17142653b46fc41a78506239c573942929da271c48989a314dd04ce9cb8013823e004c65684770b4247b4a4d860704f2189c1408301223a428494491150aca162c2c490a30266069c2eb950d0da632949ee41a782660af40d341338b4247b402d8607050622bc47381fb27b607e406981332a9e069a0fdc2830b4247b44738cad08ee526c3039311011a04cc8c091bb27b9069e50692bf26a104ce0c4853a8027189c08f83b305020a0c13c92890266004c058880105062bb42c485730c0e047c38590a30b7e42841e483b30732185c0fd836d011a06244618a1d056a0a44a9086d30222574426b81ff16362dd45a68499034e27820ffcafb065a39620fdc28311be02c4303811f21460e241d993db03e207fc169828703f610c4260916b09d2148c829832b12c60a846c888c3022203245ad91c315f907ee14180b1023e0ecc778889b14dd004e0998607023e1c2c85185bf04f24a241e4838900264f6c0ff82d303f60a443698ca5098107ee141860707120a0413c928902661c2c8518aed0b12004c9ed81ff05a6062c2b981ad03f645fc8798bc483f7047c1d9928905a60a041e4828320a60a6c6a381fb11ce4afc44d8a0e83f70e640fd829d059e14c47228dde859f14c471f429d87324664298842683f74afcad641adaa1a0c9a009c607079204cc38581fb15da162408f90a304f24a24850838906da10240d6827905020f2450e88c3182e0c1414e90c9043e004a0d6c2b5059a0c34101413384f24a2430390a105020f241c687110eae0b3c099858905f20db4182832903590c3610f84c085f34f6c0fc80d3061a0ce460b82f886730ad415c954f06550be663988368267047c1d982792512181c38882cf214217bc2e093db03f20c341c483db071a1d5c15f828107920e2c1cc828322a204cc26082f901622edc4b1852310020ca4a8585291ab90be61bc8ca5137e0be430181c50f0a287460b82a115aa14c4561821112b10be64c0954f038e06b660b88368267047c2f785c107120e2c1c681ad0981047e08f833d067204cc17c82832bc60ef42f78b9107b64f6ca7090972b990cf609980d4867304cc06a811f054618942a782f90c4e578c1de8281192e2bb45c893db03f240148a4896309e104ce08f83c926ae091c17c8133057a425c1de413387924d5c1238baa823f32b413c86270c4a0be41408301272e4a244b787690b161624850868b223a04cc069811f27b504ce98d83390d160a0c1b093bd29824acc1a381332b7d0ce615e8a0c865b0dbc2a842f984f20cb465682f912dd0cb62cf83bc85f311ec17c8627272e181c14082790e2214143b442f985f20aac815827925110be6140847b195609e4180911d0ed2162c2c485d705f24be498d8bfb082e25cc26283811ded0ca612382b4860309e494486250c4e1fe20d6d52b22d607c49ed40fb8bda06b407d82b90b16189c0e883bb0d6e168414082791c6e54c43338841067253fc60b41ad81f60ae40d68baa81f703ec2f6418785aa483207dc2790c4e18942c587f1002a0a8c07d824315da0cf20bdc17b030e49a425c8b8685fb16143db42f5962602647bf42ef87324f3a176c73b1d490aa60b981ea854b0eac00242a19be637ba145c28b1a4a333422a8d1e853f1b8c1be428da8aa1174aeb428ba0c23352144d0ef1bbd09f61d6827d006a1dd458991d284fb507c58980991f4509ce6b78e7507f239c212ec9c91ce5096600293732b49095e37e8dde849f36ac1b1906320ce22c401e811126ba0e641b58c4d1a4e369474883b6845b3a9c1fb8d7283fb505c99d41f5a5ba07862ec8a2683bb292453a918d14f50756aa685fd2596270c5848b051366416c1eb8b0283831cac3938a56835b4f3c0e841a98ac24b320c1c2af0cc905a625b8a84828f018c0ee408ba12e022c0a38f311a163b440b286bf1339051e768808b1e6e342c1cc83b31e6a3c9c72780310b4a3ce42c68168814b15d4805837c81171a3c04590f70d6d022e1d99526801b04ec1cc800f000a003404583b3014a342c79a8f27028e3cdc07e858d02d21a3ca9341698b2e2e549348eaf1e5e3b447278031174252dc27c860c828f3cd41d98f270b2e342c1cc81471a1646e46c5802d1da20ecc7938f350732393c2d280fb1e71051e79a868f296e393a052c005212e0034052800481f7162c2dd408b801a04ec0078005011603ec87b80fd820a207479c408ba1ee1adc5c8858b008a03f49a083bb01161684a7c8f23086e2a2a07ed0f7056a16bc21b8a1281f73cdc052d0f7020901e613f81e0801b04ec007800502d2003484b8fb10352011473a80a51f3a0ddc589858d1f523efc21d862d0d3201e2052d0971cea3ec479b81a9008a0efc0528ea701f636ac0e28183016103ee2bd9097207203ec3ca8fbf0f421fa48968ec8814b0efc0d490971cea3ec479b80a51b5603ec87b8fbe81f715ec81c87970e8200dc64683990dba1b5c34c8baf09f61542052c045038a020c0c18b36801b0014007813b02d243dc006405581f6) (q (ReplayFast.packedGroup 6 0x36a2069ccbd0c96015430b8d6f01a603d41b18451213a3694081875b1b3a1e5ca4d8741073236a4416855080ab35fc07a8d6f0b0e0d8c400813304661e5c3a0879b0f8e01540698da9105a48e417084d31b3904ce02a8133028703d41b188111b5232f46b785871002034c30682330e9645b46ce879500121e846bf814329361da46d195251ac2444c63782e51b5641b48ba93cb1ae5050e6b780d301ea0d8c4088cbd0b0e36a43068d9d1afe4a2415f880104661e543d0916d00121d2c0c78d611e1a368c4058dab20da14d46bb911305ca45d439d8d728267060c07a8cbd1b4a01541b183bd0242050c6b08c6f0ed101560c180551b4a03d46b78363197a0ea4a248d610266114422584391b5a369c6d18c4520020ef49cb413381ea04cc6d2414381ea114c099cd6f0c9e36a2090c0f5075235bc1b191990e9651fc228845320da22c46d18dad188a3582081c39f0285015602a868f01ea35bc2c383631002034c0818d9d1b523fec65e410380aa098465e80f51ade161c06983631b522044134805b0b4208e46b983972002040c6d585b722fa45b43878794820735bc07a83630b8217a42b285891b5a466422b909d09c2369a02ac1211afe09d407a83631b52204413482391ae60b5c0c78d6101ea0d8c4088da9197a35bc2c388010466387c3ca87b300aa36b4416909d0266040c2388da72afe27a202acf0d1fd2368c6bb805505ce417c6c5418f997a03d46b7858720f246fc3a5879d08ba1fb46d6880b049d048607a836304ea04845f391791afd060e6d48d9d1ade034c3068cbc824303d41b183b681a7034c07a83631ade20042c382330f3a1fb40c181211b49060e25784a7240d048609080f51ade161c1b1880101a635fc11987950f660b643478cbd02ba35840c783b71e1a060a0c7cda901a635fc07a8d6f197a05746b0858706c6200411987950f661cf416c868f0986119c91f8d9d2936060e6d193a5030635da096c2af0261048641680d38242369407a8363197a00cc6b78d7f02ba35846d4881101a604b4a548dad03fe3b543a5909d1d2248dc1e4906c825b03d42c3803306c6369c0998dad056204b46d18e47087e22c4537413388ae3b52096cf0d231e36742338ff681a736a465e8d6f01ea387c5c28d9d025a369c22b843f01a636b2096cda901ea0d8c4088cbd1ade362c61687970e82154430b8033170a367402d8baf0b22155c70f874b0b0e04cc6d1909d1e5a419c0c78a1d055e35dc5c68c49025a35ca0c7c6ad0d5e0e5c2e28409080e52cc88c9429239904ce91b8e910ada15942f3906c824335fc0b28cbc81eb05d46d281cf1ac207a40ba8da501f636b407a86991b5103d606b8dab039e358407d8dad1ade214c3ce877302ea369422a812301ea35dc090818b0f3621dc41c84251b46195c3708da70862119c25a85370a4903ee07d93cf1b2503ee6b78da90af6364c2c681cf1ac23f4c0ba8da50732063c00980fb235635fc350816105c62ebc09983410b22074421e934d0cba4b5c6d1418f873236ac6b78da9031e15ec6c9858d039e35847e981751b4a19746bb80f503a208d421e844f0f2a1e5c6d187b30e8249a434785ad0aa235fc2ac861b02c20b8c147934b2029063e6d58d6f1b5215ec0e78d611fa605d46d28bbb1b1608c43ce8753197a08040af93170ef606540c784ca839f364c87b8dad1afe05d46d2869d001a04ec1cc8d6f155215644a48da882eb073c6c982471b5204ec1d98d9d0b2e32f484b8dab07320444325858d0fd235dc14d86630c5635bc018835702e90a6e6d483b31b3a165c65e83990d1e52dc6b742479ac236a465e8d6f0af6091c6ce89b7009e253c6bf4247806a364a0e7cd6f1b5236b414d8d93048e0a746b08597039e04ea14ecdad1b520a6c416894885370e6409d8d6110a61e5440a8d930b0a1e6c43b8c5d1b464ffc4db42479fa607fc6d687f31b4a364c1d98fd3046a1e6c43b8795102a15ec62e93ff1b4504ce7e9800b01ee04cc6d18cbd040236942388da9136e2cc46bf4201997a36a411a90491e0507460e88cbc83d305846bf41d19b5249046bf41cf87663672099c0f101ee2e1c6d1411f84d2080206bc0130bd9034e7868da2802704cc009946901a62e441db40d383a204cc00994690c0e1e8c313841301ae034c06c82830922185c2f78b910546162400282811a86439c08f8a0d039e07a440081ff2b7a553c65284c5078a16644b941cf8c0e104c0699469039e0ad43b8857e839f181c20981f103f20a0c7ec81cf136602c4ade8da683ff35fc6ce8da91ade16946d6413382660746009839922722f9a0a0cb991a520e8469e41338266004c3129097028206b61dd91091265050623981d0823f1d2c6748e730066047a099c013076e09e4141813301622fa40a088e703860a8c12182d1059a283428b858905690506099828317d209e44c18013076e00149b5813302820a0c0588a950c4a189c0ff87ef06d646a40d687cd194a50ac26141ff8eaa1e7c61881fb8c46390a0d6c00514be13148d485988267004c1db8a95000a200413c82810265069e3098eea8267069c6d48e7302661d2a0d3c0130c2e047c0d38c310f2e1d042a88b890d1e45e477541a79ade04ce1f590e2823f1d2ca718e6481ab30c41179425006e365a009c379002604cc1cc811f0766573c151805b2a56) (ReplayFast.packedGroup 6 0x21cc00e800506d246641ae8b270162478401280851b421cdcad74025800a4b3c8ad8f9e803b0744010802f17421e5c3a087950f42004c03282830c2e20d412f94e10b561544052806f00fe155c2ca801d1dae00ec371871b03261b6412693db1c32057c79d8936804700441cc915703a24ac42db8021000a00fc0e882830c2e5154448829f2ad2471c98740118042004c14180250106532439d80110732008c0a0800517ce4c6c656945521a600fc1d592892936082c03e81f10a96337469b82fd0635050604194e08047009400980228023009401082830022020ca7080f58e960012008c0250026020c008924306fe321464f873529924f1c2b3873b050653848a780b117d2157c02081bf0366090c29695e6804b00840e8801300ca185c0698121000a40e43cc879710e61d0476f8025026616ac00685570bbe1cec70580691a65009639d8024807b05047c040258042048430b801300ca074406990390f3221cc76f80051a66009430980351ef9009659f8f96804333a40128005031e00f4012800f1b8a00140108ce900d209e40e8801300ca185c0a185ab0baa2194719887301e9050e0128ce9007a003c6e28e4302ba001413c85971cca060c02d83b306b6069a012c03d061e0084674827901a6074400980650c2e491c1d5888b004a1f943f38e331ff21d045c485ab0aa24f2c72182811cca155c34786a11cd6060c02d8e6f00ea0f440b483ff02d500f601080d319d200b40e880130c2e050c923803c828733a40028143031f063c5e84143800a393c01080d3028637140cb801319d200b40e880650c2e01a440b891b1c664f2c7354143802600840a18615032a390a0a1c01303a2019430b8143000a04ec00683990aa621c43a08b890aa239941d98e6f0d42390a0a1c02101a633a401681d10c2e00f61d58d630aae4a52010c0211b8a0a0cac880211b8a00f40a181e921ee00120a1c2010042371401e8ce903a2004c03286170286073c2a985df001a155c6eb41cf8c2e21c43a08b7f0aa1050e01e8e4f040200846e281d10026019430b82af1c72050c71985b7206a21bc43887a10f661d04a758c2682870a0c041900d04f23cfa01ece4f1c860744009837f1cee3fc437181428043390c00981cf000a008401e93590e6e56da0e7c111039d00f667480131c86057401e8ded05060d8c01093590162471c9e58e4f23c25542010c36319d2185c1008111005e004c032815d05063a0ca7180210fde3994005818311b20ef473b90cf070a076c736403d9ce208b40028459007a39b407b8e4317de33a201ec2011ce208b40028459007a004c032836b0fce1d043f787550222091c3038e430026019430b8ce9274607ecae78e6e848f080411680130c524f1c39a87371c86374c8bc422d9ce208b4009858d048e18ec86c93f0848f39c40e88283106a39ac1f685b5045a163402182010026019430b8e6d0886091c2ed94cd049e21845c485511cca1a3c09b852b1cde4eac13c8e371311093e26480131ff2205493983d3225e38cc0378e3900220ab47e4424790de21c440a874129d6235a116c20103a2004c03282830c2e39dc3708247000a20d473585b507da08b42ed8e6d0ca621ba123ce77007a156a116c6e10b6a0fb41b385db000a21c43a08b890aa2399434c93ff1cdd08065e88ce92552063e1d6818e83d30d8c0e8801305064d648bb86c483a3004c73a801303d2074469f41e9802607a41008005006a4a620e8c20103d2001400986170c263e1c1d9813b03a2385a100c0131f6215ec30b8d3f1dfa4e8c9ce886a83ff003404541e98026185c0f481ff1f620e9c35082010aa107fe00981ff075634fa0ffc1e9045a00fc009861703fe343c8bd422d80263e1c1b18e7517ce019430b8b89040321ac3cf8c3083ff004c73a81211bda016c0f4818302d207fc70b80411e1a26347db886709d507fe0098d3f1cea04841b18065050604444a787590a4e1dec0edc1db1e1507a60098efc83a3004c0328e7503a23e1c027894f1df90746244801307660a049cb8183275255820e7c01306fe015c65590bb034f250c3508e6e832b0d8c00690f700260dfc7f88e7702871a6c553411d86c6004c30b8efd1bbe003409940698c2e0444034815d2212390c01a81a680d3034c016814310d21dcc3a980690002002c04d811c8287004c03286170aa22e240a18e431cca1a840c7c0351cdd050e03280d322da2e9c04d877a8267034c87c87970e821e6443987950e7a160401b80a50aa6177469e88b7136a155c2db804f070653a4752412186c609e430b80d302420fdc5e694b50b6a16dc882873b2561048609980131f7634fc1d581211c2e0d8c06991990e963534229906d11623a447d841338266161c1b182790026185c0698143296a3eec7df8efd0242060c1de8f0d1f5240e43a587950f2e41b43d087410e7616ac2a8822d0aae1a3c55d905f05ca3cdc8898b8d1d91048609080d28307004c1409397279245e20a1c013073251545f393970ed2420c15785ea8267192c1b1801306fe034c7f8813307324c6c5f3939727521312099c0370026185ca5a8fbb29ca3bf2090c5870026185c81c94b50f2e3eeca5d8f8680cb15ec03241038b6a16dc1768f9a81eb39d481b873b1cd5034e65e80d31b5a015400981211b4a09e40a140d3997a03d46b780d31c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x2361cc8be7272e0274067931b0d0232b494d805b23fa36e4166912501da2bc413b8521294a023429286af1e820604987409d813a0e645f39397019e4d4498d84c50986088c59d80e920561a2c1c791fd015a150c8e684df06a20292056cbe707324e5c98d84c3071e47f434584c504464d447c6854d04fe4fd438080a580764c3a04ec399263613141cc931b284e02741cc8be7272e033c59d80e9235609fc02d822326a24c6c1418cad0b1e526c3fd87452bae02942a191cd0e221df4305906b22de10ca052cdf92a4214c204ec39917ce4e5c0678b3b01d209fc9a88913240a0104054952080fb4b1488c4037a356340c052827f1a7e09dc69e8037013a350403e80ad19a233a479087f31a76097c69c40ad86c6003467489490ab22aa204ec0a504fe09dc01b8d3f1a06015c87b90bb0a2500de05280ad19d20a0c02a8d3f01ba00dc87c87950f3a1e843ae809f1a661cec67c85b7157601cc172809d21ee062c19587c2815b0a0c02a8d3f1a8201f469e8575014a02b401a8d290b2e16b4435879f21f233a2056cd4100fa0a0c35b897c814b09fc0528d0308fe09dcaf040a5850617b400280a5015a030469f906b0d6a418c2ec808503921e3c0648cd119d2466408c8944814b33a400280a505061d2c8cc85ed000a41ac35a9063131a0acc6688eb50de5030e39d8cf8815b1d2c67440a599d20014141874b0bda001483186b51256136c38b910f19a1026698280a704a6105203fc2552ae101a6367832a807f0104135403b861e258caab951b26120ba2012c1891da1008e17f910a8043515c222845d1c1d007603f8e7080270414419401184f2004c0088fbb003a008408180111ce6004c7dd861718ed008600980111f7626d400980111f760a0c1fc83f31b5220d4002401d8502004473980131f7616046f682830c2e2fcc3ca87990f4221cc0118f9b0e763a942db85dd00423cd400e88f7062e0c4c06491e111e90076008828100263eec7398bf30f2a1e842c0879910e6008c7cd873b1d4a185c2db85dd00423cd400e871f042e14fc4278767004a0c4c9248d2f0495009600e8281004a004c0088fbb1ce62fcc3ca87a10b021e6443980231f361cec7528617104216dc2ee80210e3e3bec4f98a0b017a322ca5391d51976292c0619421210600342c693ef052a24b2010c0111f6a004c7dd801d0506185c18791c722be034c42f8a0b2492529c3618020804b004473980131f7616041bf801d0c2e3ef47f88bf30f3221cc0118f9b0e763a942db939b0bba457c36a885f0043295ca308a4c803b0a0400882791df6007400993a9002239cc7dd8581004220145f9879910e6008c64581bc8047004c0088fbb0c2e0efc8f290368043004c39a862927520dfc7f8860529064a6c506839105de2f9a00ec0132ace529c50c401184f200840e88617003a04840028011027600341cc81328023008400e80d30242004c03290390f2e1d040028617002233443098e05006a38441d693a30239004600e80d303a2008c1fc861700260194010812120721e644398edf0f2e1d043ca87a1000a00dc012837d0022492462883330d8600ec6998d3b162634dc1ac80f7280e031404c83990b5615442c985950e36042201dc0210046185c309803b075a0e6400e80d303a2008c1fc80210242004c03290390f2e1d040028617007e00d49e78775015a3baca7d82f4807f507cad0910916264f3c27a403b80420074090806900090046010801d02420014008861719f2184c74c80351d420eb40344025803a034c0e883f9004204840098065002240e43cb8741000a185c2ab85b70b5633e475183990c2609f2011c021003a034c090801300ca004481c87970e821e64439800503a2185c5e690350aae33e42d58613075a3a6401a8ea0803b00ec0118005003a004401081d100260194141861718621e743cc87970fda21cc3a0835d121a00945f680a5240e114c223803f1efa3e5c7858f94807f00740118005004230c4141801300ca00ec30b81d10f3221cc1ae8011004a0fcc0528bed0f2e1d042a8868f17f202c46f6808507c236849d48737007d0296058818b17da00145f383ab26360d9478583e51a6d00fe0028093007e0e64262931a807f062c618879d0fda481c22984470cca4e04574803f1a6634dca218d3a807f1dec4a783ca804b30c43cc8873004900ee0118005002200840e8861718621e64439803b004a0014009828307e6157c9df8e128077008c002861703a20084618879910e60d743cb87410f3a1fb401f801d0022004c1bf8ded050602c45f691c72b2e47846f78dd51c1616dc042944306fa3684aeb8cd11c1e1b7c36c87050e6a1cbc39b903b28fe1d1c2ca8e111e764f7451d40258e9620849584023a4de007601180110042074400e802500760014346807fa3d6466201dc025005e004c01081d100ca37b41418617008620d401d85b704660df43ca8797020a03f43d0874124e216ac2a884e50b26538402b806f15ca4eac1409081049a0e741a1890e807737547548ea31d3616d41f686cc804b00840e8801300ca0a0c30b8025000a003441a803b0b6a063201dc6430bb90096010803f03a2004c1418617004a16dc1be959101f900967548ea307e61b845d8401d931a0a0c8e3802f0046004401081d1002601946f682830c2e2e843ce87990fda) (ReplayFast.packedGroup 6 0x1c14180550002008c00280492bae52d43a586a728262d52003c023000e00dc8d58d3f04fe000402480c1011a07d2003c007235609dc13f80010046001402480c1050603740ae8033005e26346e285870d4e01d439d80850ee208cc7e0879b1c0a21dc05a8e911c1e01342ec956f1c3244641748025257e136c0774075809200040ae8007131a46ac01192cf009b0124000815d000e26346e28023000a575c3a5402f800e00044c69108800f03b4075827704fe0004011800500922a54025803702ba00cc00383b722f21a3c017804d00822fac014930b2161013606e8e151b9e3812017c0ed0092008c13b804b04fe001c1db91792946000401b816502c60a0c05381d4800f03b40758277251200bc0208beb000e04ba017d1ab009200040118277009600dc0ae80052aca371435383f30e95000601180050506037454a804d006e000401780330ea2249c3cb85ed046639d2026c2770046012e5f3808d251100be06e9085006d008e025804901820a0c13b8023217646ac3538057006a0154026815d005e34f401b807507f20e642d382f51a75013606e8cd11c2a37148258e04805f46ac353828301ba057469e8ce9005e01540eb80c300e900be0ae80370732097c3b695651e423502011c277125200bc13f804b004601342e880c10bf624c43958c930f52220405b81d910a22cecae4893f0dfe427a026c28300aa030406e807512621cac2898e751f761ea42bd80c51795008e141802f00aa008c13f804b018203741df905d191624c449b93df21164d940648205127e013403d89270a7901ee3b2819922bd01362fd8e172286066c883402f84fe09dc02491ab01d603b4494802f081a41f42898057082a4a649eb944522f100be13f80c10bf601343ee887d005d013606085fb04fe012c03d907510f2013203dc0c10bf643fc13381d9018224c449b9121294a4ca418781a100b601ec06484db294101ee0c5951a809b09fc060802f9262144c649402384fe09dc0258049018209148d593cb009a17ec13190750fae21e4017804301d603b40418c852486159ca7a81f700460bec159892a805f00bc1418b9d00aa01d403f807b061e065c88b80c880ff03746e28e170142382a03dc0c10bf601ec73a8fbb0d4a324c2cd407b8506015403d9509126901ee06080dd0b022f2c49880092246394a03ac0dd19d234fc0508d32809b09dc494404b8096034c076804d01d62fac8ee404d86c6012c06980990275012e87b804b06c604ec8d58fbb073200dc016800d009203746878fbf0aee373c7c383b30d6e01ec7d8404b84ee012c8d580dd009a3a9439d8f9b23ca01d403f404d80960374039804d00ff14bc739404d80e608ac0258093209e0d8c09d8399006e00b4007804501ba22dc1fc90f70e7e3ed40788ee11019012e1b1813b001a0e6401b802d009203742ba804d04fe09dc025404d813e0fc42da918680970d8c09d800d001e022c049904f128a296496e8dbb05b6287c9ef955928ce258a024c0490d124d446818efb075a00d477b40499df6020413f868f1a060a0c03680dd1c86412c01882350af640747758baf0f2a1e745d380090092012c02685570b2616543d0875d0fda09dc944868100fe3a3c12682670f561ebc83a882b10261f5c20294771496291c1c492f3149e294c24a846e80ff340c06e91ab27963bf47778027013e001406980432012490c041807e810309fc681828300da037413b8e43209615ec80e8eeb174e012c04094770fae41d46318a0313ea52bc10889ff13f612dc8db8e372682442415795848103295c4f98a470bf6099c3d587af1056214440992ad24fe36fc527816d14a500ee2e983de804b00940409124804b24b4012941b224a05bc985803b2ace02940bf91ab2a963edcab28512814b0a0c036941b2ace09dc0e08093019202cc2839031099e010c738850d01ba1d6401b4025a57e02b40528025038a45840d980a9019e485c83f84d1021d009605680a52836315c012851d224902b600b8a34814b02940209042814b4afc05291610152485c1498784814b449405980432356506c9ad9547011a037483592cf26b205745d3403b8446458c2a680570e0a02b42fb8d2b12f65294012c27f004a4afc0568223014a0214066803a81df07dc5db82cd0565033602080071fde44aa01dc2770e76029413f80ef03ee05240a2814d2aba00ec0428771019a2edc26881890ddd00ee111854d0e061c045db834900761bba077c08501d609fc1118203152603bc2fb854d0e0635a4169920505220bdc05489630ddd03be26c80cc81d3553c9824025814a09dc8d58dfd0e7655ac390877104fe136c06684d91f860092066c4db0a4502b613f8277014a024c8d5808d148e45e45348a5b2ad637f427484db0e760324a998a37141a0a4494088ca814b46ac046827f014a45e49b98a5a814b088c07780cd21160edc1de809d8b4254aa046c39917ce4e5c067808d01de08845ce809d00b632b48fe82830bda36e415f8277014a304c09882ab236a062498740a587324d6c9548be7195a47f498d929b0d1e12249a882832bae41e43cd87c705c20574292898508321372046c27f26a202745f38399195a03b402d939723fa033c57895d70d1e0a0c2f68db9059a403c95482bf26b641e43cd87c705c20574046877d299e41ac4de832f02f1)) (q (ReplayFast.packedGroup 6 0x2040128919143107ae36181730666081416282c303d60bc2102c6c30666107c10287cf0582329a106ce810e963db2105c275141508161048264836b0cec4a9816d12ad06a6a898d7c81870cd433c92e880574234a1a8275018600ac00a837306e2544c0d440c38e7209d48558205111100ae11280d70e72227c85580a7286a09d494d8cad0056076c06980c30a3206d4858852726f6439a0f7c431069207bc15c4205a7120ac49e290e68403357c6a680048293377c70c81490d3a388a0ffc0ed057629ca0fdc1891f4107de63188a325a907d670b8fa91f7634fc38a8efc83b3533c0ec418d84e2096c2b3818c83e7005c3d741f184c202620f7c58d04a104be7308eb318923d92008c011025d0606008818083db00444ba411d80220472084c011021106c600881b082170044085419f8022067a081c011020507a600891f083bf004486340fd802203f20eec0112bf503c600880f081df004407741db80224b2a0ecc0110b8d075e008908e83ab00444a541d3802225720e8c0111555073e00888d4839b0044469406d802201b453a89f7123e00ea05dc0bb01cd07067738e4b1a0a466204fcba3226613aa044c089013d06fe050915908f232b20d9cee51c923c4ca5a8d82834b0abca0c91b28327146418441458232064a09cc4a527f102660088098812b142487d884b110a1e0c42487c910aa1c7c1999227194e05cc0d286c305e60254375862f027205140d9842a837b06740d341b9875238a20d9c0bb0c81069e05080d28347055c80c4079850201e20d0c70712a1066e30b81c083330b6c108409d80b602720cbc1ef0d6506561d2874e80570e640154193841e45520aac06302a9063e95d80050756418a0c6d1c12965062600294551f9e11144d3418384d24e020c0c079149905ee2188b1e82f30d340dc808c82ef42a482b417195e62d646db416fa062077c65d416b8d8610820b4d27f109a22543df84ad0e4a0b6409e82c90c7e527c8f1414f8c724152010c0210009052e70a81499e3a377a0a2c337017a108a0a1d36b0cfa08da0a0cec91f5239d475393631e6d04ce002946b11d10006000814a807f000401f412f800231aa090c0010a1d04760008344821f00042a241098002224a082c0011069040e0008d5281fb00049a640fb80021e92078c00102e103be000830281db000410c40eb8002239a06ec0012bd1036e000820c819f00044cd40cd800223f2065c0011aad03160008dd881870004ade40c180021b4205ac00117d102ce0008abc816300049a740af800237d2056c001229d02a60008bec814f00048e340a5800202ba050c0010161027e00080da81330004142408d8002089a045c00111fd020e000890a81030004478407f8002241203ec00111b901ee000890880eb00044794073800223d202ac00111dd013600088f88097000448140498002240201dc00111f500ae26a8deb23a5005e19982a8802b16349e7803b002a149425e90f7108a4f3c01d80150a4a12f45fc8523006a163400b957523fe244200bc03b0b1a4f3c00a8525097a198c33285230092202c02b803506c64c04195828101f60674299956c802b004401d80150a8616349e784bd00ae19948a88663270609bc14293df0b910056024803b279e0e647fa802b002e202c02b858d06c6146c632804b0d1e1ab435784bb0a2a07cc00a865f296601342c880fb23ca2ebca844015a79e012c25d85150d5e1a3c01d8c650a3601241cc8ff50056005c00a880b00ae163401a90f70cd23904a1986391f4e3604a4e8f7f00be2b3c15f93a50f761ee43a9879b045e07ea026c3e1178601f2025c03b0b1a198c31c8977172a2fe49348ff5002e005401a8bd507c203648d98242809324d42c68003007619940248a6f279e43dc422830f064a25ec25b81dc8093000c3328a6f09d23fd400b848906c6192c06485250a46150c49a811908ca20943c5820714de04642c686630c6e43dc422830f235a068c9808173147100ee2c690f7009229bc001926917f22e544bb804b019224d401d8119113e377c4b2952903ee561c27b8e128097163487b805703a62fdc01a92690cca2fe4192868312f50126026804b1016015c01a90f704e634ec7da8f8300921832026c80b00ae16349e790f703a607345fb865d009a087c44f95df04062fe47f29529125a20ba026c58d21ee015c5fb81cd1fea005c01a93cf009a12ec28a80730d1e01545bc407382fe4fa4183405589e6552c591404d8b1a49a45fc86f680973fd400c8017006a4f3c2c68ba302ee4dfc0bd926917f225dc1f084e32b0e104c0f6814e8093559477c403b8a4a43dc0648a6f174604647094039891a5672003c8ad0fca0fdc01c857906a608ac5f290330b46001a01bc36303fd00ce3508ba4805f14044fc4025802201b2011d33f0579001e30c803a80030094003827f050601540008023000a012406e8a27011a00dc3a5825c804b00940038277050601540008023000a012406e83f507ee46ac9ad8d3f1f6e39d483381650e7638a475380731f823c047c3818b016a304c2928b3b232611dc06540258506001c0008023000a01240178c31004a1e743f6803302ba350481185ed20c500ce01195d7005e0a0c00380550002008c0028049296a17b4353402f80024b9c02440258092000413b8023004a05740258036804b) (ReplayFast.packedGroup 6 0x281404c89f9005e50c4064802500aa1c7c49489ef066a04f4250811901c61b1c6f781910299038e281811902dd034606b8fa881770b540c386452349028e32586b680e30264030c929140a018403889ff019a00ba038c0c913e2018401289ff062a230445f811700a9018601280d113f21c744f8947d1c76032406b80891e6d017605c80bb01ce01740308157084601c405187430ebe03e43f7846108c6160c44540bb83c6037c0b340b982ba045408d80e701c602ec05c414da0ae212c3c185031bb625c406f81a2805f0154501809900d6053449480d7005e3bf401280d18bb227da017c02524fe212425683250e3e05a401786e301a21a8c41386190d2a11f44f8402fa4fe213c43e884b110a1c7c30e861f0d361be4017891682d30c9410b80d1104e27c4361849f13f10536064809900d6053450181691252230445f89f1062a045a0b4c1cd039e07540e884ad0ced053618f882702d103460688928819b4e24035408f842e084c03e4089864a01aa043c1bb011e0d44382870100d642aca1884c101ae09d40d7812b0252122408890b12a9e021c9598241029a0694549910b230251cc04481df033e0334041408780024a24734856912ee1c249c08245010e2c840668209127e2a7c58c8a2c8413009410481699252280c068c16913dd03360128a051542033448a408f811e06bc0dd806b02561224088809901a2019c85880fd0d5212ec0ff4223842a554210cc6c9149908568d182d5144107d60128a4708fe523449940d9a15607d2047c06b035e06ec858954f00de04ac094818b131a035c09d80d3042a51cc8c080d928e6023c2078d352bb5036604883d90a3642ac07e809900b2036210ad35d06c64e5c5f3802514d6265c38e86151ca641c452e41c3925e0c544a2419f86c600320cdcfd114123e4a0aace970e9638d2058c025016257c4ab094fd054e05545294173897205ca0c0c2b7030105ce25e8cac824f001495495d7024e26a209fc173033103761cc80d704b1027613a818280cf09bc25e84b704ea25ec06b802100ce067c09f83b326e5019e06e84bd096e09d44bd8081004a008403385d901a60854016809d01ae3efc7dd83991f0e39d42d28efc81bb12f425b827512f6035c0108015027e4dca033c0250106296455380671501008601084bd17f23ca44bb82750386015c25b80a112f602d406e93fd20ca40046f8413f847224b2010c0a1031612f413a84b7073200845378025033602045268ef115162a0c0458067027d008605084bd0386035c13a8057096e25ec05480dd27fa008206ec0dd016a015c4c680e9010a157a0e1c2750142088c02b84bd096e087c0e181c9043203c411c856f125a0f1a10cc4b70392088c02b81c31bf210c40c583990431088e02b84bd096e2a2c5418a4d0dd224e20bbc0bd02ed04e608c813882171c742ec8511021505ce9bc81e4817302e43a14139841e471409c411782e61c7428481168413150482b41ff925a07fa010c42f0041081e104820700f90886657873b27c9086e51885ca843300147ef883e842b035c69f42118e9a5412105c2a51f75081615a806a836b06d498641a788da01aa062c0c5034d07d6a1884c483d335c46cf8cc3254d0796159806a83bf173c2c7857083bb0ae403541a9a212020209ac7330efe06a2040c0811269014e029813483a701ac0ded305013f08741929431156a1bc438081290356010404f90b10051027e0e28085013e1aac7d680d700ae13141cc8af4836b04c40bec193014205f4a408701061609d46428567043a39a20d8c1f51f7d066615e806a8327209c0354131863e01aa040c0810049042e10d88811152447a040c07d037a020403e893f01ae25142ec810b128600ac398809912621fd449c8411061e554403587d12536172c49d819322e24c7449e410b82621a3c040893f128a176403e90ab12621fd40c18485234a220c49b87db03be2254499816d1276042c49c418381fa24b2098c94500fa0c3c035832512621fd42088938810304c403e8081042e2514aa985d903fa2afc57c86f9076a09d43258945126255448e5869b00d6250ca788182826301f410b89290bf62afc4a24081837a01f2035c06b141608140158a1d0e72035c0988ca5033206c449c81dd15ae009456e8081191a1b0439193b715aa19cc25985fb03c906c6102806b141600ac9014199840a01ac505802b0cca07a47df4131840a01ac505802b0cca139a040c20500d6282c0158a1d01022b2c01282cb03c901ae1a0806b0332082c0358130833325840e9806b0102247465c8934821719cc24792e280d701ac1cc80810682081410883ff02da577c50e821902164b0c4ac895b036a4afc9a2410b840a01ac10895df2af208640d88a1d0cca05b41ff818b073202041a0810b027e13fc56a413f842a0d2c3ed889510561de424d813f226e4e1c1bd81992416523402780610b460e0c3b7901e8433081403582112bbe28740b6896115c63d3c56e4211942208140358081004a283c4958067090628743078a068417555c197910f1bdd01ae50f8a0d010200941a08a0f125601ac15380fd140d045e08b81131061045e87d884b0f06085c04a811721bd0816509820513da082c50c8211004a020487d88550fc208144f691a5125608e4503421184222862102ca19040a08462808a1e840b))) (q (q (ReplayFast.packedGroup 6 0x81c6ef80571ab61224114807d0232044c0128a3d119a022c5468095150d02be0158099003a09a4036c26100ae564a015c489004a0ab403680af069e0c7c1928275019200bc10385fb0056020400f80c1276e033c51580bd11461ebc00b8f8a81830304012401f855a007c07140c1a1ba247c000402b805e12fc0158109023902be03682ad0556026407780af0646499400e826900ae09845f080d3036242646ea8ea910063a7a057c01d00ae122418780af00ce034c0609544815f09a4130801d00ae0ab44b682310f2a1e84155830f06560b9414c80dd125a007407882ad12da08c43cd887705560a1c34786b11a0203140f78cad015e4a649b0932f0af90376244954117c2034c1248ea51baa3aa475383a51e42057444b8e991d46138474f406d85560ab44b682310f361f1c15f80fd06820c9416f82dd019225fc0f681190295014e00e8025047200bc2fd848906c631541bc814b075e16c200fc01f21cd011e2fd81f6803b01ac023823904d209d400e828700a648ec03682af01e608e413480dd018a3974118879d0fda019c07b81871346021c28f8caf12c503de062806701da122401280b3125a451c25d92ab25ba212c280880901ae00944f4801301ea0efc04385d9033a0ff2079c06d055e011c134801d0472014c91d818881bb1adc1f3406d808e09a400e823900a648ec143806d033208e4137823d04ea03141de80250912019c06b80ed018e0f1c6f38de909d2186caf89003058e1f043de88510fae4aacaad40c781da12243258025016624b48a386610976446482b92dd0d7a006c0a788550a0242d43f0822304310316012804d144a291c499847f234a1914163406d808e014c1378275073200740cc863d008e09a411c923b047a03c4036839b1bc232b4496867f25724e7c8b994b280db00740cc9351125a1abca5986ad0b8a434a029c04704ea014c08882af00da466472e82310f3621dc11c845f1a063ba477286590d1e031434c8ef6818b122403b806703fd01de51281f5027a24ca036c047047209d422f89391a06018c0454053808e08e411e826904ea098400e81990c7a014c0628939233210743ca87a100da11ac03b887f06be3b6a03bd35b233210743ce87730f2a1e840a1833100da11ac6818ddf1dce4264627815102b203cc0048077089a4072062c23904ea24e49a8806d83020ba2029c41d0f3a1dcc6858def1e6a053470f8d071d9e048c30691bf01ee3c641cc8d0c808f01ac062802f003a011c04c90ab2862014c03680b78d56009400081a51ded01b60de90ab28620372029c047003a02640de8c53055e42ac06b908904661e6c3e380c5156a1c0c10e9431068204ac0c582bf047e4814afb806f010e1aac77b82df02e2507493c4047818a062c00e841d0f361f4c04c8341215650c402381a3063a009406b808100da059c2ec821119b6248a023c0c5013208740da801d2862066431e805309120094062801d156a1c6410e94312156066431e802f05260b3411f80d90982011c0368b7301f63d9c62a817f018e02dc3d485d903ae247c04140fb9e160e2407d8132808f011c8fa40539b0e25dc02940dd891200bc26280250002069406e40c5825a4a240628fe9003a026485581910d6e0e6c1dc85548323007404c90ab0192036c012812d018a0444017848900fa0644000891f10b5064604c80c5025a3fa4a78877f0e664f143ab412d818a04b4062801d0322026403580d703a642ac35b802f2262067c3558176833f1adc98f86ab11c1064672e82bf018a00bc00e848900d644c4118879d0f361fb43e38099068242ac0e9951301ae00940bb8aef1e6a061c16f8d79118a169c34d94b51e95061e6858f351da6229476740c580d60644944818707360ee449980c50e96059a0c3c06b01320644944802f0912007403590ab06820324012841d0f361f4c0cc807d030e05dc172831917460144067891f150e28b497a8a9e80a31a3c35686af00f2067c08c851f00a2335a0d2c91f21b9067e14b937103b2414a0c8c291003a00bc04c90ab0322067c0d1c1cb0101067e0648025038605dc0658a5102ce12ac5e0874a832342ac064802f091201f40bb81879a1637bc79a8d070232387a0bbc02502df032c48f8a5082d30d04347807905be194203ec02500fa247c49f414d9a1637bc79a931f237e38f2093c00517ba526c093410d8a4e00141f98132803b0074155806a803b0074156806a803b053400e810d01ae42240a182330f3a1fb40029207014e33620b3c1671a06347c0b08ccc829b4c6c00ec10d029a00148cc8fdf014e00720a6c10d000a01ac050832501e20e640df8994821b035c086800502d205bc0dc814d233105be3e68fa082d30a2c8318fa082cf425499c410d81ae0434002874b23323f7c00e90671d6a0802086c06b000a043414692bb1f4104361d5818f1f423374086834908e24cdc9458cce829b1bd4a5a886c80db4d24036411ba4f2034a08bc73307d104567b686a11eed042601280c90212475c0674071841e01c207cc00517ce1d2a073c00121ba05dc01240e3863e04d2038c337017a10b2030c69508f9015613a802f805e02640d38060805f0264030813100e200bc0c98098805f01c40718111013227fc502802f2862032402a951713f208844fd848b13f9015638f89f51252051c02a40e393fe) (ReplayFast.packedGroup 6 0x7e01180092576002400e8027004600c49ad82330f2a007c01580370032192c014873d004a3e1c45c8b8509fa223201bc01d004e0024011803126b608cc3ca801f0056006432580290f2e1d043ce87530e7a36f46cf81e9117224345cf888d0d3e465a015c73d0062004c7bb8d991ea2013c825923f012e119c8c7802a8053008c9ad8027003a04440d98a091dd9007e018802326b608cc3cb874100320024013801f2576508c3ea8f86803f00c4011935b04661e5c3a0879d0ea61e5439e8009004e007408881b3033636147738eed03820fac222801e803300740118009004e0e640098d13008e063a005c019040900260148037004e0074018801326b608cc3ca879b0f2e1e843d987c70e82010c01f82110e9608347738eb31eee26ec08a8165134200240058baf05c20a3c2ab82bf05ca4a2408f8261049a055201fc05b26b6004c0f38205138a3c3401f804707321d2c0aa8eb305ce04ba023c5a10ed247b4136833f2609010e0188029006e4d6c11987970e821e743a987950e7a024c0138d130e963b9c7bb8f51209618245cf888d254e058c2fc80bf137100de00e90f70026079c10240298052009c4c380270052082a015ceb3128e3d92014c027003a00c40358013045e1e543cb87b30e82010c0158de505620e6401480371d923eec7d8857b02ca26ec35089a105c6002400580470235014e7e583a31f1d0146018822f0f2e1d043ce87530f2a1cf40138f130af63c4c7768c751ded010e018822f0f3a1d4c3ca873d003a01141b1802704521224012802b1bca04dc1cc817500523e1cab68c8d1f76013c5cf888d254e48fc07080df099a055c2fc83c30d4900ae009802b040900a677e8027805201440188ba10f3a1fb43ca87a1003a010c01383f300a601040e980ad131a029404c806f010a09846278e9c80a700a402940518052008c07a404786220a3a014c02900464c6a014c01d0912008c018806b17421e543d08111008e0144020930503a606ac09481b701fa03bc04c80f10052080c01f826100de01646279027076e01da028c02300a2063c029c043296a034a028c02301ea011c011801d00a209a41528f35002633fc958924b01a501461cc8013040a1224035802f01321da485580d9182613146848177031a50da023c025003a008c03580130562079c02385d92576508c96f805f0d363322023c02301ea007403582b100460e645f3949b03f60012021c023000900ae00c801c80470d8c00e801321ee003c102401d803a06a200fc5870062065445c401d805600c4117879d0fda008c00e804706c6007c8cc84590086014495d40438126010a028c02b003a007c8cc8447006208bc3ce87ed0046011c2c383632822419c9b98759129e1dec0c5809b0a4613446d8401f86c6007a023c36318f631841cc92831a263824a4d95251f8900ae70b8023806200741b1802307ee0fcc0158043802608bc3ce877303ca034c05080a7031655acab28f111d8900ae00e802307e60d8c00981e51032029c7094023803a0d8c018822f0f3a1fb463d95d5003f0e649a8815d024d00760028015802600540ee401986c6003a009c06b003a007c00980190046026402b804301e209a411e823901de00ac15781b7038a1adc3f881830aca3bdc0c287130d5500ae082805723720af431e858d0ae2285c5fc402382fa06f410e82bd28761bec31e81f9047e361a00cc0a10027007c00e8013055e163401188452862026407e8269002a42fc9c0813f00323fd2011c01d00260abc6ad822f0f2a1e842c6801f004600ac130827504d209b411e8239172a18f400e858d0ae216cc14380472536014c24680c500a24dfa029c01d04f601467fa801926e2148a023c08d174625541728caf0496147c0d0951b1d2500ae00982af0046007c0178099215600ac05b802f0e660fa4884807c805700742c693a11729008e00e8013003e008c13a826d047a09bc11c858d055e00ac0a79119172900ae09f89550032023403391668047122400e80c900260abc6ad822f0f361f1c00f802f013242ac03e8023251200ac0608256805742ac24480c9055e01e45d1811900a205dc6f740238192163415782bf059a1a140b48bf88027007400f8199008a008c00986b7005609d4134826d047608e40c194d91dee024435584a31936087c87e8f250ac605b41ee402b8d6e062c0cc8025005e02641a090ab01ae2ad4355896d0e063bdc11880c10f360afc11f83cf0f8e1f4c16f806f1dae22cc0b8831d0bb249e2009c01f0046066400e8045010e00ac04c80ef01fa09a47f08b9100da004c96e402b803a0664022808708ea040485580d9156a4644190813509820ecc3818dae8047007c011801c803f035c15682ab12da08c43cd87c7003e00ac6818ddf1dee057c040402b8d6e0094187818306820c7c1928275019200bc10385fb0056020416c807b14862a9c05e871d03d500ae16e82df029205740b08d48803f007401282ad12da08c43ce875305560c3c14380571ab600ac6818ddf015e0d3c18f832504ea0324017801f00a64a2434480470f561efc0408119058e28a2029c02f003a025400e8025005e17ec19b80c91bbe340c02b8d5b12da08c43ce875325a61c8c029839901024edc023811915061eb451e8a8d0ce605aa029cddf003a4b4c2d884c30d124ffc02940958192)) (q (ReplayFast.packedGroup 6 0x13a003c00300aa020400090bf0e6603349d08079022e032408c802d278a0142002c00300aa00942fd800500fe0134003807b011e12a2003c003000a013403f8055004a17ec00083370d6e42fca228733019a01e432587110106032424e866d0cfe4c4c06d807319a604c4032804a800b000c02a80052582001c48f8024800f0094532893f05962a7a002c0030002015485f94450e661c4433f8003019a032403c93a1017a0094002891f14ca24fc57b81448003000c0038055000600240e98001043a010c044808700661c0c26091911fce57dc023805b090d0006007848900fa00942fd8121000200dc0ab800d177201fa000c00f0032000c064848900fa055c006807f000201ec0c9869b00e64c4c041400d800601f409080c9004a17ec48f80bd114643743d78193002e28fa004c48900fa002400c815d0055002e00180250bf60cdc03f8aa1153e437405e86950326099451f40098006122403e8009004a17ec06b8d03004600a4073861b02a6056c0c9800b043a02240f28d0b059a011401a800d2556247c424807b00e60184041400d80fe28fc17580708017340c0a9802501920464005891f0115002e03f958d00e1002601b802702ba0082003c003019a122402a802500fa001c005801b003a304c02f943702de0022005c003019a1ccc0294007800603340648079023200aa002d2c1253600e2001c019030600140018018800b00142f984bd077a00f404090fd2211000e00281f1005e010405987f525ba060401291470a02001c05181fd0bb2000c1de400781ae001c96e8181002212ec033819900b2015c00640058032060c0f8800b253600140128cad00821a24523804d1266289405d8a60800b002c94d81f1008232b4002847e8017002c07681f1005e01a40088041000a4b748a3806b00c64ddc01f406b93164c6a031c0250e3a0de405984892556060442a87e100c636545b4830f033200f488c814f042a24ba031c0252556213c3b3884d0ffa1de449888c71192018c0a38139076202e2034c0fd08fe002a029d3c500a5019e063806a805f00bc10d806a80cb0984110405f831a01aa02cc7d900d500160028bd080af0014766405384c2439a028c261159d013e03580050249011e916806a808b09848854043a70601aa020c239005d00fe00292a8807b19840354037800a392201ac00519bd00ce095806a8063001473f402d800a3722015c0051b8900a60028cc4804f00146784023800a33ca010c0051b99007e0028e80803b0abc035401b856201aa00ac0051ca1003e0028ce8800f0014035830f002a1a3c00e8489097a12ec04c80fd01de03c40818269047a003ca2e8007056205e47928d670a3e43ac72c4007800a01ac25e830f09125174a2884bb000e008488c94b30036518c03481c92185001e0a1806b097612241cc80070d5a1abca5985c508d1001e198802108be001a007c09904c20d8c02b83b300322f840ba800f005a007a010c00502f6077200fc00519d239cc6e28e6500ca495a00ec005002a01ac35b82b119c20202003c005051200147248e4b1c6239346b58ddf1c7e001c76a4019800a390a00ac00501fa24b47214013800a39ba005d2c101610026727800581ae007c00483bd0016001400980a9002a079407581d30051005600e800b000a02a4785801300d602843c280090912007c18781e7064a0264010810d2a89002e004801f076d002600f80091a06004c00580150ed209d411c802508fe020496e81e1042100560028013003207940208015010a029200ac009003e002c83580148033007c005839b000a079c0a181db0031002e002801300161da4023826d037e0792005c06b003e4d6c11887950f4200140048013004607946858041015a4c0c04f9267016a03a404c952f010a0984005402380460074035800501420c940788323020e065c0f380a7003e0432011c0f9003f00749378004803b0014009820503ce077200ac0091a064d6c1cd82310e961e5c6908d1f1a2e1d04019400581ae0012005d02710fe3462002c00b0732005406a879d0fda00248318c7b0009002e005800900261da4134878c802b002c0098363006a005487b820501fe0054022800b006a0024681806b00261da41ba809c802b002c01a81a880170024005801518a603541cd879d0fda00748318c7a803b0e6c0048d031a3e345c3378d20802b00540058363077604ea00cc0091a063554698866f1a95005600581ad007a002e005800920c603e2005c00b21ee0052005c01300160772004c0d70046006400f801d00d6002401383bd002602aa013c041010a094c88840098046006400f8027042200241de8013195a1da4815827508fd002600e802b0032008c004802713263b9c77b8d7b28fe3114783402b804e008c00c821111661adc1de8a68803f009c00c802300624d6c02882330f3a1d4c0298fb113963e1a00cc01f003a01ac00c80412606027c09480eb005303f402c4019806201ac011935b003e00740048027002600641588f0d20ce050413484008033008c00f8019003a002401380292332419ca1188b11d2211140684029802608147738eb31eee36647bd862f0d36223c554850b1ee6071c2928173021d007e00c801d0912008c004811100d6007c020898d2606027c0db80a5016a03f407880851e4a01dc65084bb0305) (q (ReplayFast.packedGroup 3 0x6410380250bf6055c0028083148a02f40f988a2800b05740ab8207004a001403986ed0075001601285fb017a042c45181f314710006001800100aa0014040800700fe002403d84ad00250026001802500fe1ca404085fb0d6e03349d0951700f2045c3258083019201d402481190186013c025830f00ca032a003c0070d56000c0128009123e0152004c0070d56001c00280810732000477b800321ba064c51f8025153e1c8c46788d1041e015405e85fb066e035c00f80310d2a00240c58089154200542ec847d0db21b9c3bb8761103e107c072805d150d002600180c9153e1a6c86e8193004a1c8c528800b02a6) (ReplayFast.packedGroup 0 0xc00090ab011201540d3808100060324855830f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30950 : (runProg 6 (evenMask 217) (s30950,get4 s30950 0) p30950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h68 h76 h82 h84 h86 h88 h92 h102 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R (R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92) u116 116)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s30950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z5324 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1993,(R (R Z6222 u82 82) u116 116),Z1993,Z1993⟩,⟨(R u63 Z2826 63),Z7135,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5396 u22 22) u86 86) u126 126),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2237,(R (R Z6636 u40 40) u104 104),Z2237,Z2237⟩,⟨(R u127 Z3051 127),(R Z7285 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4793 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,(R Z5710 u106 106),Z1491,Z1491⟩,⟨Z2360,(R (R Z6818 u68 68) u92 92),Z2360,Z2360⟩,⟨(R u127 Z3248 127),(R Z7673 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5026 u76 76) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1787,(R Z5956 u68 68),Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R Z6977 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R (R Z7777 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R (R Z5340 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2104,Z6418,Z2104,Z2104⟩,⟨(R (R Z2884 u24 24) u40 40),Z7163,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3873,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1282 u81 81),(R (R (R Z5414 u22 22) u86 86) u126 126),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2255,Z6666,Z2255,Z2255⟩,⟨Z3091,(R (R Z7469 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4912 u76 76) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1529,Z5743,Z1529,Z1529⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z6845 u68 68) u116 116),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3268 63),(R Z7694 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,(R (R (R Z5074 u22 22) u26 26) u86 86),Z693,Z693⟩,⟨Z1826,(R Z6022 u68 68),Z1826,Z1826⟩,⟨(R u113 (R u83 Z2636 83) 113),(R (R Z7009 u40 40) u104 104),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3517,Z7811,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u83 Z952 83) 84),(R (R Z5360 u22 22) u86 86),(R u84 (R u83 Z952 83) 84),(R u84 (R u83 Z952 83) 84)⟩,⟨Z2142,(R (R Z6507 u40 40) u104 104),Z2142,Z2142⟩,⟨(R u113 Z2953 113),(R (R Z7229 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4255 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1344,(R (R Z5533 u26 26) u102 102),Z1344,Z1344⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6728 u68 68) u116 116),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1606,(R (R Z5789 u102 102) u106 106),Z1606,Z1606⟩,⟨(R Z2479 u40 40),(R (R (R Z6868 u40 40) u68 68) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3320,(R Z7724 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z713,(R Z5112 u26 26),Z713,Z713⟩,⟨Z1873,Z6080,Z1873,Z1873⟩,⟨(R u113 Z2732 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,(R Z7837 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3793,Z152,Z152⟩,⟨Z1129,(R (R Z5376 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2158,(R (R Z6576 u40 40) u104 104),Z2158,Z2158⟩,⟨Z3006,(R Z7255 u82 82),Z3006,Z3006⟩⟩,⟨⟨Z364,(R (R Z4742 u76 76) u102 102),Z364,Z364⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5574 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2343,(R (R (R Z6752 u68 68) u82 82) u92 92),Z2343,Z2343⟩,⟨Z3194,(R Z7647 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z581,(R (R (R Z4978 u26 26) u76 76) u126 126),Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7755,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z733 15),(R Z5176 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1920 u102 102),(R Z6184 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2777 u22 22),(R Z7112 u92 92),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5328 u22 22) u26 26) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,Z6298,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z7142 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1248,Z1248⟩,⟨Z2242,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2242,Z2242⟩,⟨(R u127 Z3062 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4797 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R Z5716 u126 126),Z1496,Z1496⟩,⟨Z2364,(R Z6830 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z7677 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5036 u76 76) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1796,(R (R Z5982 u68 68) u92 92),Z1796,Z1796⟩,⟨(R u113 Z2572 113),Z6982,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R (R Z7781 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3718,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2109,Z6442,Z2109,Z2109⟩,⟨(R (R Z2906 u104 104) u116 116),Z7169,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,⟨(R Z1287 u81 81),Z5432,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2259,(R Z6690 u116 116),Z2259,Z2259⟩,⟨Z3096,(R (R Z7473 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z491,(R (R (R Z4937 u22 22) u76 76) u86 86),Z491,Z491⟩,⟨(R Z1549 u126 126),(R (R Z5754 u102 102) u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7702 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,(R (R Z5078 u22 22) u86 86),Z697,Z697⟩,⟨Z1833,(R Z6034 u82 82),Z1833,Z1833⟩,⟨(R Z2669 u20 20),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3536,(R (R Z7821 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨(R Z1044 u22 22),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2146,(R (R Z6542 u40 40) u104 104),Z2146,Z2146⟩,⟨Z2961,(R (R (R Z7235 u82 82) u92 92) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4271 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,(R (R Z5542 u26 26) u102 102),Z1364,Z1364⟩,⟨Z2300,(R (R Z6736 u68 68) u92 92),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4955 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),(R (R Z5797 u102 102) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2502 u104 104),(R (R Z6875 u68 68) u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3325,(R Z7731 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z717,Z5153,Z717,Z717⟩,⟨Z1887,(R Z6092 u116 116),Z1887,Z1887⟩,⟨(R u113 Z2743 113),(R Z7048 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z7843 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3799,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u83 Z1156 83) 88),(R (R Z5380 u22 22) u86 86),(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2191,(R Z6590 u116 116),Z2191,Z2191⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z7262 u82 82) u116 116),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4752 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1453,(R (R Z5583 u26 26) u126 126),Z1453,Z1453⟩,⟨Z2348,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z2348,Z2348⟩,⟨Z3198,(R Z7651 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z588,(R (R Z5003 u76 76) u102 102),Z588,Z588⟩,⟨Z1735,(R Z5841 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2531 113),Z6900,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,Z7759,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z739 15),Z5183,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1930,(R Z6194 u82 82),Z1930,Z1930⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z7116 u92 92),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5332 u22 22) u26 26) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2027 u104 104),(R (R Z6323 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z7153 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1262,(R (R Z5405 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2246,(R (R Z6647 u40 40) u104 104),Z2246,Z2246⟩,⟨Z3073,(R Z7429 u92 92),Z3073,Z3073⟩⟩,⟨⟨Z459,(R Z4872 u102 102),Z459,Z459⟩,⟨Z1503,(R Z5720 u102 102),Z1503,Z1503⟩,⟨Z2368,(R Z6835 u68 68),Z2368,Z2368⟩,⟨(R u127 Z3258 127),(R Z7684 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z679,(R (R (R Z5041 u76 76) u106 106) u126 126),Z679,Z679⟩,⟨Z1812,(R (R (R Z6002 u40 40) u68 68) u104 104),Z1812,Z1812⟩,⟨Z2594,Z6991,Z2594,Z2594⟩,⟨Z3465,(R Z7795 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5350 u22 22) u86 86),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2133 u106 106),(R Z6458 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2930 49),(R (R Z7190 u82 82) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3882,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1333,(R Z5479 u102 102),Z1333,Z1333⟩,⟨Z2263,(R Z6713 u68 68),Z2263,Z2263⟩,⟨(R Z3118 u116 116),(R (R Z7590 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5768 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6854 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3296 127),(R (R Z7713 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z705,(R (R Z5082 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1840 u40 40),(R Z6056 u92 92),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2673 u20 20),Z7025,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3543,(R (R Z7825 u40 40) u104 104),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1063,(R (R Z5368 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2150,Z6552,Z2150,Z2150⟩,⟨Z2977,(R Z7243 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4299 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u83 Z1387 83),(R (R (R Z5558 u26 26) u102 102) u126 126),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2326,(R (R (R Z6741 u40 40) u68 68) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R (R Z7636 u40 40) u92 92) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,(R (R Z4968 u26 26) u76 76),Z567,Z567⟩,⟨(R Z1655 u92 92),(R Z5803 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2509 49),(R Z6879 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z7739,Z3352,Z3352⟩⟩,⟨⟨Z721,(R Z5160 u102 102),Z721,Z721⟩,⟨Z1894,Z6134,Z1894,Z1894⟩,⟨Z2753,(R Z7070 u92 92),Z2753,Z2753⟩,⟨Z3601,(R Z7852 u116 116),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3811,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u83 Z1168 83),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2217,Z6608,Z2217,Z2217⟩,⟨(R u63 Z3023 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R (R (R Z4785 u22 22) u26 26) u86 86),Z406,Z406⟩,⟨Z1470,Z5615,Z1470,Z1470⟩,⟨Z2352,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2352,Z2352⟩,⟨(R u63 Z3233 63),(R Z7663 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5012 u76 76) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5848 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6915 u82 82),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3417,(R Z7763 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5315 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1934,(R Z6204 u82 82),Z1934,Z1934⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z7123,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z768 15),(R (R (R Z5336 u22 22) u26 26) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,Z6346,Z2084,Z2084⟩,⟨Z2860,(R (R Z7157 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z256,Z3863,Z256,Z256⟩,⟨Z1268,(R (R Z5410 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2251,(R (R Z6651 u40 40) u104 104),Z2251,Z2251⟩,⟨Z3085,(R (R Z7454 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z472,(R Z4900 u126 126),Z472,Z472⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5732 u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2378,(R Z6840 u68 68),Z2378,Z2378⟩,⟨Z3264,Z7688,Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z5051 u76 76),Z689,Z689⟩,⟨Z1818,(R Z6013 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2632 113),Z6999,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R (R Z7799 u40 40) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3730,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u83 Z948 83) 84),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u84 (R u83 Z948 83) 84),(R u84 (R u83 Z948 83) 84)⟩,⟨Z2138,(R (R Z6482 u92 92) u116 116),Z2138,Z2138⟩,⟨(R u113 Z2943 113),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3886,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5511 u26 26),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2274,(R Z6722 u68 68),Z2274,Z2274⟩,⟨(R (R Z3122 u92 92) u116 116),Z7601,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5773 u106 106) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),(R (R (R Z6864 u40 40) u68 68) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3300 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z709,(R (R Z5086 u22 22) u86 86),Z709,Z709⟩,⟨(R (R Z1868 u68 68) u116 116),Z6072,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2719 49),Z7030,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,(R (R Z7829 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5372 u22 22) u86 86) u126 126),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2154,Z6570,Z2154,Z2154⟩,⟨(R Z2989 u26 26),(R Z7251 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4561 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,(R (R Z5568 u26 26) u106 106),Z1404,Z1404⟩,⟨Z2330,(R (R Z6745 u68 68) u116 116),Z2330,Z2330⟩,⟨Z3186,(R Z7642 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z576,(R (R (R Z4972 u26 26) u76 76) u106 106),Z576,Z576⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5813 u102 102) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6883 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R (R Z7750 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z728 15),Z5167,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,(R (R Z6144 u40 40) u104 104),Z1912,Z1912⟩,⟨Z2767,(R (R Z7100 u40 40) u104 104),Z2767,Z2767⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3826,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2224,(R (R Z6631 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z7279 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4789 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1480,Z5647,Z1480,Z1480⟩,⟨Z2356,(R (R (R Z6786 u40 40) u68 68) u104 104),Z2356,Z2356⟩,⟨(R u63 Z3238 63),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5021 u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R Z5865 u126 126),Z1765,Z1765⟩,⟨(R u49 Z2544 49),(R Z6971 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R Z7767 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R Z6210 u82 82),Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z7131,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),(R (R Z5325 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),(R Z6226 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z7136,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2238,(R (R Z6639 u40 40) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R Z7286 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4794 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1493,Z5713,Z1493,Z1493⟩,⟨Z2361,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z2361,Z2361⟩,⟨(R u127 Z3249 127),(R Z7674 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5027 u76 76) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,(R (R Z5962 u68 68) u82 82),Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R (R Z6979 u92 92) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R Z7778 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R (R Z5341 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2105,(R (R Z6423 u40 40) u104 104),Z2105,Z2105⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7164 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3874,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1283 u81 81),(R (R Z5415 u22 22) u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2256,Z6670,Z2256,Z2256⟩,⟨Z3092,(R (R Z7470 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R Z483 u26 26),(R Z4913 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1532,(R Z5746 u126 126),Z1532,Z1532⟩,⟨(R (R (R Z2399 u102 102) u106 106) u126 126),(R Z6846 u68 68),(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3269 63),Z7695,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R Z5075 u22 22) u86 86),Z694,Z694⟩,⟨Z1827,(R Z6026 u68 68),Z1827,Z1827⟩,⟨Z2652,(R (R Z7016 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3519,(R (R Z7818 u40 40) u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R Z5361 u22 22) u86 86),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2143,(R Z6522 u116 116),Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4257 u22 22) u26 26) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1345,(R (R Z5535 u26 26) u106 106),Z1345,Z1345⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6729 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R (R Z7613 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1627 u24 24),(R Z5790 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2492,(R Z6870 u68 68),Z2492,Z2492⟩,⟨Z3321,Z7725,Z3321,Z3321⟩⟩,⟨⟨Z714,Z5138,Z714,Z714⟩,⟨Z1874,Z6084,Z1874,Z1874⟩,⟨(R u113 Z2733 113),(R Z7043 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,Z7839,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z159,Z159⟩,⟨(R (R Z1151 u19 19) u24 24),(R (R Z5377 u22 22) u86 86),(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨Z2159,Z6578,Z2159,Z2159⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7256 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4743 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5576 u26 26) u126 126),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2344,(R (R Z6754 u68 68) u82 82),Z2344,Z2344⟩,⟨Z3195,(R Z7648 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z582,(R Z4981 u76 76),Z582,Z582⟩,⟨Z1712,(R Z5821 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6895,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R Z7756 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5177 u106 106) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R (R Z6186 u82 82) u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u22 22),(R Z7113 u92 92),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3680,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5329 u22 22) u26 26) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2019,Z6314,Z2019,Z2019⟩,⟨(R u127 Z2846 127),(R (R Z7145 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1256 u26 26),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2243,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2243,Z2243⟩,⟨(R u127 Z3063 127),(R Z7292 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4798 u22 22) u86 86) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,(R Z5717 u102 102),Z1497,Z1497⟩,⟨Z2365,(R (R (R Z6832 u40 40) u68 68) u104 104),Z2365,Z2365⟩,⟨(R u127 Z3253 127),(R (R Z7679 u92 92) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R (R Z5037 u76 76) u106 106),Z671,Z671⟩,⟨Z1797,(R Z5990 u68 68),Z1797,Z1797⟩,⟨(R u113 Z2573 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,Z7783,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5346 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,Z6446,Z2122,Z2122⟩,⟨Z2912,(R Z7170 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),Z3879,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1320,Z5451,Z1320,Z1320⟩,⟨Z2260,(R Z6702 u116 116),Z2260,Z2260⟩,⟨Z3097,(R Z7487 u116 116),Z3097,Z3097⟩⟩,⟨⟨Z502,(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),Z502,Z502⟩,⟨(R (R Z1550 u86 86) u126 126),(R Z5755 u102 102),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6851 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,(R (R (R Z5079 u22 22) u86 86) u102 102),Z702,Z702⟩,⟨Z1834,(R Z6036 u82 82),Z1834,Z1834⟩,⟨(R Z2670 u20 20),(R (R Z7020 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3539,(R (R Z7822 u40 40) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1045 u22 22),(R (R Z5365 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2147,(R (R Z6543 u40 40) u104 104),Z2147,Z2147⟩,⟨Z2965,(R (R Z7236 u82 82) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4276 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1366 u19 19),(R (R Z5544 u26 26) u106 106),(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2316,(R Z6737 u68 68),Z2316,Z2316⟩,⟨(R u127 Z3163 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4963 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),(R (R Z5798 u102 102) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2503,(R Z6876 u68 68),Z2503,Z2503⟩,⟨Z3326,Z7732,Z3326,Z3326⟩⟩,⟨⟨Z718,(R Z5156 u126 126),Z718,Z718⟩,⟨Z1891,Z6096,Z1891,Z1891⟩,⟨(R u113 Z2744 113),(R Z7049 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z7846 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3800,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1158 88),(R (R (R Z5381 u22 22) u86 86) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2211,Z6598,Z2211,Z2211⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u88 Z382 88),Z4757,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1455,Z5598,Z1455,Z1455⟩,⟨Z2349,(R (R Z6758 u68 68) u82 82),Z2349,Z2349⟩,⟨Z3200,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z590,(R Z5006 u76 76),Z590,Z590⟩,⟨Z1736,(R Z5843 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2532 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z7760 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),(R Z5186 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1931,(R Z6196 u82 82),Z1931,Z1931⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7117 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R (R (R (R Z5333 u22 22) u26 26) u86 86) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2028 u104 104),(R (R Z6324 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R (R Z7154 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1264,(R (R Z5406 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2248,(R (R Z6648 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3075,Z7440,Z3075,Z3075⟩⟩,⟨⟨Z460,(R (R Z4875 u102 102) u126 126),Z460,Z460⟩,⟨Z1504,(R Z5721 u102 102),Z1504,Z1504⟩,⟨Z2369,(R (R Z6836 u68 68) u116 116),Z2369,Z2369⟩,⟨(R u127 Z3259 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R Z5043 u76 76),Z682,Z682⟩,⟨Z1814,(R (R (R Z6003 u40 40) u68 68) u104 104),Z1814,Z1814⟩,⟨(R u49 Z2595 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3467,Z7796,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5351 u22 22) u86 86) u126 126),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2134 u106 106),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3883,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5504,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2264,(R (R Z6714 u68 68) u82 82),Z2264,Z2264⟩,⟨(R (R Z3119 u92 92) u116 116),Z7595,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4942 u22 22) u76 76) u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z706,(R (R Z5083 u22 22) u86 86),Z706,Z706⟩,⟨Z1846,Z6066,Z1846,Z1846⟩,⟨Z2700,Z7026,Z2700,Z2700⟩,⟨Z3553,(R (R Z7826 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3763,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1064,(R (R Z5369 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2151,(R Z6558 u116 116),Z2151,Z2151⟩,⟨Z2986,(R Z7246 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),Z4357,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1390 u92 92),(R (R Z5559 u26 26) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2327,(R Z6742 u68 68),Z2327,Z2327⟩,⟨(R Z3175 u126 126),(R Z7637 u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z568,(R (R Z4969 u26 26) u76 76),Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5807 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6880 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,(R (R Z7741 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z722,(R Z5161 u102 102),Z722,Z722⟩,⟨Z1896,Z6138,Z1896,Z1896⟩,⟨Z2755,Z7072,Z2755,Z2755⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u83 Z1174 83),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2218,Z6612,Z2218,Z2218⟩,⟨(R u63 Z3024 63),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4786 u22 22) u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1471,(R Z5623 u102 102),Z1471,Z1471⟩,⟨Z2353,(R (R Z6762 u68 68) u82 82),Z2353,Z2353⟩,⟨(R u63 Z3234 63),(R Z7665 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5014 u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5849 u106 106) u126 126),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2541,(R (R Z6939 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3418,Z7764,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5316 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1941,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1941,Z1941⟩,⟨Z2806,Z7127,Z2806,Z2806⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5337 u22 22) u26 26) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2086,Z6410,Z2086,Z2086⟩,⟨Z2870,Z7159,Z2870,Z2870⟩⟩,⟨⟨Z262,Z3864,Z262,Z262⟩,⟨Z1273,(R (R (R Z5411 u22 22) u86 86) u126 126),Z1273,Z1273⟩,⟨Z2252,(R (R Z6652 u40 40) u104 104),Z2252,Z2252⟩,⟨Z3086,(R (R Z7461 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z474,(R (R (R Z4905 u22 22) u76 76) u86 86),Z474,Z474⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5736 u106 106),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z6841 u40 40) u68 68) u104 104),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3265 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R Z5052 u76 76),Z690,Z690⟩,⟨Z1820,(R Z6014 u68 68),Z1820,Z1820⟩,⟨(R u113 (R u83 Z2633 83) 113),Z7000,(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3493,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 (R u83 Z949 83) 84),(R (R Z5355 u22 22) u86 86),(R u84 (R u83 Z949 83) 84),(R u84 (R u83 Z949 83) 84)⟩,⟨Z2139,(R Z6486 u92 92),Z2139,Z2139⟩,⟨(R u113 Z2946 113),(R Z7223 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1339 u82 82),(R Z5519 u26 26),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2276,(R Z6723 u68 68),Z2276,Z2276⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7605 u40 40) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5777,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u40 40),(R (R (R Z6865 u40 40) u68 68) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3317,(R Z7720 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z710,(R (R (R Z5087 u22 22) u86 86) u126 126),Z710,Z710⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z6073 u40 40) u104 104),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2724,Z7033,Z2724,Z2724⟩,⟨Z3560,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3771,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5373 u22 22) u86 86) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2155,Z6571,Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R Z7252 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z349,(R Z4733 u76 76),Z349,Z349⟩,⟨Z1413,(R (R Z5569 u26 26) u106 106),Z1413,Z1413⟩,⟨Z2338,(R Z6746 u68 68),Z2338,Z2338⟩,⟨Z3188,(R Z7644 u92 92),Z3188,Z3188⟩⟩,⟨⟨Z577,(R (R Z4973 u26 26) u76 76),Z577,Z577⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5816 u102 102) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R Z6884 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),Z5168,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1913,(R Z6158 u116 116),Z1913,Z1913⟩,⟨Z2774,(R Z7107 u92 92),Z2774,Z2774⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3828,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R (R (R (R Z5389 u22 22) u86 86) u102 102) u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2229,(R (R Z6632 u40 40) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R (R Z7280 u82 82) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,(R (R Z5673 u102 102) u106 106),Z1481,Z1481⟩,⟨Z2357,(R Z6788 u68 68),Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,(R Z5870 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2545 49),(R Z6972 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3436,Z7768,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5321 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1946 u40 40),(R Z6212 u82 82),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2815 63),Z7132,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R (R Z5326 u22 22) u86 86) u126 126),Z758,Z758⟩,⟨(R Z2002 u40 40),(R Z6228 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),(R (R Z7138 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3837,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2240,(R (R Z6640 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R Z7289 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4795 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z5714,Z1494,Z1494⟩,⟨Z2362,(R (R Z6827 u68 68) u92 92),Z2362,Z2362⟩,⟨(R u127 Z3250 127),(R (R Z7675 u92 92) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5028 u76 76) u102 102) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1789,(R Z5970 u68 68),Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R Z6980 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R (R Z5342 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2107,Z6426,Z2107,Z2107⟩,⟨(R u88 Z2889 88),Z7165,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3875,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1285 u81 81),(R (R (R Z5416 u22 22) u86 86) u126 126),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2257,Z6672,Z2257,Z2257⟩,⟨Z3094,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R Z484 u26 26),(R Z4917 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1538,(R Z5749 u126 126),Z1538,Z1538⟩,⟨(R (R (R Z2400 u102 102) u106 106) u126 126),(R Z6847 u68 68),(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3270 63),Z7696,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R (R Z5076 u22 22) u86 86),Z695,Z695⟩,⟨Z1828,Z6030,Z1828,Z1828⟩,⟨Z2653,(R (R Z7017 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3521,(R (R Z7819 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R (R Z5362 u22 22) u86 86) u126 126),Z1023,Z1023⟩,⟨Z2144,Z6534,Z2144,Z2144⟩,⟨(R u113 Z2956 113),(R (R Z7232 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4259 u22 22) u26 26) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1351,(R Z5539 u26 26),Z1351,Z1351⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6731 u68 68) u82 82),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z4951 u22 22) u76 76) u86 86) u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1628 u24 24),(R Z5794 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2493,(R Z6873 u68 68),Z2493,Z2493⟩,⟨Z3323,Z7726,Z3323,Z3323⟩⟩,⟨⟨Z715,Z5144,Z715,Z715⟩,⟨Z1885,Z6088,Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3582,(R Z7840 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3795,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),(R (R Z5378 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2162,Z6586,Z2162,Z2162⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4744 u76 76) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1447,(R Z5577 u26 26),Z1447,Z1447⟩,⟨Z2345,(R (R Z6755 u68 68) u82 82),Z2345,Z2345⟩,⟨Z3196,(R (R Z7649 u92 92) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z585,(R (R Z4982 u76 76) u102 102),Z585,Z585⟩,⟨Z1723,(R Z5838 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2527 113),Z6896,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,Z7757,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z736 15),Z5178,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1923,(R Z6190 u82 82),Z1923,Z1923⟩,⟨(R Z2779 u22 22),(R Z7114 u92 92),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3682,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5330 u22 22) u26 26) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2024 u104 104),Z6315,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7149 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1259 u26 26),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2244,(R (R Z6645 u40 40) u104 104),Z2244,Z2244⟩,⟨Z3068,(R Z7424 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),Z4855,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R (R Z5718 u102 102) u106 106),Z1499,Z1499⟩,⟨Z2366,(R Z6833 u68 68),Z2366,Z2366⟩,⟨(R u127 Z3254 127),(R Z7681 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R (R Z5038 u76 76) u106 106),Z676,Z676⟩,⟨Z1798,(R Z5994 u68 68),Z1798,Z1798⟩,⟨(R u113 Z2575 113),Z6987,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R Z7788 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5348 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6454 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2920 49),(R Z7171 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3880,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1321,(R Z5455 u102 102),Z1321,Z1321⟩,⟨Z2261,(R Z6706 u116 116),Z2261,Z2261⟩,⟨Z3100,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5757 u102 102),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6852 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),Z7711,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z703,(R (R Z5080 u22 22) u86 86),Z703,Z703⟩,⟨Z1838,Z6042,Z1838,Z1838⟩,⟨(R Z2671 u20 20),(R (R Z7021 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3540,(R (R Z7823 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5366 u22 22) u86 86) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2148,(R (R Z6544 u40 40) u104 104),Z2148,Z2148⟩,⟨Z2966,(R (R Z7237 u82 82) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u83 Z1381 83),(R (R (R Z5552 u26 26) u102 102) u106 106),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2318,(R Z6738 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z7623,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4966 u26 26) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1646 88),(R (R Z5800 u102 102) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2504 u104 104),(R Z6877 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3327,(R (R Z7734 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z719,(R (R Z5158 u102 102) u106 106),Z719,Z719⟩,⟨Z1892,(R Z6102 u82 82),Z1892,Z1892⟩,⟨(R u113 Z2745 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7848,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3809,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2212,(R (R Z6603 u40 40) u104 104),Z2212,Z2212⟩,⟨Z3018,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z393 88),Z4764,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1456,(R Z5599 u102 102),Z1456,Z1456⟩,⟨Z2350,(R (R Z6759 u68 68) u82 82),Z2350,Z2350⟩,⟨Z3201,(R Z7658 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z591,(R Z5008 u76 76),Z591,Z591⟩,⟨Z1737,(R Z5845 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R Z6907 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,Z7761,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5313 u22 22) u26 26) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1932,(R Z6198 u82 82),Z1932,Z1932⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z7118,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5334 u22 22) u26 26) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2029,(R Z6338 u116 116),Z2029,Z2029⟩,⟨Z2855,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z249,Z3860,Z249,Z249⟩,⟨Z1265,(R (R Z5408 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2249,(R (R Z6649 u40 40) u104 104),Z2249,Z2249⟩,⟨Z3080,(R (R Z7446 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z463,Z4894,Z463,Z463⟩,⟨Z1510,(R Z5723 u102 102),Z1510,Z1510⟩,⟨Z2370,(R Z6837 u68 68),Z2370,Z2370⟩,⟨(R u127 Z3261 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,(R Z5045 u76 76),Z683,Z683⟩,⟨Z1815,(R (R (R Z6004 u40 40) u68 68) u104 104),Z1815,Z1815⟩,⟨(R u49 Z2596 49),Z6995,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,(R (R Z7797 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5352 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2135,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2135,Z2135⟩,⟨Z2935,(R Z7200 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3884,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5509 u26 26),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2265,(R Z6720 u68 68),Z2265,Z2265⟩,⟨(R Z3120 u92 92),Z7597,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5770 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6860 u68 68) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z707,(R (R Z5084 u22 22) u86 86),Z707,Z707⟩,⟨(R (R Z1865 u104 104) u116 116),Z6068,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),Z7027,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,(R (R Z5370 u22 22) u86 86),Z1069,Z1069⟩,⟨Z2152,Z6566,Z2152,Z2152⟩,⟨(R Z2987 u26 26),(R Z7248 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4359,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1400,(R (R Z5566 u26 26) u106 106),Z1400,Z1400⟩,⟨Z2328,(R Z6743 u68 68),Z2328,Z2328⟩,⟨Z3182,(R Z7638 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z569,(R (R (R Z4970 u26 26) u76 76) u102 102),Z569,Z569⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5810 u102 102) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R (R Z6881 u68 68) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R (R Z7748 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z723,(R (R Z5164 u102 102) u126 126),Z723,Z723⟩,⟨Z1897,(R (R Z6142 u40 40) u104 104),Z1897,Z1897⟩,⟨Z2756,(R (R Z7075 u40 40) u104 104),Z2756,Z2756⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3817,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2219,(R Z6618 u116 116),Z2219,Z2219⟩,⟨(R u63 Z3025 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4787 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R Z5632 u106 106),Z1478,Z1478⟩,⟨Z2354,(R (R Z6781 u68 68) u92 92),Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5015 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),(R (R Z5852 u106 106) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2542 49),Z6960,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7765,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5317 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1942,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1942,Z1942⟩,⟨(R u63 Z2808 63),Z7128,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z787 79),(R (R (R Z5338 u22 22) u26 26) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2089,Z6414,Z2089,Z2089⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7160 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1274,(R (R Z5412 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2253,Z6656,Z2253,Z2253⟩,⟨Z3087,Z7464,Z3087,Z3087⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4907 u26 26) u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5737 u106 106) u126 126),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6842 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z7691,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z691,(R (R Z5056 u76 76) u126 126),Z691,Z691⟩,⟨Z1821,(R Z6015 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R (R Z7801 u40 40) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u83 Z950 83) 84),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u84 (R u83 Z950 83) 84),(R u84 (R u83 Z950 83) 84)⟩,⟨Z2140,Z6498,Z2140,Z2140⟩,⟨(R u113 Z2947 113),(R (R Z7227 u82 82) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4107 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5521 u26 26),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2285,(R (R (R Z6724 u40 40) u68 68) u104 104),Z2285,Z2285⟩,⟨Z3124,Z7607,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5783,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),Z2477,Z2477⟩,⟨Z3318,Z7722,Z3318,Z3318⟩⟩,⟨⟨Z711,(R (R Z5106 u26 26) u102 102),Z711,Z711⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6075 u40 40) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2727 113),(R Z7034 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3773,Z146,Z146⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5374 u22 22) u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2156,(R (R Z6574 u40 40) u104 104),Z2156,Z2156⟩,⟨(R Z2991 u26 26),(R Z7253 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z353,(R (R (R Z4735 u22 22) u76 76) u86 86),Z353,Z353⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5571 u26 26) u106 106) u126 126),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2341,(R Z6747 u68 68),Z2341,Z2341⟩,⟨Z3190,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3190,Z3190⟩⟩,⟨⟨Z579,(R (R Z4976 u26 26) u76 76),Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2521 49),Z6890,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,(R (R Z7752 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z5173 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1918 u102 102),Z6162,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2775 u22 22),(R Z7108 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3617⟩⟩,⟨⟨⟨Z218,Z3829,Z218,Z218⟩,⟨(R u88 Z1217 88),(R (R Z5394 u22 22) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2230,(R (R Z6633 u40 40) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R Z7282 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4791 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,(R Z5678 u102 102),Z1482,Z1482⟩,⟨Z2358,(R Z6789 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5023 u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1782,(R Z5872 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2546 49),(R Z6974 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R (R Z7769 u40 40) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5322 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1948 u40 40),(R Z6218 u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2820 63),Z7133,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5327 u22 22) u26 26) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2015,(R Z6230 u82 82),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z7141,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2241,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4796 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,Z5715,Z1495,Z1495⟩,⟨Z2363,(R Z6829 u68 68),Z2363,Z2363⟩,⟨(R u127 Z3251 127),(R Z7676 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5032 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R Z5978 u68 68),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z6981 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,(R (R Z7780 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z810 u76 76),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2108,(R Z6438 u116 116),Z2108,Z2108⟩,⟨(R u88 Z2900 88),(R Z7167 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z275,Z3876,Z275,Z275⟩,⟨(R Z1286 u81 81),(R (R (R Z5417 u22 22) u86 86) u126 126),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2258,Z6688,Z2258,Z2258⟩,⟨Z3095,(R (R Z7472 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4920 u76 76) u126 126),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5752 u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6848 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z696,(R (R Z5077 u22 22) u86 86),Z696,Z696⟩,⟨Z1832,Z6032,Z1832,Z1832⟩,⟨Z2664,(R (R Z7018 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3524,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3756,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1043,(R (R Z5363 u22 22) u86 86),Z1043,Z1043⟩,⟨Z2145,(R (R Z6541 u40 40) u104 104),Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R (R Z7233 u82 82) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4269 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1362 u19 19),(R Z5540 u26 26),(R Z1362 u19 19),(R Z1362 u19 19)⟩,⟨Z2295,(R Z6733 u68 68),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4953 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1629,(R (R Z5796 u102 102) u106 106),Z1629,Z1629⟩,⟨(R Z2501 u104 104),(R Z6874 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3324,(R Z7730 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z716,(R Z5148 u102 102),Z716,Z716⟩,⟨Z1886,(R Z6090 u116 116),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z7047 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,(R Z7841 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3797,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1154 u19 19) u24 24),(R (R Z5379 u22 22) u86 86),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨Z2189,Z6587,Z2189,Z2189⟩,⟨(R Z3015 u106 106),(R Z7259 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4747 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1452,(R (R Z5580 u26 26) u126 126),Z1452,Z1452⟩,⟨Z2347,(R (R Z6756 u68 68) u82 82),Z2347,Z2347⟩,⟨Z3197,(R Z7650 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z587,(R Z5002 u76 76),Z587,Z587⟩,⟨Z1733,(R Z5839 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2530 113),Z6897,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,Z7758,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),Z5179,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1929,(R Z6192 u82 82),Z1929,Z1929⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z7115 u92 92) u116 116),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R (R (R (R Z5331 u22 22) u26 26) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2025 u104 104),Z6318,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7152 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1260 u26 26),(R (R Z5404 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2245,(R (R Z6646 u40 40) u104 104),Z2245,Z2245⟩,⟨Z3071,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z455,(R Z4871 u102 102),Z455,Z455⟩,⟨Z1500,(R Z5719 u102 102),Z1500,Z1500⟩,⟨Z2367,(R Z6834 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R Z7683 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z677,(R (R Z5040 u76 76) u106 106),Z677,Z677⟩,⟨Z1809,(R Z5998 u68 68),Z1809,Z1809⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6989 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3464,(R Z7794 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5349 u22 22) u86 86),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z2131 u106 106),(R Z6456 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2921 49),Z7172,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3881,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1324,(R Z5475 u102 102),Z1324,Z1324⟩,⟨Z2262,Z6710,Z2262,Z2262⟩,⟨Z3109,(R (R Z7581 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5760 u102 102) u126 126),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6853 u68 68) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7712 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z704,(R (R (R Z5081 u22 22) u86 86) u106 106),Z704,Z704⟩,⟨(R Z1839 u40 40),Z6050,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2672 u20 20),Z7023,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3542,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R (R Z5367 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2149,Z6548,Z2149,Z2149⟩,⟨Z2968,(R (R (R Z7241 u40 40) u82 82) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4297 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u83 Z1382 83),(R (R Z5555 u26 26) u102 102),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2319,(R Z6739 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z7633 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4967 u26 26) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u88 Z1647 88),(R (R (R Z5801 u102 102) u106 106) u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2505 u104 104),(R (R Z6878 u68 68) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3351,Z7736,Z3351,Z3351⟩⟩,⟨⟨Z720,(R Z5159 u102 102),Z720,Z720⟩,⟨Z1893,Z6130,Z1893,Z1893⟩,⟨Z2750,(R Z7052 u82 82),Z2750,Z2750⟩,⟨Z3596,(R Z7850 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3810,Z194,Z194⟩,⟨(R u88 (R u83 Z1162 83) 88),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2214,(R (R Z6604 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3019 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z4784 u22 22) u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1464,Z5611,Z1464,Z1464⟩,⟨Z2351,(R (R Z6760 u68 68) u82 82),Z2351,Z2351⟩,⟨(R u63 Z3232 63),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z618,(R Z5010 u76 76),Z618,Z618⟩,⟨Z1754,(R (R Z5846 u106 106) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2537 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,Z7762,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5314 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,(R Z6202 u82 82),Z1933,Z1933⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R Z7121 u40 40) u104 104),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5335 u22 22) u26 26) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨Z2859,(R (R Z7156 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z251,Z3861,Z251,Z251⟩,⟨Z1267,(R (R Z5409 u22 22) u86 86),Z1267,Z1267⟩,⟨Z2250,(R (R Z6650 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3084,Z7451,Z3084,Z3084⟩⟩,⟨⟨Z470,(R Z4897 u126 126),Z470,Z470⟩,⟨Z1516,(R (R Z5724 u102 102) u126 126),Z1516,Z1516⟩,⟨Z2372,(R Z6839 u68 68),Z2372,Z2372⟩,⟨(R u127 Z3263 127),(R Z7687 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R Z5047 u76 76),Z688,Z688⟩,⟨Z1817,(R Z6006 u68 68),Z1817,Z1817⟩,⟨(R u49 Z2597 49),(R Z6998 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R Z7798 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5353 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2137,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2137,Z2137⟩,⟨(R u113 Z2940 113),(R Z7219 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R Z1337 u92 92),(R Z5510 u26 26),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2273,(R Z6721 u68 68),Z2273,Z2273⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7598 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5772 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R (R (R Z6863 u40 40) u68 68) u104 104),Z2454,Z2454⟩,⟨(R u127 Z3299 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,(R (R Z5085 u22 22) u86 86),Z708,Z708⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6070,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R Z7028 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R (R Z7828 u40 40) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3765,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5371 u22 22) u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2153,Z6568,Z2153,Z2153⟩,⟨(R Z2988 u26 26),(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4401 u26 26),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,(R (R Z5567 u26 26) u106 106),Z1401,Z1401⟩,⟨Z2329,(R Z6744 u68 68),Z2329,Z2329⟩,⟨Z3184,(R (R Z7640 u92 92) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z573,(R (R Z4971 u26 26) u76 76),Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5812 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3370,(R (R Z7749 u40 40) u104 104),Z3370,Z3370⟩⟩,⟨⟨(R u15 Z726 15),Z5166,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R (R Z6143 u40 40) u104 104),Z1911,Z1911⟩,⟨Z2764,Z7077,Z2764,Z2764⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2223,Z6622,Z2223,Z2223⟩,⟨(R u63 Z3036 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4788 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,Z5639,Z1479,Z1479⟩,⟨Z2355,(R Z6783 u68 68),Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5019 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5858,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2543 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R Z7766 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1943,Z1943⟩,⟨(R u63 Z2811 63),(R (R Z7130 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2096,Z6415,Z2096,Z2096⟩,⟨(R (R Z2883 u24 24) u40 40),Z7162,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3868,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1277,(R (R Z5413 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2254,Z6660,Z2254,Z2254⟩,⟨Z3089,(R (R Z7468 u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z481,(R Z4910 u76 76),Z481,Z481⟩,⟨Z1527,Z5741,Z1527,Z1527⟩,⟨(R (R Z2397 u106 106) u126 126),(R Z6843 u68 68),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u63 Z3267 63),Z7692,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z692,(R (R Z5073 u22 22) u86 86),Z692,Z692⟩,⟨Z1822,(R (R Z6018 u68 68) u116 116),Z1822,Z1822⟩,⟨(R u113 (R u83 Z2635 83) 113),Z7007,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3496,(R (R Z7802 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R u83 Z951 83) 84),(R (R Z5359 u22 22) u86 86),(R u84 (R u83 Z951 83) 84),(R u84 (R u83 Z951 83) 84)⟩,⟨Z2141,Z6499,Z2141,Z2141⟩,⟨(R u113 Z2952 113),(R (R Z7228 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4253 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5532 u26 26),Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6727 u68 68),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3125 63),(R Z7609 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5785 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2478 u40 40),(R (R (R Z6867 u40 40) u68 68) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3319,Z7723,Z3319,Z3319⟩⟩,⟨⟨Z712,(R (R Z5108 u26 26) u106 106),Z712,Z712⟩,⟨Z1871,(R (R Z6076 u40 40) u104 104),Z1871,Z1871⟩,⟨(R u113 Z2731 113),(R Z7035 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R (R Z7832 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z150,Z3774,Z150,Z150⟩,⟨(R Z1075 u81 81),(R (R (R Z5375 u22 22) u86 86) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2157,(R (R Z6575 u40 40) u104 104),Z2157,Z2157⟩,⟨Z2995,(R (R Z7254 u82 82) u116 116),Z2995,Z2995⟩⟩,⟨⟨Z354,(R Z4740 u76 76),Z354,Z354⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5572 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2342,(R (R Z6749 u68 68) u82 82),Z2342,Z2342⟩,⟨Z3192,(R Z7646 u92 92),Z3192,Z3192⟩⟩,⟨⟨Z580,(R (R Z4977 u26 26) u76 76),Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6891,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R (R Z7753 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),(R Z5174 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1919 u102 102),(R Z6182 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u22 22),(R (R (R Z7111 u40 40) u92 92) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2236,(R (R Z6635 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u127 Z3050 127),(R (R Z7284 u82 82) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R Z5708 u102 102),Z1490,Z1490⟩,⟨Z2359,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2359,Z2359⟩,⟨(R u63 Z3247 63),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5025 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1786,(R Z5954 u68 68),Z1786,Z1786⟩,⟨(R u49 Z2547 49),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,(R (R Z7776 u40 40) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5323 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,(R Z6220 u82 82),Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R Z7134 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30950 ok30950)
