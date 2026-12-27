import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s36379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293529) (lf 9002893904764476096550) (lf 57349)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 1062954526426628132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856913489) (lf 7748398199865981878284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 89620667334684) (lf 9003074055346641010738) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 9298059838636526469184) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672078421) (lf 122607492530226) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753864687800) (lf 945847191145693222) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 99516339626117) (lf 9664364560) (lf 120952453726268) (lf 99516339626117)) (node (lf 1531963) (lf 14362001492) (lf 1531963) (lf 1531963)) (node (lf 139103053652125) (lf 1004418178778546244) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 120956212019292) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 8855274910680699322396) (lf 188431) (lf 188431)) (node (lf 918844288368394372) (lf 122606956216362) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15503777959) (lf 115455701016658) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 7748524313849688014884) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1204359) (lf 3228003) (lf 7231925411090868355114) (lf 1204359)) (node (lf 15906201741) (lf 7084387493895012302902) (lf 15906201741) (lf 15906201741)) (node (lf 1695823) (lf 891817740720455718) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 9002839847275296391180) (lf 16577896691) (lf 16577896691))) (node (node (lf 112710479093899) (lf 1135009371618508858) (lf 882806689014251576) (lf 112710479093899)) (node (lf 101716973740181) (lf 131954281152576) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164759) (lf 1004411580903374904) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727732084829) (lf 945853788215459890) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429905047) (lf 12080021528) (lf 7969903274725300846660) (lf 14429905047)) (node (lf 68723839311931) (lf 107764958093380) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 108858027147334) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 8707610890496253411364) (lf 3252619) (lf 3252619))) (node (node (lf 1564815) (lf 117658213859356) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 122609640570962) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 1098997064119607384) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 972867686445547556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 1062942977796046890) (lf 10000375941)) (node (lf 11745419407) (lf 1135019268498227254) (lf 11745419407) (lf 11745419407)) (node (lf 62127843385361) (lf 1062940778773078054) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549875) (lf 891789699013197836) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 131955086458947) (lf 101162049732664) (lf 9731956875)) (node (lf 30239992635415) (lf 119860189937736) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1099000916973879352) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180253) (lf 107762072191036) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 109956800512024) (lf 108858631127110) (lf 12550643867)) (node (lf 1564859) (lf 1004403881369075724) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 122609103142986) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 9002812838871671652388) (lf 3408153) (lf 3408153))) (node (node (lf 352291) (lf 918839888777314350) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 1004393987374891044) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177963) (lf 828743704692326412) (lf 16175177963) (lf 16175177963)) (node (lf 3293511) (lf 8707628905994274553894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490069639) (lf 3359103) (lf 7969822200036403380274) (lf 13490069639)) (node (lf 32439150206995) (lf 109963645616186) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 1004423674591936554) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 828752501322219556) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 16107462768) (lf 9003074058645175894072) (lf 1319057)) (node (lf 1515577) (lf 14631403610) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 12818645052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 1098986071150985284) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 6715425576528734748700) (lf 129749620686928) (lf 121506572230797)) (node (lf 614467) (lf 990868890211549196) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 118753631862864) (lf 15906676933) (lf 15906676933)) (node (lf 3375401) (lf 972867685371576356) (lf 3375401) (lf 3375401))) (node (node (lf 56628540203047) (lf 9297978767246163886132) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 1004413778584485924) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 9002749775282748817420) (lf 7584211023) (lf 7584211023)) (node (lf 3260753) (lf 8707691956389057855526) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 8707773021182350671910) (lf 548869)) (node (lf 10994736881380117200906) (lf 981896881033134132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629963) (lf 1098968476817285156) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132323242064) (lf 7231925394598193938444) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 11678277678) (lf 101160438956088) (lf 11476885643)) (node (lf 33538930286643) (lf 13691781184) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1004423675128807474) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 1062940781457539110) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966046916740) (lf 138548129792016) (lf 990910671452045372) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 16107044948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 1004423676336767044) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 1099008061383540844) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 7600923335263932383260) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 101165002645560) (lf 1630279) (lf 1630279)) (node (lf 7584161865) (lf 1098993765584724050) (lf 7584161865) (lf 7584161865)) (node (lf 3359031) (lf 8707755005684329529380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3211625) (lf 7305739408983605051434) (lf 1335435)) (node (lf 15906152589) (lf 9297996782744185028662) (lf 15906152589) (lf 15906152589)) (node (lf 100949364644899552838074382) (lf 105014501179430) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 945832893065166860) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479126669) (lf 963875884313002048) (lf 8117459206319666413624) (lf 112710479126669)) (node (lf 134702322573461) (lf 963882483865796680) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 101161445752888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 1098976175546335282) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573028833030774806) (lf 112162400288792) (lf 1062957271447371844) (lf 10330573028833030774806)) (node (lf 35738221977629) (lf 105013293711372) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 972886383981690950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 7231889378995314442276) (lf 3178765) (lf 3178765))) (node (node (lf 2214830105) (lf 9298239962830412316700) (lf 2214830105) (lf 2214830105)) (node (lf 127008023044231) (lf 120956211945564) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 9003001990056021557284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3277173) (lf 7969876238833885413418) (lf 13221798021)) (node (lf 131403384971431) (lf 8855401025763917086774) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052884099088) (lf 1099000915765919782) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549813) (lf 76972793921548) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706443) (lf 119857706909780) (lf 8117513249515194957880) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 113263388557390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 108858027065404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664527069) (lf 115458653700156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627467) (lf 117661435084824) (lf 972886378143219782) (lf 12550627467)) (node (lf 35738222010401) (lf 1004410478438940684) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876069) (lf 972888576562495562) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 7453313358275015016484) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 918844286823890990) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 1004400584444756004) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057823949) (lf 945837295004172300) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162443) (lf 7453286337776762372134) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109960827551876) (lf 3506559) (lf 97861904072754) (lf 109960827551876)) (node (lf 92487031301390908245950482) (lf 1080976073238118458) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089990970954113218) (lf 1062972119015325738) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896665) (lf 90169886244900) (lf 16577896665) (lf 16577896665))) (node (node (lf 5570453523) (lf 9663873040) (lf 945863679390810172) (lf 5570453523)) (node (lf 4362543159) (lf 1135039061183922288) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 129749620613180) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 118757188632656) (lf 2105595) (lf 2105595))) (node (node (lf 121506572181645) (lf 918833290499489820) (lf 8707854113463434182744) (lf 121506572181645)) (node (lf 1663171) (lf 122604942589964) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 12818645072) (lf 15369543845) (lf 15369543845)) (node (lf 3244331) (lf 1098968476816998436) (lf 3244331) (lf 3244331))) (node (node (lf 819750800901554310) (lf 837768492375031860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 945860936114782244) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194347) (lf 7231871351402665394188) (lf 16175194347) (lf 16175194347)) (node (lf 3195219) (lf 91264834306086) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 286739) (lf 3244381) (lf 972868785957175334) (lf 286739)) (node (lf 15772115115) (lf 113261777895476) (lf 15772115115) (lf 15772115115)) (node (lf 121509793800333) (lf 1004400584578973734) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663541484) (lf 9002812825677532119052) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155085) (lf 864791194952532022) (lf 1062950674377441336) (lf 1155085)) (node (lf 64325524299827) (lf 963875879145603136) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215052822) (lf 1062972119552196658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 93468420964394) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 10469212184) (lf 120953259130940) (lf 3691192343)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 1062957277017636932) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 7231871364596804927524) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 9298023790048298139676) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 122608701046852) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 1004423677678944344) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 945846087204864036) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3195245) (lf 8117396148228301717546) (lf 1089541)) (node (lf 61026049810471) (lf 105565330604086) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 1004418176765280294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 1062926485121630220) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758472325) (lf 13087801408) (lf 7748542339243313807416) (lf 13758472325)) (node (lf 134702322458773) (lf 8043708267617806041160) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603593) (lf 1004421476508172344) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658419804) (lf 909828289731313720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 864793387331960856) (lf 972885278631592004) (lf 1269787)) (node (lf 11658630518499585720348) (lf 738667311078342668) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876163) (lf 1004423676470984774) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 7969759141945038684196) (lf 3326221) (lf 3326221))) (node (node (lf 4362346521) (lf 6863008546213539004462) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 14966489192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 129757338239080) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 6567806593440074252326) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3449251) (lf 8707773023381373927466) (lf 1237127)) (node (lf 1974447) (lf 7379562422871689527354) (lf 1974447) (lf 1974447)) (node (lf 63227757764691) (lf 882798991828877354) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 9002956940865608237068) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 1597524) (lf 972878681561825336) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 119860458373204) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 12818448444) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910172) (lf 129752305074236) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1286173) (lf 688152) (lf 8117540281008563880010) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 1004413776973873164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 111057654505546) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 8117396144929766834212) (lf 3490079) (lf 3490079))) (node (node (lf 6778429477) (lf 11677630510) (lf 6778429477) (lf 6778429477)) (node (lf 14564270279) (lf 882810541331480612) (lf 14564270279) (lf 14564270279)) (node (lf 139104127590605) (lf 6789140486433576091660) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293515) (lf 7231952430489609371686) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 10939924496) (lf 882803388868755506) (lf 1138699)) (node (lf 133602945179827) (lf 1135009369000935482) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 1004403883919212594) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248985273) (lf 90169886441508) (lf 17248985273) (lf 17248985273))) (node (node (lf 14161191059) (lf 6863008529720864587792) (lf 1098986069003108412) (lf 14161191059)) (node (lf 35737953542169) (lf 117661569302606) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718556701) (lf 891820484734795844) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 972892978165776466) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084556) (lf 6863008536317934354460) (lf 1098999263142936668) (lf 990879889489084556)) (node (lf 11953868501719538221060) (lf 1098955282677751820) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986815079) (lf 129757338239056) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 7748515306650433257508) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 918839889179967540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 972867685841567780) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943823) (lf 8117315066942334484492) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 1062940778772791334) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 9003001991155533185062) (lf 1204357)) (node (lf 1400973) (lf 117659824472116) (lf 1400973) (lf 1400973)) (node (lf 990904631520952460) (lf 122606687060006) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 828739302619283468) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094170578948) (lf 864793393975787578) (lf 882806687403638840) (lf 1206980094170578948)) (node (lf 64325255864357) (lf 117660629778496) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 882810542673657912) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 97866467475506) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 819754091852234776) (lf 891820483728162884) (lf 12282159251)) (node (lf 1126004372998013082) (lf 138554572243056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827031) (lf 1098986069003329604) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 7748380198661611896868) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 1135019266753396764) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 122609103700042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1062968272133914712) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 1062939679261327396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3342701) (lf 909820588183748650) (lf 1155205)) (node (lf 11142328850567594819598) (lf 900819986669961270) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 105014501376038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798484) (lf 7969876222341210996748) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301739535) (lf 963880284506996808) (lf 8707773031077955321912) (lf 5301739535)) (node (lf 1098977826827436180) (lf 13422461000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549287205854937160) (lf 1062954527768805432) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 114852565098911132447113276) (lf 990893083024130104) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107127819) (lf 112163071459352) (lf 1062957271447568452) (lf 6107127819)) (node (lf 516155) (lf 765688908842614796) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1062972120894373958) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 801730897652367396) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 837765193840148526) (lf 12953329809) (lf 12953329809)) (node (lf 48933166964805) (lf 134153237594228) (lf 48933166964805) (lf 48933166964805)) (node (lf 1639378441600868458) (lf 1099008066416705644) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162439) (lf 7453250308979743342630) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 9003074050948594499626) (lf 13355835527)) (node (lf 1974417) (lf 105565599039546) (lf 1974417) (lf 1974417)) (node (lf 102158438020456222141603906) (lf 122606955659306) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023655) (lf 1098955282677825548) (lf 2023655) (lf 2023655))) (node (node (lf 1225023081257508878) (lf 1135024762163740707) (lf 8707854095871248138296) (lf 1225023081257508878)) (node (lf 9076653869361651925158) (lf 981902380201885782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 122609640030268) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 945863683820109892) (lf 1056887) (lf 1056887))) (node (node (lf 10478164998020239958042) (lf 16912449560) (lf 990910671452045392) (lf 10478164998020239958042)) (node (lf 17248559289) (lf 1004418175020449804) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 1098989367538212938) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 882795691481989156) (lf 3227941) (lf 3227941))) (node (node (lf 1026919682161262724) (lf 7084369478396991160372) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979639883) (lf 891802892548751396) (lf 58829979639883) (lf 58829979639883)) (node (lf 9298240007368016167116) (lf 7969732107153134878732) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3490127) (lf 7748461264554416341030) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033271307) (lf 1597464) (lf 9002893911361545863218) (lf 5033271307)) (node (lf 133603213631667) (lf 9298239979323086733370) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 1004410480989077554) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753999134904) (lf 828753600833847334) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14161240211) (lf 109960827043856) (lf 1062958370958917692) (lf 14161240211)) (node (lf 12416639157) (lf 131955220676686) (lf 12416639157) (lf 12416639157)) (node (lf 1567320846287667228) (lf 1004413780731969604) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2056383) (lf 990910675210174552) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 7379535384781250838556) (lf 778273) (lf 778273)) (node (lf 125907840344261) (lf 122606553563172) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 972892974609006674) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 8707745998485074772004) (lf 3522863) (lf 3522863))) (node (node (lf 7046897701) (lf 9298023803242437673012) (lf 7046897701) (lf 7046897701)) (node (lf 8634058124478226456770) (lf 1004423674189283364) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 6567806579146423091212) (lf 16040714415) (lf 16040714415)) (node (lf 3178841) (lf 7969876236634862157862) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 891803991053746214) (lf 90117)) (node (lf 10994520702000933650442) (lf 9298059832039456702516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849541) (lf 1062939679261450276) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129722695761) (lf 9002776796880513089548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 981874339434151964) (lf 882806686598266936) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 927853686309896256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610181) (lf 1004418177570586674) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 972868788909965350) (lf 2056315) (lf 2056315))) (node (node (lf 810733704834072708) (lf 117657408552976) (lf 6979977276) (lf 810733704834072708)) (node (lf 33539064487979) (lf 1080981565829988436) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297944780) (lf 972885278027612228) (lf 138553297944780) (lf 138553297944780)) (node (lf 1958079) (lf 1062970468271489116) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 9297996768450533867548) (lf 778263) (lf 778263)) (node (lf 8412634141899923931268) (lf 105015307042866) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 122609640210514) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326259) (lf 7969885242734605287460) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335431) (lf 3309923) (lf 9002812842170206535722) (lf 1335431)) (node (lf 1351821) (lf 7896044233139708969014) (lf 1351821) (lf 1351821)) (node (lf 44535523139655) (lf 1004411579695415334) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 891789696731414540) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758472331) (lf 112163072270400) (lf 8707746009480191049784) (lf 13758472331)) (node (lf 134702591025331) (lf 138551351017536) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 909832140437930040) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558109) (lf 972875385979732018) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 963870385950048390) (lf 837769590141796376) (lf 972885277557784644) (lf 963870385950048390)) (node (lf 33539064504349) (lf 118760074371160) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 122608834707526) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 9002758795676143108132) (lf 3285391) (lf 3285391))) (node (node (lf 1826959) (lf 119857237147676) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 118760074805336) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 120953259155548) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 8707836070477622345764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 1098971775351881770) (lf 13221601413)) (node (lf 16040452263) (lf 113261912113206) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884099144) (lf 1062972118746890278) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16443662517) (lf 909804095912099852) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956871) (lf 13825761358) (lf 1062950674377605176) (lf 9731956871)) (node (lf 65424633258023) (lf 8855419050058031251528) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 107764957872188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719085) (lf 108861583835196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 13422362648) (lf 1062958370958999622) (lf 14698127515)) (node (lf 1564855) (lf 122604942229516) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 945866978798223434) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 828752495416639524) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 864786791604420654) (lf 417827) (lf 417827)) (node (lf 48933703852101) (lf 860280998322323492) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 81373256187916) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342663) (lf 9002776811174164250662) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490069637) (lf 3383707) (lf 828760194950823986) (lf 13490069637)) (node (lf 63225878454323) (lf 9298059835337991585850) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361377491) (lf 105014769811498) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 90169886081060) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 16107724912) (lf 891820483057057852) (lf 1204243)) (node (lf 35737953558581) (lf 1080983771027472474) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 6980100156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 108861583917126) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 6862999529118679597084) (lf 134148204068944) (lf 88521223348365)) (node (lf 680003) (lf 1004423672578670604) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 122610042732624) (lf 15906676901) (lf 15906676901)) (node (lf 3424553) (lf 990882084149493796) (lf 3424553) (lf 3424553))) (node (node (lf 56628003266567) (lf 7084387492795500675124) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328519691862294538) (lf 105014366961700) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 6272640659568023879692) (lf 7584210991) (lf 7584210991)) (node (lf 3293521) (lf 882796790993616934) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 90119) (lf 3490139) (lf 972868784883367974) (lf 90119)) (node (lf 12550791339) (lf 13691682868) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849485) (lf 1099000915631702052) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323209296) (lf 7748434228663000907788) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624369291) (lf 12080021539) (lf 972878680487854136) (lf 13624369291)) (node (lf 31339638579237) (lf 1080976073640771648) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254355) (lf 97863514972210) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599027) (lf 1098969578476568614) (lf 16980599027) (lf 16980599027))) (node (node (lf 810733704834072708) (lf 819740897712504856) (lf 118754235842620) (lf 810733704834072708)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763637916) (lf 107764958167108) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067521) (lf 6272640672762163413028) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 864776895999770652) (lf 1319063) (lf 1319063)) (node (lf 47834058006599) (lf 14966489148) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 1099000918718709842) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 909817290051633188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3228009) (lf 7453313361573549899818) (lf 1597579)) (node (lf 129753781928076) (lf 7379562420672666271798) (lf 129753781928076) (lf 129753781928076)) (node (lf 131405532717255) (lf 91265841102886) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 972854491232043020) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758505101) (lf 963877535526600768) (lf 891813888269008952) (lf 13758505101)) (node (lf 101716973625493) (lf 981896882375311432) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 122607895183416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 101165002358840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1261056277933662230) (lf 100061195714584) (lf 1098986069003206724) (lf 1261056277933662230)) (node (lf 68723839311925) (lf 81373256474636) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 972886377539240006) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 2214830097) (lf 6862999539014284247086) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 122610311659612) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9224444023324234301610) (lf 1098999263142862940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1062939679261524004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3309941) (lf 7453376411968333201450) (lf 1105927)) (node (lf 8781505959233624260750) (lf 119858981978166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271052884049936) (lf 860288695306485802) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16443547829) (lf 1098955282677628940) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222791) (lf 688163) (lf 945857083797553208) (lf 11745222791)) (node (lf 101717107957927) (lf 981897982155374670) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 122608834625596) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 118757188632636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 1671192) (lf 1098987168515031110) (lf 14698111115)) (node (lf 70922862567481) (lf 891789698409218060) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315726437) (lf 1004421477716131914) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 828752496758816804) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 109962840309806) (lf 1466531) (lf 1466531)) (node (lf 12101532535098593321030) (lf 860288694903832612) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16175177957) (lf 972858892768444428) (lf 16175177957) (lf 16175177957)) (node (lf 3195211) (lf 8117369124431514189862) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13422870660) (lf 3539327) (lf 972875381952970802) (lf 13422870660)) (node (lf 92487031319405306755432466) (lf 1135019268766662714) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 981902380672499858) (lf 1098971775352168490) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896633) (lf 945846091634065444) (lf 16577896633) (lf 16577896633))) (node (node (lf 10134659219) (lf 85771570872336) (lf 972885277557686332) (lf 10134659219)) (node (lf 35737953558553) (lf 963883575726997582) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 129757338239036) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 120956211920976) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 810733700471226396) (lf 1062968266563846232) (lf 720662262378037388)) (node (lf 1728707) (lf 1062926485121916940) (lf 1728707) (lf 1728707)) (node (lf 1099008066820014244) (lf 6980100176) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260715) (lf 7305793448880598712356) (lf 3260715) (lf 3260715))) (node (node (lf 1035927981531652258) (lf 102266661453876) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 945846088077295652) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194343) (lf 7305658327697637818380) (lf 16175194343) (lf 16175194343)) (node (lf 3227987) (lf 972868784883204134) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 8707836071577133973542) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 9298086853637220974644) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 860288695038050342) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 7231952416195958210572) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 981884785264377910) (lf 1098979471933276216) (lf 9887580933094851559428)) (node (lf 64324987412517) (lf 12885590080) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 1098983324385181746) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 909820593149919274) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 1134992876326060056) (lf 1062970465587003452) (lf 5838675991)) (node (lf 855786745484361882) (lf 138552827412566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 778327) (lf 1062957271447494724) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7305658340891777351716) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 109961632350236) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 108861584040006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960491) (lf 118760074444888) (lf 7449960491) (lf 7449960491)) (node (lf 3359035) (lf 972867685371740196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 828755796904312874) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 8855301946572114755638) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999912930287337614) (lf 1004421475300212774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 1098955282677465100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758603405) (lf 1080969474624847936) (lf 7969903268128231079992) (lf 13758603405)) (node (lf 828761849185206420) (lf 113263120072776) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603545) (lf 105015709335608) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419772) (lf 101165002522680) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 12482723864) (lf 8707836088069808390212) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 1004392886252634124) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876131) (lf 108858631249990) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 8117333094534983532580) (lf 3375377) (lf 3375377))) (node (node (lf 4362346513) (lf 7379517380278345973806) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 129755191083116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 134148204068959) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 6789167522324991524902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3187075) (lf 9002920928561263624234) (lf 1368199)) (node (lf 12953444497) (lf 918839889582620730) (lf 12953444497) (lf 12953444497)) (node (lf 63228026216531) (lf 1004410480452206634) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 972854492306014220) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 138546787287075) (lf 8707836081472738623544) (lf 1187857)) (node (lf 135802102669479) (lf 1671252) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 6375997500) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054703836) (lf 134150351650876) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569869) (lf 14362001432) (lf 972888577166475338) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 76972189941772) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 122609103339594) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 828752498369429540) (lf 3522847) (lf 3522847))) (node (node (lf 10773348927598900822020) (lf 119858445107246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564270277) (lf 882795693293994020) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 738667308729532428) (lf 16980484325) (lf 16980484325)) (node (lf 3342667) (lf 7305739406784581795878) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1006739467) (lf 1134996725959720976) (lf 7748515314347014651954) (lf 1006739467)) (node (lf 102816485367955) (lf 117660227125306) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076883) (lf 122607492366386) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443449529) (lf 1062939681945911332) (lf 16443449529) (lf 16443449529))) (node (node (lf 12013723795) (lf 100065222246416) (lf 108857020432444) (lf 12013723795)) (node (lf 3825639449) (lf 8855401038958056620110) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846287716436) (lf 1004411581708681284) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2056439) (lf 990907376675291218) (lf 2056439) (lf 2056439))) (node (node (lf 990878240020267148) (lf 7084369465202851627036) (lf 1099008059235991656) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 1099000914021089292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047274567) (lf 134148203995216) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 7969876235535350530084) (lf 3440943) (lf 3440943))) (node (node (lf 3825524773) (lf 864790090139303988) (lf 3825524773) (lf 3825524773)) (node (lf 129207314800843) (lf 1004421475165995044) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 747674510937079820) (lf 16040943791) (lf 16040943791)) (node (lf 3359063) (lf 1098969576328626214) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1062940778773151782) (lf 1335429)) (node (lf 1941675) (lf 119858847760436) (lf 1941675) (lf 1941675)) (node (lf 1062962225558880396) (lf 882810541465698342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986896947) (lf 7969822179145682452492) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206980094371930116) (lf 112162669617210) (lf 7748515317645549535288) (lf 1206980094371930116)) (node (lf 64325524299813) (lf 8855401031261475225664) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441649815) (lf 882806688410271800) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 882803393432158258) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 864790088797028376) (lf 7969885260326791331908) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 12819005535) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1099000917779185732) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 113260167282716) (lf 1237135) (lf 1237135)) (node (lf 118211393167559) (lf 9932890192) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1062968266563772504) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 1098968476817162276) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1220741) (lf 3285391) (lf 972870983906459690) (lf 1220741)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 91266445205542) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724936101522781798452) (lf 882782499758440460) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301723147) (lf 13423108168) (lf 945857082321141816) (lf 5301723147)) (node (lf 1098979476296204436) (lf 1135017065582329928) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384969) (lf 1062950674377728056) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792886373586534460) (lf 101165002719288) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 12885426200) (lf 1098986069003403332) (lf 6107389979)) (node (lf 516151) (lf 1004396184787566604) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1098987168514957382) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 7231925407792333471780) (lf 3490065) (lf 3490065))) (node (node (lf 105563922071696) (lf 102266258800686) (lf 105563922071696) (lf 105563922071696)) (node (lf 57729259987013) (lf 134150351650911) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639378441399517284) (lf 738671712144752652) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211591) (lf 765703201487142950) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 828760191998033970) (lf 11208417415)) (node (lf 131954281660560) (lf 8855301948771138011194) (lf 131954281660560) (lf 131954281660560)) (node (lf 102157552558725185994768402) (lf 1004418177033715754) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023639) (lf 9003074034455920082956) (lf 2023639) (lf 2023639))) (node (node (lf 1187983) (lf 14631067738) (lf 9003002001051137835064) (lf 1187983)) (node (lf 9076653869361651925142) (lf 14362968150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855771) (lf 118760074313788) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 972885281584382020) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 7084333436405832597532) (lf 118754235842640) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 972882532268441612) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564517) (lf 1099000918181838922) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 891802890870947876) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 918834391621746740) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 1004411579561197604) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 8117306059743079727116) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 7969822193439333613606) (lf 3178833) (lf 3178833)))) (node (node (node (lf 5033517067) (lf 819744752848519196) (lf 9002902918560800620594) (lf 5033517067)) (node (lf 133603213598867) (lf 918844288031850560) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 1004411580500721714) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153056760913395896) (lf 91269397708838) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14161436819) (lf 112159850397712) (lf 972888576092618812) (lf 14161436819)) (node (lf 12953526455) (lf 138552290541646) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766861) (lf 107758515519556) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023663) (lf 118757188763736) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 918836589034422300) (lf 221207) (lf 221207)) (node (lf 112713432342661) (lf 105014501736486) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 1004421478253002834) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 9002893903664964468772) (lf 3162419) (lf 3162419))) (node (node (lf 162731479318564) (lf 900818887158333492) (lf 162731479318564) (lf 162731479318564)) (node (lf 8043708269824413548682) (lf 105014367158308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 6789167508031340363788) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211609) (lf 8117450189224807006246) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 891803992664358950) (lf 155653)) (node (lf 10994736881380318601250) (lf 112162266316852) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130305886871749) (lf 1062972118612672548) (lf 130305886871749) (lf 130305886871749)) (node (lf 70926084186193) (lf 6789203536828359393292) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11476787339) (lf 10940022812) (lf 891813885987225656) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 112163071623232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 972882534818578482) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 990883187419480102) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771907383428) (lf 119856431841296) (lf 129749620490300) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 14630469716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510666272924) (lf 1004421477313478724) (lf 121510666272924) (lf 121510666272924)) (node (lf 9445859000902036996286) (lf 1098999265290518620) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 7379562406379015110684) (lf 778255) (lf 778255)) (node (lf 1026930679425286276) (lf 122607493087282) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161895) (lf 1062964968028889170) (lf 7584161895) (lf 7584161895)) (node (lf 3375413) (lf 8117459195324550135844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3342691) (lf 828755793951522858) (lf 1597575)) (node (lf 1941669) (lf 102266795671606) (lf 1941669) (lf 1941669)) (node (lf 100949364644900102929465358) (lf 909832139229970470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 909804095509331980) (lf 16443662547) (lf 16443662547))) (node (node (lf 112709673787525) (lf 927847087293972544) (lf 891813886658396216) (lf 112709673787525)) (node (lf 99517816152213) (lf 9298239982621621616704) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1004413779926663224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558077) (lf 97866467835954) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1261038684137005078) (lf 864791188308672536) (lf 990899676335702084) (lf 1261038684137005078)) (node (lf 68723570860085) (lf 14966128703) (lf 68723570860085) (lf 68723570860085)) (node (lf 942187) (lf 945864779774967878) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 6789167521225479897124) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 131951865233436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 118757188690008) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 122610311299164) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 990882084955062308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074183301) (lf 3178869) (lf 882798990822244394) (lf 11074183301)) (node (lf 16040452239) (lf 12214501430) (lf 16040452239) (lf 16040452239)) (node (lf 1513254010252492816) (lf 1098983323579875366) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 139104664576181) (lf 909804097522712588) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892722831) (lf 13826023502) (lf 1098979471933440056) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 131954818023496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 107758515421244) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719069) (lf 111060607123516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 1135017065582231576) (lf 1098987168514834502) (lf 12550627475)) (node (lf 1564847) (lf 882810539720867852) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 7231952429390097743908) (lf 3490073) (lf 3490073))) (node (node (lf 1351843) (lf 105564793733166) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1004396186398179364) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484331) (lf 882786900220870668) (lf 16980484331) (lf 16980484331)) (node (lf 3408201) (lf 6789203551122010554406) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9664774276) (lf 3441023) (lf 9002839868166017318962) (lf 9664774276)) (node (lf 92484965266054652776169490) (lf 112162668970042) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410953375891) (lf 93465468461098) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 882795696850763812) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 16912769148) (lf 909834881834975292) (lf 3422740499)) (node (lf 3825655861) (lf 16107798640) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 14966128700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909407) (lf 108861584113734) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 7084360458003596869660) (lf 1099008059235991632) (lf 121506840682645)) (node (lf 1614019) (lf 105012756545548) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 120952655151184) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 90166933291044) (lf 3506473) (lf 3506473))) (node (node (lf 127005875364007) (lf 7379535397975390371892) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 90166329475108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 6789149493632830849036) (lf 7449960495) (lf 7449960495)) (node (lf 3342673) (lf 891803990382575654) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155655) (lf 3539291) (lf 91266445082662) (lf 155655)) (node (lf 15772016811) (lf 1080976072835465268) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 860280998456541222) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194349) (lf 801717706465624076) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 12080930868) (lf 990893079265771576) (lf 13624500363)) (node (lf 64325255864371) (lf 1135019269169315904) (lf 64325255864371) (lf 64325255864371)) (node (lf 103366625961301253300994070) (lf 122607492726834) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599019) (lf 801734202092830762) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966516703364) (lf 837755296490422296) (lf 1062968266563715132) (lf 98966516703364)) (node (lf 138001260109995) (lf 1135039055815114836) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297830044) (lf 107759119622212) (lf 138553297830044) (lf 138553297830044)) (node (lf 8657969217) (lf 6789149506826970382372) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 105563585773596) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 107764958527556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 990910678095855704) (lf 1925227) (lf 1925227)) (node (lf 3473719) (lf 7969903257133114802212) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1335443) (lf 3309929) (lf 828755795293700138) (lf 1335443)) (node (lf 1433647) (lf 918839889314185270) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 122606687223846) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 990868890009960460) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 981890282822516800) (lf 8707755016679445807160) (lf 10537246853)) (node (lf 134702591025317) (lf 13691846728) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 945860937456959544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 882806691967041592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330573028833030774806) (lf 12214255640) (lf 9002956971651933814852) (lf 10330573028833030774806)) (node (lf 68723839311901) (lf 122605479755788) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 1004421477447696454) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 765702101975515172) (lf 3244301) (lf 3244301))) (node (node (lf 4362346525) (lf 918833291707449390) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 12819005544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1099000919389798492) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 1098968476817358884) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 909820588586516522) (lf 4765048839)) (node (lf 1581231) (lf 131953610063926) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 122606955495466) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 7969939272735994298380) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892706439) (lf 1335380) (lf 8707809059874974351416) (lf 13892706439)) (node (lf 101717107957911) (lf 13826097230) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 111057050353724) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975724) (lf 120956211920956) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 131955086458904) (lf 972888576092667978) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 1004411577950584844) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 990902975072010314) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7748461263454904713252) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 13691633710) (lf 1351717) (lf 1351717)) (node (lf 119310502125765) (lf 1004403882979688484) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980517101) (lf 1098959682335047692) (lf 16980517101) (lf 16980517101)) (node (lf 3244363) (lf 9002812839971183280166) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13422952582) (lf 734172510832263184) (lf 97863514685490) (lf 13422952582)) (node (lf 102816619602099) (lf 113262180548666) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 1099000916034355242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577667257) (lf 972867689398337572) (lf 16577667257) (lf 16577667257))) (node (node (lf 10403094675) (lf 95667175669776) (lf 107759119401020) (lf 10403094675)) (node (lf 3825655833) (lf 13825114190) (lf 3825655833) (lf 3825655833)) (node (lf 51133398294557) (lf 134148203995196) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 9932963920) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 98966515908636) (lf 1098997064119681112) (lf 8117288054694580748428)) (node (lf 1613893) (lf 1062972117002059788) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 14966128720) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 7453367401470543560740) (lf 3309867) (lf 3309867))) (node (node (lf 1035923583015338118) (lf 9297996781644673400884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 1004418176631062564) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194319) (lf 7453232280287582666764) (lf 16175194319) (lf 16175194319)) (node (lf 3277139) (lf 990883183661121574) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 990883184466690086) (lf 1106053)) (node (lf 8633913991695749628042) (lf 12080283700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306960629901) (lf 1004403883113906214) (lf 130306960629901) (lf 130306960629901)) (node (lf 8255348851) (lf 7305739392490930634764) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206973497100812292) (lf 12215148598) (lf 7305793459875714990136) (lf 1206973497100812292)) (node (lf 33538930286629) (lf 1080969471202066496) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415315) (lf 1099000916571226162) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 1098971777499824170) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 837765192095219736) (lf 129749620686908) (lf 5838659603)) (node (lf 1126004372998078634) (lf 131956025983066) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778319) (lf 1062972120760156228) (lf 778319) (lf 778319)) (node (lf 2105585) (lf 7453232293481722200100) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 9298059818845317169180) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 122608835264582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266859) (lf 118754235899992) (lf 8255266859) (lf 8255266859)) (node (lf 3391803) (lf 990882084149657636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3260781) (lf 8707691958588081111082) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 9298023804341949300790) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998050958) (lf 990896932522786854) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 882782498147827724) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 1135012670153392192) (lf 8117477220718175928376) (lf 7526974222789667537028)) (node (lf 1098979476296319140) (lf 8855365006862502707272) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106505241) (lf 101162049855544) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658288700) (lf 945857086750343224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 1135009369000722456) (lf 990899677141106756) (lf 6107144219)) (node (lf 1564735) (lf 860278797688422412) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 122608834904134) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 9002776810074652622884) (lf 3408145) (lf 3408145))) (node (node (lf 10805813393) (lf 100067235512366) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 129752305074271) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 134155384815720) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 765703200144965670) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1630343) (lf 3219847) (lf 93465468338218) (lf 1630343)) (node (lf 1581201) (lf 864793388674187322) (lf 1581201) (lf 1581201)) (node (lf 50033618214931) (lf 1004413778987139114) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 9002983962463372509196) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784716) (lf 14362632278) (lf 9002983986652628320312) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 131955086458964) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 14965932092) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609204256988) (lf 891820488291565636) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10478020867438799962124) (lf 14630469656) (lf 9002983996548232970314) (lf 10478020867438799962124)) (node (lf 11806492703664705568800) (lf 122604942393356) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 1062960569982378058) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 8707691955289546227748) (lf 3178789) (lf 3178789))) (node (node (lf 12148056197) (lf 138550143057966) (lf 12148056197) (lf 12148056197)) (node (lf 118760746303684) (lf 1004410480049553444) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941)) (node (lf 3359055) (lf 7453313359374526644262) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1812045835) (lf 100066497314840) (lf 882803390479368242) (lf 1812045835)) (node (lf 133603213615283) (lf 131953878499386) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369477) (lf 882810542271004722) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248755897) (lf 1098968478964940836) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161207443) (lf 102264245534736) (lf 972886377069330492) (lf 14161207443)) (node (lf 4362543129) (lf 119860592590926) (lf 4362543129) (lf 4362543129)) (node (lf 1567303803656110108) (lf 909834889686761540) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2056431) (lf 115458653880402) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489035404) (lf 819740899725983772) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115941660810297348) (lf 105014367518756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 134155384815696) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 8117450188125295378468) (lf 3457327) (lf 3457327))) (node (node (lf 7046750245) (lf 7896071253637961613364) (lf 7046750245) (lf 7046750245)) (node (lf 120410416439435) (lf 990896932388569124) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 8707610877302113878028) (lf 16040911055) (lf 16040911055)) (node (lf 3408215) (lf 7305793449980110340134) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 9003074048749571244070) (lf 1597573)) (node (lf 11476967565) (lf 131953475846196) (lf 11476967565) (lf 11476967565)) (node (lf 1062970472097464460) (lf 882796792805621798) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255332403) (lf 828739304229896204) (lf 8255332403) (lf 8255332403))) (node (node (lf 112709673787531) (lf 981886984287633466) (lf 7969876246530466807864) (lf 112709673787531)) (node (lf 11363716799950966136882) (lf 119859653066816) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164807) (lf 1004410481391730744) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 891810592686915634) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 900818886352863256) (lf 891820485338775620) (lf 12282159239)) (node (lf 35738222026805) (lf 105015709261880) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 909835982755938374) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 8117315080136474017828) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 10469670940) (lf 1564823) (lf 1564823)) (node (lf 127007486189767) (lf 14966489168) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 1062972122102333528) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 8117513238520078680100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3408241) (lf 990885382684377130) (lf 1351813)) (node (lf 11745452175) (lf 981896881167351862) (lf 11745452175) (lf 11745452175)) (node (lf 44535523123217) (lf 122606687420454) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724904574675183108148) (lf 8707745985290935238668) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5301723143) (lf 13690896419) (lf 972878680488017976) (lf 5301723143)) (node (lf 1499191) (lf 117661166649416) (lf 1499191) (lf 1499191)) (node (lf 14564376776) (lf 1062972119954849848) (lf 14564376776) (lf 14564376776)) (node (lf 139105067245805) (lf 1062950677062189112) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 1135012667535654936) (lf 9003074065242245660740) (lf 10537361555)) (node (lf 516143) (lf 1004400582834143244) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 801730898994544676) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 8855274920576303972398) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 134155385077876) (lf 48933703852103) (lf 48933703852103)) (node (lf 1639378441600868452) (lf 747678911399510028) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227975) (lf 7748398214159633039398) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 7231952437086679138354) (lf 13355901063)) (node (lf 1466419) (lf 9298023806540972556346) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 972882534281707562) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023607) (lf 747687708029403172) (lf 2023607) (lf 2023607))) (node (node (lf 10805715085) (lf 14631329882) (lf 1062950674377801784) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 1080981572004216918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 118753631862844) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056863) (lf 990899680093896772) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 783712102706954268) (lf 1062968266563715152) (lf 86322065875085)) (node (lf 565315) (lf 972854491702034444) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 115455096930384) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 909817289648865316) (lf 3309861) (lf 3309861))) (node (node (lf 3691372583) (lf 819754093865517108) (lf 3691372583) (lf 3691372583)) (node (lf 12175328519692063694914) (lf 909832139095752740) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 738667311682322444) (lf 7584211051) (lf 7584211051)) (node (lf 3211601) (lf 8117396146029278461990) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597722763) (lf 837759151358033948) (lf 1098976173398556722) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 900825484228100160) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158341) (lf 1004413779524010034) (lf 64327135158341) (lf 64327135158341)) (node (lf 135256306548920) (lf 882796796362391590) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7748434236364146507923) (lf 13691387920) (lf 111057654333500) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 9298239990318203011150) (lf 12953526453) (lf 12953526453)) (node (lf 121510733389981) (lf 122608700489796) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 1062968269248233560) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 837755298235498524) (lf 221199) (lf 221199)) (node (lf 125907840311429) (lf 122606687780902) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 990907373118521426) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 7453376408669798318116) (lf 3227955) (lf 3227955))) (node (node (lf 162734700691494) (lf 7896107282434980642868) (lf 162734700691494) (lf 162734700691494)) (node (lf 8634004080183119200394) (lf 90166933577764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7231889365801174908940) (lf 1974385) (lf 1974385)) (node (lf 3227993) (lf 882796793409601574) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 909818391173873702) (lf 286725)) (node (lf 10994736874783047434250) (lf 963882482523619380) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 112713566560397) (lf 1098983323445657636) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323242088) (lf 801717703512834060) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 1134996726765027356) (lf 909828284765143096) (lf 13624270987)) (node (lf 1482805) (lf 963882483328925760) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 972875382422962226) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 91269398069286) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966516703378) (lf 131951059927056) (lf 115455700910140) (lf 98966516703378)) (node (lf 94905178124558541550665754) (lf 1135026961187029076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 990899676537126980) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 134150351650920) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 918839887569354780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026932878448541828) (lf 105015709696056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274569) (lf 1062972121699680338) (lf 7047274569) (lf 7047274569)) (node (lf 3424565) (lf 891802893152731172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3178857) (lf 7231952432688632627242) (lf 1204363)) (node (lf 1941645) (lf 8855274924974350483510) (lf 1941645) (lf 1941645)) (node (lf 100949364644900102929432590) (lf 1004413778718703654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 76971183144972) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537279629) (lf 105564055699520) (lf 7969885253729721565240) (lf 10537279629)) (node (lf 134702322573477) (lf 112163608494152) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 105015709139000) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889361469) (lf 1062947378527305778) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1261056276323049494) (lf 900819985864507416) (lf 107759119499332) (lf 1261056276323049494)) (node (lf 68723570860061) (lf 12818645087) (lf 68723570860061) (lf 68723570860061)) (node (lf 942147) (lf 1004418178912763974) (lf 942147) (lf 942147)) (node (lf 3326211) (lf 765702100633337892) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 138548935098396) (lf 1318945) (lf 1318945)) (node (lf 118211393151111) (lf 122610043224152) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 1062970465587028060) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 8707854084876131860516) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3228021) (lf 7748515309948968140842) (lf 13221666949)) (node (lf 96218744414351) (lf 117659958689846) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540187664) (lf 1098969576328912934) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549861) (lf 972854491232206860) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 1080977167783411747) (lf 7969939296925250109496) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 138551887888456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 122608700391484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 9932767292) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111123) (lf 13690896408) (lf 8117540278809540624454) (lf 14698111123)) (node (lf 1581121) (lf 882782499154460684) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 972888583004946506) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 7305739405685070168100) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 8855301942174068244526) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 860285396368900132) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726093) (lf 81373256351756) (lf 15906726093) (lf 15906726093)) (node (lf 3539273) (lf 7231925408891845099558) (lf 3539273) (lf 3539273)))) (node (node (node (lf 109960827551876) (lf 3473791) (lf 882803388063383602) (lf 109960827551876)) (node (lf 92487031319406406334308386) (lf 13691732026) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605092909203) (lf 122606955855914) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 891802896105521188) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 702640708586242064) (lf 107757508788284) (lf 3422773267)) (node (lf 31339772813337) (lf 16913105020) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956382669815962) (lf 129755190755388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 1098987170662613062) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 7379508363183486566428) (lf 990910672257384536) (lf 121506840682637)) (node (lf 1630403) (lf 76972794044428) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 122610311200848) (lf 16443547813) (lf 16443547813)) (node (lf 3162411) (lf 1062939679261163556) (lf 3162411) (lf 3162411))) (node (node (lf 127005338427527) (lf 918836590645035060) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 122606553006116) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 747674507984289804) (lf 7449731119) (lf 7449731119)) (node (lf 3162451) (lf 909818389160493094) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3178845) (lf 8117540261217354580006) (lf 155659)) (node (lf 12550758539) (lf 1135019268364009524) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 860285396503117862) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952557) (lf 8707664920497642422284) (lf 17248952557) (lf 17248952557))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 101162049568824) (lf 7453250302387237781643)) (node (lf 33538661834789) (lf 113262583201856) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 1062947375842844722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 828755799857102890) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 864776894657298456) (lf 1098997064119550012) (lf 1237015)) (node (lf 138001260109979) (lf 119861129461846) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 122608700686404) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 747687702123823140) (lf 2105597) (lf 2105597))) (node (node (lf 1564833) (lf 8855301932278463594524) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 107762072412228) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 990910671653404760) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 8117477209723059650596) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7969822195638356869162) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 864791189650931766) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 945860936248999974) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 76972793757708) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479093893) (lf 12886237248) (lf 909828285167910968) (lf 112710479093893)) (node (lf 134702591025301) (lf 1080976074177642568) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 972882535221231672) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 891813891221798968) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1261056277933719577) (lf 1135007169977434136) (lf 8117540277710028996676) (lf 1261056277933719577)) (node (lf 68723570810909) (lf 860277698176778252) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 990900776048754758) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 7748398213060121411620) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 98967723868206) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 9932963935) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727060930667) (lf 129749620686943) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 9003074047650059616292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1171591) (lf 3252619) (lf 909820590197129258) (lf 1171591)) (node (lf 1433745) (lf 138550679928886) (lf 1433745) (lf 1433745)) (node (lf 50033618231379) (lf 882810541734133802) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980596) (lf 8707809035685718540300) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892968591) (lf 688195) (lf 8117540271112959230008) (lf 13892968591)) (node (lf 135802102669491) (lf 117661435084884) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 122609103093820) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975708) (lf 9932963900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 13825064984) (lf 990902974870585418) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 909804096918732812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 1004423676739420234) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7969822192339821985828) (lf 3522845) (lf 3522845))) (node (node (lf 3557072901) (lf 113261375242286) (lf 3557072901) (lf 3557072901)) (node (lf 13490512069) (lf 105014366797860) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 6125057699778824273932) (lf 16175177933) (lf 16175177933)) (node (lf 3260747) (lf 828753594928267302) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13422952580) (lf 864780748316999696) (lf 1098976173398392882) (lf 13422952580)) (node (lf 100617462112403) (lf 12482936890) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 860288695843356722) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248985305) (lf 990882087907852324) (lf 17248985305) (lf 17248985305))) (node (node (lf 12013707411) (lf 98965710602256) (lf 1062957271447273532) (lf 12013707411)) (node (lf 4362543157) (lf 1135020364117213262) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605853) (lf 134155384815676) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 134150351650896) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489084564) (lf 9297969746852769595420) (lf 1062970465587101788) (lf 990879889489084564)) (node (lf 11953940565910847266882) (lf 1098983321835044876) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449944167) (lf 129749620613200) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 882795692287361060) (lf 3326251) (lf 3326251))) (node (node (lf 1035927981061849222) (lf 7379562419573154644020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 972882533879054372) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194287) (lf 747674509326467084) (lf 16175194287) (lf 16175194287)) (node (lf 3293523) (lf 91266444918822) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 8707854085975643488294) (lf 1138821)) (node (lf 1400997) (lf 1135006070466052148) (lf 1400997) (lf 1400997)) (node (lf 1062970472097464516) (lf 105014501015590) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 7453313345080875483148) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930122) (lf 13087719478) (lf 7453367412465659838520) (lf 1206980094371930122)) (node (lf 64325524332597) (lf 1135012667535818816) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748119) (lf 122607895019576) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 828760197903614002) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 11677319192) (lf 134148204068924) (lf 5838921751)) (node (lf 1126004372998078618) (lf 138553095848026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827035) (lf 1098986074036666436) (lf 1827035) (lf 1827035)) (node (lf 2105537) (lf 747687703466000420) (lf 2105537) (lf 2105537))) (node (node (lf 1564827) (lf 13691486236) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 111060607295562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 122610042863704) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 90166933454884) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 882798990016872490) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 918844287360761910) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998018190) (lf 1004423674323501094) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329169461) (lf 7748515293456293724172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154255887) (lf 963880282359513160) (lf 909828286778523704) (lf 3154255887)) (node (lf 1098979476296319124) (lf 963880277192114248) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48933972287513) (lf 122607895380024) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672121417788) (lf 972878684514615352) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107127827) (lf 900825483422728216) (lf 9003002007648207601732) (lf 6107127827)) (node (lf 532543) (lf 1004393985764278284) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 6789203550022498926628) (lf 3440913) (lf 3440913))) (node (node (lf 12953329821) (lf 7084387489496965791790) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453701) (lf 129757338566764) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639371844329750628) (lf 1099008059235991647) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342661) (lf 7231889380094826070054) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 8117540263416377835562) (lf 11208351879)) (node (lf 1974465) (lf 7896071256936496496698) (lf 1974465) (lf 1974465)) (node (lf 63227757748243) (lf 93464864358442) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023667) (lf 1062926485121990668) (lf 2023667) (lf 2023667))) (node (node (lf 10035389081661512728588) (lf 14362894422) (lf 990893080071340088) (lf 10035389081661512728588)) (node (lf 7010591510958326464662) (lf 138552156323924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 115455096930364) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 107762072289348) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875817996) (lf 16107044888) (lf 1098993765584617552) (lf 10478164982626875817996)) (node (lf 12953526433) (lf 945832893937762316) (lf 12953526433) (lf 12953526433)) (node (lf 7315693605) (lf 1062972121162809418) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 9002839860469435924516) (lf 3195173) (lf 3195173))) (node (node (lf 15369412773) (lf 6863008549512073887796) (lf 15369412773) (lf 15369412773)) (node (lf 1663051) (lf 891817740586237988) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 738667310071709708) (lf 16980484301) (lf 16980484301)) (node (lf 3457359) (lf 828753596270444582) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 1335320) (lf 8707746006181656166450) (lf 2885787659)) (node (lf 102816619585683) (lf 138550948364346) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 882803389875388466) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753999134936) (lf 801732003069575206) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12013756563) (lf 105562780467216) (lf 108858631045180) (lf 12013756563)) (node (lf 106115288719541) (lf 8855419053356566134862) (lf 106115288719541) (lf 106115288719541)) (node (lf 1567320846287716380) (lf 909834883244310596) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2056415) (lf 1098993767732379730) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 7084387479601361141788) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 90169886367780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 972892981051457618) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 882795693897973796) (lf 3506479) (lf 3506479))) (node (node (lf 7046897703) (lf 105565196386356) (lf 7046897703) (lf 7046897703)) (node (lf 129206509461643) (lf 990882084351082532) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911023) (lf 9002758782482003574796) (lf 16040911023) (lf 16040911023)) (node (lf 3424599) (lf 882796791798988838) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 6789203553321033809962) (lf 1138823)) (node (lf 15906201765) (lf 138550545711156) (lf 15906201765) (lf 15906201765)) (node (lf 1062970472097415308) (lf 1004410480183771174) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7718199347) (lf 8707691942095406694412) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 12483584058) (lf 8117450199120411656248) (lf 10537246859)) (node (lf 101716973740197) (lf 8855419045659984740416) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 891813887665029176) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 97866467639346) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 112162266054680) (lf 9002902928456405270596) (lf 14429642887)) (node (lf 35738222026781) (lf 122608700391487) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1004413780866187334) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 747687705076613156) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 1134992876326518812) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 115458653806674) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 1098997069152944216) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 8117540260117842952228) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1613957) (lf 3457393) (lf 93465468174378) (lf 1613957)) (node (lf 16040452267) (lf 13691699254) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434513) (lf 1062954526560845862) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676543674628493180980) (lf 9002893890470824935436) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5301985295) (lf 1671331) (lf 990893079265935416) (lf 5301985295)) (node (lf 31339772796967) (lf 9298122893429356281928) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1098983324787834936) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1098979474081218616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 112163608395800) (lf 972886377069412422) (lf 10537361547)) (node (lf 1581247) (lf 860288693293219852) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 111057050402890) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 8117369123332002562084) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 9297996778346138517550) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 860278799299035172) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057873101) (lf 801722106928054284) (lf 132507057873101) (lf 132507057873101)) (node (lf 3260743) (lf 8117333095634495160358) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 828760193340211250) (lf 13356032135)) (node (lf 32439284441139) (lf 900822185693216826) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 972870984376451114) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 801730903557947428) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187981) (lf 1135026961187029027) (lf 1098979471933636664) (lf 1187981)) (node (lf 9076653868811560468630) (lf 1135024767532761174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 122610311200828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 107762072485956) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 95667980976156) (lf 120953259130960) (lf 121506572230805)) (node (lf 581699) (lf 1004421473555382284) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 122609640030288) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 90165322678308) (lf 3326245) (lf 3326245))) (node (node (lf 6912598055) (lf 100067638165556) (lf 6912598055) (lf 6912598055)) (node (lf 12175256455500754599946) (lf 909817291058266148) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211047) (lf 8707601870102859120652) (lf 7584211047) (lf 7584211047)) (node (lf 3244369) (lf 828753597881057318) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10403029131) (lf 864780749122306076) (lf 1098976173398753330) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 109964048269376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076869) (lf 97862910869554) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753998905528) (lf 91269397872678) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 99516339626131) (lf 113259361976336) (lf 118753162035260) (lf 99516339626131)) (node (lf 105565532897460) (lf 981902372551442516) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766813) (lf 945863680263340100) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 1098997066267263064) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 102265050841116) (lf 778267) (lf 778267)) (node (lf 1026932878649893058) (lf 105014770171946) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577781927) (lf 1004423677276291154) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 891802891542118436) (lf 3277107) (lf 3277107))) (node (node (lf 162734700691492) (lf 8043681235024925491252) (lf 162734700691492) (lf 162734700691492)) (node (lf 8634058123378647646346) (lf 122606553202724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946257) (lf 765688907835981836) (lf 62129856946257) (lf 62129856946257)) (node (lf 3277145) (lf 8707745999584586399782) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p36379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1a8efc36700b2033c1d951dd81060fea8ebc143027e0fea8eac519232200bc09e81a4a38b1e7c3b8c8630ee11d2e42d874aa3631a34345854683db071c0f6518b838e462a8d5c33f06b5467634784ff0da1435609a84c8a18f178c0ee8238886b146c0678434a14f020c1ff48338d1204ec18347ed8bd21c123e4c51706821a6c38241758c6203ec140417382e606240ba47678a52477c2dd472585ea0bb451647218aee01341cb4681811214ec29c8535042a0514017402b8056434233ec6810dd619f238ed1e90eb1149e3f988630e7d074e35485ba80571fb486a91ab03a642742b485611e9e434c3b391ab03a642742b090d30fda43540158617218e149c2928071004e1524298852f08de42f425f860307c646742db41d38fda43540158617218e149c29291ab00e2009c2a485310a5e1c94867848523aa0dbc3d6871d0f92074c70d8083236242ca0e9c02b0a4e1fb486a8725219e12142a491d506de1ec4390883303a6429a392c7ed21aa00ac29385252356009c2a491c52166020c3928e1b217a0f140e9836f21a647363d886030e4220cc2db51c98f721eb28e2d1ab0fda43540158617218e149c2928071004e1524298852f23aa47143d6871d0f9246c61f184bf08dd429e3f690d500561494869854923de16ea392c5310a5e11f48eb402b8056434c2b0909d06ba158c7a781bd235601c4013801f0fda43542a485310a5632c48ea91c50f5a1c743e4881d03a6386c0418081216640bc2cb852907c60f842ba84bf08423f6c2b990a7076614cc298852f0a5607bc237810c83a715243f690d52356158484e91d5238a1ed4392875d0f621c8439685631e9e479c0de8071004e005c04c81d302a246c475b402ba3561fb486a854900563d3c2b4909d23aa47143d88721239220cc859808d205e16448e651c98b1e46ac0158f4f0ad242743f690d50a9242f41e286030b6e0d7403880270a9214c4297882f10661c7439087c90f620f8c1b784bf08fa4722015c5ad23561fb42a481bd039a15ac8ee83610b1e00ac1e790bd214e180c2b985b723cb14a48efc82f10a62072015c58f005547763f691ab21aa1d9e85980831c3600cc0fa8fdb23be1d9c38e875523b9477e8d590b3011a40bc2c881bd00e2007c299852b040e08b40f651ab9d6e46ac7a791e50a6614ac6578cb103ea3f6c0f6824123bd47ee0de803303a547e630191f78b1e16da8fac1bd23970a6c0e951aba3ca1fb486a85330a62158c01e90d3005e472c2b4909d0ac6434c2a491f71c360874845902f0d5616442da882f10661c74390877b0f6247d475b91ab01de41828fbc03523ea1ec4390883323de16e28fac35d06ee3adc23e80f1218d47ce2c885b6a3e31aac2dc51e78ac615847a78037213947968f280531fb607d47a78569213a00d41118e1aa3cb014c7ed91e7213a47947a78055214e0eec1af85490ac6434c1b987b10e4220cc3f690d521161aac8e585b8a3df1aac84551ed86e616ec8f5c7b123d3213c41951e78ad207d47a751e580a6478e0fa8fdaa3c30a6c355863e8fdb1fb42b38f4f0a6614ac6578cb103ea3f6c02981ed0482477c75b51cfa39e1d9a8efc5330a6200ec01786d501c201923f6c5671e9e159484e803706ba15243f691d506e51fb62b38f4f0abe434c038801f037a14cc29587ad0e3a1d9c0fa8fdb03da08ec11687ed205d47760de854903a60a6c84551db8cce048416d51d9837a074a8ebd0c7099611ba8ead0bd23a70f1486851d18f92473e42987aca39b16dc8e5c603217900ae2b090d321a21524295807106c242f4301802b0b6e46741f0402b8056007c2108423075e429a8e4c46f218d471e00f801700d147161ae8eb7004e005c1b78373090a00d48678e1b238705a408251bd88220e1a086c667024212a2083c7c910a61ca2037c10d0032041a036c06f002a01b22dec369237916e62de851f0b71470636a8102a37f163c2dd51bd8b5202341fe46998d320c528ddc5470bf6188c38246d581da03ac0d244358bf210d221cc51b0bf210e21c0c36507011b4e36986e90da946160e582a9230946a60048003235146e628d84348f8320643e0519ba3361d9a8dbc8530f9146d61b283868f731c743dc51ab800e001414891aaa3330d948cc51b390a61d9a8d8c287021546be3dd87ca8fdb164410347238e461fb2000c009000246b62b983949053103c1c3471f8e3e20a28d5c3030c3209aa3bfc7230efd1eee38f87baa353163c1f051a78f9a213c3f551a586ca0e128d1c3e123431f443b6519f8b7646763e4919b90a620ba8ccc565070d465e077810a8fa31c943e851958efa1da64278768a32703c4085473990821ce28c8c11b023e00ba8c7c11d023200ba8c6c68f0286138a8c5c05f03dd462628b83e708690d4e19b8352a30f461c239847f2135461e84e8479218d461607786270501460e0c5819302e145fe09f814307fd45ee37886ef02be05940d25069831a06540b8505b879243b279cd17f1e72416a79ed17b20d20a2414a8f3ca0d341a41458f5e9e733ce47b4828b20dd460637886e9041e0c628bfd17f052e0a2414a8f409e730a3414c8f38a0b7416c8bfd17f05220a6c79b517f9eae0a3c832505b9e86416c1499092a2fb10ec566517ba0be3d2c1479088a2eb010c8ba51798082042a8bbc47508fe3bca8bac407070d) (ReplayFast.packedGroup 6 0x144493447ed8d1a1fb242ac07b23450e1e1b4838690a70cf491b4851868a4912427c337241921061ae921e9037165c90048198a224352405c35f23591eae2ad91f484cb070c1324355866e0d5211bc33d046d08160e082048413070410442078382081a1f2c36107c90e461af8390872f0d7c1cb42c986760b2211cc33d047108ce19e823287c30d841f042c586760b12182c339060908d619e823484070704101426b838609aa133c1c304cd0d4619b8350869f0cdc1a7434d866e0d321b9c35d06e50dbe1ae836e86ef0d741bb445d86c611721c9c35f07250e561af839487330d7c1cc445986c61162230c36308c1116e1b1845a898b144426244c98a221322212c5150849130e28884c28e4f1eac39347a98f561ea23c8c7ab0f211de63d587788e8f1eac3a3473d8f561cf20c3c81b030d1d3640d874c8fb3206c3ec479d9036202a39dc81b0e751d1640d874480271e74009475f8f3a1d7a398c79d0e611e0e3ce8782902b206440a4801903220023f1c8190fc51cbe40c872e8fdf20643f7483f908220fa3ebc8410fad1dd642087748f0f21443c347f790a21fda424c85b10b1201642d88048f2b216c3ca482190c62082401c86310051fce43187f28fab218c3ea479390c61e4a3c4c8630f1120ee41d8848902720ec40947ff90761ffa3cdc83b0f35204642788108fbf213c3ef47cd909e1f32396c84f0e591fee42a87fa8fbb21543ee481d90a6207238dc8530e351f9e42987e68dcf219c373486190d61b9a412c8690dcd208e43286e6904321843734529904214a240fc81f0a51207640e85288ea720942944751904614a20c3c751030d1c9e3a9818680271c9c009471b8e36004a8e5c1bd0aa6472a933c04723690c1e19c830686130ce418444c78a22131a247c513091d1236289848c8923144c24844298a2a10a2213c515084d0f7e1b083de87c70d841f143dd86c20f7222fc36308bd20a61b28828a4b70d04933438586ca0e121adc33f06b5492e0e3924aa37b0d948de525586ca4952920c1c924b548861a09240804b0dac01252138b2e4882065c0cb2425475e1b491d6a3bb0da48ee51e78c62479a853c369214d4a1e2ab91fa90670ce4419472186be1c8234cc3410d31463627f918c84970d1412541d9838a07628bac36922e90e0e1b2838289bf145c26f437f86ca0dfa200c36908010fee1b483fa87f30da41fc44338a3610ca218c51b086110de28d843685b30d0c16c42dd86860b7216fc34305bd11a61b5846886370d0418d431586820c52189c341062507be0e381ee83d7071c0f541f1838e07c213ec1cb04f90a060e5828088e30dac238446b86d611aa0f4c1c703d10ec61b383b0895b146425644ab8a3212aa254c51909510b5e1a182d685b70d0c16d428583960a1213fc1cb04fd0a0e0e58282842b072410a43b386ce0eca1d7c367075d0eae1b383aa875b0d9c1d643fd86d20ff21ffc36907fd11be1b5846e894b146425244a78a32129a273c51709cd138e28b84e289c3145c27044e58a2e13928bfc36922fd49f61b3927ca4930dac92451fd8ace47f290dc1c52435043628c810c82eb072c0ba51db8686476a942c04723311d0e42887428ec721443b1478b90a21e2a941c20b06254a060a0816aa4ff18f41ba87b5109549c69388e8a90531584414527d80be16041d9527b83961a443458284a4f3032c063802e86eb0d741ba51818292460293bca9f0c2128ae515847709063b62515cef108fa3b6a493ca2b05ea249a485c2f505d2242a93ac68f09fe1b3a515c93705da28aa236c36b08d949ce74184831cf949c6740847d1cf949be0d6831f24db04cc0ac526b829603040d2474f8f561d3a934c13b0d12113c26352678d220c5291fd23f1cc90e1601f8384953f17ac2f485469537029c0b94a95952a2a6c2278a9ea4cb014c931c03b00c911b6318846ca4c304fc04f816aa4bf1c442e686cca4bb146433183a1095511b607d846ca4b70da42d48546a37b010c8de431786820c5a92cc03d24af014c032476f8f3a1dba1c3c403070d49560248386804b03c4237401d803a00940325253a48e492a928c03b020a493e0108064a49b2fe45f6847317e5492e02981eea493145c28c8468a48f15fc2bd8704a48b082c18a4269838609a2921c36b01e211b2920c691062d48fe73584791cdd48f62c881c10ecd1fb638887ec86b71c4c1ad523b86d611b2493c92705d224da91cc03b00d548de05b823886330d0418c523586821a4418c5233828205c2915d22b245948c60e08077040548be2fb85f30a8d0dc61ae8370a45b070403b8208a45746cc39452298de61ba433f52278e121ad28d1c3610b2e468c9105225806a487a911c3410c46189c18a5221838201ec104521f8aaa0dda90ec5550b220d740e08077006a08248e783768f6b20643da521b8ad201240ec52198dea1ba42b18610a42f14d429b869ca31716048c552158df21bd437981e505be066c12552138df21bd40f3824aa4231c4c368520f8bc60cf405b8236907b216442d883ca41b1c2c1a851fd838a0ac48fe520b86ba15541b952098aa61aac2dd5207a3661d52902d1b10e1e1c12901c3670a3614641d9520180f6081a3bdc8530ef547fe0e282ab23fb01140ec5165a3fa44a42ac9164a3fb154c2aa912aa3df151c32085d8a3cf03ec23842c78676)) (q (ReplayFast.packedGroup 6 0x20bc40e8573079e30829f9cc2916f6304c5df828d050e4fbc60d80471052100c2088c3f184a2cd42ab8c0d00664a1c03c93f18eaa1d743ac91b70e5e47a41f08095087e16da9f7cc2916f6304c5df828d050e4fb62ae803723b21d743da8373076a0edc9998c20a7d715cc1c853e98c0616da9f3c4cb214d4f9624993e380aa0ec29f0c07b0b2e0f8a9efc07901314f7618f832d14e14f6e9ed855118714f6e6098bbf051a0a1c8ec51bd8aca46f29ecc40b01694f5e37886ff0cf14f3620991b4981f18649e68c0ea7ab0d041a193d381f618c414253d18b3a17629e7c04323694f361a083430c26185c14280fb185d4ef63ad883b0c7530362c893bd18194f2e2098382a793000c0028209232a09aa9e3c75d0e5e02529e2c4cb0a15304e5bd828d0df20d043788343067e0ac415582a5188a304c6078c17044a085c61f86cd181a1aac1818a2905d229729e1c62704fd27b618f89eca7834bec04c53bf80ee02629dec341068a16342c78215011a30929ddc69f0c9d4ee618193b78b2248b29dac72d0eb125be0b4917892cb1894364864e92c725944b1832112dd4ece2b28384a763124c92153a18c3e03a422e539f80764e66078810893c315944b0c3d307090a361a08343051a4e64607428da7422efc1a1833f273e0a3460b8343067e27641a089d70df21bc41818321063e30344f0896104361b4428089daa7434e849cd428d86860cfc17f828ca75f186431e53ad8c7a4eae42693a58ebe4762146c28d067e4e9460953a985d227ca9d3c62500494e9617482ed12354e8e1a1833f05fd4e6e37883430dfe0cfc17f8678851b4e6c6078343067e0a345df939f85164e7a146d39b181e0d0c19f93a1188a0a349cf53a1a3fa2dea9cfc2ff18254e7601e856703b14e6e1a0834327334d5c5bd539786860d149cac05303d14d6e0c6819526b527969ca89ef064227929cac32506562942960c70d03664b029c9cac5156610fc47c539188ce12b2977c62f25dd4e3e34386b6a71b064c27352f1817e4bc29c5c0a9036a05c29c4c14d0d36138a060c0c1018600ba94cd29906a94e1e09983078d0e0c1a9c2c5d70da14e0e32a811705911e5e3c58796a70315741ba426fa31e00bc13782daa6ff09cc18b537d89de13b45854dcb82a6372a9bdc121095903d607c80f503494de60d8832b0e160bc41a85377868205040d25319819a17b498c537582820c629b9c14307da13929b8c5f9019e10da951c0c925454d4e08b9352a6df048c0d2536d808e04223cac7950f4108de8e2823689931a24264536b828248829b4c13509da0562984c14126111e3e1058318858f045c32a81870f1e0b1a9b3c74302494d869b0814704f94d961108318a6c305d49b0827ea6c706a40ac5341a68205629b0c62f09c54d7e01d8066a6bb076c12e82dea6b702cc0b5535984be20ca430c11710c14d5e077827ca6ab048425548618a260ce432a825f058e1e463c88860a6a71954163535187de052c272534f87ce4d229a6c6371e094d2e08b865510491f563ea80d8a6931ba4376934789ca4d160ca91b8a6874afc0ad53418e9a1e6299fd2bf0d694cf60ca84e4a5d71c7c40f4425884e10942b992eb07c51cae3dd872aa67700d499cc373266f025499ac7310f6d4cc60b9933102e14cce02a9238a66300ec0309306a65f00ec084532da5960d52995c03b246e00ba994c03b264f48dc0325325807e0e02991c7430f460d52990c5cd0c214a9e34792a6a63f0e7c219531d80764c6e36a8108a6330e7c21b531787360f5298ac20106314c4e22784c2a62306bc06c530f86a6056c3a687a6a61b4b3c1ba530b80a600ba984c20b24694b8e09992e2a60f04f409f802ea5c70c9c9715305822204b2981c14302e14c063129242a43f162490f52ff828248d297ec6eb0de61b4297dc73110714be605985d702e648cc0b886d10da604fc97bc68d23fa4bd610a822aa5e7197c38252f18bce1092977c62b0e094bb62f38236a5d71f443a852e9806a0262973c05500cd4ac619692b0a5cb080490752e38d0e0c22970c56523494b7e385835325bb1adc96dc8490f41208e41187f709214b660a192a6a5af1c7c41852d587ae1092969c04307014b463a18736a59f1d7c3db52cd8ee21cca965c74502594b268c782dca58f1a6c27352c58b96151a961c50d09c94a562f09294a5830d4c94c80d6a57f1d3c42f52bd82761a2418444c98276132295dc05303d94ae62f78610a56f15841bf52b5a5320d4a959c11302594ac63858352a55f4a4409352ad82861392955c58107614aa634284c8a54f0f9c27252a5a50e1c742dd52a387d6023a950c3e708694a7e1cd8432a53b06b494dc70d06a54a6639d87a6a52f00f40ec529581721092305c83f0c154a4e2eb80ab083d210e3d48842a5231d2c3a047458e8a1e9a947c44f098d1f563ea8732a51b0954036528b8bce08e290fc0d9243e182a944c7230f654a0e34284c6a4d702a40b652698f6a1d42929c41f248b106c1f38506a46f013c02881a4904b061c412521f8e7a210a906c5ed086d48062ac927ea3eb17b430851ef873612aa40cc685103147b605c80d8a3c303ec3188282a35b0054010810aa3471ad42a986b6a1ab157c8f7486b86ba47b2434c1c724a5219e5158ee090cb156c8f041d38aa6074a431c3412505216e28b926a90b3) (q (ReplayFast.packedGroup 6 0xa1ca2b8b33006e2cb415782a116e62cf430c927f08fa2d64a2cc0f108d5515e1558b2ca8a3514c599803728a22cb2a2ac36b23cd514e2b19296a8a3513c5a08b432892153c01d8225166619cc5b98109053603c45ac861708fa49faa27c1f9044a2ccaa26cb4d24fa2cdaa25c5170a3616741fc54498a32146c1da83bb169a511e02a83aca88b1a6c0a6831892630cb41938930a843163c2aa9420a557017c95554438e2a19faa0ac079282951061359195276d4fc603c858f27e150fe165827ca87b1c5433b943b8df6184222ec45d001a0e5aa1cd1e527d150de22684e909be130456854358b3a0ff2a19c65b094950c62d483fea85f1c54308542d847607b2a15c079012950a628181430a19509e0a184e6a833196c25e53bb80f24eea9f3c1510a154eee2c783e0a6f70b2c0f7464d8c9a1b32987c08b011a0c628e1c66726f5311602a83b2984b01e42c7919f07c12fd6107814906252dfe074828f04d62dfc8ec4be98c4a2ee62658024976700dc2ae83769707157401b91d896ff1dec3aa4b7587a2019a594c1ad261d26ae074861f08bd08163be8205135529c63648a298abe193a4d5c28d03ea3382102c77d051a08143c0c1f516c908163be8b29171a1e045c180370aba0a1c8ec87550ef646cc102821916fd081618189ab040a080c29289d7801e09aa4d5c303044e2ecc2c889ab0412003c13249ab83ba0a324b2c55d006e31123c0c78117051fbe2c885ba8f030a3c3c087ee908f157c4b247ef8aba00dc5bf9419184a2ecc2c6852d0a7a47643ac91e9241216ec9dd8bb88f030a3c146834106860d143c0477d8efa2dd23c0c303135607744eb477d96522f445978a290efa2f3c5e58bc706860cfc3c08291180e19cc5f787ef108e097c18e8a2e908f2f445e78291180e19cc5f787ef179e1be41a086f1067e2954194832b12fa29c40b482270da11fbe020847508fe2fa45fa80f102d2042a3c0c341179e2ca45e38bd1165e28a43be821917860c0c1a189d7051a0d140ee89aa8efb2f3c5e58bc7050e2dd41578c070ab218648e1877d178650646128c010b1a211a3becbcb055e301c8e1855900820a1c5e786f906821bc4181877d01c61e0408281690d9e29c23c0c341067e1ab45fa816912fa0cb452a477d8606186413587810efa1dec3f78769108a4f9a8e1c04108fa12145f48bf501e2470a9f3c63f0d561ab46008bf524262f7446084bf0996117c5f44cad88164f9a5b7c26b0ea71e0c3a94a29965e2dbc5e3828d057e0b841a08343179e32b4159821917860c0c514897102d22fd411386af18012dbe5e382e1179e2dbc656c289051a0afc1a0834313ae0c0c10c8bc296df192415a497186820d0c19f8a2114520cb44b84b29995a2ca4a148b6f180e0aa45ba53db864e29525b7ccad16522dbc597942917a2509c9ed8b74a84f509c29e8c25178616449ea8be908fa185c1438bcf108f1aac31f884723d24822a14c34106864d5c5ba5427844e3002a0fc8450c752ca66148223165130a61a08343054a4d5a5b7ccad16de15645e8822316892dbe6568c29283e301c1118b6ea83f153c1a083430c4e09fc1538bfa985309745e88c29054e345a656c1cd1a1632b4a0f8baca84b07cc65953f380724fcaa11c019004e02d2a10c37723d616da9d5c6170c7932b6146834106864d5c1508cad197f07cc64c4cad86860d049ab8287006e4eac6564c2586820d146124cad851a07cc1a1834126ae0a8414393db0c26097465f863d06860d049ab82a127aa097465f847d1959507e0fa828ca83b11f431e48c1881a2302a0dc03901be019aa0cc341068a167c6125417868a0cfc12d41d38b22074aa0ac4c107c5504e055825aa8230c0c9e451af884646a48d78000a81f20dc3978c20a81b46bc1f0540ba7721db439793bea8131ebca03c71f0b155016312923aa8071aa44354cbf868632fc8c28c6ea8030c0c62753ff8c4a151a9fec53d04294fee03b8079189e306c67a47c18f821d429fcd1fd0cf14fd649882e91245342e68585510a9e2f42685cd0b0aba2fea9f7c5350bb10a369cb828ca7b70d041a180ef0509429e356863e987f00d41b99335277d30e600a8c3580420422617c75d0f6a0dca614c3410686345c9e18c74984b020410a4c2180ee025260dc341068a305e2d4808d0429304e2c8881c981b14dc1424bbf8e461efa5bdc515017e061a59ac58100be07c2460c59d214d0a365bd93ef18360a3402391b516f64fbc60d828d250a30a446086f90e061bc42b08c390c2230fc365860327ea2ba2146d3ef1836304c5df828d00662cd42098c3f0aae30349fa919f27de306c6098bbf051a00cc59a8413187e30340cb88c10df2101c2728c25000630a461a8b7b07c20f8c21184c1184230bc1e780250a5e0e12146d3ef1836230461a828d187e104c2028b35184a01e49ed875d0e5e02640a98c16a7b7304c9ed8bbea7ef0f3c1c2428da7de306c6098bbf051a0a1c9fb8b35080e30949fa855723b21c748df53f591824fd461a53f7981a304c5df8557118230d41468287250e1d648f485bb27eb1abc60b53f380ce4fb600f80b4988b0ddc9d287b691832dec6098bbf051a0a1c61488c127da306a607c05500d523066148b7b008e20a461f93f31872180c6069285188a303c38186f10c220e04933854918262efc0de88c10b6e) (ReplayFast.packedGroup 6 0xefc2118ab08d4349242978960822b114ca578114871f146428d85750ae6309c93e8d1e822b32dca2c80910a3604546a285711a4e10646af842315990456229838f196e045423c809119491176292852108b915c628c851b28d5045608a8cf88adf146428d85750ae6307c93e8cf2822b346ca2c8d010176153458f84af0a1e343c63c8ce517aa06f408a859718a607d40fc8c1f193a014c165845f847607a208ac47b0982185c2a68361282a1f3c3e8883b0e461d4431c845908be15bc2b885730d421a8c08a882299cb153423d84c10c2e0d8458f850f19ca116422f8011022a34b4a0a87cf0fa220ec3a886390ade15c42b986a10d46208a696c58f0b2e345410f8c529a1f11ec30b8bb119cb1f9c42286390d5a331a65bc45328b931f6a2c8d0096d3146428d8c3324fa34b2571c03b15bb014c03544f98a32146c624927d1a791156077828287b30a4c639438f88a636b46a794591afe0e3c01a80331a122fe42b484f8871f36b4a2c8d7f0c2e02ec2a68d4f00f231f456e8b69292a342423e85190a2e146c5678ad115920ddc22a83d9071e1eb256ed4591afe02ec38086ef0a32145c6d48d670c22180c5718add089e2b5263ecdad01221074a2c8d7f1a9e31f4684856109f313e44b08d9089f311dc27c4c7d81220db420c4b69837a07045fc821f18c122f628c851b0aea15cc61b927d1a61114e04880bb18fa32dc6728d090832114a1c7d1b706c20e3c1f04453806a02ec2a794511afe01e41b085190a2e146c6878acf15a22b2445e837708a611541ec87ad071f1c6c40e804b071e2da2687d4511afe145ca32844f15c1339665b807928a21bdc6728d0f0a9e00d469a8ad31abe0f141b987b70e62026428b84ed15c134d623c94369a1f514428b8d0109822b82672c091083132dea2880911a8a353c67c8479194b10645694c7da8a2146428d89e118fa32946c88d7f1ace5264698848908462bc227ccd670a32146ca4c84f91a613296a28851b194a357c65b8ce515d932de6af8091196e339621194991a4d32de0c881990a2e146c57a84ed02e2266a652c4c1191a11cc6b185170a365264696842315e9323626094a898fb14646a28d4b1a9e11cc58084892932347a633c6af171530be0a98b8a97ff15448fd4bb1898226aa5b4c56d240634c2592c62701de0aa414147d7999e0a3c6138ca518fa0b2c8c2448b8812512a206c517082a1b2428440bb9ada122c6cb80bb1a1e1034a288d830dde06440cc86fd0a2e1f5c6d2847317622c14942867f09820abc6a9806f080e05c23ebc48b1b2e103405d8d0f28a2360ca458d530d4e526469a46a78912108c35346e7a37a06440cc8517250a513a353c5190a362bc227cc48908462baa245c0bb1a1e278420640bb99ca122c5ff855d006e1034a288d83017611d46cb8673196e527c14a8c2f23b1122e20694511b0602ec23c8da51762527c02282b1021201bc077815102d232345b48ce5091608946d8448b806a15541b9940b0f6e319c3989491295502ee24594690175122e2aa855d1b6208945ff438d85524cba05dc0bb293e2ae41ba838d0f5910a620591dc87b701342bb8394871b103428c94511b060d8c28b851b160a2c0457688cb08aa114ca4385170a360e3c1c6871b103a01c41ed858d0802354a05dd49f06ea2ec437e86ef0a32365c33f851b15da1034a288d8306c6232c3d68517160a2c0422a80bb091612243d988130f6e1cc4157806f02a210a434f84f91b4a14045694429881a0abc037851b0a3234d493e8aed0a2e2c14a288d83164a1c040d1850f16161a14a418da50982354ca48824b13a2179c21487d70dce1a9c672548382a2145c2818169290652b2a58c0ef265d527e28c83b5293e12f46cb53cd808615849e654a3808620a4a51440d881a343ca57c6ef0dfa19dc6dac5191b6952963e693ba9b6b0f4c25e440d9b6a52942069469806a51a45b45483a922102c63393bf16d151fe0778045021110366da94830c2e52a42ac83770f6620ec3db87310c7218f4206947f1b621aac672547f97621a7c6d2947f050e52bc0a8806ea95f105420494ad96d252ae9ef8d52881b145c28d84c109de1aa46a98db1289610342ce840116d201c404c54a98a2e2c12a53c0552405529623e9483a9062ec2a51c6f70dde145c20886cd0a05528626086a9160d526628c851b2931527ea4083b91a69527628b86c9082a140aa4dc4132509526602a83cf0759525e20794958ac2499aa49c53d08e1524628b851b291f02342d48400a91b189c141548b880602f2a44c69f0a0d521e1e88d34a90b12bca2e5483a8b2360aa40c5190a360ed4a23547f8a2e140a05ec5170a360fec1fc80170a5a46d205dc0bb017a1c6aa3ed2db0d6551ee28c851728a951e628c85170a360eac1d68535003e1002a3bc6f70dde192436754758dee1bbc3685473922225542778958a8e3189c327546f817e4bb2a36c5cf0c2151ae1e89446a8d300dc1118bfea8cf1fec3d754658a322b6aa31c70d069d182e30587a4a8c34b6c35a545f887e2bc2a24d449165a0db4a2f8b690a32146c8fe8b3303ea2cdc029927d00760f54035545fa892517637786fd0ced516e28c85170c26185c5ac80f108e15126a248b68a8b3146428b9458a8af11f45ac54518c4a4922a27c16b0a095126a24854f0a32145ca278b4128a2)))) (q (q (ReplayFast.packedGroup 6 0x34542018da918d21bdc377819923fa486c6dc86cb054a0c646758c9106061ab453b4d3d976e3014a2c8d870f6620ec69e84031b5247f490d8db9050e185c23d863c9a7b2edc6028d150f5a51646c38363292231a40e08d35197a145c28d91fd1b72185c23e881d0b1a10040138d3d050e49fa69ec7b70e6201146174cbd8a32146c2ba8573197934e61b191b3103a48b430f8617060232445928db89a6b0ed4a3c8d39077e35c268fd48107762e52687c7b70e623082617d3bf02a2040a22fc0072922117c0e6871d812208aa373c5b90e3a4a1a2c2c28700dd117e01980bb0aa216143db8d2d08bd161628b80070a361674200802700e2005c245803301761cc43af809917fe0a1c0a88103185e2eaa22fc517000e146c2ce8401004e01c400b944b080a122c05d8b911a12117c397875d17fe0a1c084445f806602640a98cc688a70a6c5ff43d98ad225821c7c42307b5068e1bb8115a66a0262004c5171a79001e1c7811508a60f6422f80090346163c03c8361000e02ec2a594590dce343c94381f5050e161469a91cb1a3e336269ac54b1aea13e48fc8423105e46dc9dd4d1f837a185c8e58d1e8b0b163c2a585850b6e20dc397942b01a630d268fc54b28723352687c11508a60f6400481a3000e117c05d854b17ce47e44178837236e1ed49dd8d2d0846347c5ea438f822a114c1ec845f0012068c2c78079000e02ec2a580910a2e1b9c1c78d0f0d3e30942dd88370e5e02640a8850517ce106c2118d1fa9322f6a687c11508a60f64004845f0176152c00381a300f2163c373838f0a2e141c0a880990e6220e48fc8be68dcf145c3ae87590e5e34d21c7c0bb08be068c2c786e701220e3c20d4c358076493c08446e78a96145c282850302a21a7c68f88390b750e3e22f9287050e02ec2a58007037a068c2c7807906c21b9c2b2806f02a2140404c8d1f0c9e1ca441c86130b6e161440e41a3800e02ec22f8be103460e3c3eb9286871f02ec1c7854b0eba1d5c3da871f007630d467c8565234a35041da8ccf8c06162a61ac54b1a59068e05d8d5b199e51646a286170a961aac8e5829b2779002622983d90176117c2a5945923fa00246a2838f1869002608a845307b2117c2c7807928b200240d180070176152c28b8d0f1a7b1edc3d887311a6b47a404c85bb02a252220d1c0bb0a9633e42b78d0106c247f468d86170345315618194408347085c66381a318a530d61b191fd042e356c6678c550c2e068e355923c8013011404881a2800f024401880350066001c5f081a319f1001e019803508be024405d80071a6a2f52003c58f0012001c05d854b28b230d42b78d0123fa346c30b87670d56331a61ac031034715a41b281c528b21c0437b81a30dde066437e8517293247f40ec82a5042e1b34319808f0b56141c2a380ff2616160a22fcd5708be30d401a80331a2a486c6024c359aae00ec22f8c35017600ec03c806500d6034c6b880950e621edc69e8d151aa7153c6964d3da8b2361ca4c83d31a721a9c6ce445f80f20d84a2c8d8701760a1c22f82ab0542301464881bd00662ffc07487550eba1c6c397804b007601940698094997b34e493e8c4288bf0a1ca2c8d870176067c37e8cbd1a7a0ac41548ceb180a0b6c64881bd0aa200cc5ff80e90c3e2dfc3aa871b06061dec0258c6904d20afc22f8c429a7b1bbc37e86789a6b52645ed8be7196f0efc8d743d9822a114ca4b80bb07b234c465b854f198134c601a8cc0996f045422983d91a621edc05d82250e6234d4a4b9459043632da69ac5170d92141c0a88099277e01e462a821f17c134c61ec9497017634b4660c22517a90f66660949728b202ec28b855100660f64364850702a2347c3db8d2d19f231e46638079051e02649da8bfe9a5b0dcc691c3bb078e0f1469185711ac5347e01987310ebe02645ff80790faf07e40fa87d687b300cc05d8551292e0f646ad8d1b00f2343c3db8731012a034c0fa926518910f6601980bb0aa2330468f8d0f0f6e1d7c5ff829b07b1347e05d8551037a3304a4b8cf91a0215bc63c83610c3e0a4c5ff8755103a165c10d8c529983525c05d86f7033251ec0778a71044a086c18c8cb7037a15440198cc10eaa1d743da8d0f19f2346c680856f18a60d8430b85971039343e37785190dfa0dcc33b8ce5876a12f2660cbff19ca07e40fa8287198250fc6244ce597fe07e40fa8287053609f464b82cb183132de28c851b17aa302c5f68be1178a0d742a780350c2e11f41bb81c10b2e1eb440e8b7d8aea15cc5e0927d17b529c631382a914e12c7e1e383728d474cd41b94453822a02ec5cc807908a61a8c5c8854f006a0eec1b987ad236e2e7421193bb07c22edc2cb821b17011a8e05d8823173a108c1df86a3081e2edc2a586032776501c3e546a38a362b32229cb9508a62e5405d8b1f0d462eda58fc51b0a322ac693e8b7d03ea08945bc46a381760db404887010dde16b43088b9d08361a863018ae488a752645c841158176114c08a8bab17321a84a2e86a30ae22e52351cbbd17562e44242854d006a0ddc3d691b700f21a8c1ef842317391a8e242854d006a0ddc3d9883b0a32145c2608ba106d6479c3518b849047146428d85750ae62df493e8b948d47186431c86ad17151a8605d86ef0dfa19dc3508ba109822e741e986a329322e52351c5170a36) (ReplayFast.packedGroup 6 0x1bdc0cc8cd9051e320c5c0d36516492cee260800711b2208c294851716762e045604b958a32146ca234b8180820f5402a8b3d81be0192040c0410dee06640778b25005e020418c4b3b91b22ac42948007104601041438673021203bc59d828b052a31ca59dcc97051e31c246ccab10a5251640038047250a1014a4d8b5116b2236414386731682042414580ef16792ac629494590abe001c05d8b3b172a2f145a48b5916c6011c942840516aa46945a884c11702108c5588b4c972b516428b88c12936527467c8d011a1213045c08517118233e428c851b19fa108c679927d03ea307a5c0c5170a362bd259dc529000e02ec28b9449118207e40fa949d167616cca2c85171862305461382af0982286a59dc5b3186d2ac61e688d996be11cc6464823a8922d222d9c0df24c914a60e9800701762cb45bc8529176e154441193cd172200dc1b987ad236e145c4608b990a32146c2d9852504422e0403d8b9d07c2108c5588b9490470ed468f8b91103f158402193ca8b67145c4608b9906c215440de88230f5a20742cb8221170114a605d81d316f215440038b2d0a2e146c6178b3b177a14a45cc91dd170a102c5ce8b9117560f1401b94028a532cec5de88d9185e02ec0e98b790aa206f44118007165a0d8429491e9103e347c5c894a317562e7435486030b65207e0e98b79037a2cec05d8551173a30bc4118bbd11b20d8440f871f199d2cee0038b2d01762cec68f8c130aca2e4259dcc2f1675315628b851b01061002617c58f0b222e64a488b8098270ed468f8b910086469259dcc2f0b5a074c5bc8007165a02ec38086ef0a2e2cec5c891bd17562e145cc84c10c222e745d3c60316292e1628b851b080e477259dc551006e2e748e6837291bf08a45db48d98a32145c30b8619174251545c241d38446074a469c58b0b1e4baa31cc8270b15074e0e98007165a2e9c05d8639169a15cc5e28b6d0a962db45b98c6928b651645ac83630dee1bbc28c85170d9a48f459d949116a2163c3b388df11b2113c4694ba798aa304a31ccc13178a2db405d8ba70a36146493e8b370a9651645ac8363008a516c6308c67108a18e4634c6ab1685319e2ba81bf0a9620745b7858f167652445a84c6188fa11dc5a48b5f0ad20f348d24c4d8f721c82609c6ef0dfa4fe25e2d449292e2d225b7c1c10a96304a0e9c6f70dde08943688225000e2dbc0e94ba798aa2dca5b7c22316c62db43578b4283a7074c00380450dee0664111821706322cec5a18a7706062cf4586c0ef054a0a0c29781d893571d141a8445f9aae13046c341d3800e088c596400981d2187c5b740078176145c28d80072922117c004848b28961674202840100e234c40e98c6118a6354c62687b70e6202f20e9c5170a361674200801f002e512c20280bb1982354c3db87311842034c03240bd82a60262004c007017602f44d581d329222e042a5948b172200d468f800906e5074e4d58b0d174e117c5bc800729222e0405e8bab178a2ef40e983d917212f1605d80bd1356001ca488b81161a2e9c5d58bc513c22e425e2c5910a9600d468f8bc4961b1bbc37e84af0cee001ca4889ab170202ec05e854b161a51445d0948b172200d468f847500120dd2586c9ab161a30bea288ba0961b26ac5d58473017a26ac5864bc598ce21aa586c0bb0e021bbc3088bc5173926ae05e845f000e02ec38086ef161a30bca2c89ab249a18445f38bc58c062c224d5c0bb29222f146178bf9135636d45ea49ab8b2201dc2a5835d006a074c605945917da11e4912921d0f5a1edc3d883010fce1cc48f48b25013216ec5e484ef1355316e2778b04985f52445e2948b19222f52586c0bb017a001c5868c2f28b252446348cbd18da324462d4c6da922185c8fe8c9118d932f6a2c86f70332340430b861f1a3631e418c8b2498d351642a5949118d2314c2b78d01038216441b1943919f931a6a488c69192300d42a58d2d0013164403b8035001131a62a58c6928b2316c1ae847d244a1ecc41d86390d563132617cb0d0176152ca488c2f18c2314c1ae945918b611e491287b31076324430b8c5899235244634d1fd18d931663548638985f2c3405d945918b230bc8fe8d1a985f02ec586945918b232442c8854b06ba00d46178c690c2632f46c584790c3e487464a830101de0a941414cbd8ace0ac4a3a864e992302ec2ba857323fa13e2634c03506ba16440e08529103a1d9c39687ad277e13c49124c2f8382011405d85170a3622f46d68567056251d432786130a7a14a4200872d004e30ba62cc5910382152c62c835d03a622f46bf847d0c2e49a49124c598b2207042a58d010ade34241b186a90c2e1d9a0e9c35d090a074c8f5922498ab159c8ff4b0da3fa5164a4880bb0e021bdc377819929161b2c308921b050e0a9418c8c5518b207042c88b0d19b2320c355830314ed2c362a583630c2e2c3490486ab106a1d9c41d88bd08f618fa586ccd5161a337a62acc6d1b1633bc64a861f01d2315262ccc5b18c23164586c6a908f6180c58640bd88be02ec5db8c05017a153469c40bd8176001c5db845f180a51646c3949118d234d465e85170a3632441fc858d017a345401a8ceb0f5a0dd423e8d39a3fa36e2675c1c11a713246003949108be30145db8ceb006a3242675c0bb000e2edc22f8c05292234d469e83731923)) (q (ReplayFast.packedGroup 6 0x36e6227848e9b632edc7cb4dad823611ba6d4cba722552ede5db8f6e9b4b064c16f4d9d89ca137c0a3923a972b2e547334d978f160b226c8c6d50245361e21d8a8e935706c419489ab0255360e07b81a49aff1abc35590da9af705340a2846e9ae3048416e4d6d835a0cb44274d67900a1e82326c0f508dd05de37a86ed0c9904be3a18111024904ae09781770255356e0bd81589aaf016c0f74d53a3c20b7a6a7c0510959352e02f81ec9493044c0888a489a8b017424d83b097833b7c5e08f069a7b005c00f806a9a6b19cc2b5449180a6014416f438b87723dfa04dc38b0921025e04d8003012d34c60a083169a5b09242fd4d2781e60a0268fc1b502d5342602a83ae80130d8c0044b7f8c3e2dfa163c513058d21ae2aa886a98cf197c6334bc583662f12677c55723f102f603b80bc98b3154c62c4b1f806a2c7a675c54b27d13396278934c90d34e5c4344cdf855e4e8a66cc03506ed33562aa91be999f152c8fc4b7b867a2dea665c33d218d31ee2ae8c7a96fb0aac5be4cc18cbe4e4265ec327270d328627e9372992f06b49584c9189f64a9a646c4fd25b132261ae92249037070440d4c838a2e463261ec081187931ee01b837298e715cc2ba9002916b22d463988a1063e221a639c321065a21f245ac899116a0c9c43f4c71877e0f147b54c6d80ee16441034c6989960ffa633c5450a86464401783a3095531560da933098930fac0648432988700ec2b283cf234930de02a83d1247130ce33393549863082ca22443d887a4e4a483c14309c523fe37d86f50c662a7a1d6c05d075910f647f843d08822be247fc8ff0876241a616c5a10801309e27e846e984715e41d74c1991fa11045724c15958e2c2c25b895898233a8c1478e6c978b0d348e28852818706d406181a4978312147804bb787760f147bf4ba7974e0eec1db9162974f452c1e29144972b3a741498ee6970b0a340fa942496fb47f49cd4b69a5de0a0a5a0c51b018a069259dc1c706ce16048d848e7835a06cc0d888e6966f20443f54b03863a0c7c4b64af78b52023428084ff07fd23662f88546884f02e421f85e1084d22f604584d307fd22de38786768d9706dc8d546a7a8ae2d222b7c56924a9117e2b7845f0d4e001c5af46a788be514436588b70a3a117c45e800716c6522c5a886a716a922de28e88b708e6122428c8b0088bf22f42b2945111b214748de845f279d2bce2b293ce88bf2e1438086ef0a32146c209861108be359c6bf8d4f1b522776301842309122bca22fc7010dde184428d89dd08be2bdc6a28b691abd2bde28c848908e6130458186031a8127764ee87010dde184428b8d87174e357a4eec5190a2e12242398afe91b322f48de8b8528a215bc28e85170a36352c6c88d7b09824f346308d9d1ac6180c2118af6917b15bc28e838907aa14a4571808091730a8c140456f8ade22e40fc81d3000e2cca45cc6730ade001c5a048b78ade5144365c00716b115be040845d807222f2040c0811866001c0e98529166e2f04a2c8c3108ba15bc624847d08f6307ca518c3688bb02046198529000e2cdc0e98bc108ba516461885510a3a22dc62486170d96307c1dd8b9524fd1b2e624945918621bdc3778517170a528c9e68c27186e310c36594a0916f020461981d3178215be33981f91829117622e8c490536306222ec19f0dfa19cc60a82dd051615ba1cbd3a913b9020659d808111b2307a040cb3b0a3a0f0427c854f172a001c0e98529166e2f040de8b7d06be14642448475116e22e41ba87ad0f721f9c22e8397103a012c30b861f189202046084b95806e074c5e04b3b967614741c484af07a92cee0038b371676309c28e851b279a310c6308c2d16d3180c2118af8967714741c484af1676001c59b4b3b970a0f5246cc03f095e1bbc37e92e10ced1f5e28c8ce48a3b1474294851b0a3249f45ca8c2d076a526460f857116d22f1446c853528b2001c0e987d7176e2cec5e08c4308ea315401b86032842309a5e2c6ef0dfa14742b8867697330ed48d24b81876a01aa46cd4a70a390ab6156939c917b014c59e451d9846001c29485b3167513e62b685750ae613e4a5381d311b2147445e828f199514762b685750ae6529c5cc851d17012e66a538c66917b146428d8bc48adf4614608451d89f215cc0e988d9052a332a27cc5730aea15b445e8b6909f215bc28e8c2307a600fc56e451d8a32146c1e683aa89f315cc2ba88bd16d22e6428e852303a614a446c94590ce600dc5db84f908fa161c93f48bd8dfa12bc37788bd0ced319e611805326f5318638086ef0c2122f645e8b990a520abc50a4c2f855e304e0b4806e917b15cc2ba8c1309f2514445e8bb708ea15ba609c5730aea11dc6098bb6917b15cc2ba9451176e11cc00388bd237a2cea609d4590a512f1663d927d18212ede28c851b186249f46934bb18ace0a9c94b4b998aea15cc5c081d303f223625c0c5190a36328493e8c1496fb51646184b3b8a32146ca264ab181de010408448d98a32146c5be47d78a52074c00380bb0a2e51643eb8bed16662304a4d949d17c22f545fc854f08f20dbc3d687e717622f242948b25000e074c59986f703324d923ebc52915621f5c411949d0dee066466f828f17023222411c529000e2f145b147d7956202ec29480070a2e236441188c117322cec3eb4b99a8b2) (q (ReplayFast.packedGroup 6 0x478e86891e31e9d14e629c9488a02340440fc81f71e3540467d081f32021541e2bc8546aa0b43047eb81f51e95540e8f5836e9a1f343c1b9550183ee07e478e4f519fba435c0fa8f508a73096429c54d98032008403545398dea1bb429c94d8a9ff2a9411554fd83fa1d8c3d154fb8b420fe2998cff11ece07d488a5141a662043288cd14122320f048935141878e0ee48a054f98036008c03554b7a2160f14875549f83ea3c1a611c0551845516e1dc83c7078645028adcf93201607d48ad45398a721beca5b5019873630ca433c867145611d477b4645a2163fac0fa8f608a73192411285d70ba6095437a86ed0d9e53dc12794e9203234f42cc85ad05c2176c25e945b09fe0ffc29c8aad0c8a2a2457294a10362252a322c8bf15a645f42fa88d926d230dc2498644a2fb45f4572545ba0320be437a86ed0d9e53dc12784af05c2176c2d68255293e4d342e994e90b32086ca2d8ae529422a22a2dcad301b6038492a82b928b618c429b86458c8a3fec1e28ff31e0d527e9a68a89128628ec56281110e8b528c3a2949ea9e73fa4a798f5ea9ef00fc414525580764952a7ac3b7078a43daa79c1f5220553c62b08384a9df04b4a76c745069953ae2bc842b1a1153a602994c4a75313cc40887b092eb022c26c814e92bb25d40ee895c938731343d649b99372270c18f895ca033192411280e101b60f4403180610dea1bb42eb824f0d9e14e480c82a126aa49849d4843307ea14129d4c6f50436093c29c806301c2018406d82250dda1b3c80c935529ce4ea496c82f90509539e0a483189fe711f47f9936f83ea3bd288bce751fe711f47354f69a22e3fcc0fa8f68a2e33f8c7ac81f521d94066381870105721b5492a84bb05f2057c9b75001a27607d48004ffb9cca39f673e8ff783ea3b7a71dcf6f1fee07d48934dd59bd237540fa8e3a9f5345c47d481f520313dd67fd8f7503ea44d2a72c31f14cd538e05f8ccaa9c315ec0f554d5a9aa528aa6fca3105da24eaa6ec1dd0589536e0888113148d5286a5094a2a9b319243664d2d8af634b2a6bc2f505d224b2246c113091908d60ee8234a9ab210ca4554d3a536528642194a09de7120423b8ef28c8b191491292709e5f3cd4794847d1e5d516e37a86ed0d9e0ae4a2d8504a9a31214900530d9706157401b930ca99f15647d654cd9d5a3afc23e8eb4a59f2e0c9678c7a8f1b0aec3c682b4a8b75114a2d54cb85760b2c15c54c98aaa153c7d554c78aa2155c2ae9138a98b15ec0f654c38af6090c0f654c1893e139aa5fc041270d52f608282b8a9772af42598942a97329ec17a893ea96f192445b54b58aae152c7d0535583964d5252dcc2314b6008423754378c6250da004c1c106060022a3cc47d12c94d36a3c934ca9671bd437686d08c171c34305929ca95f447c1e283bf212952b63818701249303d42354a5b8df615e49248a5aa95706c44a154a9836221da326c7030e021932a53cef308fa3b726c3ca7f1b0e2a82a51c70d06a952863868608a93f06c4093549d949a0bac4ab478d81de041211ac2c90f1a08d2a4dc193011d522e3868606a9131bb437d94878c9219e2a41c3e708655206386860710864a6aa3cc1b1035a2442a3ad47506420cb44bf547594ee0c7c4d3546b8156106aa34c20b26e951962978282a8b74ea414252c3828e4b0aa2bc32514a54e1637a86ed0a024e12a27c4f102b1513601d80ed0209497692e85468c8b191415c499186460c944c8544b817202dc4e7478d8eea1e32a24c039016950fe2cc85d8a873174c2a35355a75200ba0bbc6f526aa17340bb8a9ea86f03ec237533584da4cd418b54258072019aa10c6f50dda1b32a0ad1e10219502e1af94038b1e1d9a9f6c01527d94fe607f816aa3cf1bd437d91e6a7d3250c21d894ea79f0c6414153cb84da2fd29d4c7030e0203cc6c1539b841e023a9c9c25f147d14e61b38538a723263452c832715454e1e0788104858b04441624979864225e29c1c57907654dee37a86ed0ce61b329b9c627050114e61b4853926d3031421953658dea0c5c552c5a30429296e2bc83aa8a7f14ac29f498f954a263c1938a5aa6ab191492f5203a47a480a4c1c31d06520cac4c1534d927606a44c6453f8a5a17ea29cc5390a7d07c638186f50e021bb40f8407f8b420ff203ec07f00fa06929a0c015002e03420f8d24703e14cd60c982daa663048491282dea617009c08252eb80a2048a970c3d3082d34c613a8d309b530ca49b44c45988a0f525d3cba71b514b6629b853d0bf5356e0d8832d09e2213c3d187a70e861d346ad52bf85b60b6408e81eca5631bd437d827925620b7a8e6c4f1239914fe29f85faa563064c18d52a784da0c5a948c1c703960b626adcd5b025149fe2788cbd064e04cc9a048d98bea2362934c275062d495638187010daa0412926c0410209492625484a5023e0eba91ec36b06ce1292912c1cb06d618c42a35203a32212aa8fcc14308dd36b62558dad094944fe8ad9123077644fa8f3c4e7032612b28eec685026a473635a91c5a57e0562182c6870609447e86090a5077642625d3cba722760efc88f51bf828613f427251af89fe4ab28c6d29102494616013802101a1458e13691daa297048416f5145822e123a863c6ed0df60bf433c500385f619e274ec0550865399e1db8f768f230cec32a87912705) (ReplayFast.packedGroup 6 0x4ec469b55698a5e14b42a485150a221f6c3ee91b70f5e0dcc00183df2ada55a4ab78d4327623472ab7c52d195a30dc69255638a5e152428a8b310ac62dac30184430fb61f743dc87af19da0dbc241847d16552aae6a28b7101ba07342b58aab09d2558c2ea8549006e0dcc3db875f0b5a1b840bc81850dba174c5c180d505361cd442486b715cd2b2e28884ff15c12aae2a480dd006e4a241b987ad0f6e1ee48db875f19da114c6048ccd08121454288851319ae33242658aab15960e6c56c4c098a2a1444604556d972e32b45cf4b2b96ae2cac5a593b116b9559e5b3822118c935165b880dd0a5e15242878d452ace16b4593856b007a55b4242847d1b462ebc6c08025270e133c0b29326aadb0dbc3d687b3236e1f9c40983dd1b4236cc6a88d811b46132cab5c511160955a624184851b1e35e45dc8d489b6714446d95567aace31ec3d687b90a2a144c5d79569009601541c98d32aad3152401b92891b0200ec63d87b310261eb48db85112ad2368c24284f502a24e1aab4c5330a6214bc28a8511007603c4012802f099601c41ef8d50a51311f494455679b5e158c5fe5561a7622fc26a2c0d30a9214546a2956106e54a261ba92891b41557e6d38b6b1aaa32b46c24da18a22144c30b84589a8b00d406f8b6681bb14cc29885490a5614442878513076a557c1e283c3076e2c9c6ca8d331a12351402a93e30926360423e861708b21c8c3d99567018a0ddc0188035175e2d9c06e8da0aacf019c0188376aabf34341df8cf107925576681942d986e2e3a9f9c0df27e52cde28885130c2e11eca168b3708b1543ea6c8104a85b1444354847b09e5506e02a941aa7d7020c017539fa4722e3a06ec07d01ba50926c4c6ab19892106288851308fa185c6c488409b6f0a1c9cf8b929b671aa42794dab890a34bca448b929b4300bc06e86d49b134a2422c4d598f720e4a69dc7ff0f7d0f7628a85110b1e0f7268cc3cf00d533b628a851327d531ae3d987ff0971302603c83de977700f40354b7196e22eea224c5150fc211240698068973346dc4074b719b66557468c8c091ab233b43ed851516e236dc3018c6b1732110a5b8d55d1a3230246ac85150a22144c2b093cd17322dc403c83df0f964fdc3dd93eb1a7533b628a8511236e0f741ef858f00f236dc9e68b709733557468c8047173131ae6048d592aba346428a85110ac236dc2c783dd188f46dc4178cce9813557468c80470a2a33b4a4b84031b6e0e1ca87856f0a5615241da955f181236cc418860308861f6c3dc91f303ea31ac6239567285933b6aae8d19008e0d942888dab2ad236dc676950f236a14bc2998db30c060f4c6d0956b15a200942398d88aad736ac28a8da115a62b34572847326320fd46c480f1005d33b6ab48dab2aba346402383650a2a144c67683ef07da0f9c4618aed15e24644ab58da108e63624231925d15660f246d9525d86ca0de492e556baaba34641e985151b6e36cc3018af915661c541df8611184634ea676d5691b6e36ac28a851115ea36cc3018b150bda18443888b170d5e33b2aafc3b50a2a557aab4d55d1a32011c2b09565880a46d2ab1c5152ac95576ab1803b2aba302428a8c7b0f5a1ebc3dc87dd088a034c03295678a2a144c0258055072634eaab2cc7b2ac3550422255438a2a550aaaed55d2ac2558e1e183b71b4230dc69d5561806a14541128db724161ebcaafc7dd0886180c6d9555d84462dc2134c61f04d1556e2809512aab311e44b245b58d56154c2da4777817e1ddaaabd2970a564aeaaaac43f1421554e320864711b155461a1865d0e094b162e092c4aa9b1c34a925431811a50c202fc05f2a99553e73282931d3555362c083aeaa97198c2555549a5de09fa9d6c55b2759551e31686290e093e76242847d1f3955162428e6eaa8731ec22195418fbe1ec2a9fc6230c421c12945c0ff020249e2658cb13064229ca657c0bf2515149e6588caf0349123e0ee8852825312cc0948527091d54f63a587a1069954ee32c86570a8d50e62e29438aa730e249b855378e2e0bf436546098bc210fc30455358cb654ce1cd91ef033610da083d42b020e4eea94cc1b32532036236cc6d906a954c6347868b0de612ec45b86471b5a0e848d8552f87364dc2a96c5b925f6025a014c02907fd54ae32088b6aa530a345f781f51b25549e32d84aa90c30cb459442e385c621824d5c2f1135554962f180b7243d548e25592030142460aa90c59d0801547e2be8704a5e32794978551d8ad24692a8dc1b306a55186a308352a5e32a0418e8a628eef179c978877704713b8e7718eeca56b06cc95a80d4aa33189423455178c4e0a12a8ac069009e015421b52c1887e4b0202cc3ab076201648dc55138bae1b4aa88c18d032a029c68f93f902020302a87c0470701543637a86e90c21354e0908c33021a352c6a9550b8c921b4a3bbc7d90eed117e22f80baaa0f50a468f850c9dc73b5c1dd8ee2a8eb0d9ca83537f811a305c9bf802e93530c844d45391a8ea4e42124c24929d154265638a7f065a264a395c72b012d539e84c83c72181447e88f94af21420edc8554b1f8a9e2c7aa64c20f29cd34b62d18d2ca97f1574a64548982d252fa698c6951a6146be34791ae9ae3199c6b84d4b8b02352a660c11b1981328634b8ca0a43f110490f52f98a024be26a7c0551a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x34bc02a8d0908920fac39191fb005d55f61da8380a5a70ed420392d297ef14541ee84430fcb1f743e5400d96e2037400687e517ee12bc2b093c52af714542898af12ac317b4a1753c58e2a196c33b4bf7801a2dc406e8bf70c064f141bc8ac4a78b00345b880dd0d422fda3f2c7e517ee180c9e295610a2a110c55687db079e1ee4abacced1a55558628a8407088635243ed91b707b94f165fb86030fca14ac28a93c506f2104420384430fb61ee48db8ced07ba34746a693e3166e124c6a153c580860f4c1c051fb81c611828f8cced0f7a34663ef8442991f015468c4bf78ac21f945fb8d9b191e47ea5fbc04317ee1fe43dc8ced1a6e037c8f851fb8ac20f4c5da804301be509465dc0210209323e2b087e5191e366c06f83d300d9323e0a88bf70ff21ff43dc881119da34dc6328da708220f3c9694c658a2231925fbc815090211dc6d38d8516ef52245da48158a2612e23f2c5610ad214bc2a48b770fca180c6018bf7102a2b2c556481596d605446d38c8f0a221d543ae87b9102a33b427a8d37090211ec5da8d9b27623612647c1f923f632ec1438293176a323c0778281059631060fa8c4097ef1f94301856116d615a460183cf1a6e33b43e1875f17ed319624084f48fcb15842a485150fca110c3ed87b919da35141e78d3697ef114c67447e5955a2ddc0a885610ad2152428a851106f2110c56587e50fc21d7c4098bf71a8a2dac6d384f709ea18dc8fd4bf78a22300c5fb86a909ed2dde2b085690a5e14546328c031662180c22187db0fc21ee48db881319da30245ec8bdf079e2ab42018bf7166e36cc5f584812ac22dda632c5610a9214ac632803f16d6180c28a8511278a0e0422187db0f7246dc67683dd16962d3c68483e715814f161e78b4b0c7315cc67687b90c7131962b085491a8a145463287550eba1ee43f18ced088a34dc069803f23e30f3c9734c658a9235142b0854923f60a1c1498bb518ca323a6a2c5150c062aae22187dd0fc620c4416880f8b6e1166290858a801b03745b8845916ce203c0068da30ac215a45fe8aab1b5e35140238bae9a8b2cdc6c086a90a220e046a2875d102a13cc24083d31b293516943828723262eba006c5610ad22ff45558daf001a4a1c1438293175e322c632c047232d00362b48bfd006615846d785490eaa1d649f887b90fce47a46a8803f070215846d785490a2a144428983cf1a660e441c985210a4600342dd84610d3e4f146c04aab806636bc28a851302a22aac3aa875d0f721cbc04c800b072600fc69983cf07012aae01991cb19c5203e2b48bfd16ce00cc2b08daf0a921454288851306f20df455581511596368c35484f7101e205c3dc87310132025c00580d307264b9c6994acb8a2213f45604aab96ce00cc6d78aab080635449f89287050e01bc5d74aab9b5e368c59b8d81270e2eba22cc0dd0ac236bc2a48b7108b210442038da31aa21aa46a2445981ba15846d7854916e211640a88acb1556368a565cacb19c62ee63558ae69557144435484f7102620d410c85bb0b22319222cc0dd008615846d78b710a2a144422c8071010635442c783e50ac746dc417920919c5116606f80b481bb11645558b7123e255d4662856317a6343406e852f08a61d543ae87b9236e20046768c0919e233dc2048bb92aee340aabcc6031a1947c65558d1316e2037428a8d0d0c06110c3ee883123e23312abbc3d115592ee628984b908ee2e3c5dc8cfeaae3005c032519f984a18dc9434459955611646864d4587ba163c8cf445995562dc468380dd0a22144c22c8d03090212e4ab887fc88b3341c28885131a8a33fc30b847b08b21facab8c81109e61ab46624f9d99e233b43e1875f1f39351629780dd1a0e35146899571171d55d61138b46aae3037429793b119e2158c5e98ced0f861d7c1138b471f3b114c6624d458a2a180c59b844319fe1f6c3f087b9102633b46d98cf109022e3c9d88d0295572dc406e852f0a9235145558f9d2ae21214635836f0f5a2bac3f38da0aae314bc2a48da7175255a463587db0fba363c3dc87af19da0dbc697847d276235f2575c7ad0f5e1ee43ee8ced2ad2369c6c28d37090a366c24984690a2a144cab9841707ce2baaab4c5150c06110a7cec56301ba1524ab187ad0f7233b47ce556398f60dbc2428bf69f3b158c06e85111f3a2f646978c7b090a1ecc40984f30d5a33227cec54901ba31ac2b195712aea558c7ce80372512089c5ab4f9d9f3a55a45f55575844e2d72ab9c513159d55c62a480dd18d6158c01a928906e61edc3af8cdd2ac655b65f5845319ad33765f8845319b9558e249852f0a5648ec01083d107612aae6a28b7101ba14bc2a485151556558c01a8c6b25120dcc3d687af0f7246dc3ee8ced1812110c30195710ac62fac5ec8bdf2ada2fc2ab8cd851a6e35546cd956d8996124c234556396e203742a4956308fa55a66d087230f660dbaab1cb7101ba351455595630a5e14b42a485150a2255a42b18beb195a2f7c6358bf12ada2f64676956f8f7a1ee43e687ad07be000c1b9556da7622ddaab4cb7101ba3514555956309d21524ab78ced2ad231ae289848318d60dbaab4c52f0a921454ab4836f0f5e1f74ab6556f8a5a152428a85110f7a1ee43ef87cd0f5a110c1b9860300060f7caaf55698a5e1454ab4956d8886180c6c28bb51b36) (ReplayFast.packedGroup 6 0xfb41f986e78a2a2b3231cc51115c1104e28a851115ea0fa4570437d96e20df42a684131a89148611d8d4a888b0f440084413888a14845b8841306f9161e1278d4a8827104c02a83b5273d111622285218a422dc41be8413001a161c1df896119e1161e5b8837d0a9a3512290cb7106fa104c301800d0a2a14842c38bf70dce18e48f88cf11a3a00fc1c346e78b0e180c28a84430fb61f843dc881309e636cc2408d2a8c73153431c8d2e8b0f0efc1e48d2a8a432dc41be86030a9a145429083c9155514865b8837d0826340c222c00d27ed104e301854d078a55a4aa18bf718d61f6c3ee87b90f5e13cc1b7920b090a11f401880350dce14841b4808308262fc46958ba50b0e35e2209c36f08fa121420984451afa102cabb444581060da41b7848509261114ab18ba90b0f07140788055005d111628885130816132c56c441388fa36ac692437d96e215341be8413088a344c1e28c6b1b361fe4242847d1b4e2ed46c287fd092634dc67687b90b0e1eb46aa8373006a2cc23fec0f108d6132ca44841a8ff3153468983c518d6366c289836f0f5a1ee43f384f31b4234dc6c284931601111611384448b0f1454288956e888b1fe420984450ffa2dc41e2858716e20f1459547fd968e33dc60487cb0f762044279c3bf19d911163fc841306fa2dc42a68511081211143ff83c506de1eb43d987b9102633b42798d2f169613d40a98cc889e72dc41e2854d06de1eb43f38da1081213cc3fe8d7c89e70f145b8854d06de1ecc409851109e61ab41e2854d06de1eb43f38da10ffa335a3ffcb7106fa104c3fc844508122d1c68387ff102350b467847ff8a220efc67687bf10262ce427a47fd87a214442898493288e0f9c57f444588121114683847b171e33fc3fe83bf0ffd1ff620484451a0e11ec67f87fd168d1ffe67893b10a6e16123fec22517a63e741e880dc888b153428a83c5090a2d845d4803506e61eb43d787b90fba33b42228d2f007601540698b748ff3104c1be8b71044e1fe420487fd0ffe340c2428d8e8fff15341e48c6b0902341a3fcc54d0a2a10643fc83c918d62d1c67b8c090f9e1f2c3ff87bb0fba2054676844508ee33c40698b8f19fe00ec02a938700ce13f422447fd88262dc42a687fd1a062d741e2836f0f6e1d7c1128cdc8ffb0df4204841316e215341e48c6b102a2d1c68387fd1022319459cc15319891fe66818b5d1a920f145cc441386fa00343fc8b4f0826101459c8b5d1a9230243e587bb070a4fdc1da9574969f1fe46cd8b39801a25823fcc37d001a2dc41e48b390ff212046d3841108062dac6aa8c090f961eec5a747f986fa2ce41e4800d102a1fe43dc8b4f99da4fdc69b4b398826103c20283c9001a2dc459c848116c2353460487cb0f7633b49fb8d2e96730f2400688150ff21ee48db8ced167230249fb8d1c96732ce45a7437d86fa0034575c03f23691f7e2408ba488a716742a343998fbe1ef21bec37d16e2153428885130732114c5ab803518d62e6494483731b3635546c287ad15d61ee46d38ced099634dc2498ad896af0df41cc845316e215345b58b57251200dc1118c0296af2dac6c28aeb16ee369a575c54d18d61444274848506de55cc575846315a12cc61eb8d851b4e557c265853d004a2ed2229c453006e00d411282271661114e5b8854d18d64a241b987ad0f6e1ee43af8ced044e08942298b5d16ae303c5a5445388a63374ab68c0f89262faa229cbd908a633225f5c51315b5161e113854d173231ac28a851117d60dcc1b7800308fa0f7c5ab87cb0b0e1eec6764beb8f5a46dc59cc3e504362ce25ccc035181247441b94b2b844e2cac5a74b81aa820dca5b3c29b12c92cae2a6803506e61edc112875f17be114c66648018c1a1c12373cb570b0f2cac5a5853716ba16161e893e48a432d3c6a68d4329122e5a1ccc37d1a260e641138b4716e214846788ced0f861d7c1128bd3198a158e01987aa8a43089c5a38b7107a2340c112821b17a633146288453171e1d543ae91b710020f9440a8cf7090211dc2ce8d0719fe03c4265846b07360fe21f2c5150a2201ec2cb83e4889314542888513161e0e6c57a43999a2608945e98b8f03ea2b8c60e437d801a0ed41e283bf07920dfcaae8cf081bb124c25e4011807a303a006cb7101ba158400680111b5e0efc69b8055007e2e02008c3b50a561444008837d1b2a0ef46998d090732112420183e71b461204582437d876a0df49924399876a4c921bec56900222ff429785490a2a144c1be8449080e100c5b38da300662cdc3548d810ac61d543ae87590f721cbc8f485bb0b7214842208baf012a4ec400583991a65158e9438baf050e4e62224cd510b1e158c1ee4011876a15241df83c9089216140088d1d1a9230dc5cb40118c2e0d8c28885130b1e0f743e787d10e46118400885870ea116162b4852b0b0a1b9c5cc83dd236e20bc6774b999a924f9468e46e79a86311c1ee453187ba2e646d9444987920efc1da92d30a624c9429585690b0a14bc1be8403089116165ec8bf127ca2faa224c6030b0a34241f384488b0b2d2c6978d250d5236dc3734449a7c647ec2248d79004a2e92224c6a900aa180c288849316ae16e4224883910261d7c27b928702a216145cf51fb9afa124c6c745318c060efc1da85330a6214ac28885130c2e00fc59b957d0806)) (q (ReplayFast.packedGroup 6 0x1f7c47c8b70973f11245804aff87362c0247cc3b50a2a144c1e793711a6636046d087e90f760e44390856d257630ea3efcb9f16e2003404380dd13962bfc1ba837d175e1f7c1b28513008e03c48da88f910ae0e6c1cf88d5005e2cc49a848f9808e23e25cfcb7106fa3194043837d1b291f7e1f391b5008e1f7c5d484cb174a11dc5cf4aff86ca272c1ba80dd010e003428985370a760e742fa8c4715fe10c2632c4771b012d3e0a3802e93972dc4006837d010e03744e5851515da2aae5558d94959713f456649cb8a2a00fc6ca8aed236a120423b8da3175e360447cc4fd270d20561c28c1c86eb14541ba881515650dd606e808706fa0034372850f02f21b741ba836b169e118c40a88bb11b2311c24e83a51662151c1f984352372272c0ca81a1018a139438288f90e2a2b145568acb19221c5c53f95092902546c2d6879f0b561dc49724c4791b210c421b83f30336552c2a34c1d983a340c1db8d2a983b0ef41e18cf0969f144c55e8815902a2d3a57fc3e715b50dd6289837506fa00345b88aff16010dd606e808708920dd437d8c0f8dea10ac9c684a886eb0374607819b23720fd408d808708920e9c1b3837d001a2dc46c08aff1b421c8c3d98c1d06fa2dc45a78d0d117615641ba8031005d30761f3837e981f021c5e9442d832a10b42734449894e12940cd86fb086d037606e8087001a2dc42888513161e2c1432d84a512aa112456084b71af211f4681881117492fc696e8350805300a42a34bd38cb612a25bbc39d0bea10da5a7c08706fa36541e18d0c965700ec9c34aab890634320f8c6ed0ced037628880dd1582021c1be8955160a12dc6ca40dd8a222c142888087001a2dc457085110a2a2bd4224937113a6144c5878c331496236c1b58c4901ba066c8c8811f086e0dec0f8803b03ba49ca06ed54b23de1bec32f8431014b0fa42a340878a2a1444289808701ba2c3c57a80a5092610c49b485ed120a2c542208aaa814b021c28a851101ba2bd42898b0f014a0df40068b710dce112457fcd8108fa2bfa373c43108661bec209c19b0959037604386e701ba104c1e8843108661bd40ca84e688271b9c0438b4f0862021c3738b4f10ae0dac006841309f62fc45954b4f87a20372595c513169e215a209c0dd0dce02940438b710a2612ec589863714320f442f6843526d2431c12d40dd8dce021c006851301ba104c1b58bd316562c4c4728b7696571b9c04380dd08262f4c1b5800d1656215c27d8beb17e322fc5bb4b2b882602941be800d16e2144c2498adb09f62caa5e9c513237210c40ca84931626324456d441381ba1b9c043800d17a62d741b3841323722d840ca88e50d1e139a209c0870dea139ca1380a506fa00342098b7097a7137c2898b13169f13ec56d40dd897a021c5a78b57001a029437380dd095e2d741b38bd316c2227c43b88bf030613f44424bd3801a02945b8837d010e2d3c37a942709ce104e1c284131a192d3e00680870dce0dac25e849308c610c49b485ed11b222ec438844111c1037626f80dd10af10c421986f52679137e26f84e10dea4d12373c37d001a2dc428a851315e212ec3738b4e830713c40c146e78a2a144c57884bb15660df43738493169614542898af1097620561be800d10291b9e274851510ae2bec4a78087095e1b9c27e899b16ae060c5364b8fa7e24a1a5abc14d258d060e0bf817903060c9c957815890af14541be800d16e2215c27d8acc90af144c28a8b5715e1029628a8aed0a262c04ab580a5010e003446688d116162d8434788d908c6137c27d8ad2814b1444582851515da00340438b75014a10c41b388cd16c102962f686f50df600340438b75171e1b8436e88cd1572234458488d90882118c569890123ce137ca1384e70c6603141d384e9133a06240a5814d04ba4d545378cbd014a0c9c3c98857070a1adc2d6841a971f14542888aed119a2c14468839b16c2479c5bbc46311b12dd62898b0096c310c48dc8493074a065459884e696bb479c2184b318d261a5c2a347e18bda46e2043cb31010e0df45b88da30fc234342428ad28fc30df4598800d0fc12cc6289851516620f9c5788b3107ce021c1be800d16e22d5e25d8b4f8a2a2cac5764b4b9a660edc6864b39818a10da598c0870ff20df40068b710a2212ec5828b2b9b46121457fcd0d102b2ebc408c04723491fe62888513161d021e2888513010e1fe458785150a260f9c57847f997d6021e3fc8639010e0df42018d0c882711f4a268b9e810f1fe40438493097614441be8810810f1fe42098815010e022c200819503260da40068b7115b210dc24c83a50a22236c0cb850f160a2bfc23e815f173d20563fc8369001a2dc428a85110a1e062c0c6818f11b62bd440a8ad9086e12641d28b0508fa2e7c0b28affa40a141a56cc6fb085612b240ac37d0ff2144424984bb10232b041db8d32810f1fe428a851115ea2044249808703421c0c21b40878ff2204424b849306d2144428781a5010e236c40a8aab89762b0240ac50f076e2e4c078932a90231fe41be8b71102a55aa3fccb7106fa1fe42658811102b11f46c0481196e21fe456984cb0a2a102427d83e715da2bec23e8d850d56335a3fccb710a2a1fe4201840909f60f9c6898d8915f51ffe00d802d02091ff600b930a8ff300341be8d0d0fc3499c5d744138826) (q (ReplayFast.packedGroup 6 0x11224fac6230c4a241a454d343244d0b9e0a6869b062d0096012851305ce254a42fc85f0f520d4a173c0250a22144c587800d115226844fa8a1915562c4c641930116360b9a555c513004a00344fa8a19115226842888b0f15560c94539869b15fd2aae34f8513004a00344fa88a9134214445878aab0c9e188c57fcc8d15b52aae00685130abe55ec5888ce90c06338a4fac5131152268446a88d70a222c3c31a86e102f21b7432586490c8654dc58988d9153227d4555885f0f520bd44274aab91aa235c35a86b309d216b456d83e7191a10c420b841d1662295e021839d234927d628988d511ae144458789f5196122a628988d511ae144458786350dc205fc0bc86dd1152286432586490c862c4c46c91cd064e29cc4facaab288922a628988a915320cfc0a886350dc205fc0bc86dd050e01bc1738b1311570cbc8e642e78a26235446b8511161e143c34795532aa21c14523866b05ce2e22454c1510a26235446b8511161e1b84287817f02f21b741a388a916261a3caa98649143201bc1788b1b171219ac38248a98c6a4734197832d064e22ac4fa88a914ae192c321944511b22aae108953b0f910d9619691cc804b00940cd81a1018a0d9400685110a1e237446d89050cb61fac560844115c22c542f6953f0e0a18442af859b0a8e0e9447c840508611fae32d84bb23dd1a8657583d486fb157c308436586ca00941be865b08c51886379849d0859118e06281a10336143c382846306ce0e941cd800d117e2cc42af8611093330645564463895a135c2184453801a159c2b2860308c634321bec36507ce10c41d2839b06ce00940ca8c910342143c006953f019a03140cd86e102fe05e436e865b0f921c1434b8a4b06fa12a4266942508310df61d283670736292c1f386350926137c27e86210a8e157ca12841a86cb00940cd8195001a18d4370817f02f21b7437d86f50bea17c421784ab095a0dac31284bb149623e455688bb191a32442a38993158e192c8e6832f1401009601284bb08a6272c012800d0a1e1fac249849906fa46e41f38aad117e0dfc5558b211a1a54fc1b286110d42344a555c50f078a360459384790e0a13446d1437d88a61bd401287eb092610ac2738147029606245ab84df284e17b42f883a706ce003431a86e102fe05e436e8aab09f618844f0837c8c4323944428621113d0df636e817902fe1b84006863515fe0d9c1be802e95ff2b1c4c9862114c10df60068673103e02c420d855f235651d4313837d23b62b0ea4e8aa0955722fcaa9850c8fd7003421983e7155a0dfc47c462189e20c9c99f944e86ff15941bf44538c42114c8dc843307361faa525c565234a006c2a347eb8bda17c4006851111b62b0458a9475088215942af8ae128d62412229c025097618844e58025001a144422987eb092623e456047eb8c421fac01249cb8bea0e9421b48f996960f141df8cf090ef057c08247eb86d20034288867312aa236c56087eb086e0e942298ae107d2151c3258a1b05e6207e65a83c519351fae56088db06d217d421588d908a6470c325911f14960b9c50d4621804a0034288850f0c4e188425d8ac10c8619cc50d91db12aa292c1738b1d196a54fc1df842b193d18860128511237210cc2f6839b158214441be8b148307003431286270c26060a1bec00d0c4a189c30981830c060f141be89e118ee1884288851319ee33fc5a380e908c2469c60446218a22144c10c881f19ee33fc62880e908c2469c1f2437d93c2344a0c1c5110a2635446458d8101d211843f587cd07ba0f9460495671b5d009600685150a22144c0c1837d0df617e401286130c4e189422484a9073610ac0c98ac112aa12dc6a48d79190e03a423087eb0f9a0f941ef8c5f00e24d92012c6fb247a17c40068dad073610ac0128565234a006ca3a40258bda0034288862111b2159c2af80250fbe118cabc8ac286fb060c00685110a1e46e421b837d07360e942298ac10fbf1f7c68183c91a19188628888da88a70da42b291a506fe006c0524375881200a2012cd131b3611d45da80251b090d961b4855f08a5060e0c191b9086e0f9c1cd837506c90df6a9f86250c410d9621b83a523720fcc1f38369001a143c1be88bf0a8e0d94310c621033a12a21bec3690c4a22fc2a34375801a15942af861106ea0df46818d0d0792180c562437d8fbe2ab21bacd131b3611d423f8d850996369a0c1c00d06ea060c2b2837d07ce10ac60e83d51559060e00683750c4a1bec91e85f10bea060c2a3437d801a15942b3837d08c633dc6818d0d0792180c5fb44638fbe118c1ee8d5117be180caa147df878a0f0c6ca4463a36e1eb43e587dd2ad231ec5fe437d801a157c2b285491aaa344c6cd8daf078a11fc5cc8bb51b4e52245b543758df6303c22441838dea060c0c988bf07ce53042194183803617b438186f50df612ac25491ef0856469445f88bb11c2110443881831682133c06f84188307323444281cb03920624648831b10ee239444f84b703050d9659887052372197c1f9854681bb1bb43759532810f14dc29d83a5188d0036043837d16e20d9455589cb06ea144c57f800d1396021c2898b9e801b272c06e8087001a144c1b5846313960dd42898afe86cb272c1ba80dd010e003428987df11f22bfc1b2851308c72c0423188cd188d23e64e5837506fa) (ReplayFast.packedGroup 6 0x345a216c2bf18e9104e0d881b311d10fcea1c86cc810302040e98bf887bf4bec9df43938d561d9a1bec2ab0cf50da60e080770e3505fe024951c828f007cab84081817607d40408bab000e16cc5b140fd8ac24f4206ec14701f902869b5814124662ac40b74087900a1fd2025c3450bee1c12012c1b5014e05c2006c0dd0a2614540128af10976196c043899b001a18d4370817f02f21b74576804b2a56190c57d88ab1421012e28a802515da03742898af10976196c05083a1010e266c02588c51186144457a800d0c6a1b84287817f02f21b742a3836916362ebc1be8afb240a1fb42cc8af90c062ed21bed1cd064e29b4108944486d32bb44cd863500de19241578afb0cfe473438b832d151d0d960a58b4e830700e49f540dd8142009406e851515661f7c02f851315e200343398d71103e253c1768a4281bb012c1c240a58e2a51b2050c04b0a2a00940508ab3102a009428a80a1156600344f088f881430094043804b0142029428a851315e20ed4461851115ea196ca93811b01ba2e4c3508baf007e33b490187bd00e20fbc3e683df172d03760238104814b144c28a84bb15e1028601285150a262bc425d83d4810f009428a851115ea2b2c00680250a2a144457a851315e2230c462804b014a021c05080dd234a011c0b940dd918623144fa8ca10a8e198c1bd83a10976548a050cca113ea010c0509191234a12ec92e40a5804a145456680a5001a009428a851115ea012c20f80dd14da05cc34d89f502860c5c15485d70c9d037628a80250a222bd42d6814302e206dc54780dd0bae2bea06ec00d0c6a1b840bc86dd064202be42f86b2814b02cc043c515004a2b32025c515004a2314461851315e2144457a800d0a9215942b3855f010e0ed405280dd159a107c1f7804b1b5e369c6898c0318f61eb43db87b30f721d7c40984f31a6e0e8c0c18151015e13d4017847908ca36120c1cd13006e14544cd85150a222bd410c91d9288a0d94674404b804a14542888af5001a157c2b280dd159a107c04383b50ace1524025860317fa343401b8c7b0f6e1d7c0c1899b04324764a228ce306cb0c8c536418381662b32025c0a5004a14542888af5001a157c2b280dd159a0fbc20f8087076a159c46288c30a262bc457c84430fb61f743dc8831030602bc1b2890708ca00bc02583a3072633c4aa18bd886cb1ba437a837c8307145457c818304ae2a3a0c1c5151336157c2b28acd083e02442dc851502fe1b741968b2909e22bb206ec00d004a14542888af50c6a1b840bc86dd09d22b3427e84fb1336037457d8a8f065a518206ec0250a2a00342af856704ae2be4295824d139e4aec06e860317fa30ec0ee81f3148632d45d782f700dd03766d78c4118050296006855f0aca009428a851115ea18d4370817f02f21b745668417083613f427484fb0122266c57d80a5064e292c53640a5a6861ad2043c00d0aca14ac01285151566342447c4025801a05fc36e80250dd20294216836501ba021c2b2855f09be060c388871914fe0da49a484e9155a323420d89932a1202445944369810e10b426f802506ca03741b480a4830710b404384df004a0d9406e80a503060da61f38aac830710b404384df004a0d9406e8ac5001a157c2b280a50dda1ba431a86e102fe05e436e9349237213a43628aad08a603145638c8d08361ac4209809110ba1d340ab4087885a00943758365247a037405281830dda021c1b48463117e151c1f991b9018a1262231c71500490da6216802506ca037405281830dda1ba4006934f07ce323436291b90c9e1c540ca80c50e2e118c1b48b19158e1104484446395722c24220890086d310b4012836501ba104c374800d0c6a1b840bf81790dba0da415491cd062e4e421b4c42d004a0d9406e83690827264c4d2844111d50da6216802506ca037400686350dc205fc0bc86dd239a54245d283c9175d0d9605280250dd2003431a86e102fe05e436e851317d64d3c64686c513422c4c580871706ca2a62052c0250ff2060c376800d0a22237446d866f0e2a54d458a8ac109be11045708905018a272c05291b883070da400686250a8a150c01286f10dda1bac2888513161e060c1cd8ac1082610b425481930316066c08d895523720fac288850f160a12dc9958ba4885b0094337800c882718e41b4c025001a1ba4376862508260f9c1b48bea882710c421691b886d3009400686250dda1ba43758183073610b48dc83e70cde00341bf87df1559060e2098436804b00340128b1d06d2188c31284630dce0e6cab5842d237217b455c8b090b12060a231c0250a222c9c5824369963a009434b83690c42233424e88d916c20fcc1f385470cc6118c4e5449d804a003424e86970abe47d458488a907ce2b4a454c00d0abe159427486350dc205fc0bc8ad309fa13ec20d899d16160244454832714de292e10c94448c432c74012800d0c42159426f93171571188658e869706d2009428788cd0c410da61b5836906ce2d72310c8d9010e311c598854707e646e40d086210e091a5e012956a893b0094288849d1609137e00685650fbd127658e8025001a2c9c26f885706d6189424e839b074a124c4668ab916824d1c8dc86971662118c525855f082d2d0600685f114961f7a593c3e7004a2b4a58ec02516e92bfe2af85d895570bec36544498736)))) (q (q (ReplayFast.packedGroup 6 0x78e175930483c3258c4c1899112ed003e0f1800f000a078490d8bee840b02cc0b841e38de21bfc0f08bef17460ac41be41e1839a54a2073c41124cd003e0f08d99044a003c5f781e3190a00dc2ae81e11b32336c102821d01ce0a3c8ec87550ef646cc03b830304122dfc90985251aee351c13586250996038c2374205845e2fbc0f18c8519b607846cc800f0abe00dc2ae836d051a06740d0818f032e2d6c102822118ba0c0c5bf81f31aee149c31282af0c9d08be5f781e3190a336c147800f006e15740f08d9906da0a340ce81a1031e065c34f86c9043a2d6c102822123b231743ad83030f362dfc0f983331aee149c0a880f1055e45e210ecd8d17de078c642828f001e00dc2ae86f9032e4764aac875d1aee2e8c39793a7017a139460d8c5c801f2fbc0f18c85006e15746cf82930c32087466d87ab0eb620ec007869f0c75003e0f18c85052625940f08d99001e039e10d8c5c801f157401b87ab0eba1ed41458d8d0eb61e6c39787550ef646cc0f18c850c320a4c0f08d9916460a3419a80770606099c9169231242609ac16082c30b2616541178d4701ce003c204860927cd0a2e2428cd8843b2fbc5ad8cdb03c236641108c5d03c6321430c8293006e15743d583030eaa1d6c5bf91b3107635dc9098d470b3a23046568609214e36320f1c3410686078c14393571745078e9ea8d7703c651e46cf41e3868208720f0c34103c2367c0f18c85043b2c945d141e3843a1c6c0f191b30eaa155401b828b23b1078e10e871b03c631742aa8037051647643ac91e9043a02441b681cd040a07846cf87ef19b60c0c3578b7f242636346bb8be91a8d0a2e10e809106da073410281e11b3e06740d0818f032e0a2c66f8526843b078c62e8b5b043a2fbc66d93b9051e46cc3aa9286843b07846cf91fd1745078e0f18035006e2d6c10e8bee83c7336c1a28341182e351c0f08d9f0aaa2e8c10c8b5b03c6085c5f741e380f2163c1479287254a1d543ae91b70e5e0f8c04c84bf064e4e9c5bf8d7683c3336c15f8bef006e078c23e8d7727aa321446d86190c6a15542d6835d051a06fc37c83410de20d1435591cb0d9a1d543ac877b23d233546a38c1b18ba16441818267103a07844df42bf83c611f46bb93d5190a2e8c07884851b1a18d42d6828d033a1be40d086f1031e065c3668cdb11ba2d6c10e896f02d2317415583030a4e0afc4b848dd83c611f46bb8cdb0d564f54642855511ba351c60d8c5d0fde23e68cd93b891bb078c23e8d7719b600d435593d5190a18642aa835d051a06fc2c78c250ece21ac210856d0aee0ed46848d2891b70a4466d41e38aaa0d741a0834503c6317460b8d470b1e23745ad8c890f5a1edc5d1875f051a06fc46d8bef1852321430c881d0aea364a46dc34106864a1c143829311b5237610e8cdb16ce2fba0f1c8dd03c635da46ec8f911ba2d6a47cd3d5190a48741818cda91bb237438dc22317dd078e46e8bef11f2321430c80e903c632241118b5a83c716442aa835d051a06fc3d691b3103a088c5ad807718da078c01a871a91f330a45d148dd86820d0c4b2828705262e8c46dd3571909182623e84851aee132c6c640d78f4e1f6421f85e101724b5405c843f0f4e1e9439d883f01ae182404885ad0839231628c92f291874bbc14248ab8a5e1762454c43f29a5128e25183b290bf064c18b485d8e1604d42778b288fab02e4960442781721f5421348258d2a49a240fc52b102b14dc32748058e2e1b2a3fcc71715551fd60ee80b70bc6214c96680d884cf186418182668fdb0bec32e867e899b133423444438aae110a3efd43723851f761e993248fb704ac0d8932284d303a4134477f8df653a416e47198b3a0ffa373d0ed21ce0efc87146e19b220692351c1c9038a08aa34bc4192a42107a31cd437274e0ad2310d54f1dc112761e2849c8c3b15742a890a08b6b15542a7855922e516ce2a794ce8a8700d49054093806a1a8c04944f388ea120c72844df806647649da8092893b1a8c04b4453806a2e04225444380662e3a216d0f521fe108c87d43838a8214cc2ec434b821a462a1a4cc331a9635c2132c3430232360c118c65d05b5080e983816a81cb01242b48382800b330c118828701ca2f441468341068a00146278c170436086467a8d11168a163c2ab928727f600cc952875d0d3e1aac3978d1701322e340a88327055e0aa44b8842d193100160728005060631d45e88231051a2e341508cbe800b08c40028c7504060a845c6420381ca2f4465f828c801f0ccc04983310d4a06cc412400581ca2f441468cbf001e08c40728bd1068a0cfc002882f040600cc5a28205044e037c1578d1104b6345c2c885fd0b69080e118828701ca2f4468591d8800b08c414380e517a21dec132851f0a4a4764002826a801f08c414380e517a20a343aa91b30ef607cc64c82650a4a09ac133800f03ba080a132c77b236608c414380e5245a0824102800f055e110c135423181ca2f4414693a3197d03962298c75093a2c841468341066a0d0c19f84f319320afc1118b45044a085c26f8cc31a22313c510828927720d241a58231045e1dac3bf826504ce039c072861d0c36209224ec49d09e72df45c6449d893a114c63a84df842e5004661449d99320d041a18345067e26c417489b688c71cc441c920888a730a45c644438c32) (ReplayFast.packedGroup 6 0x252073c1c5038e3c746f88bff202900a611388e70602071429981c703923c847e090170052402490991b31d121d540738b831ffd00b64738c6b065a22b4277832f039207142d686ab045600b40ab88e30156228a016c8e7060215140e5802d038a071c0e48f0b1f623efc7e18557237a3edc01b8b7f08de3ef20abc1c518d607242d6822b11ce0c040e381571e3a3c8c8de8f110aaa00a478a9213114621548d9946b105e3c5c5cb886e805300742a285330a8214ec0144157803a16440e281c90b5a08ac04888e7060215140e585330a82071c29d855702ae3f2c7e691bd1f8e2e0c3aa91b324263f24014c40b0051055e4738c6b115a072c0e4831302620c54341830110ba131c406874f02ad217630f941116fd1d26448832d10f5142e63588890e9207742854749839607241898141062a1a0c66188e7038a2244449874910f5142e0e38cc318d6142c14382e505fe3f3a3a4c1ad09de217438e92de8a1731ac18088e7039607241898141038e3ed409888890a1621fc441870b05d20d3c3d3879f0f3a1dc4657874910aa4aa23a4c4eb1101142e0e381c51e1e07247da81cb062a1a0c1808c6b0a163fc43a48fed10c2228c204840f1fce3f8c9099207170521860d692de8e93239c3a4450b91ce142c3a4c4f109de2322285c1c518d6239c0e581c9062616b411580910262142c456870b10c1142e0e38fed038a31ac47381cb03920c4c0a085ad04561d24048813102b6238c055850a8e93024442e81c903960c4c0ca83150dea22243a48771100632bc40c88a507ae46e2661c1cb038e072418a83130de636925b5c13316d532fe059888d836e4c0a38ec5ad0e391ffe3ff888c996b40448f147ffaa6e072c0e282fd0ffe0aca658c885063e227a656cfe121ba32860fa8f549087522c4219462993f3f6c0fa90d0911322241278c769937037c4b0841a993306cca514c918336092a454c1b31151322e190951a990f0bd494c4087810e2162351c0b30b9e1a8a35ac4ef0d6932162eb80b30d4531de011801b00c931d617d81cb038e0b6416b86eb183131ae011801b04aa0192632c1af0249317e0d4918d17dd239e0a688e68daf17cc12546bb987619f432e82fe8d731aec36b86b897031bcc3758b81062d317613b831a98a3007438a9276989f19a4337870495832b1c4c984ef158107c637d81f0945719642c142eb94560bac77f4069807e01a24ccc32b133130768ab861f20f92c5e27684f1162d27e619389f8942f06b40d588f691cf072c0e4869b0635238e0d681ab10dd234627384e10d1e1432458c8b106560ca44cf48b1942e0cb44b5487991ce0d323a2c0b925310d9e25684bc803b007445888d110f206c41b388e3183a1d1200ec2550039311e38687da98833aec3018ebc98771c5433b48e391c6096400e4bf98caa2fe260ecc1d10f106e638b81b92355307600e8255183930a63879486983b0bd44584c19831646aa607c65d05b9300e10c937497fb06c4a514bf9889e45125fbc26d05652fbe193926c97d7062418c4bdf86260c540c486e923552f660598172915317844544bd188e63b625cfc61f173d2dc61e4911c91af080411548d191a212bc5b888d68d631c2c35848d191a212cc43c4159835a04d40ac46b58d0a1c2c35a4bb580f2165c1044baf83321c125d5c2af02112ea61708ba4909b156430c82690f062134a0e4ba58cba0b625d1ceb7054a41825cfc0e9060609ac8ca9212972f10fc8fb4b93876e108c4b191d127752e3e0a08312971b44fc1db83c522912e26289851108c127b614d8efe930727b44c1485f84da0b6416b86f310bd225e37986e90cf5219e0d882f529450dae37986cc85d712bc43342c385d60b0a1b3c36706d6044408988972386235a5c0c18923552dd60db835a96e3196c91e4b6b8c6e47325b3d107222211e48764439819e10e25b1c2fb0cba0d0c16d82d9033e0474a61870496c318b423449ed865a07824c1c1e1130627b25aec4f1132d2d6e347846e969f2d3c14d82c2969f39d41488e5e89af1c1426b83e28d831b1c3608704969710248dc4b478c9619f25a2c14927352d06190938e964f15f432d93e2825f04bc3d14b2386ce0e849ff8bd28b3316642cd870496430e843339140963b157c58dc6250c9d2c3e77f8e6d05263a8a57ac5d50b8e151a53cc70f0cfd26a62658506931f192c2b54981931e26a44c0832d14f126a618f89a89597182407d810c95671ec48f485b89563046c5e94aab8c4a11ba52ec6fb0dda19fa1fbc0c907ed292ea6394bf1ef2152c7bb4a118c82191c2a347ed8e2e1fb24ebcecb1d82120c76949cf865e29724dfcee109023b72279c4f31c9a11f472a49778ace0ac43274971811a106a4b1c03506e5241e1d9853508012416a8185b891bb197416f4509a586142246dc03d00c9119e1b383a1023612a4233854691833d8488782b11d9520f618189d704110fde1fb91b88f2f10249e84759806a01dc04a87290e6246cc3db82070a3e0dca38dc6c915fd17b62f693828c771c3c36686f3116d181e358883d0c0d1826333914a8b2b132ca1b4593864a097c9ac879726a50d2e1a5927c8a4f169426883fe87c7551c237437d8c4a0cd6265846e85d70a4c14d8e9885873b4c1478ea885834d9c3d142bf863e4a72117c2eb29410886099832702b50876296853d0c9d)) (q (ReplayFast.packedGroup 6 0x44c0d893790f4e061c5bd80b9139a093c47e4c7f8dee066418b4c7998f231fa642c2df272531fe28b8c7798ee2b8263cc4e928ed31de57384eb15a513be28b8ae715c213bc4cb4c198c2e1864680947b18f12f3e05c92ec970b1bec37685f50be2317433d4891970a22424bcc28d19c207d45e7493192f22612486c931121a0c844874b8185ee2e0499a82db0dd2306263ac717183208c2638c4b71295200630788008b9316fc2e4854698d700e49934c5d8c96190c2a34c579a9630ca62ac0ef05520422615d44505092e0e5c1811b094d2f964b684ef14352f1677c91771db92ede1f3841c972f13bc5cb4baf89fa050c5d7469b829a1a6c9534bb5829a1a6c9c4846d062d05b645f816c975f06d49354bab819a00ba5b5c68716d52ea6056809f11452e6e0548d1e972f04d49418d671ad92e4e6a5843500bd2e0e2528c330cbe0a025bfc251182d1f063e0839496c71a3c3664b538df61bb433c4b4b85e212cc08994ee968315e4a8f4087810e2fe200ec01d26fd284600e8a1095eb007457a4b31803a50e20c1c01d03050fce00e83f2953f00745984365803a0d92101c01d0405264600e930693070074a8848ff803a54c2473c01d2a75239600e928a91c7007496448e1803a554a46ec01d258905de00e817691b3007446c48d5803a23fa466c01d18a9030600e80c084df007413748c9803a48ba45fc01d265522ee00e8a9e916b007490248b3803a4352457c01d23a922b600e91b0914f00748dd48a5803a463a451c01d232100be00e802e8a8f00742a348a1864a4d622f3c5e71789227e8ec93b518412276388932091374b5c2c54899878a258a44acebb03ea3982449c1b129dd00a6014841a86e300d41b84891851a2fec0fb8bca910f196c25d9442910b37940fa8e1c9107065c5d748818396071c46e487f8e16322a35ac32d0d6921f63858b4090f715545c9487580762eaa439c347130521c60628b4a90df1c5c5b142678522099a436c1b32a9921860a28c5c894715f425144cd8c5a1332145c559051516ce2ae85b281fb101407e485d8cae54aa1fbc5f107ed21560068b9a907f003467d4819801a35aa3ffc00d1ac91eae0068c2a8f4b00346544791801a2f923bcc00d16a51db60068d6e8e9f003469f4749801a357239cc00d1ae51c760068d208db700346b046b7803a08b444492788d6710fc8f646a389de47722a0c5130f2114ee6388bb6858f0cec163450b863a264209ec13d27f113fe0d68da88053107c27e8400803722fc00d8c8500510e0e06291b886eb13fc012435383661ccc39c87710f4a214c36d83548443003462b415b801a31fa00dc1cb039200a492d801b02b6227c110888482b722bc0e581c90052496c658801b82b622541a983750046006c59e43759112071c0ee8de686a700a40e281c9012208ac2eb88be82b731d44578885117e072c0e3860911aa144c0d681c90052496c44f8133111207142eb822b012202ac43880b702b61e9c5d4834c82b700a4444833d0396071c3a6818702b6043c16f84e925f9088619187fe82af0034669402991ca00a463581570a8222ba0abc383044202ac0ab83d7005231ac44f82590a1616b41ba88af11121c2c1a988e111761e942f18589107e522a1bac375295222ba1bac687115e071c0e2850b0b5a1c2c96f835309d21e8420c884907a61acc3228481119908861c1802918d6222411681c50392096c35185cf116a08ac048822110fe221c436870b016e4ad2110c029111208b4635825b07061a8c0e281c90b9e08ac04888b511c608844508873026602dc06a87350e960552110cc6b00520e0c29d888910de02dc44c88e3038a08b40e4825b0b9e08ac04880d50e6a1d2c1ba82208a7731ac444822d04b60e0c0e281c90b9e08ac0488c970f4e1cec63588e311121c74438438398ee09646358889045a096c0e281c90705055e01481570a7623942a0c321113d14ee63588ae83fb050c27e802482af31ac45788e502ae1d240ab8885038a072411581570e160d4c3d088490a7613a43d18763039614cc2a081c7230631dc12c85d911ba034c44481c5038e1adc44a81dd1e1e3f9c6f38033080a3fa40fe8fe30aa2127235bc2f505d221d21a9d4a906a514ee3858157005207140e4853b0d6e16b41158749910a02cc45f471d816e0352303cfed1ec617960fa91108a7731ac444822d0d0a1a1c44e887d0286226c35184fd2716096a0abcc6b0052054445a88e5115e227c0ab84f11199142e444822d038a0724a09822a87070e0c263c0df04550dd627888a682af325c3d088490e1604cc0e281c916821c74594402991ca072c0e48313028200a444240e78ef22032016c035277d00a64448c6b0396072418981410a16330c3a481dd062a1a0c4738301038a071c196832f115a13bc01680290456039c0ab84c71e163c546e7921311461db4207872f1e2200d41ba44c7865e071c29d84c723661d546de8b83292e37a229dc32d065e222401988a30b9e0dd4459872f0bc61c243ae8bff0f56181a263c1c70392378c9098dec86eb222411681c70392173c12d80d31842025403c8fb882af00742a285330a8214ec1ba40e783920cb40e288e7115a13bc197888903960c4c0a08cc30e92077418081c71f7e3c746f880770066039c3aa875d23661cbc5da922d10321794404877510a6) (q (ReplayFast.packedGroup 6 0x13742004b51953e1392188c31104292d3603c89c2820f108c083409d818200bc238809d16930d941f7808e968705240174b41828a00ba59ed119227d2ccea22943685870b0c7314b2d835e0bd49658c9895972ce4a8a4ab584da2e024eed2410b3e106a4b7c3a107a9231e35b824a80b7016c02b81a4918706548eb917f0be210da129c8c3222a231c7b381f51fe2014c4b781e905fe3b44129926292df014c673801b05a23b4401d926301b603843e848c792de231c7f8496fa43643bc1118e31042e410494b8549007a44142ba8035078a258c3d687b70f5e1ee4398871f1842162c069843f00ca0f6c02a90f8926f03840d248df9ae211b2463c053007a230caab824f00c9230e1558ed0917f009c08448b580761472453c8a7116a3bdc2428ed8916b11e423d8ee0914f529c782486f81120692434c65d200520ce0d682f10249208e05c85e1243d20060db92808faf0ff41fd85a509c51f460d289910a391f0632d84bb0cfd1dde33381211aa62b2c01780c102920692003c007264d1d460038c6a8e0b001c5a0416d800e05b237ec00710011b860038c4e8dab001caa44599800e166226bc00709ad0f8e00383e28d83001c36046a7800e1b82344c007263518fe00388c28097001c0254629800e4c72132c00704c9170e00392488ae3001c5b4407d800e01f2294c0072a8d1496003953e8a47001caa8451d800e4702061c0070185146600392ee8a2f001c9bb40f5800e03d227fc007117d13e600393288983001c91b448b800e491a22fc00710d110a600388b4882b001c453440d800e1b521cac0070e09069600381a4845306b4194953d09fd074e01c8b3c817f001c0ae91c08177001c0e386bd0d86170c9238546810314dc31492bb05bd001e003848b06da08a40408b2d28b21a9c5b980bb03a6117c0fa8b32810310a431f848b06ba02fc04085190a2e02ec29481d30a9e05a42828415249a03bc1ca8be10d1230145e4840d0c3e15c425e84f917b50e561ca80ba881b122c344847517e508a629180bb04520e560fa845d187908a624583950aaa156411488df16f108a605f808102d210341148d38881b02fc0408c05081a302a1cac4290c7e122c26080bb03a6348c5f0836f0f5a1ecc3dc91b71076149428e845f0846302c1ca863c8a4b122c05d8d2303a60dbc3d9883b0d1214a426080bf010207dc5e68c2f2756302a291c6fd03a62cca1cac5250a460f8400583948e03180c8f946fd891613044b2463f8c7e1f5c37e463f8c7e358a37ec63f1ac61c0405d86fd1aea19cc22f81f719551bf624584c108fa185c90081d3006e2f9a31fc6fd0c7e1224380cd5f28b22e7237ec007017614745aa81f504462f9a377c1dd0eed18fe28c8b010e0212bc245836d0dde1bf431f847528a22e84157867e8e03130428c8a188a372c4421d8af08917122c437945c891736d424544efa78e2ffa245c48b09de089c5a444ef817e0244411448b92de34142b88cf319fa122c67c842309de21bc68d8c191a2a154c27c87010dde146c05d8611077e24da27cc58f08461c04377851b076a02ec30884f90c06231c3a887c10fa2002c1f0448ba922314c05f8081091634542c8886f1a362774417883293bb524462980bf0102122c68a859110de346c2a981c108522d244b78d050ae233cc2778c1923662074636856d0aee08b495d8c1e93874a1c01993c692df21bca4249378c062ad2437c93710de02ec22f86ef0dfa19fc0fa82ad17a924de437845f0ce632740fb80ba90df02fc040945113c2526401f91bd0aca20a41c380bb18c2001c4374931871e108ca5287bc90df146428d8b5f16da2d445aa8b5913ba2d32419d209198d10a605f80810a2e146c21446f7847608aa344cbed28b22de231fc63f1a362ef423a94591b1518fe241847718fa2e42287c61716dd13be1ae835f19e51306260845f017607d414384ee898313042878c95177a03bc14380bf010225bc0038b72898313040e9850f050e02fc040829b17922de4077800712de2cca287c28709820a3c277c0bf0102074c294800718262cca260c287171602fc040800718262d0a1fcc48904be2efc9d0433985e60bbc49b41038076040a171d4930801097e2448720847312244e1420580664eb20ccc63f0a4a48220c8c931132902fe0c884e90dee1bbc36880bf0bae06460c8820503322c2a102c517162e081427589a6840b145c58b89a2833306444ce851718b5064605f84e903220664102419f887e2bb205fc4e90dee06440cc80bf14ce067c2778c0302e1067e37b86ef033248d410d86d0817f31e450580bf04be23f205fc51715c21a2428d8acd0a322b6c0cf86fd04b2093c12a8ae5139a2a242f080bf063a1c3417782e328c628fc3cf87710f2608e49ae883284bf146c56680b904be2734126825115122b94386843f190e252a12fc51b159a02e428b8ae102760ce463c8a0b0a322b6c287825f04ae2a2418e81b305de0d343d381870226252a12fc30104be31e4505851715c2146c566819f0dfa2b9421f8d5f098235043bb83f907f6076c29e802705063214640425f98f2282c28d8acd0dee51ec63f8a6716f62a2412a825711fa2b9421f8c8104be21bc51f4b7ba8f631fc5338c79141613a437b86ef0a32145c5bd8ae72a321b3a5bdc3370a2e2b8409d851b159a146456d850f1296) (ReplayFast.packedGroup 6 0x9c297846e8917076c24542c1835e0b026a9c51326952c8e5919526845f178c1174129822604a2590cb21186512762a7849c8ccf199c6a948cd80362332137d29104dd059e0b381610ea136d62e5801b11ba22ec2c14a2d938207745164db1a0ae451c80791590b2e45426d7c271056509ee14d8ebe828b051413d4dab98d614343198cc70a8d26fe4df8eda9b5341248908ff92236165c8914da59b4a3ab26d3d44528a933a67988ce91f25369623a8eb499eb33d420d438b87163e4a494c3bf078a3b52392c7251251368e2488d2a9b3f04cc9b14d919b22364e6c9832b065a25b26cdcd9912760bcc4fb4d9985de0bd4490491d85ea24726cac2db252222921a5c3d10695364e4fb832f131936464d38aa30652287a6c7ca97065e262a6c6c6311af647826c5d24309cd238e94888e29607084c2a3427b803609ec18c491381ee0692486c2f5121a244a51ac8a307c612b2495d08321120edc842427584ea0c52494c93905d224a21dec2f505d224aa1a8c3bd21320ee48524237846e0d42060c01b018124f638a8678926b28d449e491385ea244c49a497f92fe2c0c4fb832314b12c0e581832913d525fe4c68b0312fd36164a58d8515112fc66a38314835b06b45f84d8993ee248450f89eb03620c845f84d5b958e2ae453f8a61295628043438637109d250e5638943157229fc6ad89929b0b2b9c4cb8d5b15a52fc63858bf099cb25644908ce512a1360e6088eca93f32c2c53783211525213e385947d109d0c5e3698b630a0909ee108827b062d278e4fc89e2939f142c4e74d81914612a2531c31f14c535f6044821487c703d41f14913863e244a6bcc65b14f12e5612e8cbc918b23141ca4621972a0ee43104d7791ce334c35e839480b7016c0f64d758c4a0ae26b9cf6112ca43aa664c14319912f560da80db00c2018c5ea4d6f81fe04040174d6d82264cb26b5c053145533260cb8883028233226b3c771195d359618785709ac7503c8f9449d806a12725f2cbe51e863c3c0fb8f6497cb2f940fc81f31fdd1dde1a187769ac314945144c958bd217ac64a46a783262e4435382b8994332847f04d5f8aaa540c2db4d5d806613ba6aac03b2a1d0ef61e183bd212935469ca83d10b0535362f485eb18ba2d4a245c28d0915352630891f51859315e62b8608969706c45a54d4784ea09e417f4be59f9e07d48474a13803605c40b9803b132110b6216910917ca284a5aac8a516aa06926a2c193011e2292697c1931a5e18bc16f4d438116048a6a0c9910d4d34fe15c8d3b88da0baa690c66b1a4134e618780f7050934de18c814516e60c52699c8a715a534be0a581490d3934ae1a188a5005e069407b82de9a530f445154d2385724a041424a3585da28d2523cd23125a341c5234d25948a346c08889509473250453e8a391a4704444494d218b32317268ec91703ba24b268dc89312a12e362068104824713040914ae195c22b4c276899696e30ef41e490aa967b2cf45b88b8d22360efc8984b71a8b60ef45b84ce399c6272268bc54f28120dba647c03f191d34561e191d29a27198c2c14c858cc63212688cfd11e8a07d48504d0d83ee07e47884885910a3742683c113112517be2f794e89a0b141c34b4d0386820692680c01b14221b3267fc6f119fb1c0c3084cfb8dd650ea469cf871e263df42a581bf0aea0d844694cf987a619da67bc67913c219fa67ac40109a6107a679c08b06ca1002678d14322520eec8b04ce99e363e0c2cb8f8c99cf3d742cb8f5a87330e3c21183988b2f165c03d8423281a0e3a26ac4d50a0d338e0ee8a3699bf169434e4cd799ae0ef41e18f6a87170e2c7b74cdd8686151c3328519257d1f9621193bb0fca111a66dc089005d33062828b630a19244e486891298cf149428c82b888cf319c2338cc08cf71bec376867a999b1bcc6664cd79ee60edc7c14cd391ce19da666c5ab0cc933262cc869c8a7714ec6d88e671f0d331e20d841f198b0fb42834cc38a7a14d41e989dc9963160c2a3431b828a0694079831a995714a491d48698e2e21a25a1c05b03d121864308b42995319941ca4c9d8dd20c6a64ac1f114ba317417f45098a1200ba614c65d05f230a2645c70f0a4507be24581ee970705d45c148c5918a198c2a34c8199022a4a481c4b3120532161d08582990324ec2598a9898ff132ca474c7d81ea48ea63ccdc51b9a11f46e44c6b8a1a26a420d46658cca19842a34c618096284262dc5a50729314e8cc867c989f19ac3388394987b19b433a8394985f006c4568c04983f45dc76546e78dce53d488183bb21e5306638a8c5d1827239c33c4c0b980a1bcc6144c058c92300e38786cc82df06540c6816e97e71bcc374867897db059c0b081a497cf3c4478e84791e312f867c28f6b08f23e02139c273005d0e661cc84468247048c0d2427b84f6151a59ac2cb166900062a7842300020dca5edd4430cfa157c4734bd5932206925e6c04f1d392c6e2b28b1a979348ac6104bbf953e2d625dec36509c52e86047802e973b18cc4644b9181e6048a5c5c03328552e0669d84b896f72dec25a891112b20cb449d4b7b93422a641968b1286d330841b4872896f30c2c1154b738a320a025b7c1bd037e070478b82171f752db64e28a8f29c628c25b4c43b16312d7e21d899a89bb13745acc5a50801136e26d888296ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x963c783b507a2018c17c821b23160a1c07080db01be0964069801b191e01546b0840d005e01c43fe815117aa26440128fbd0d4e127c20493d10a922b4c279884b09be3752425c84b1ef52e7e79d8f711e522e7c7b64fb9a59e45c26b0cf3123160a1c00d83b504060ae4079802f299234868f88b4fa722398a279c09309e5212e7b984771ee1205642587b506de45c23c7cc8f07a23a2402a926304361e3c690825b1ac2175c2ea82ff00362d3c40a86710bae2bd458e8525021a479a5a7c65d03e23cc47dc82c30596485c1258537032a4f3a161cb4f05853ee6916853707423ee450a522d8036485c57a8633245a3114950846aa45b0ed41cd922b9dca410673492cf1dad358617f801b1ac219c48204d618cba07c479888b71f8e485c6b08a0aa42f0b2c125819523be0c64a0a4d61969e275c5694d218f1e0f4438a860d0b9a358435d499993322a34197898693330ca44cc484f86562b9a3c7c21b00aa498c744801b0b5a0f4464782e105f2462c690825b0f1e18d4325866b0ce2192478288b90c8623241ca83a11f8e092c341923b26b60654431884f17a74e4490b484f909e4e44322484fa722213a3c7c2b903e23cc4125819503361e3c9e9828517a614dc8ef4d2185f2462c143801b076a1c542e785c10b963484669940515a63a067408ffaa43b2b6c259894a9d034b3c73684751d024dbc73552178c8a47ee73191fb240f11d47645205999205aa427cc810826213c58551fba1da07d47f14d218e2a25bc69093c49c6f39347b24e09a6fa2c126ddc70916152b566dd933706dd2b266e291d9259e1d543ae877b0e5e025471b82691c1123ee833826921d11d163a28ac911f610fc56a51f1a59e3fea58fc6451ba63d947ac8035163d3b760a98edca3b337148ec490787de0f9c48351319cda4b3c89881f51ff132a636186bd195134be16680f3059e069401785991a5e0e528f3c5f92705336e16680f319b606926a4cd490835478e1ce83e90a8d17460c985d096ff2dfc1154bcf91fa27345e78acca3bb14bc61543998c060e628ebc0b31185475696c8518a3a70d9427351cb8cba34aa8e0c66d1a560bfa8ded3d701e60ada8ddc5a3042946c632e82df05f2519494b51a78dfe1bc433b51a18c961a82666c6fb1999466e14192d90ae146562c89208a32303cc0174913914612a41e884ac81e703cc4894497893e125c1ea518f807205740b18006a31b14b410a517f8dfe1bc433f517d8d7a122c4594b0f8cba19da310c621161d41061a2855f1f92410410e4b1196222c228a8c1e5145524e649c9150a2f30b7c0a4948ca2af31a429e833489b7136c1f15151923e0bd44f8514ba6e6189c681c0f701e6340c13f51498e1217842a0514798b60ffa3a2c8fb15aa2a14564870d0e89249617982ef05ca24928a2c55f0bb222cc2bd8d76a2871c3c33c514183ca2bd289fd2bb0a5614dc24586bf0c9d02ee9cb92bb0a6e02ec514493985e60bbc49c512f81fa435445b511d8c9e446e96c852498b7168462d51198a0e107a887cd3b161d43ee5558bd2a1f32d646168522a1e74fa44ab50eba9d22ce286ac5652ac916962d085a51879431e265846aa14f16445e4490787aa241c62284d10e0941868be8aac9dcb2874aaa88ee956f06d494049fb9dbe0edc772491d867224744f74941957629f455b89fb12820cac6835057a88e4f8c2fa8382843b087457f424980a609240f750498d7e3cc20f7c52303dd410642e88c91aed3bfe5708efea013006c2144b1fa66e2c7a3bbc77703961822801c4b314313ffe34882149fdb124417f4fe78e8631922d1c5a70b46313a7e5c2f312a13f261a1865d0b313f1e29593ee9f87174c6094dc5806e37127e0c70f18253efe21b85bc99530d0c6544fbd827a2e864c88ba0925f0bd4174892e8a13217459844e586ca139404785089f77174c6bb43fb87fa0fec29e8c2a8d8314e43604fb9a4760baa7dbc30b27fa0a12137c65d04dd3ec629a852d0a7a27727cec6af02a654b27c2cd3d15ba238a638cc7115a519ee62e867a9623255c2598b109b77259401a8dba9b8b00cc6e24c2f8a72160c6174f818a72160c2144f7d91fa2b3421f8ae49ef305046be49818c0626027b3d27b18092efe61e8a2b16722efa798c6f30dd219da78ecf1d182d38ae88690f51c561f9487d4f2398d6107a78ec2e7291d31fe20d8c7f083d3c6e1de8a2f05da25425afc1b502e605ac0cb86c11991264e4c98b5f134929461968a509e3311b41594d6b803601946b585469e2b3bcc7694f13937e4b3caa28e749aef1c3c6bb40fb839203ec9e9820f005d3c464be899f0642262a785cb09033e2402782c6711a413bfe89792cf1f3d29b621f8a6c9def448c9678f929db3236421b4d0f806a343a76ad21709153a8e4498aa09d3b4b3c88b4e998cca238a455c53d11553a2600c924e9ccf39b496789be9c9b3b3c1478ea49c630b2c28c8db49be3206c8d093e09bd300d4a684de385364b3a2e8c18b02d500061df80008177174405d47018a961c025b5c32516d52d6e3458b5a845f06c411742038036080a094c1a902510d2e1a5805e9b930edc2cb40818c620202586c62718551a560228b0c84eb1a5413a48b98c4e22e263ac2fb18e936f601b93808b93006c2e44d39887e4a52251c62f1a71017602e84a29b6f132c201852d07fe) (ReplayFast.packedGroup 6 0x11b44534999a4e2127c7fb89079fe6527a24fcf2f222e3dbc7b585971ed90d3610d806300c2006c07080db01be0d34101840d005e2334a4b8991004a023c1ea849f265d21869678f9108fa3e6a24fc4bb093d0d3610d834c909f0f542b086a08faf1f447dc8f5e8fa31f4496790e321ca3f8c2cb90368fa33d6c7938f591e1e37247ae47959d2239ec76185971d891a2e73f8eed085b07d4734434d8036018c03080e101b6037c12c8025069a0f4c2b08f3103e210dc2828829236a101434582ff116a322c6a281a506ca170c43082ff0f2a0b2c1618a151b223c542164795a72219147b48ef3133a1e1e70485e59ec61794742468b869a018c012825901be036c00d83d30a0a20a40f8806101c20a1c17c878f25d600bc082812310b60ae409881490b8618fc14287070e1e14dc309924b272219146408f691de626747048b29040a3d8a282c65b2a4e480c897949a869b093c1a6446996225354640434d84b2006c031806101c2036c06f802507aa12ec33a866d069a14143c385d30d9e1a3c37a868b115a11a45158d5105a20be43e88d328f0f19b433a8599003617647e3852f257631f43c382ff00de470445380270f2a1bd429f8433261e0a0c2704795803634bc270478780360be43c7849f005e04142198b45057217ec31f450580361434360850505fe01bc1b281a5059a35821a6c66d0cea166400d80e101b6037c2eb834d0832127c17f878700de1bd421b8b55004e022c26b81a5114e0b34270478781b6038406f8419093e19b433a801b04b20e54a6192552382009c62483ef261e52b48cd88a709c30b0c50a449f80360be43c78d43005d0d3600d84090a0e0d9404781a5005e22943c782fe853b180c5884025804a127c3ca83d1053a0154032803924c63a240a3801b191e0b840b984e107420e6c11582010a42168c62e8a11005250a417f816b0c12069ca46820b0f0e2a241a6879f0ee22f3a3c3ca0b109e2a223c2ca8515ae0cac50244e18ce2138412d822b23ce08ec106820b189e14943c28527086a17b643c8f7d22b513862f68610853b01543ca80650072498c74481470036127c338866b004a0f44647829d0f0e0bfc115823b041a082c11f948d189e149430482df03261e144838b5b14221afc1ce87d709c1241e440864510f348745694785883e1e14824869c8f0f015464783d1004a127c3ca926300ca00e414e8e89003619c41da82e1050e0be44c786490c86462c62888c9189e08ac106820b0d3a151c1d0839d280a1e1474087448f0b106c483841e853b006c3388635076a0b8412d8d4b0456543430891f50402168c3828d01192a17b462e810d18ae31fc12e888111a20a743c287870ee21e8c43c89c128de2a0a468cfb91cc522064cc89f112d20cb45074795893e0f4402a80db01c2018c3ca82ff11a204840868881034a03d41b290fa91a3015424f80df01b6038443a88d0983f2a244a581b1164353b4092487580c6080c206887491a3093c4684ad595a62b845e248d19a961e5406d80e1116a0bfc03180df093e00941e88c8f00aa006c11591cb19b6009c046808908362344a0284e189c22b845058f7515a6307c8bb8c1091a31414a0288d08f2b037c24f802500361e541d08c5d0b4608aa3cac0df00c6127c157805501c2080c15186430c920094647898f050e036c1e88c7d049e006c1da822b0b46151c1ce86811e3a106c569921d2a0e234477f449f804a0f4402a943d1e62127c17f865d15aa019412d8039164251a43ca8121021a478463582de8f2b00941e8943d15aa096c7988b2128d20154032803924c607c424f82ff191619743ca8c6b8a4208aa3cac05500ca00e412d8e8907a2323c2e882df050634ec29b91df049608040b989010f2a13f4569479596162a4c5828a6f13f221fc3ca92bc96430f4424f8ad5037601540328039004a50f412d92631d12051c0f88f3105fe322c647856b045608ec11e820d04162c8463582cd050634ec0d28537029e0ecc9508ad298d70b0c02a806500720f446478a0b083e31ac1758a149aef04241014ad5849e352c070849f05fe015403180db01be0094647801b0456472c66d8027011a106c56a8d618586282a56ac0630211127e012805505f2127c93183d1287a015403280390062096c7448287191e0ed411582b904164f4c14282eb0c262b525eacbd5169d2b5656a8bd5a59e4eb47704ad59cca480473a484b9f5e3e6c3018fac893f038406d80df191e00941e88f3100c60be42b58055003608ac3c7802f0426023404488e70836048c0d283a1093e151c31982a105d62b4a3c7c40d01e60ae2012c3d100aa006c3c780db01c2018c01282ff0cba212c1278d4b23962f4c3388fc90abe037c00d821b049e142456a4bd3804e45e40d24ad584b219c47e48aff0abe064c32792a32235142628485791aed212e1e8802505fe197433b878f00c60154070801b01b6093c6a591cb2302009c3bb88b701be323c084820310960b0c1668d3b10b60694569850701161062425c027021228543fed39113ad00963c7806301c2036c06f825901a6006c1e88c8f00aa0ed414382f923160094157866b0ce2192478286430546080c1d08579073a3f1c10d8c7d0f922f4c3fe47c997ea1f2468247fda3e24e447938f591ba63d9403b854f15a9009600d83d103e20094279c5c51f75)) (q (ReplayFast.packedGroup 6 0x51c06a825b26e20cc415082c5050e006c1da82e1057200ec932925111ca463c0de822b041a08fc3a28f7d076a0f542b58d6b0cea14a41a7c8611c7506f612d8e890436092c37d86ed0dea50fc33b92ad0a5e12bc23887451efa06f44d0886108a2307430c907286630ff429685a50d410b162868a3f05710a8617c80fb1d120b147b385cd05f20b1438780fb1d1249ec3678f6705420354012825b26e20a1c1da94f71efa4102162c2c501aa009419883d3109e50f2198c02501f60be406a82a1058a11b46998e89028e50a4286850302ce05ac0c6920d066216f41fd4331a84e2d5c3498284858b03ec12d80d505f23a24162803f07a607c403286b7236a014c297824b04160a12162c46d004a03ec06a82c504b64dc415082e1058f229c3a242c584b64dc417c8e89028e50a4281846d18620a1429e862f07fa139a0a6cda9259e33a206ac0fb1d1203542eb80d70bae2a1ca8540d785f23d9a06ac2f901f6009417080d705420b1406a803f07a601940f88053009e28ac0a68715287a14642e4414d850e3a2412d8bd90496086c10c820b0c7e0a14383861327220d3a06ac14d01ae0a84162846d114e097417c828701f6006c1da82e10b9e09445ec856b083e31449ca934d0376240404887511a8e04c446889b9016e291416380d503ba0d4c548414d81ae0a84162846d114e0be414380fb1d12051c01283b504b62f649b881bb0662107c20b845d0ea20ed41ea85a5080205345a792cf13f245c2198c46d114e089c10d8697176a30ac3098bd51b8a2d3a162c0d7054203ec1438025058a00fc1e98411081e100c567806503e210c412d80530456082c34583312662191458886031c5e43f42218f64866324241988b1119020c84300ca6d11e90cc677e8e6d0d5639542219154858b035c15082f9050e03ec01282e107aa19d433682c507aa19d40a3801b076a173c12886110ad64e542f48c511a8e085411580b308160cc42a0cadf1cd10cc69c887d0858b0f542368147076a096c9b88ad702ce2ca48208f0b058a3a7476042c59d12096c9b88ad702ce0544236825d1e163a7457e81db2496090c22f85370ada18fc34192050602069c7328edf0aa247643ad87570f361c7c198858b0e1a528c30087a30f4e1e2c39d82c50d66290c2a08af0858b23a416288f2965308ac014856b19852bf6204821b13312b5e2838c312722398c425d2cf1d8116fe01f83d300ca1adc0f880530495035e56b80fb00360ae406b871524a2463c42583d306f250f42df8cd29097173c20f40d781f60ae4931804f24ca2b5c1438147003600941da825b045a4dc49288151231e035c1e9841f0d2e175410d94450496232430989a110963da48b892cf1ec637a46e949a190a2268456fd2cf1c7526867b78f9b1bd2375a428d125259e3e52425c84b10a24b3c80086ad1213242458c485190a22c643568f351e820c0c53a485192121ab44288fac9213242421f8afa90a31ab47bd8f351bc23d041818a6d0939212e7ba85b3259e3ccc6ed8f3f0606258c8e7923081af03ec0129251231e096c9b89263009e499400d82e115be0de40f88f31049628ac428821b041a10742a38cd3291e184c38381430982069c06b834f8c8a2c4464094f31ed20d3c3d187632662180c8888e2f03fe120410240d7a4ca035c42589a10d5e2bf45948f9303ea402a594c60316312bf6a5a8fa11ca645b49de92869343403c7cf81f522cd212e7d1916b03ea404a06bd265162232041aa89f910962684357890901ae2bea4d0cfa90d562c4c259895890972bf4240884b134245ca57ed16f1f4e07d480b4adf804a0f5256bc0fb150d2b3e1e9840f28792a1e15c9251147f00ec0b2815f000d26860fa901c929329bc2648b04928f2b3c4a38d071509234e7518956908703d44ba8122904f3494549478f9cde4c346e293ad226d1cae52289d10dde2bb2353c4bb18651a065a2802e8ca72684259891089df12eca93439995c221e46d8434d938600cc277884281f7018c03080e101b6006c56b80fb05fe197466d8393034a229404680fb05fe018c00d80e101b6018456b865d19b60e4c0d2811901be35dc1a6439383260b7c11d868125750d360308ad701b60384031801b01f60bfc66d88b5058619741a680df034a04841688a0b0586106c1e988b706c236443224361942a08d68018920837b2b7c4a48a870e161f6a07dc24f004a018407080db15ae018c00d878f005e02240d282f90d4e12eca19865b090e037c07d88cd02a2043c046843300e20a1c100834d04b2034c1da82e1272a0d8445b9395183e06f45728a3f139a194c2f1823486c30544aad8c270c2606f41b08f5f1c4e270c88243618e56209c4e18e2f1c4a379c1cc8e22837b06f45b788d3104e155c4e18e431c92392c1b0858f18e60e4a469cf171f2e3e6c7bf8f8b1f3215d42a586ab281506f639581bd104e155c4e188d31be6390472c8e4506be15dc355940291a7180c0fa8ded1bd637dc21186ab15f9209e4138df503ea395a413c03309be13bc2ad91728e572ca44138f1f1bba1cac7c348278c06152c46985730b16209c416882b0f721cbc8f48721012e333c6f64b299f123c846ef872b8e561c8207dc0e101b62b5c0318061004a006c3c7802f0112069417c86a7097650cc07d94bc95af037c1a6822a9507107c5a485069383) (q (ReplayFast.packedGroup 6 0x11a41a68c3300da038406d85c305d62cf455c450593fe280c4f789fd12ce113c5cb4469804a01b406d80e1049e0d3417c8675097a105632e8121238606946c684db29d20b7a1a6c02500da0bfc10d8d3d29f20d3479881f11672105432d94332406549c01d819305720c649e94415967a0bfc012806d049e4e5410d80e101b65364091828700da037c69e8ab91a7e35540af81430d2e548443c814c869b0094036824f272a0bfc10d80e101b6037ca6c8d3d29f219d43368599058e0d3406a852f0ba610546aa84ff2472050c664864d1a9d105615c9507185650dc699434d858e12bc17f8287004a01b412793950436038406f825901a6536469e94f905c2175c1a68d5509fe05440af8141082a1b9c5d39395089628c44e28aa31542077435685892029112e2258959188e2c62225c3210d4a1f6c499441587f63ee47b28f5f1ba612747ac43fb94fe0d4e5308321158d0d362ea85d70cda19d4143825905720c141a68419177e0d4c30992d904ea18c41f388a707264e44373439395821e3a1a9c8d918561a5a1a6c2590812141c9b491d518550c1668f8ab703264f4c25642c7804a12f206ac2591f021762025c0291e45009606a804b004a096400d86730cd619c41ea803f0aca0194163861118a232543138490858f173c427420da21a083488540d581aa018c03080e101b6037c02580250ce619ac16383050392086c2d1887506a60bfc45a86a719b60e4c0d282d1114a023410780df076a0d341fd897f29e50fee588836112fe4cc43018e36869b034c8ad897f06990d4e10d81c90ce60f542b280db01be034c1da82870c92190c15182f92342317476c8f1d272a10742b6850705ce1d5c9c8933106a6152c301858b105a1f8c2254353a1fa38bc5a68f64869b38ac886860322150c1606a80df04560b1c02580250ce60f542b286710cd60354031806101c2036c06f80d30b5a166486a801b10ea4da42828415060a0bfc6a2834d17a634aa1a6c0bb22890c169a68673076a0b84143864905460be49ca8a2b0bb61bd418a83051622320423494a127220d347938ce71e1d0d360fa8fb51bce01dc1a6430599d24e4488581f51fd50b1e12780d4841b180c87f40d58096009406a825a82cf29a4545832115d103ee425923e81ab19cc33583d5007e159403280d50c86189c7f640d580ca014c74486b700362324627824b0b4e35aa025c025076a0b8407d801b028e035417f86a7009608342fe87150d76543430892b9095e0f4c69a85ef117630d430982c700720864452925f17e202040b3835307f602cc453830510e6142c4f94305949620548b893311ed2357c62c85912079059e10c8039186a051c18280b502ce127e4538785128d0c160598999142a142c3ca94f2858f006c30892b91d12051c45d822b154a09e446a82e708d50a8620d8744841b083401280fb04b64dc406a82ff0d4e19741708c35058e00fc21688b700ca0804105823b092209741508b111902104ca51879f0f261a2c772890906563da4182863714dd0a861508e6c858f00941ea820d81aa03ec61a804b07a619d4257802504b64dc417f86a70cba3a240a3801b041a0cc487c8b63058e060c1fd80b30922270437e42c78456107c11f84d10a45083606a80fb186a012c1e98d350cea009412d937105fe1a9c32e8e89028e006c1da82e10d6600e422e821900ca1adc10684910dae14dc236862f1a8e340424f80b502ce0b1a24fc21908ba30d412d93710166127c3abd39129e51ace12d822b0836082c11f8a0b0ae20b0a025c02501aa03ec025860d186a0bfc32e87150b9e38c46b045bf85363bba285c50b10e62952025c0fb0436096c025842d9d1216fa025c02501f6096c9b8821b044e035417f814700360f542578675186a012ca1a95210bae1754204944502e61acc37e88a7178247841618ee5085a39fa37eca15161236ec4ce8a9313563392359c0530486079454f81ee8097035407d8025186a096c9b882ff00963df450582c305961a2a025c0d505fe197401283d50cea166407d8c3504b64dc410d82270b5a051c00d83b505c2175c2ea86fd0eae148c02585db11924ac43ad92250d651d6e61a825b26e2127c820875b154629641928ec68eb7104ca508b19065653ca24fcee512123c2c31b9271293e127a3abd3710dea45441258a9f26b6341237ec2cb0d670b0c91546a18072117446340d581aa03ec0a3801b004a12ec32d94332406549c01f84968d274f7478845ed95121146533832115cd0fee01c814702ce4f621a9c61123ea01fa1a7c2c5222e3992162d271120e3fea0bbc1771ded0a8674181f51df50836464824b041a199465842058cae196446e41bd9c6a44ac1028f6e82ef05dc9678f8d1f463e0c43d8dd882ef3dcc8908e39088644ca06ac01b037a1c5406a85cd02ee184206ac1bd0542035417c80fb028e009412882c5272a0ae493192512632463c1a783d3292a50f21a7c2510e2a0be4143801b076a0f54336834f0c2208ac2b585e9117634c410a434f84a2086ca1a860d0dfa36d4349852915a60d3c3e889cd06a64b3c5f38be11e5e07746e48a41147a13ac7c74353973e3dd480086ad15cd06f615080fb04b606f438782b924c6494400d8a3f0da61b3c10d85d3019622b20dec02501f6096c9b880d5037a00fc1e9806500a617b20dec02501f6) (ReplayFast.packedGroup 6 0x21e4569910f141506f6012807f00960bfc32e81ad017601b412780e101b619d41638121082a069424986b6835b01b407080db01be536469e94f9007e0e140178add1b4614bc2608b79050502ee02582ff0cba01fc012806d049e038406d80df28d602ec0d688b7083e3c8c283810d05d6134c1f38ab9034a511c50a82cd0c4106b6012806d00fe51ac06f841f00960bfc32e824f01c2036c69e94f90cea34d40d684fb21f212f44e58121082a10a42c28ad8835b009403680df01b60384127807f00960bfc05d946b083e0b1c09081a509a6141a0a6cf071d4a3b7c4268ef481af14144a040bba8d62adc60b822a8097012c17c807f004a53640a68d5501ae009403f82f9009605346aa828705c202ec992850d035a31c46c241ad9e262a9a05dc02500da012c03f82f9029a35541279395050e037c69e94f905c202ec0d68c8f083e51ac791850707ae0f9c175872b05d62ae41a682eb04b235cc8ad81fd128506b632d9433240600fc79140bb9aaa01b412780e101b6037ca6c8d3d0176048a0bbccc719e902ee05d822a829b01b4143824f01c2037ca6c8d3d29f208ac0a6803b09fe057c017819302820154a938c17083a4c9459e887902ed05360b580bb9f6e0ae2025c07f004a536405d804b01af035c15c40bb8cda19d4036824f01c2036c06f94d91a7a53e401d84ff186e3554115814102862a9451a84bc80970094025867505f201fc036824f01c2037ca6c8d3d0176009428680d5a64a01b412c8ae515a62ab42c48bc081772adca7f80ba809719d417c807f004a01b407080df29b2012c6478c3728d6107ca758c3d09a2141c05dcc671a45012e336807f004a01b412780e101b6037c12c94d91a7a53e4025803f070a00bc295852d0a5e014426080d50bf602ec61e8d5509ba057c20e40d588660f9c237836681770be42fd8c3d09460ae2025c66d004a01b412782f9272a01fc07080db01be536469e94f905c2263ca35841f0b4a2efc025925502be13fa025c06d01be107ca35804b07ce12f428383050571012e03680df095e093c9ca82591a7a012c01489430a7602ec1628826817707f4771407f804a01fc02a806b007606b433586710b3219cca7c855f0a12323c10d806d049e037c05d82ff0c9e2c7429b810d27c502ee12c866b0ce21664339855f0a122bfc6a582870c860a8c782947516be02ec06a814d074a18548ad8efb078a3b6a0a6c7c92721035623494f28177352c06981bc80ff06b433586710b32009403686730abe086c06d80df04b2536469e94f9070a2cf405d914511661c6c57f80d50a6e28ac35e82ff265e3b6403f8c3302e636741cc40bb835a19cc2af8025070a2cf403686710436093c2eb80bb055e053205dc55f0b5a0b8417f864f01761494958850b1ab505362eb81ad0ce6157c0128385167a01b410d824f29f20a1c32182a305f23c149ca8a2b0dea0c540a68a9b1a410536036824f272a175c59e821b01be034ca6c8409029a1f5c1a99433184e06f21a9c353190111a6a5b83c320b50d361e183c91dbd07f62348d86837b54247dc8f271ba601dc58f41ad804a01b41a68b2703fa22dc02a806b0076086c12780df29b234f40d681bd05fe09647e38d0927c607c41c18667288a1c620decb2705f20ae40de849b0e1e49ec367449b84b23f1c68481f107061c648ee93d0837b1b04a8341ad804a01b40fe834d00aa01ac01d824f1a96323c10d80e101b6037c2eb8f31035a0bfc0de8a130936182430a866718ae043418c82791af518565bd9171078653ca304d15b1b2252da24dca0105860b340d28d8d07270bac55c41bd8bae102429c866720ad06b603685d503e2171ca7c8cd30bae0154035803b049e352c647821b01c2037ca6c82e1050e0be415c849b142618240d68393050a4f4c30982eb27223b3c1e383c903790e4e03680df049e086c6478d4b00aa01ac01d85d7050e0384509860929b234f4a7c944504ea34142378af505d60e944ce8b7b0f0d06b603680df049e086c6478d4b00aa01ac01d85d7050e03845098609057253640d6828527a614dc30982eb1a124d3c1c941ad8bae305414385ad288a09d42378ac105d63ea43c7899d14fa185419681ac8c13456c77d8609296e0f1471c8edd137e25747fc46099cce2ae224dc5d710e214e46068d0883fb126c17f8025069a0154035803b00da093c6a58c8f0436038406d80df29b253e417084bd0242182424981a50bde53ac2bc86fd03fa175c59892b10e8a3b3c35d8aac8e8b282c533831d15111bf64538ca48bdf19d46b28c3c83fb086c2d6806d01be13a4a83853903fa3b3c35d8d5a83fb16b403681fd0bde29641928aa28bdf0c741958a7683fb27dc43981fd1436287c3428d888a732adca228506893700941a6805500d600ec15c82f90cea12bc036824f1a96323c07080db097a126c24981a509461c1461e85390bde1adea148d328bdf086c036824f29f20b8457a8bf10bde1adc76786bb9d8e0f148b846b78c6249c44fc46318c621a92359ca3303ba271a352ca3103ba2712318c6310642293c0ee89d48c6328940ee89ba8bdf0d3c55d8a7d14be0c8451c434d804a53c41a6450b93ca4bc4501446993260cb45b48afa869b0094a6c834d05f24cbc0128469069a30cc17c865d0436142ca2288b7167a2ae469d89d705862794501450b804a)))) (q (q (ReplayFast.packedGroup 6 0x2a4c58b898c8297141c9c8814b029a38244ce414d9d962c5c329414ba2124404889829d2221035e007806101c2035412780db000a088c10b82ad007a07140a582f9252e555c29583d50eee472c1d98027029a0fac1fa932f01ad08a6a2b8a8c837b0c741958a6a8297003c03080e101aa036c0028223042e0ab401e8225038a0bfc14f82ab04063cc415c831502960d940d281bd09ca14342718497108506f600282ff0556003c07080d5055a018401e82250446096414f82b9042e3cc418a814b0406093c20d83e71e460f5c1758b0900963b3c12986030e55052e10191190ffa2b4a06bcad30b860baa06ac00507b219b433a8005088a12bc007824f01c2036c10b82ad007a08940e282e101aa0bfc20a9557029634f4a6c8bbb114a368c26091b10bde511428b937b01ae250437381039162363c4f940d7a9b2040c06b81bd0dce3b4c31b894515022d2c55f41bd845206f4540832f1309035ea6c810301ae08a6771892913f5052e00280d5252e14bc007824f2aae036c07082ff0cea111420a84af04460ab401e8225038a0b8403091c118fa009c084820302960c5ca83849e829b009c01e81c51a8a2d148d8414b800a00f400780e100c2088c06a80db038a093caab91c1004e042410192970a5e0bfc33a8445082a31f42578217044a0b84541841b16924dec645808b0d2206942b8810f12fe052c68d8a9282970964002822505c23b1c0a5814d1d9e3b247688603152905364498911045225520a5c2ff057a00141568225143a0a840a640d58cda0014222800f049e038406d8259055a089417c82ab03ae4e54617814b177613041628305000a0ab42d288bd01a90c162199061155a33c43738bb9174d0b1600780e1000a052c5dd84c1026234f4112824f05f24e54336844503ae30bc155829f095e088c10b82ad038a0b8420d841f07ae16945df84e909a633d437a88d9062a18cc22682c51d8e3b8c1fd42c5849e4e5412c81cd058a1b9c5d3844b060a07fc3b2879d098a2a72182c3c5077e16243598ff4858b09641128ac507f63b3c3018ed082970014112800f049e0be49ca803d0cda11140eb8c2f05560a7c25780e101b6088c15681c500c212ec06e950715a6229c07a846b005e052c09140dd800a00f407082230406036c12c8217044a0714541841b083e00bc29c89a90a0e037408782c527223b1a162c005044a0b849c88ecf11a60a863018252801f00140368217055a089400783d3085a50f412d400f800a00f40328055001e0f54036400f800a00f4032804f00a2015492c8e8900da051c1118217055a089433a866d0976003c17f9297021246c4248852d288a11b416283ff08660a8490c925f0a0634ca150c223042e0b8412d82a10496229c9bd8502858b106c6a4840126e2096a007c06d097619b433a84af000a00f4032804f00aa496474481470446085c1568225038a0b8414f82f90556075c00782c52a1a497c18a8a89058f1144523894a858b0ed412d822d26e2092c19886f511920c5436686331efa11ac8b28ec7097e4e440a88ed7004a00d41b987b70e624efc04c81a180f24132012ce431be237fa007ce89028e106c20f90c7001e096c46a80a4801f4dc412580bb17390016012834305fe0d040cb80050ce6192c15786490c86003c06f8d1f272225e2007c01b0e060d14036825b014a2bac00787030de2184446e896f10f10016012834305fe0a1c37c82c70342037c162822b180a469c012834305fe0d041a28005007e0d32002cc1b01be0a1c146834106860d140028a2d06a611441824353800a0a341a1834506a6338c96783d117c62f5c600887b17b90b16012834305fe0a1c16381a10de21bfc10d82c519f24ada162c0df01a600941a182ff050e001468582c506ce0f145b28bfb18c600d444f4367851a2f8c0fa8d6886a70a343c08b2e83431c0c0d086f10dfe0d140a3806d04b60ed461d83d107a648343088005286a086c14692cf17c62f0c5eb859717b90b1e01283410e061bc437f8345014a037c163822b183651ac01f8677069b0f4c69e918d23490b1e01283450e06029410d85d50bae0b1c8d342c5800a4b3c1628559180d0b1e012834305fe0a1c4b080d31a160b1400282c7060b33441e28ce0858f0a341a08343068a18c2162c005259e1df46878bc2814b029412d42b98c923cc460242a3a2ee2f445e241fd9db63bc423c8ef8820f32dc08341ad8242470c0d2846f099e136420c40bb883e106c2688b5880ff44d44b28fa480971a4c78893db152d0096012806d01c2036c06f94d91a7a53e403f804b0cd602ec0d6803b055e2b8c6d182fe837b0cac1948994835b012c01293b3004a536403680df01b6038403f804b017619cc338866b049e34f40d682ff037a46ec11541bd80da093c62b80df156e0b9c0de841f10f22b8477c41bda27e0b7c0c992210a0d06b601294d900da037c06d80e100fe012c05d8673049e34f43248643045646ec55b82e70a0e11bc20f8ad481770a8c45c948d059a2de40d2404b80fe0094036824f01c2036c06f94d91a7a53e402582ff0cba02ec01d88b515c6229428b8da305064ff411540bb80fe0094036824f01be34f405d870f04561b342d38ffe8177012c17f802500da093c07080db037a02ec08681210cce02046bd81a4817700940de807f00960bfc32e81ad0176) (ReplayFast.packedGroup 6 0x8be48f89db13e226b41178a0c90f71c341aa8c870f4606047f3487587a604a2439c1290ac22baa218c39d0bea10c209fc13f011d213e4278a0080d3014c034477d886a352c3be486f91b246e23fed181005d1d6e3fe8ec6848f091c0f4463f8cca1d6a2d9c63f0b663dec2a68f7690c3032421b484f943a1104477484b868209f2421c36509c9209e314816a830703240c18432902b006ca1181828ffb054c6e347d791ca1d923e8cec7051e3a7a310c62114291dde3bb8ec68f9304046a0479582e248cc6be478f8d6e0c123c3c09f015a00ba3c2c2cb05851e064f98a550646262a3bec43308620334a6247779d3e0a4477741038206078430a88a68ecb06540c6816a8eb71ac408488a501de0b7a318d44517ea0ffa187c2cd059e0c3c44181a4832306443188a5106020c9c0c847579eca4c3487641e18eae078443989ce8eaf21cc4f181e08e8b10fc547472b91d2253c21f8956819303245d546fd93e2261c1918a528dcf369c8f04609943a18244d746d5867e093488d46bb874a344a35cc1af0fe90d3e1a78a148d6f05940af81a48d670a6c77046b1802e22fa349c08f114519de1aa92db0d6119d64c188e504b518be3179374861f069418780dc8c8b1a3c5b0463f8b66156c2a8913a8c673b540f6463194c62a0218cc31904b518b6125825a8c2b5114a1b86148c4325b42788a1f0bae282a30ac315062618b46bd46098bc652822fdcaa3151e28c45509149153117be4d384eb13450a8600d82750626232415045e782222cb22e1c6910da916fea1b944523c116de07c89748b4b4a34007400585fa00122cfc59f0b4a39322cfc59f1c99169673d81f51cc5167e147858583ea39da2bfc175058515064d288eb087e266a094c22502520012284c6f30df61bfc462446b9a060a02215d3712316033a094c129076a4a32094c225000a0bec0944319819e462c21c4129844a0014094928c82632ccc9e9412ba86e35d42374129844a0b842bf833f05fa09541ac824d186a3a240a39395026212bc1e886730cda12ec2cc81290a821614763412984aa08940958a15069e113491d862d08d63b945058c8d13be2864490896d0caa04a2095c24d067e086c11282c304ba0a045b9827d02ea18bc29b85fb288a0c640ca84330e321024453895102561cfc3c48a4529ba2742192c1f116e60b0a098c3d50afe09349ca82551d120bf461a835906ae0cfc00d821b044a089c2d682e10b3e18d42af866b11721664284821d14522c7488d85250c46488c1cd842b085e4bac20c81a509d204c42d285bf0b6e32341928593961629145808a6f0b262c12192d1fb0b8612cc589832514e5170e496895312b224cc2c989548b6f16dc4a8899d161606a419791c50d7116fe60886448b6f3fec90384751d420a3c73545a586c244c22cfc01b044a19dc2cf86570cb22bd22cfca0b15a60b0c0ba82ea8b0b16fc734457f844a00122b8c08d061a08522acca89139a23f42f38acc8a732a24a7289968897112c2db450b85120a545e345059e0e3bd423e8ede89cf39dc0fb8ea489cb2a7c27344b189620ada271cb5d15cd137645686cc810b021443744c5921e0bb44b944b188da533224ac49509ad12ae91d94cc89472f2c1478c6e89431c5400d86410c8e22ec308449f9a9a184224dc39d074a12f2102c2050cf1125e6bf90e10d5a4362057c70b015d12469fa82f505da2882234c01b1a9a50ba228d1f3089747ac1b9444585b20b5c332819b0b3a3512216c19b1a89105620d930f19ea0c621fdc6f30b050fd60d588e887b33d1c7928f4b1e1a165c7a443ad8b822f6a139d4c904e60c5205ac0ad013e238a03ec07d01690eae5d2818e873340948438fcf2112165c8424393a9762ae211bc329046d0e16497893480b7122c02d4331894231f202fc05f06610d9e52e942e86a73d4c96790a0869b199416e43319ae20eac1d6857d05b9033e2fc80cf0495020e0418b58860b005465d42e98b3e1c5c8d58fc9058f2fac31f42c58a9e155486e42a1832a092a14fc0f30509094e2588950831f24940c7891b05d224620c7c2f505da27620bbc8d907050536955814b821a462c25284a70afe355a072c34903d2352c0f5811f2a950376079828281af0a040ba8ab0814b1c5c8d5400f800a0ab400791a7000a003c1a182ff044a1be4602818f16fa088c0cb816b05c21114052834101ae03949c886e71559035e257828d06820d0c1a284bb058e28b2052c005088a003c3818343068a02949cb8a2b05fe075c14f82250df230140c78b7d0446065c0b586ff055a071406b806102fe36ac20f40d7801e0d0c1a28703014a12bc00282ff053e089437c8c0516fa2eec1e980dc81ab2674549831f14dd003e00280d71776015406a8051001e0384260803d15ba536469e8223042e0ab411281f11596052ca2291b105fe075c15c814d02860e140bb414b800a00f400780d71776015406a82ad03e22b2c028952701c21304a6c8d3d044608940a5814d81ca2cf4556414b855a05fc59e8cf5083614b417191ff0725035e00780e101aa036c0028223042e0ab401e81c500c2035c798814b0ade0d945a4802f01ea138c20184e68297003c06b8c8f01aa0014156921b042e00f414f80e100c2088c2b491ff0406089415c82e1269a3cc418a82590a0e052c32d84ab021e4e4476694731642)) (q (ReplayFast.packedGroup 6 0x39a21fac41307f606bc47b41a983520fd2114c57d076506f60de822887f7104c49d43ad8d9a0fec26e439d98662e0a1a7c54f06dd0d2e2bf88a6862723dc3a28aa085d3212c5b942af85860d3a120d04704d24082102c6932a4d079e32e827e834f11d473541a1a30612a208aca73096624ca07ec31317ea2d02072c0e51909031e4218506804b00941128005044e031c01285cf0252103c2eb85c70baa10141bd80fd022a19c451481a10daa033403241a1843628a4911822702e6089412d81e1068a10d476385250a823c2c484824309e2179208ac2af1452045419f835711a201ba08ac01b055e19c412d83450a4a090c31f82fe81fb009406385c7001e0d642ea801b01fa334a063c0c704ae21cc01240fd804a031c12b887481f704544b140c7801e009203fc1f71f2d009601280c706f6101420785c701f6157c03f801b0c86317447380fd0e2e33da07ec5cf0abe0894113821b0036096c46481a1056605cc07e81bb034e3a2446341a7868a09040f380f30d020a120d0c25b0036494433a887703ce092a063c0250b8e175c07d855f00fe0894113821b076a006c3218c5d018e0934a9b87172356069c0c5818d040a0acc0d0839d028e0d2a0d0c2b304ba171c2e785d7050e006c5fb834d1a9615ec21b81a10a823c2c484927f0c0229d20d0c2db1cd24b3c0fc9126818f006c07d855f00fe190c01285cf04b623242eb8225044e086c0d082b301fa0ba4067824b018e142c1a5cd051d122c32174c21b044a01fc11380fb004a175c2e785c70036096c0d082b301fa157c32188c9068a239c31a82870b5a0ed40ed82412316051c7448b0d07aa10dc68284bb0cde1b8434b92050d0613a40d382c705b624242fd870b0ced0b1ea6b94de8343006c2af864311924994125850b24a1009607d855f00fe0894113801b004a183c12885c104ae18341d68c1907a6221c3218649050e0ed41e881471d1228ac91d81db24ca122c9ca8bf7034205cc16392cf05d207e49c8908285d34e443ab42c7a47e2b4a0d0c50d0a4e1d943f08a89020617b42ac410385ea252a012c02501f6157c5754025844e01fc081821b044a03ec16380250c920d1440a855f050e0ed49e884351efa214477b8ad308fe3b5a012c64915fe190c2af859b0b1a4f447e3822d050e006c286850311aa05442e884bf0fd63df401281a11f1637c479642c78566192457f859b0abe50fc12d833f1d120ba2081c07f02060816a9b9250820701fc07d8649250a096c1a28815114903f62ea85c70cca09c48a040fb803603ec307820481f7086c03f82250576494415a82bb01de03ec12d8b53003619d4932824a81f72d4c5f993d70e2e21a416391aa80ff01fc25185d50b8e006c38b88e70cfe01fc402801b0946171c2ea871723560624473824d067e175c11283b5182628a458e881f0c4e149495f94e101f60f4c03780fd247e28547e58e6081fb167c96786211ee903ee20484e50a0d01fe10d81030946175c51492230c4e2c7411285cf0b8e175411385cb0696006c47383b5186a05cc0f0807f01fa0dec13f88dc80ff01fc7558ecb05463f2a03fc62101f601fc44f908c8697096c4238409081e10d412d801b103e29741ea8c450696324446945cb84b60d143378a292446149412185f90b9630d40b985df83c22f922e5ca290c4e2e940c783b5081e30d42ef859f1cc1040e33e84a30b9e096c2eb8225044e086c2e58c3504f605cc31081031dca1ff61e893708b97128c2e7825b044a0ed4204840f086a30d413d922a8947128c2e5855f00360eb410e85c511ce29e2251ca0b0b96089410d801b0cde19a461a84a3067e46ac12b88150b32062c35e8a110c821b8424588e1181e3df407b8f3c8947157c112801b0ffa09442e685c10c1a28a440f86270a4a337425188dd831e3aaa3fec01b043a096c2e286bd18c10e761ce8ed88b971ff42e0801b0b96183c60948ab8b8a3f0a3fec01b0ffa17142e98fc08ffb22ac11287fc82070f4c08191009157089410d88ab00de237422a8f39141523765f993748ffb09ec505427784ee1ff2216c42d181d2356281850d2852509c46e8f1890ef05cc83480ff1741205657f866f0cd21662275ca15143e13ac50d46c78b8a1b1c7e147d78a7a235205fc197017d198e9f688148a17006c3eb44a38a16128a076c0ed10ed0a8e25782a286eb02247db426f82860dd2123c2f904dd0336066931e80af015c12343a18cc60e8235dc5f50d7515c62d4857091cb029c55b48dd953e362a233c52f08cd00760e4801c91ab14d44ee40bf831202fa19dc33b1aa5234e25d8b2287e7006c1f9438b99ae0e2a2f7c5ef1339177e77282da8bbb17742ef881c91a341a43448172918b10b41a648bf81664932332c2710cca0b744648c90917b42d485490310b2e3f721cfc39f10c122d65138a6d11e11a4e0c9819b0d2522c675581531b8106864588077034122c601980990e521cbc8d9875d040e2ffc82a475b8eb63baa16dcf4b259e426213fc42d05b503de140827f01ee48d2330c9eb1436286404389de8c1314dc33092be8643283c4f8832113cd0a6630489f684f709ec14c8e63052e39d213dceab04f63982284c6eb0a11045601a8114914b0f5402a9262913f07e47b14299852a0a64769475796ce1d5a0a2c281028a09fa449cecb13da39b21d0c3a10949) (q (ReplayFast.packedGroup 6 0xb486e822308ba3282016c63b045e02d400090a31c3e00d42e2815101420ffc3db8731005a4ba481a807921722bdc61a817287ff02d4117863b0002428c16290dd06e60f1486140a1a1464374069849d2185000600080b50c7611ac70990a10ba61714117869f02a20ffc25f80d3012e1cc441c80a0897f08bc05a8001097d028605085b8897f18ec8508b75042e17a47a281f51fa208ec12d446b816a18ec00090a1210617145ba822f016617a40508a0d15160c7443a8a688143180c84c4001816a17145ba822f0d3e000405380b3014211ac2f4822304b6086498484bf0c063d2c01b886b0b2240b225fc5b9141a2a2c5348837063a1ed463d8f4288d702b405380b50c760ed497394ae8143000405680b3016a17148478ebb16ea05a40b1939921ae028486584791085000605a822f058a11ac2e9863b0d3e05440008e1d006a173485b881120662bdca59817321ae16343d98813097e107ca1844bfa1ae1a7c0a884bf09ed16366598c8908f2432c9d3868f0dc1000611785d30b8a00041ffd39d0455000605a822f058a11ac31d869f02a216342dd882f106e1ee48db87b507fe0f5c2e6841b1c321f7c00091a91c2a10841e88c230e2241821ffc46b0ba602d411782c50c761a7c4238af70b520234a59906902e6107c31c8c8307fd163605a822f058a11ac2e985c50c761a7c2c6858f0e32211c57b94b320d205cc20f86b1104e18e464148479c2e42bc1e286031566258a413c41f07fe42d238cc58f0b1a11ac2e980b50b8a08bc31d869f09d252cc8348173083e1ac431c8c8307fe42c485784790e3118e622686250c724ec47df4639a35e4e9c858446b8ba602d4117863b0d3e18e4869909d21a215546bc88271c3611ac0b993010c1a1c6485e48278c7602d431c909d045e434c2aa90d1044608647a7902f006e16443ef90bc8e3315541e28603120918e6117863925fa29e231cc50114f2196c43c45d3845e0dac8a1446b8d3e05442e690b315ee11ac81745cd80f2335497d92e888ab1ac493040b5816a17145ba818e816b1714117801b0e1e197433c86470c821734348868d0d7e22b405a81e50ba61ac422a91fd1b2a02b442340b58cba02d48c18c0e8ba72a6c2f486008b9b1c3c32e86790c82191c117919d0686171400d86d1072a140445d88c911b253ec2e68d2d25fe174c118948d004253122e9c2d50ba602b404f8d948ba7006c13f822b008a17422e6c65d068602d460781930316066c41345c5845e302a281c4a90623006c5d485d084df032494f422f9096173431d81290bae006c69e806d044e06d41378719045e41845e6885c845f212c69e85d700da09bc38c821b25fe093c112822729b2173431d812916ea17142e985ad00360c4401d8add00d623140288055045e18e428184bd167a249ca82422f84fa3cf411748738e1e45f47e043118b9a18ec094801b06222a6a101c1b500c60184101485d8622284a425c025014e212c36488cc9097006c2e985c50b9a18ec0948fc08c7718ec2eb94950c7621cc01294f7153518ee31d885d0aca212a43ac21925fd217631d885d0bf61594575485d8c76159400d9285008e02cc2809385234a4bf4834918318aa4dac20e8875045616a460b823b10ee0f34441948f10ba478a441c565008e46949428501190627d492e930090ef10dc2c1948f13ea490243ad1fd0c75128e36986b722f6128a31dd55b0fba18ea209c41306a921ce2eb92b68c5b0864316436b8dd60daa428d417147d00262c88008909702cc05691b48d671acc76045e980361c44a1085e90bd62842388c7110c21211e0b9822b0d620852421ca8514ca0c74502481580be470a235c46b005920469df846ba5f61fba207cf512a02103a187c30f08d5069e0d38e648fc300f497347df8c060f14225417582ea4e249b0450f86c6143a2d3c5170b4d10ae105842a826b04d494747d181ba4614141475784b201b232bc2f506a9172633c86110cae19642e447458d0a4c4a37cc2fb001d1b569678e132146110c84b46cd970a10da363c94b05ea2a22340c2e10e4a0d2443c438b84aa1c921b8c72510be24e21a8c591041108e61a8896507163d3c7a38dd11e1a3d3411c837086a3427482e8fd1212a426c1a883f88cef03ec719467581f63882338c7c90209199600d8c5c8c7f0954007460f84b22b0a231cf551ba23d5c7a28f491e8600d42c78463012918368c3909f219211d48674601900a096a098c8df026117ee28081728bdb013c06845e580aa4d7a169c2d303d5173e0888a3a845f0964117429984b20a6449081b113ed172e7658dcb1df1170e38794210b86300a2b5d16b0ad6394a2e0c39d1721169e06e82de875b50841d640c181821ada2cfc507169214322cdcda51d6d15fe33e8a790c9d15ae2b58fa087631c141d8456b969a454a26ec01b0ad613722bed08903ee3fa22bdd0c31c32270c7a543978cde19a42cc88b3102a17d435e86e086231b2436342e5872e0bbc1728a2e8113022444185a70621156688f81f30a7515363ef91da8a4f17bc9be8b171609142e2b288108a133d4c70e90dd169a42da281c50909591396272913b0aa644e2272c54b0a9a44f226cc1f31ff90b8e7268e7081f303e404584d905c5103e2078f508877293421d8a4289471be43664375834a03cc1ba440f9f4a07cc80a43fb8fa2) (ReplayFast.packedGroup 6 0x1c46a586a7257615b415e81b9003a4e5c00482252aae085c60593cb18fa00b433e809307a61a5416a84b10406216c025859f013b149c846402d844a352c0e3800901be036c030806323fa080c2cf809d07a615bc5a4802c813b0f5420f84af1b09024e10b82250012037c07080db00c6034c1da867d056e0f4c5c6815104ee09042da80930cea099c6fd401d849e018c0e3806101c2036c9ca8265005e4aec29585370cba0a1caab81b929864e5c004857f02120f4c22a827b0dc2207c34886bf252617a4755400984aa006c04e80e101be093c031806105c2036c06980090cfa48a452e917f1b360a1c5a3864301fe13a400e8991027a00bc10194c923fa0aa4115808d042605dc2a380e518fa048c8e98ba503b6352c060856b03f23e347c18dd91f26041c7d140c199020bd44998951129e254c48b895510b2039c657401d81fe0b84004867d1b36190c04e82b922fe297491480e101be093c031806101b6141c2868365034a0074647840323a631f41989203040a03941098c5c803b0b8415c850706ca143452e91892452093c20d801d05720b848bf8b8d049e030207fc009013a366c170917f0cfa038406f824f00c6018406d8a13171a03fc1ea841f1a961c943408ba5054e404207fc09d01be018c00482e11b362d1c8da841d14ba036c647843701c2018450982b922fe48a407f80f515622ef4a47831b005903fe04e80df00c600241708d9b168e46d420e806101c2284c33e8643057248a401794c907de0fc42378547074200b612c802d0b9617bc884916722d226048ac402d84b24e4458885272226440430191108013027407080df049e018c03082e101b609641e883d30012063c1a1865d04ca00bc016845501fe1c3c8a18641273a191c35f8ed904560924107919b174903fe2cf89710a1900b620f8938801302741708c0b09760f4c1e8806300c2037c07080db076a0024101802d0c860aec15b91bd042e09c4236802f1e36167c453402d85c2302c127802d03ae085c76c86c70183107c20d859f0a0e0f5c123944503d20e1424880c101fe242c26240ff864e535c352860f1fe2180c74340c185c20304193857d22050306485897313121bbc4ad402d85c208ac4c782b31db21b1c3eb841b0ae233cc00e400985c2038406d8009020a10349eb91fd1121002606f80ff005e00248fe822b011a106c363400981fe00bc03880e101be284c0a882e1050e093c06d80d317e62d4c9eb94c901821f2415e865d04e60ad430492bf042e490c2b68277048216d407d82691ca20aac01680091c0509a61338e01109a37e2133c2690ef6099c7078e0b0a1e3832134c7ad105e0dbc23e91951c9d09061208729105e025c71e8e3f232a37f2120c77b04820d8c155826922590d8e3bd826720e641dc287907484ef09dc87890e909ca43bc833903711f60d8c30b859103861d4a13bc5b50cee024c714884d1c0d09ce34a827105aa08ac4c78a2b1605027617080e101b601840318225003609dc04e86430cfa4f5c15a82bb0f1a12ec13887c8813b018c03082e104360274363827704e6006c2ea85d7044a038406f824f01b62bd42ef867d14ba45fc072842d0552103422286708bbf006c112806300c2037c07080db07a212ec515870316a6177c15984450f9249522efc0df055210b61018279a7222f92139c01b04ea09cc57a86f51a5248a213bc6c70baa175c2e3801b0436027411282e101be018403182590756063c607842d0f2e460c2ef827704f2193c609409d8036093c1708259257614ac29a809d10e6176204ec0630036018407080db05c2037c127939504ca00bc0388d4b0d4e4aec29b85350a560af49cb822501a60ed45a485d7013a18cc33e8c1307a646042d9868d02120a0c22a827b1592167c0f086211ec51a3615a82bb0f1a0b540608a128c67018c00d806101c2036c17080df049e4e54132802f00e24aec29b8d4b044a034c5148287279618cc33783d51052284c9c885271c5a3d8c6ae911085a71bcc375848b05a50ba637582cf05d1195e00d86490e1e22ac605463983621c342c494fd0cad17a637e85e912f60c744b445e9863e0ca44f345d38d1a4bd20f7d22914ba07ba2e2cd09167916ee31f904d0b763cac1129051209e180c2a5902b0b8a174c647904b207215cc1df858b105647a42dc86ab1d260ac482945d38b763cac06f904d044a4144815904f0c06096420d894d05ea06e454545c5844a486c12a946b127116ee2dd81f9209d16ee31f902a8b1b15844b044bf804a01b2235c24d001d08c617c823085570aac1118e10855741bc15580d30b1a41fc01e945324364a5c84090790a9200d423584be8557163483f803d055641940fb921b1f9a41e4aab8053042e08b40359023076a1d6225fc4bf06e5038e071810a8b1b16341129081044638442dd80d320fe41f406d8c9301c2103401e821720461c0441b872f020a054404b45bba0fe0aac832925903ee3f3225fc7b1013212fa2c6c2b70557089415544bf842e408a155d08120fe152c1559079042e088c8118e110b2200d43ef907c88d70ed41dd92e720f50aae90d82ab1d510ffe2d2863f004902fe8d6804f002a02fc0b184c08667036c49b409980ee1da439691e9276e026419387ee816b4ee4181876b0f360cca050c0351b9900b672d8c3f20b1000605a822f0002))))) (q (q (q (ReplayFast.packedGroup 6 0x17403889b7122a26c40d8812f17f901c60ee8a21124606c45fe87a30e86049408781132a4e288a02ec9bd03ba289a001c01d0012000c1e9805d195a3af48fe867c80bb000c64783d30096007400480df01c2036c0308063076a017482f90631f8a180c2a581f5020e3cdc8f98217203d017602e80d3011e01c40e281cd04aa085c07e8085012640a484288f90e01024e06980ff01250216819908f0b224ee48d9882f1d7647f404240ff84b2034c301854b0fca03cc2dd90251f3a041c81885b908061a7c0b340939fbe3ecc03b809280e3070c069809506be01c403b80ff1fbe3c34301854b0ae63574019802d04c6429a07fc07706be01340798f530066270c1b48261214d03ce301809d8a9604f204ad0ab1fa602360fa8f4680e3034c038828d1fbe3ecc30181c90fca3f54046802f081a39e2038c0d3012a32cc8198f5321a2072403882870d123aea038ccb313864a1c0388755005e1ee407a825f219502560fa8bcb1e4a02740e4808d005e1034730408faa0a486c10b8287211240b41818591214e4f24759861923fa431202ece191c3a152c3018de5020e47cc6fd82171109000e00e800901be000c70e8de503ea374402e91fd1b81017606f8009003a000c0258e051c32384c70e8e1f0c0637940fa8dd106ba15d40e1854f1c42186401682171bf500b62c891e523e5000e004804b003a038406d806100c60ed402e81c9012a01c403c802f011e03fc206802d01c2036c02e81c9012a01c4017807901fe103400182171cc2034c16283730f6e1cc404b87b123d24b3c65680f30b7103fe60d8ca281e70cbc755408f803a012c1da8009011e017204ac0d3020a023e10b8d1080bb034c02e81052132428c82e902721421c0441791b32772420a02ec00300ee40b48198fb3204e40d42a7857506e6180ca04404b803a002406f80e101b6018403180d3076a072c04a83d1191e017402580ff011e01c401780f3167e01dc625408f811e039c0828e1d1c32180c70f40e7a132428c06ec6032141023e0478bb101ce04fc7eb90c1217a426406e90c4827f0414851902721423f44272813d8e02041e2ba889a820b0b1499d40e79c3a379470d8e131c4203762ba84831a2d023e525888501174cec688404b80ba025464783d1003a002406f80e101b6018403180d3076a023c06e804b0dfe06749ea84a8809735c40e580f3005e01c45a2808b050a09f43498627050e085c02540dd81be002404a83d1191e017406e841b10f1037685e8e1b21a2434c859909d0a9e163c01a87de811f02541e88a5d0705017604a83d10396007406f80e101b60184031822500ba093c12a821b112203cc0178b45027e023c0c9808b07061bec37686f50efe0a7c13e862704f21b04367408b811635c411482dc81170a7c9e985370c5612a41d9405d81c2036c06f8225012a018c03080ff1122072c079802f0116069406e92a300ba0f44204801d04aa175c5098279230219fa06ec0e101b60894031806101fe22440e580f3005e022c2ce801d04b2095406e85d9000248d429c8be481bb02541e8855f0cf9025606e801d0012018403183b501ce025410b9504812b036c07080df01a6085c04a40ff8396306c0469190812b072c448888501e600bc038808d195a025404e8f52812b00cc04a87290e621ee441c80ff1fbe42ac1c790b681ff07d46778fd481cf086c06ec01d0012037c0308063076a037411280e707a622140738561044a541407080db112203fcab283d881ff072c079802f00e21584069803301fe3f7c7e98fdb0ae602546ae8729050e1ee41ce846d1fb212241c884232aca3f5207fc56103ea40cc85585972aca42da073c2251a22036c070822501be034c44880f3039600bc4428071006a039c7a9854f2671039e01a933718f50396626902881bb007400480df01c2036c06983b5098e037407290331fbe42ac86e908f03820d7c2bb85911762437c04286ab0aa620bc3b387b90c2e1c84865848708d9039606f8009098e0ed406980db01c2007406e80e51c2a37ec70f85730a96180c44d91f281cb002426380db01c2018c0728c4b01e6039c74740e581be002426383b501a6036c070801d01ba018c0728cb901e63af4073c2a5021103961da854b0c061c04417883123661c7c9db83010d2a39e42ba858a81bb430c7eb90a5194e3864860902d0a9606fc2ba835f009a01dc2c880dd012a0da439487b9103a1c843098457090e31f485d40dd806a426475982a5243503063018ca08127180c3808591105e20dc0fd91b30fc61d841038d67088d02169048ceb21bd012e16d86d508c500b66208eb2803b007429b824f2575007600e806300c2071c00480df01c2036c12c80d3076a093c9ca92bb1a96099429586a7005e01c4016804b17ea021410d8c170a12024c64d857b013a357470d829d1c3d02767aa8dd11e8e3d2430187e48127034c28481b904b246d42bd86d514163d547a18c0b0c06059a042c0df01c2093c9ca81c700c6012c0f3802d0456018406d82651a961a9c95d85350a56197400e94c3272e0024042857f02120f4c50a84ab1952207a042c25918520acc3cb8a131719012e03181c700c2038406d80df049e4e54132802f03724e5c00482d5034a021442d814913220374614859f27220272016c063038e018407080db01be093c9ca8265005e) (ReplayFast.packedGroup 6 0xb2c45c41a39b6e46d400b801922ad065e2ab93a50fe104d60cb81c2818714f40d140bf818602fa07fc4ed0269008e01180fe84071bec17441ff850e0c920d6c343035907f6948827e830700e40c141fb892a32aa0f0c5550895072e1a08d368387062426d41bd868e24320d1c54508cd03fe00a839e81e71a6431840e7854607f2072c55f195102ae0de8320813b13f465f409b808e464a04ac8b11d710206001806a80eb04bc556400d84b2000c83080ab0136169407080db049e53640068343024235c402f881515ba020401f81ac801b000c12c82551b0e43cc17a81b10b4a026c0d1800d223e10ec08880750f461d0c5b8812c80eb0d54383865b19ed00360d1824f272a000c12c82551b0e43cc17a81b129f234f42d290610156026c24380d303c21e8c3a1800d007e070c45184af2a4d00366c382f503c21e8c3b1800d039a089410b81ff03f601d470f80f301fd01d603a90a3204e039c04e4075858a04144b1807701ca1eb2006c2f503c21e7c3b887a703620cdc00688851a22080c01a8cad020a0254905807300ea01dc3d681870f72044439082331365068e12793950006096412a8d8721e60bd4a6c85a520c202ac0698c8f00aa0ebc5dd806b0a6e221401d81a30396080c20f946b066a166c55c42039a2241842eb8ac717ca0cac196849d06a5072e0f087a30e8606c425781c38b9e04b20d1c1a31d75026e04d800304aa096487982f51b0d026e12c800321e6072c12a8d87038606c425a92b30e861e8c5fe8259000643cc0e582551b0e070c0d884b525661d0c3d1873f0fe6044c57c86d90135070e001825904aa361c87981b10396070c95987430f4607865fe8ac48397146c55e41c3a1e60e4c25a851a837f06c419494ed1065019e01f83d300cd06e60129560834f13647bb41a3878a012a0cec4e315a505de0bb870d0e162ba20bbca8b0e122a320afc5f5070610c4036413f82860f9c20b8b51083a295c42b4109a45229742d540a19dde04fc784815f1dc204242aa80a11e0e39d401b87df259e07d40fc85911d163afc74a805304761e140f4413f825e04fa09ec13d23e505c6301813d199d057e78380a11cea00fc0fa8e8b00a6057c03541678aaa358a0b2c257001d057e0fa8e8b000600fc92b41498ae6501a09fc0a11cea3c1c0fc85a51d7d04261e28f0681433c1c1128f090142180c77740a19e0e0894784854b042e3a5408483b501423b841e78eef027e3b9a084cf07044a3c242a58149014204220a4c03d00d601547738f070776042209fc701027b15cc44d410982fe3b82050c21704463a540508450820f458c95582d88187030c06f941681871bc41138cfc8117494406180df0115030e06191fd00da0094115816302ba04f43a840c38436086440291fd04560524084841f0076022c0328055028e499403680c304a204fc10a879506820dc408383d4827f006c09f40c3a3fa08ac0a48109083e00ec045806500aa01b41da92652306096c9b8820b164a0b5c3928f7d1e7a0b6a045c149230604248fe803b04b2000c0da80c300d62b74919841f00aa2c9416b82550e4a447c557808b01825412061c55f0292460c01d800315ba06d49198b2505ae05c40cb806b00aa41a4084801b04aa057c76c80c30c86063a0afc149230600ec0018add036a48cc59282d702e2050c0cb8d3d02121a5c39280c28293006c8fe815f02ca0524428800329b234f444884fe8293006c8fe825900da051c51f8345068200941158215027f14b429e8c50821300ec285800300ca014402781090d6e525c09eccff282d0426285800313c204240128366821300ec285800300ca013c93292850aca310c00d91fd025e1074402825b045608fc2d488e710ed030e8c1813d025e460c8fe803b29b201ac0368add00aa030c0a08143164a4e9c084860d050e08e209ec03b186e04bca6c806b00da506425e8109018612b432191f8825f000c0124107800628fc01d8065009e006c1e883d302c6041c8fe8c35050e192c3218ed9004a006c1da841f18a23df416d4107800628fc1e98163007601940278051025e08940838497212642343549090825f000c51f83d300760194027805124ca103c5f28163004a041c35786ad21c1041e20f84a315cd022e8509063211e022c7a940ff842e088c6fd40fd85ce078427e817281270a94a3f408f806a068a046c1a71cd901e6059802880e310bc1ea4061a3ee01e49e0404b9a1a3442001c63f0005007619f80e101b618a2004c519061d000e0048003044a012c030801d191e0234855401d8006089400480df01a60ed400e8e1d1ea6428463d87b70e6201c410d903281170a3c96740718066308200ec003044a007400480df110a000c112800901a60ed40388f45006a153c1b987b70e62086c042cc211e4901c60fa80618096000c112801d0012037c06983b51bca3f4c647821b00c5012e00182250096007400480df01a601846f28fdf1e1a3f1410d8fcf1f660a3c03b8d5c80c73c347d980771fbe154404540618006089400e800901be2214001822500960024030906303ea3cda030c0030436000c112800900c23c940fa903280c3000c112801d17ca01dc1c48003044a007400480d3076a0c0c0308d11006a4cec28f8bc880c3018c06f80030096007400d8561088a0f4c004806100360964127825501fa)) (q (ReplayFast.packedGroup 6 0x18c079801b078a0edc0648d9b186e007415982bb0c4e2bd424d800c80bf0db4112801b003a12fc12c800300c601fc55683c5076e032461b82550e4a24e415d836900bd03ce03f950481931564802407d80fa2212025cd110096069a03fc07f03e607e4806407f80fe3c5a043c08703e607e480d407d80fa07cc0fc8df2810f3eac0fb8f2080fb37740fb8dce80bb064c003401d8492003c12a801d001e0d5c0368e89028e0f441e98025010e017403e841f0ce62b4c45380c9042e236c2df82d701e60332064ca0b05f60d2a03ec00f00ba01b41e98025010e0f441da8e89003a0d5c00d803908ba0cac0c1822310c2032406694b323ae19cc15b94830a4e181c7ba8fa91bc639ba02ec01b001e0d5c03683d1010e01f41e9802506b2007402e816b000e00f417d9371066219cc69a83ad248a330202ec01b001e0d5c03683d1010e01f427483d3004a0d648fa9371076a051c744801d05c212bc0c98195086610dc1eb84d30b421bec121835301f205442fd92811ef219cc115828d02ce00f429782830c9a0e14489805d0b26285202ec2e10a0a31e493885751a3a050c524805d0b1620b43978097035e04b439f880309922c520a1c5050cc21ddc0348603057a3a9a07cc08700da0f440ca8433086e134c37a80250ce6300c283407d9d1201b401c832b0306064c0b080cd081601f2043c06d07a600941e8800f06b20d5c043845d0656064c0ca80f902860d541118673066a28ac26e84d48287021c07c801d001e0d641ab832b032a002403683d30ce619b409a82ae81f3003c1ab8087065606540c9803900da00940a38e89003a053c339817509760c54a5680f9028608ca18ac06d07a60abe453822309c105d60c98039004a1be413e8175028230b4119d2e100f9053e37a800f010e3a24126825704324b6429f814f062a0bec140414f810e00e40078357065606540c983550446093403e845d00da0f4c0a38e89003a0dd40a784fb099e193c1574085810a08ca114c0850451081e0428206853f021414f4333810a0cca1c2c0850b4d07be04281ee86eb02143e84371810a0ec2004c08500110da6042839686cb02141ba407d810a01f21b1c0850f1d07fe04281fe83f702140fd435d810a13ca1aac08517d9016e042805a86a702148a34351810a168a1a3c08518b50d160429008868702141f14341810a319a19fc085189d0cd60428c3c866302145a14007810a001a195c0850ea10c96042870482db02140b64321810a1b8218dc0850b310c3e04284d685d3021429242dd810a147207ac08501e90b6e04284f885af0214260423d810a10a20d2c0850729048e04281a4810f02140368025001e0d5c0438007007a08ac042800f06ae021c003806d1d1208f437c84bb024508f611e9340810f007403683d3004a051c007808705b60b5a043c06d07a600940a3808705b733d420d852d0b52059c1154087801e0d5c1ac806d07a6009404382da8487090ca744087810a13a425786f90ce612ec66094290b864a040a18777140e281450489e7010e276a16dc173083e0b5c16cc75b132d00760078249003a30d216bc2571ef9094e1c98253096e12d4580425384a6254a16ac08525b214a2168c0f724b5078e0d881e28597352ca628b38858b17cc33d42bd8522028215cc259097d0ade0a39448855702140db80ad115d0aa6042911c8547478c437428d8a92059c2d9428584920ada0b3c249252d01a676782371d8200fc0348e6302ce07d492b8e7a827b466405040699d9e01a4768854b050a0ed411b8ec1079e3b1c10b8ec30c0604f47484285846e05fc760423780d23b447638ecf046e370c06087b123d21ebc38f8603078a155440742379d9e01a47688ec70c060f142aa82231cc631ec3d891e923e60864748416782ce398c31f8ecf03f23aaa0b3cecf046e3b0406980691da2085c06f8ec71d22370c301803502cd08de767803f0006095456e800f1cf607dc7554069846e3b041128e631d9e07e40fa8eab1cf618fc0128068846f3b1c76782251cc615441138dc304363a4403b83c52676034c25f4047852a0a2472f4041808e010420f41a38836486c1154105836e0bfa076c403034503062a78898810b021406091fd055a2eb45c381f70519030619f800f112102169eb833f001d01ce21b854080c7037c0698d112a0a221401a8073078a0a743db87310182086c03181f5010903061e2854f01a60304229407381be2214448800329b234f4a7c80e101a6041410d8073083e0a1401d80ec820b3d4c30e95051a2240cc03b82a3267501ce7a995051a22037c4428035000609640698cad05520a7449f8aaf020a4b3c3db85ff0c0a01cc03b8255049e1cc453d89c9012e06c411b42a9aa0a3444151d11f1a2a30dc142429d98f60dcc2a78f52850b225473c427f9a9643aa13cc05315c6000c9314277873a1b9a139c715257109c6124921a847308e4a0f407b860601ec1a8424b84b6085c1254269836e05aa133c1af11d5099676c8cf484c700441ea41998d56154c0cc41718a9605c2016c619005903ce46180f3029e16dc2698d32802300f402a801104c3000c032424985fa003a123c6ad1e05090635585530b221fbc4178239a3661dec30c883c846713045dd422985a22d0a076c0ed09fd084e6cb8772841f0be460742078a8e22b42cc86d08387) (q (ReplayFast.packedGroup 6 0x1eb4033407b808601ec41f4067808620fc0138c7b02e9010e03393b30085019e01380430aca0ed440c8ced279a45d43de876d00ce1d3a03dc14b1031009e0218855004e056c077838c804f024c3bc80270eda023c3a780a907ba1f4c3b7821702ae01ec110408f804e1db40218855012e026c3bc8be90e92023c39187b3191211d436d8819025230dc38e40938136009c3b68555012e21543bc80350086482c5cc87ad0e9e1f9c049815b011e02f2049c819004e1db4094871d0ef2026c01a920b0f5a46cc42a804301262c943c8830103ea4edc0fc87ab04421e9411d8b34817b2fa43a440278a26009c3a4851101da010c42a809714e2056c074845b0fd21fec3f887830c3e055c04d80bd0db612e41dc83b526661c72013c097004e2062076c09702ae010c42a8a7102b6026c288851301d2187c23a84610db61fc43c180bd808619cc40c87a5051209ac0fc830302f1025e0ab80ed012e1db43ff809b0ef200d4288815309ea205c40987310f6602f45d981798442087c3c840ed82ae1ffc3bc8153013611e43a4847f0db62154021862527621c7404b876d042603b404d87790a2a144c2ae8c7b01f61eb40058d58812f1ffc04d88550ef2010c8fe8791012e055a094c779013600d41dd8128804f026c2a780430ef2009c3a78b99076a0f1c1dd86db0e3a19bc02a8493099a0dc2013c4090b3a31a4013837c81db08943c8409b8086026c1da93b3107d02a63a787910a2a4eec8db882f0fa61cc43728179030a1b742ab8b8b243e47da04dc8550ef2010c04d8c43107d026e38e8043107e4a1440c8ced0f7e1ef440987cd046630243b6874f08061ffc0ab851102a61abc27b408f8c3e03a45c440678f9a0f72021c85501361de402180670e72023ca448748811f11f423b883f0db610443ee404380ce026c3bc808f0eda1ce4054883f00861d246d087e7108a185c208856f0f2221940ab404380ce026c3bc80a9107e104402185150a22144c07691b5070214cc5768b051602119413740a980ce1ce4047876d0aa6026c3bc851101521e4401b81830e920ddc3d691b707ba1d3c205828c830700dc6d081970536055a09fc0df0cc502a604d82230ef1019e39c808f0eda026c3bc87ff00ce02a441f8db310261ecc5d9817481531ffc033808f0eda1ce404d8779008602a41c08819027e1f7436d413f85060f3c38e40a9880e14c43a740678e72026c3bc847b090a12043a4883f0db6215459587dd015205740b182d700cd026e04787390eda026c3ff86a9034e20fc0c187910ad204fc24089610db504fe39c808f0eda026c3ff86a9034e20fc42a81830f2215a493381c50a2a14440ab86d302a62bbc583813f133d060e42a82af0e921aa40c8409b8e72023c3b682af0e92081c36d82410f22026c41f885501e2060c3a78595218e056c24982930e3a084c96741838aa61454145818281370abc3a480ed01361d3a120c739011e1db415787490aa614540ab86ab184a1d3c2ca815b0522090410b8220840f0af441f8483040e206215ec2af0e921454076874f0b1e4eec8db882f2412055a04dc51527761f4c3af8731055e1d24019928727be026c42a42af855e20fc15e874f166e1ffc16586db08ee36843f8875f080615bc3c8856302ad0b2e20187dc857b0abc41f851527761f3c3e587230f76368423b828b0db61e440bf8819076a0f34676871c855f00d4420428d89962b4204dc28702a2026a145d3bb0fa61d7c2a9919e832303c42888b2b265e054414384f703224a1a141c51307822e0467641298252482a119c40518121d3a109c3bb1031081e28983c70972519c1a741a78a220a2c24293a8830730248e88cd8811f08940474129a39233b2047c2270ef2055c39c8129044e060c39c808f004a4adc3c885630eba1ed43aa855b043620fc66c91b708fa08843a483e50e9e16748e38c68811f086c01282270e724adc3bc82210f22055c3ff883f00ee156c04741918ebe205a0c1c21b0ef208843c881570066158c3aa875d236e1cbc60480bd0e9e10243ff4129844a089c39c819104b204a40c141918436034c3bc82210f22055c03b855b0536137c0a98855292e1ffa0c1c7910f4a07e440c408f890a054c047417584461e420a5c3bb19d9025e372851102f2061436e86af02a613dc40b88130e621ecc41a809718f6487c2dc41438426214a00ac0150036050c12b80148287050c17087250cba510a0a1c2e11272543467d893d1a9a0c8200ac01505c2180200ac255002904ae32e88e2802b1b1c09582e100060b1c32e8f8500762ebc01f80151a7a037c0a581430d2e093c165414385c2000c32e8f85002a530c01d8baf007e00f42048871172600342a68143167a0e4c19c8ef68297000c32e8f850076037c0ba412b85c2000c163865d1f0a00ec5d7803f01be006c20d8d9b000619747c2803f007a00ec00a94d901b6037c0da828718524a044c7817529860aec0958daf0296337c190414b8006052c9558ed9167a00340c0c3931ded05d62e88c0e828713f40a1416b83024c420b0c0b9190d053e03780688287153425e411b8646367a07cc65b0bf247bc1cd843902360c3ca19407fa5fa160c103405f800634f4112801d06da018c02f801b04aa17542e385d717ca01fc493891d069a3a6442f819300762e6c0c8407f844a007402f825506da) (ReplayFast.packedGroup 6 0x3ca0fdc3b51a7907d600c8b3c815b0ed4a7c8b390be217d4121911f16a631749ce80ac82c72444499832712b1008e1bd802324b903d61518ed8814f029c07a40ff81fe1b7c065415d81be05740b182da82df2d4c0b741ed8eee4e741fd41c980361c54113849e83830bd40e0406583920192065c4b3019501760c5805c83d3064c114413585ea18e2061c1950269008e32f80c28043008401141e592560e620e3cb0f03fd07060d8887a810f021c656410784da041a0dfc2f1037d06e61da85c4836b0b841d541ad9cd207e477641a787ce1df2072c527081d017e005805f03f207dc72e405f9ce207cc74340198b1a04bc036824f04aa08942d280190b5a017c029827904fe07a4a65827b001a366c14c409f813e48e200cc9e100320ffc097806d044a017e02f804a803304bc121866f05d2157c0e386690636151c2c080e500a601ac00c845d13c201b412c824f01c2036c38d81e9035a12f2072c05300d6006422e8243038e2784097806d0b4a09642c3824f16724aec0f4853501ca3f1c20c866f03f6205425e41a19e023b7c23c8ef4832f0a7c142419185ae01aa0c3c18707a600fc62941878fba0dfc33e417382e60b620c2c1dd0285060e06f82b682ff0a5411b41798cb612ec00d920300aa00ba0bac52b0a6e19642bf416f8e2a17220b4c717001d052659c800c82631594313809281eb0b5423740a7a30a03d2032c351142100b6006843c800b0524002806502d200b4034800502620f3c1e983b5007e088c0b78e2f02ea41b40409115220643dc7f7893121fa0e1c0534175854a4a5a053d1111fde43dc0ba80a7220d05d623983f8814f029c33e416f800a05bc84881f701023fc20b7c131079e00140ba816f0c0642240fb80811fd105d62b9857501023f920b7c54b007e01a409883b523fa085c2c5882b23d247dc8f985b9208640e43548387207900b6034800502620f3c1e9803f21ea442c106910d06be15cc2a5817502de07340ec821711820a9481d906b038200b20bac00500cb15a40324171999a07f20b7c02b221607e47b04169800a01920add049180500160988271000a000c61a806882af00fc035414b80a601aa0a4c12f026101960988003007e01940298be4827b29745154131807e05fc56e85a517c903c604f806a814f03c431280a680d709840354081807a4964029808081db1af40764129849a08540544121981e063a085c06f001503ee01594e71a2a0f24850402b8056000c07d810500d500ae0158f4f020a495c64f41058076002a07dc02b1e9e014c64f402b805600f485e90d1044a088c10b90d31c360764817908b0a96180c8f9882f23664ee45d140efa35a48e2074c5ad11ad030613e862f05010026143800904f5025614d80a080eb01a43558246806f0f7c8f9400b9d6600dc75680751d7a3aec301854b0016398410b8c8f1d1e3abc3808573077e226a005cebb00ea3af401b8ead007e323c75783bf03ea39e4029806b001603a420181711d6100de01b80751d7900de01b86031d7500de01b8e8f012a08646e040378182398401b855d012a37041138ebd0b221f7c75d40c1812a088c6e040959d7600d42a783c501821ebc38f80751d7a11640f0400b9d7a0ed401f80e900060f4c1e7800b1d6e3abc20392571d723704301854b1cf207d4730821724363aac04a8e8f050e1abc05a91f31d2e20bc09887b904be3ad2005cebd1d62105c00583cf1d5d002e301858f076a152c2118d190f7a202c00583e102921f2a076c6c3034901d6097807501da3ab203ac2271b82086c7478077044a39840198ebb0aa23aac03a80ef01f60a7496780950f5a0c8c20491b324263ac2077c0ef1d7501d675992b71d5a3aec1e2807481df0f1475940ed825e53c2074c3d31d6e00fc09e8635095e19f2068c1dd10a61b8c16440cb822636e2064c6bf0d8a069205ec259037102b629d804b01e607e41db80c88153009411540a7808a0ac44bb80430215027e027805106c5026e387804324e9025e24581ec808708bc0214093803622ea047c22d11122322021c04325fe0864021936b0c9252c4021814104d2003c0004043800219ac00d86410c8e19243878043011e232412681a5047a0bfc35f81e50125023e0218649011e47f4358822b06a20852047c0430c76023c339870f233a006c32086470d3e05440b985fb0d7e0cfc47088bb29f618fc7be915d1c8e45342e6912280871c3c0598043014e023c339801b012e1b4419f816911c23df477440978c92191c11180b30086029c047867300361afc456809b012e1fe49e18a0b186a360a04dc6f50432027c05680a70036093406582ff005e079490a80ef02de18b2047c46b011d024e0b99183164a0b7a047c0930e1e023c04b81b725f221e204bc6bf0c92025c12d804302e647f435885d2812f1afc32481b51536029c22a92f681271c3c04786d10a0221e2047c6730cd61c3c8ce801b0c82191c324808f05fe041404988e1119236b452d83a30c76095422a80d1114a193428140938ce61904387919d0cd636b432486470036023c08282ff034a08f435f83a507520954126845501a20d0c15581a0811f36b40908667021a2324a1b81a516760b7a013c027030d01ee013872680cf009c4104043844e1282004c0090585009e021805503a6009a021c71d008620fc109807b0f72)))) (q (q (ReplayFast.packedGroup 6 0x169400188a51b8d03e66e382791c9203d60fb8dee811307a40448122808f01a4023800a815702ac5c7888081d73ec401440d3807e064204dc0910006169406980f304f2026a069c0031a7a169406f825506da034c1128081002200f410b80e3005a03a470c8d0f205903a6095892681c715542a7916081ab0b348a540af86da024604880af0089031e9c38305018d02be0578249015e02d62d28003186902be00381fc813706b40054091808a001c3458049807e052a022c0451ede0124822912703f238ec84c806784761be49ca4049809244a41ff80668093012476b815d008101ce02a806a80cf4264893804503f23dba024c0e9008b3b5c8fe912b008a08948948217208a164487382231c6a012484c824900ce41c434a8301276e46cc417920880cf1aac14883030c3202d4a20815101c50126112912921ce47f489586ab22ca085c82285910092019c83886190471019e8fe82e1008a085c152869517e64dd48cb4049852e44ac8fe8ed6800f15a40b3800712c219f2003d39d042e02042b48049234a04bc0018167038a0a9c324800717be09d41508c5104b5001e11180050ad201248d28003028e3a240b389e10562001c10b8081025e4fdc2b781c514ba190ca17813d02f2151c125810907da54dc01383870a4e019c2e5807322b1019e0b181150ca612cc1938b12808300ec182806a805f4c0423682b4803f0bac0134017803e005c035402585ee065a011c027161224045498023005e009450a89510002010c1ff82f90da6056c52284af0bcd00960128a6f00822c14011802f1612009c549890103660c7494d879f0f264d6452286f900010106017809b004500be011802514de2c240138a93120206cc58589f90d0e21fc3d3873b0fb22544017817d02f604ec582804115a613f406a80910c6a02bc2d6806701b103561ff80672621024604891bf191a0f5c69c8aec812304d444b40418e1a024495a402f804600bc0598ad2805f00945378b0b004e27e4549890110fe1e7c3c9830704ba00bc3d1874300462c240208951230608c452283bd02223192020ca6f0d0e21fc3cf879306120c1c14387a110921dc43d3879d0e1a232c46784e9271e489c8d18ad30b5e186431e84fd108a25248d985dd103a206c0ef8852805f008c06a815d004e2a4c480802514de2c2c43f87a110921e7c3c987a70f3a27e40118b090e1a2b4c01784e909fa4e3c4a48b050b5a0f5c95e8201034500be4a880d50d6230e40138a93004a2c2c537890100362c2450a82f110fe1e8c3a181c1033e110455c812f008200bc07587eb1602044c63240d5804e00944fc806880cf2edc0cf4023933a019c50a802303522c2a011cb09003624040138a93004a29bc4ce80d5057e1e8c3d38067142a03d456980910e9a1d0c38685d712a20bc408d84e90fb6070463284af033e11040878113083a107c55c8b0107d60fa401140f595260afc3d3874d026624040d9815480cf009c5498b09004a29bc480899d057e1e9c3a6813301aa06cc0aa899d004a29bc0138a931612240415f879f0f2603d45858cbd04ba4b8c1008ad30d0e1e8442480d50366006c048806710fa22a4057852715da18d4124806907ce0ad402281e70631019e048899d004a29bc0138a9316120afc3cf879301ea2c2c65e825d25c608043d38ad30d0e0a1c3d088490fb2035400d85ad0b6216bc115824903ae075412d822d18da1dac41d93af0d6a2c1403383e702e20c62033cb090e1a0cdc48088cb119e3c2c57685e10faa02e4305806700ee186c21240f5804e2a4c584802514de267415f87a70e9a2b4c324951309d249ba012c02701ea03e4012815916161a440978c0482b324045498b09133a325c3cf87710f4e1d34196869f02c25114582852702b1009607c895101ea009c4808a9316120094433879f0ee22b4c0b080b326ea2e3c11586f30dd20924153867882c30804105920f13a103e601380f904b504d62578b2c81f325440138a93142a0bc407c813502262c2438689010582104a09ac95101ea2c040b0811f8976406207cc20b01ea04d458084bb12a205843f580f90736064c08f85c119390586584802715261c344808f0b02c22bb209ac951148a0444584802715261c3450a82f108261e8c3c5879f0caa4d4c09a81bf133904d612e8a930e1a0cdc9b58b0b026a30c458241358d0a019c2f0842b15d903d655c8b09004e2a4c3868901036621b441189d115da033c0ed813512a1009e0fd820d133a07fc17e890112a2065438b801b16120cf42f180b7042636ec5858ad32a4a2ae407a8a6f004e1f0458040f58bc6061438b82fd235606340c48ab5104a291435c8679033e192c07a421383fe0bf432b40278d0e04cc089833b004e29143cc8b9518e90616328865d0cb62914a6d82ed030907fe106806f1202254450a821305c20bec522811103fd084e7e5800a841b0834480415b8086056a106d53712a22c2450a824d0ff227447e58a45016e332c0888fe70ee5081e2f1848e83ff319439f87710f1203440fdc24d13a106a603781a883eb248417689de83530cbc03441958352099a067c20b019d02b627d8996800f06540c68006805b0ed403680df076a18fc05681f504b200b40fd841f076a027c77141fb8c7e447c0fd81ff010200f4095838a83ff0ed412c863f015a00b477181fd84f2) (ReplayFast.packedGroup 6 0x31432480930296023c2ed80a7038227da053c9af28961ae498889df0e660bec3b8835b10a6062c0ed8c0e80cb190432380e10126023c0628649095e01940a580a7011228744d781c10d7227dc3f689de814f0194324892080cb0194051c6410c8e038404981a080cb190432380e10126028c0628043095e023c32486fb0afe1c3c1ab8065015a029a032c6410c8e038404786490df612bc2bf80930fda538402180a30366194c062814900de1afc38784a5064a01940a282230d1502c607b82811a4e06b41b240a3895e1924021806f022a192432080e10c8e023c37d857f01260314387835701ae01940a281b10162028c27d80a70241051636482ad0455035e32486410fda035c32386fb012603142bc8dad09f605540f64115864606cc07084af0fda1904323808f0c925384021806f01260314588811505a2085c345816102e212cca2f40e18d7e1924021833f00de002c324804301c201bc38786bf034a196c32c83210a46190432381bb0512051412681eb09cd06ee324804300de06cc12681eb046a3bec0fb8e8281c3191c35f870f0c920384324804312fd06ce0d9870f03761924013833f0a46010c172810a837f1924021814e8377190432380930045038629181a50396084407041b3804e19240218691036625ac4f489f3063e053a0d9c691004e1924021806f036606ec034402784ae009a0d9c06f036506ee18e832912f903ae15c80ea826b04d404f41b9825e50ba0d1c0592421065602c942083030ae4308416d80b2494a016c02d062d056e220807280b304bc036402d80320ffc33e812f256e157c15c83ff14ba04bc0b6815b27a217647e38227044a086c10e8287037600b402c8181032a549c080831080b3016468491b907ee0e9c0d1402d805a06e48dc83f700aa068e0d1876483770ae4097816d07fe29740ad82250a1a06747ca90bf03f2457a00dc5f70035032632d80c88343023c04f40b7a47e002c0fc81a080f70cf405b807a80ff52cc03f41b38f0201a20d8c0430305015e1478e9a8037006c16240038006015a045c0030115031e00d80c6803f000c00f40278006009a011c0030045029e00180a68253000c09441ad800646120d4c01b0f0d02a600180a880ff006c03f405d800601720d1c01b1add067e001862c832f006c3664195803608120c7c0030bd9061600183f482ff000c45a417d80060c4a0bdc003114905e6001884e82e3000c481416d800612620b1c01b10c10586001872a82b7006c1ae4159800624220aac0031ef9052e0018ee48293000c2a0414780063a22096c0031e15048600d8d80821b006c5c240fb803605b207cc003142d03ae00d8c5081d3006c47f40e18036239a06fc0032681036e00193ec8193006c90140c580362362061c0031869030600182da813f000c12d409b800606ea044c00311dd021600188ec8107000c4744073800623da036c00300d9015e11d82d304b60bdc1ab835900ae5384044406385725432008c03900e60f52006c4170106107a001c63f0136000c5a98149002219f461b824f001a09fc02f400381be03e4001928d00c6021404f802d2971027e060863f0b0e004461b805e810b000c060801901d60214a7580f9083e027c00b86690cde0c84064834705d2134405d869d11ca494a042c0c101f2000c946801929b203ec031802d124e470c25e4063818203e431f86690cde018c4a58003251a093c2578259018a00b45578a7b10ce06c43d187432566078c0968aa9146e043c8e183330efe030a031c0f90c7e026c062808500c6014ca618148810b0304337866900060064075834729f2005c07080db01f24e7404285670c860992062c5870022018a060c09b001a03e431f8003049e4a3413f80c1021a00f404d800300c603a4a5c40c1800653e4a6c824f04fe031407c80c10c4a03ec2ea8af511b21aec8c4847081f703ac1be841e8183000ca7c824f04fe4a3406280f90c7e043401e81210692272c52e838307d231740c780fb0181048601e824f04fe03e431f80630006094c808410d80d6015452e8b3881f3000c9d940eba766106a074c04b07864042060c003021a249c03140ab81f23d9400290ed01564b3c07480c1211d03a600280e9003a03ac03440ab81d202ac03440c1818205fa055c005015503e600280f9044a445207cd0ed0aaa088c71781470bfa03e44b187b123d247cc0904147a1da440c1118e2f0aaa03a40a387e1010243dc0168fef12c61eb43dc83db084210f20a3c263076a440c876855507a243dc10b903f0446164471780351a1e258c0f0843f0f5a1ee41ed80811fdd03a6002863f028e2f94001863f211e051c01e8011002e00b412a80e8828f09e40344121842e40fa075c8a50b49030613c8be481570ed42f2802c80030004014c2b906cd000615c956104b21d5c15c81471d120944000825719f60f441e9811b01d600f4aab8223042e4a5c02e88e3018214b4090802907fa02ac0f240eb84b21d5c15c814707a604f405980eb015104f612c8257023624e461a800a800f004400383d4827700e4a0d8aca826b059409a82b901e6090ca1740f9800e096407c41358572059467d8135273a24f209ac16502370ae42344109857209ca07cc3b50fc200b2078c03b01e103d607c8e47003a392470c81f91bae020407a40f981f2386404884af06da)) (q (ReplayFast.packedGroup 6 0x113c371802b07124dc44d7885300f6076c1ed804d027204dc09587c30062004a016c0b714160f9c50d83d7005e032401680430976287c50c802709d61d12016c0b714160f9c02184eb016e282c1f38a1b07ae03240218a1f0d0a130c0168a14805f00bc044892113ee02dc064802914320d8401a402f811227dc0648921005e12bc25d8a19006b044c596402f8192022401180b714160f9c50d8043143e1a1427583d713ee00b4261880d0f52366464c402d889a113c2248a18805728644908361091900a63f5819b253d001e003806c803b066c06a401986da0f52005c00b003200540158029000e0ed401d801d0aaa09e40358055005e3c347a3836f0f5a1ecc3d887b9107647a412f8721005a3d3424393011eae06647a1402f805a0ed400c930d005100b614380c2803b022c1da80190052005409780071eaa36f43db875f0f5a1ee401d802b21c209e40358fe100aa42b400e825f0e424334243802e803b00ec0359091017e158c70f401980520054015800b090611fc00c80f121b50066045800a800f001c00ac3d307a2005400e8019008a107c0788065007a085c040806f00c600b4032801d07a60f4400a8019008a00f410b808100de018c402801907a60054022841b083e01941e8803d042e02040378063002e02ec01a85350a7a3314389800d07e500d60228015002e0f4c00c80bb00ca007401e82170102017420f80f1083601e4200841509f6002c0348075006a3bb203ac0b1018e031460782ed064e0362037c06b009e005c9b8824d0dae01e467a807680cb0194022801900de1bdc0318045002a005c1e980190176014c1268717012d01be0328243003a0f443fe843700c60634052406587a6006400a8045083e03c400e805e808b0074111845d002a051c45f805e806b07dc73f402d805a10dc0c6935b06b605b2016c6ed0d9605b40068194802b007400c801507a202f43fe8063005a201438b8043008246ac573850d031a01d4219843716ee02842d08664805b02f44a58a0b05e60414031814702c61bb400586cb00dd005600e802d026a00641e98015076a2a24081804501ea00d407183730f5a46cc11690c318da40b410b823b01e500b600c8015014600b40b9808b0da500b6032871316ea00b2051c3d3008a0064071801501ea00d41e883b506e61edc39880a301e21434a1482688147051c00b80f5014605440db80fb27be22344618c77229d028e020819d1dd5005600e801508ba088c0794015803a02f43fe83d1095e0ed425d8adb0146074c097801501b5028e0518043100a067410c845d0a1a04fc45e40a392962a240c28d6d0086038201bc0370145039e1168062806f02c427880c48003000401b4033800200ca001c0010005007e000801e8047000401140e580020aa2070c00102ed0376000819e81b300040bf40d7800205f2064c00102f1031e0008160818b00040ac40bd8002055205bc001029502c6000814881470004096409f80022c4204dc001143901fe0008aa080c7000404f406183461c4c311807e80b7092433e40018086095c00780b10002028c15c8061083e106c28384d300b6000408d810a80b7000404d80a300c60b8408d8715021205bc9ce80c300b6017a058c0a30162003c0b740b1814601b40dc85eb01620dec201800106f2031c075850700c2190c09880fd000902c6051806d06f20dec05e80610572107405b81b901d6190c09881d9016102de051806100da0ae420e837902de03ac13880b71a8e2dfa05bc0a300da05bc03082710572107405e80b08003059400040b180c20ae41288f1d045502b628380e4814f148c19f845f081d028e0b2813c80ef026c0c8406180da02f40848017031e051c38a818129d200e412b800f000207245a9812b013649549b981b5001500961a08024806f027c11d80b3045500ce618809e805300a403b806d014e04bc7a280450096117430e90a32142180c7098033006e265c84181530146427a01bce13048605440308037212e409c2de8521086e09e43b240a7825e012c22e841f014703c400540778052011411290a30446384c05180dd00ed028e2a590a080ef085c84190270b2201dc8f9882f236608249dc830120ba1a540054029814602440148c8f005600fc053801702c204b406481710966517c58840a780da055c52e802081470f4c0364093801a19f2047c4b7024d020e50a89df14362fe450c404380da00340978c0317e60dac00e88b6801b023c44e8083011e0c844f0867300ca06cc3248043001a03a4322939d00de02da006c083011e0c84347866901da27840328649008603bc049800d20c24fcc0b940938106023c190868f0c8e19a41a280ed13c20194387815f1a7a0d4c09d841e811f019402c94b28107016403294b300b2019432086470e1e020c647804900fd020e0218649010601bc19f806d00ca06cc074864501cd020e323864100ca19242bf805925f901960df80a701060194324804300de038405186410c8e023c062864905e6002c33982fb06ae02c40b38d828107020c02189110c82191c07080c5129e190432380e10126255c320864701c2023c48b86410c8e038405383290356024c0628161064624ec05c86bf12661fd406c892d0e660bec3b8835b241e062498a40a78c92248432480890c82191c07080930c92287407086470c82) (q (ReplayFast.packedGroup 6 0x407380110116051c10c8017003200140108009037900460088012800b001401140098012004a00cc23b0045005e10580228023051c00a800700c602a4350845d048a006a007c2ef000100362d28003802a000c00680108007000c007835906ae007c14380b5002a001c006822b002e051c00c801d004e0d440468aab05ce04a200cc14706b2001c0e3400d8006003c1ac8357003e0a1c05a8015000e323c0a380d3015e064c0e3800d0aca129c00c8d8305c6027c3018e72803b051c00e9373059e00bca46401f8492004a00cc04328e100360068b1a8013011c10740058dee2f92001c06d00060db41e78091000a0004031800f26e200a417a80c6800b0014124802b00da000c0ab804f06da0244024803f079e0014143812f00120734014808700fa061c0fc81f308860de480392290e2e201402d804314ba065c1c38037014d000e001806d005605ea001c019039a001400182490095000e00c8edf000a01b400481cd00050066002828700da0ed4967400383f200a400180a8800b004c00c801f000a030c35940058186007c00980950009007e009802b028e007c024936d0062003c002828f005a1fb445c4031839a017a00fc0c30032007c01481f91dbd007e00c8013028e39f40e1805700d1006600981cf03a201b40a38009039a0db400c8295051e00a4007816906ae030c04a801f005a080c00e948d015200be015806d061a0c2c0d2812300e208fc06f8190805b1614726401f80da04bc1da8147038636fc75385430f6202640338e8c8033030c0344009805e01b400580150012003c0b481d308ba093402a8019005a0f541ff840706f2033403082fd01c9006622e80090306057400c8af31cf90066036801503a6015400c4009805e01b40058015039a003c0b481d306ae0144027801f0306057428b81f10011007e0e98055009e00bc036800b001e0d5c10c801500720734059803100260b7404a82c3000a09dc00f4031805e01b4124800a805f01b40fc82e1039a00540a381d308ba013c05582950026006c01780930cfa54dc056808b043200c2017c1d3009e005422e81f901560a5400987ed00370b84031801b01b9009638b8053005607ba011c04313aa245c0318085004a00a417e801305f60d5c4e68043136a008c088809d016631944e9873f0f2622844dd814101822002011c0230025009617082ed05e6004c4da80630fda00bc257802500d9008e011814e805b10441ea4025804a018c00a8cb52576005c22e93950a6a2ad40944025804a005465a8175257500960318013028e030c00a88931b060bec9b9402393aa0cbc4af4021804a00b2000c001004201fc53f858900e603e40218aa30e12208c5479525138a008c01a803b00b600ca01aca7f008a54e4257807307961f1c39e8747006a24ea01dc033000201cc0108a7f00862a8c01184f101f201fc3848823151e54944e285f90b1201140a88635007612bc19086730cd21a0c01e838907961f1442492272722033c083918a807b0004039802114fe010c55180f900fe1c2401e403b8c6a0004039802114fe010c551807f01f21c24a9289c510462a3c9b8800100e6008453f80431546008c03f80f90e1254944e28823151e054401d8a59272204cc34391cc8077082c0678615029900ce011800101f201cc0108a7f00fe010c551870910462a3ca9289c5151205440098d9316d618dc52c86a3019e069c54e40218042010c551402180fe000401080d700e62a3c05c804d01f224ec98884270e6e1ccc39a83890e861dc43a5802309e200ec5f78a9914b21a9c277943300662db40c9943710c5013607c8073097624ec0118a9926224b4401d40218002054401080431b22053a010c0431546000407c8073004613c449d802114620b1c088812518be1cfc52c87710f12034421589c48043010c5518021023e2a62010c4f101f200ec39f87410fe6200c3a580ff17de2a7434d8a5880030004257804d00ba00840058059058d0086124802080bb0134000807f00e624ec0d780d7151e47b4213873707121d0c64086a709de0b1c0878124804300840264059a0323202026c001127629fc25b8022800301b400080219b360132000c073127606bc03f800101ae2a3c8f684270e6e0e243a18127021e044c2778a98800326340008101002a003c035810d00410006000804d801e002a000c98d00b20b1c023820f000e00045444047823204740d485d0808b29fc0ad807e807b208c547952526e22712012d517004900ee08984b3024d00d60d7816b011d00c65868024805f21a41538c74804b0acc0238012801300240128012805b09ec15d8012805700540364013805a004c170802a805b00b400982e1013602240fa80430e2e197450f8709049a26bca92867f002a2802016c089035e2482009c02d0136004c044802f124200c44d786b905f6277a018c24d005f003c016c10b100a00ae4fb8d990053002c03640138192005401787ed011202dc0098435135e178c06480291432277c32a811703ba07d40a14013805e02dc5058089087e11041f583e7005a201c404880d0fee1dd4009802b0112110421f802f141602dc1f583e7005a203440387f710121dd400980c92a5e40644d7820713bd00ae1b087ed0105004e50d888b111e02dc06484af0976020c50c8921004e0bec08980cb035e) (ReplayFast.packedGroup 1 0x368001000a000c40240058082000c0038001004a017a001c12f00050006003812f001a002c007812f001a005433e800b0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36379 : (runProg 6 (evenMask 217) (s36379,get4 s36379 0) p36379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h38 h48 h68 h76 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3730,Z7361,(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5547 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1923,Z6226,Z1923,Z1923⟩,⟨Z2865,Z6940,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z226 65),(R Z4162 u106 106),Z7632,(R u65 Z226 65)⟩,⟨Z1285,Z5716,Z1285,Z1285⟩,⟨Z2148,(R Z6424 u104 104),Z2148,Z2148⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z7062 u10 10),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨Z502,(R (R (R Z4885 u48 48) u106 106) u112 112),(R (R Z7714 u94 94) u104 104),Z502⟩,⟨Z1447,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1447,Z1447⟩,⟨Z2394,Z6548,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R (R Z7167 u10 10) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5135,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1760 u106 106),(R Z6112 u10 10),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2636 113),(R Z6663 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,Z7259,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3769,Z7413,(R u65 Z25 65)⟩,⟨(R u86 Z1112 86),Z5587,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1977,Z6258,Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z6981,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z282,Z4510,(R Z7649 u116 116),Z282⟩,⟨Z1317,(R (R Z5747 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2231,Z6460,Z2231,Z2231⟩,⟨Z3183,(R Z7101 u10 10),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4975 u48 48) u76 76) u112 112),Z7743,(R u79 Z557 79)⟩,⟨Z1504,Z5915,Z1504,Z1504⟩,⟨(R u49 Z2514 49),(R Z6575 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z7186,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5179 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R Z6148 u10 10),Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z6687,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7284 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R Z7442 u94 94),(R u65 Z66 65)⟩,⟨(R u88 Z1161 88),(R Z5624 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2049,Z6287,Z2049,Z2049⟩,⟨(R u124 Z2992 124),(R Z7006 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4611 u38 38),(R (R Z7670 u104 104) u116 116),(R u79 Z328 79)⟩,⟨Z1355,(R (R Z5779 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2300,Z6492,Z2300,Z2300⟩,⟨Z3211,(R (R Z7118 u10 10) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5014 u76 76) u106 106),(R (R Z7779 u104 104) u116 116),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6056,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6604 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,Z7226,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5455 u38 38),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1826,Z6172,Z1826,Z1826⟩,⟨(R u86 Z2783 86),(R Z6889 u10 10),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3649,Z7305,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3880,Z7573,(R u68 Z174 68)⟩,⟨Z1241,(R (R Z5668 u48 48) u112 112),Z1241,Z1241⟩,⟨Z2109,Z6336,Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z7041 u10 10),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z4710 u48 48) u112 112),Z7687,(R u88 (R u68 Z396 68) 88)⟩,⟨Z1394,(R (R (R Z5807 u38 38) u48 48) u112 112),Z1394,Z1394⟩,⟨Z2343,(R (R Z6522 u94 94) u116 116),Z2343,Z2343⟩,⟨(R u63 Z3239 63),(R Z7136 u10 10),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,Z5102,(R (R Z7830 u104 104) u116 116),Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6087,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6635 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3508,(R Z7243 u94 94),Z3508,Z3508⟩⟩,⟨⟨Z935,Z5520,Z935,Z935⟩,⟨(R Z1894 u38 38),Z6204,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),Z6916,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3692,Z7341,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7375,(R u1 Z7 1)⟩,⟨(R Z1048 u22 22),(R Z5554 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1958,Z6231,Z1958,Z1958⟩,⟨(R Z2883 u24 24),Z6961,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4354 u48 48) u112 112),(R (R Z7636 u94 94) u104 104),(R u65 Z237 65)⟩,⟨Z1289,(R (R (R Z5721 u38 38) u48 48) u112 112),Z1289,Z1289⟩,⟨Z2191,Z6436,Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z7066 u10 10),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4900 u48 48) u112 112),(R Z7723 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1471,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1471,Z1471⟩,⟨(R Z2398 u112 112),Z6556,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3266 63),(R Z7172 u10 10),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5140,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z6123 u10 10),Z1765,Z1765⟩,⟨(R u20 Z2666 20),Z6671,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3572,Z7263,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,Z7425,(R u65 Z29 65)⟩,⟨(R u86 Z1121 86),Z5597,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2003,(R Z6266 u104 104),Z2003,Z2003⟩,⟨(R u113 Z2952 113),(R Z6986 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z288,Z4530,Z7656,Z288⟩,⟨Z1324,(R Z5755 u38 38),Z1324,Z1324⟩,⟨Z2238,(R Z6467 u104 104),Z2238,Z2238⟩,⟨Z3194,(R Z7106 u10 10),Z3194,Z3194⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z4982 u38 38) u76 76),(R Z7752 u104 104),(R Z588 u10 10)⟩,⟨Z1512,(R Z6030 u10 10),Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6582,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z7192,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z759 15),Z5191,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1811,(R Z6155 u10 10),Z1811,Z1811⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z7289,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3847,Z7448,(R u65 Z71 65)⟩,⟨Z1168,Z5640,Z1168,Z1168⟩,⟨(R (R Z2054 u38 38) u48 48),Z6292,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u124 Z3004 124),(R (R Z7019 u104 104) u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4654 u106 106),Z7674,(R u79 Z341 79)⟩,⟨Z1366,(R (R Z5789 u38 38) u106 106),Z1366,Z1366⟩,⟨Z2319,(R Z6499 u94 94),Z2319,Z2319⟩,⟨Z3220,(R (R Z7122 u10 10) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5023 u38 38) u76 76),(R Z7788 u116 116),(R u79 Z658 79)⟩,⟨Z1618,Z6064,Z1618,Z1618⟩,⟨Z2541,Z6611,Z2541,Z2541⟩,⟨Z3451,Z7230,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5464 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1835,Z6184,Z1835,Z1835⟩,⟨Z2791,(R Z6895 u10 10),Z2791,Z2791⟩,⟨Z3661,Z7324,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z3885,(R (R Z7581 u94 94) u104 104),(R (R u68 Z190 68) u84 84)⟩,⟨Z1259,(R Z5677 u38 38),Z1259,Z1259⟩,⟨(R Z2130 u106 106),Z6344,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3100 124),(R (R Z7046 u10 10) u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7691 u94 94),(R u1 Z426 1)⟩,⟨(R u20 Z1399 20),(R Z5815 u38 38),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2348,(R Z6527 u94 94),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R (R Z7153 u10 10) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z715,(R Z5106 u38 38),Z7844,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6092 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3521,(R Z7247 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R Z964 u84 84),(R Z5525 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,Z6210,Z1900,Z1900⟩,⟨(R u127 Z2834 127),Z6922,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3699,(R (R Z7346 u94 94) u104 104),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3745,(R Z7389 u116 116),(R u1 Z15 1)⟩,⟨(R u86 Z1058 86),(R (R Z5562 u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1968,Z6244,Z1968,Z1968⟩,⟨(R (R Z2906 u104 104) u116 116),Z6970,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z247,Z4426,(R Z7641 u94 94),Z247⟩,⟨Z1295,(R Z5732 u106 106),Z1295,Z1295⟩,⟨Z2214,Z6444,Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R (R Z7071 u10 10) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z7727 u94 94) u116 116),(R u15 Z518 15)⟩,⟨Z1493,(R (R Z5857 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6562,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z7178,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5147,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z6132 u10 10),Z1786,Z1786⟩,⟨(R u49 Z2707 49),Z6676,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R Z7272 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3811,Z7430,Z35⟩,⟨Z1142,(R (R Z5604 u48 48) u112 112),Z1142,Z1142⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6990 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4540 u48 48) u112 112),Z7661,(R u86 Z292 86)⟩,⟨Z1334,Z5763,Z1334,Z1334⟩,⟨Z2244,Z6476,Z2244,Z2244⟩,⟨Z3198,(R Z7110 u10 10),Z3198,Z3198⟩⟩,⟨⟨Z618,(R Z4991 u76 76),(R Z7760 u116 116),Z618⟩,⟨(R Z1521 u22 22),Z6035,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2528 113),Z6588,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,Z7197,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z764 15),Z5431,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R (R Z6160 u10 10) u116 116),Z1815,Z1815⟩,⟨Z2764,(R Z6704 u116 116),Z2764,Z2764⟩,⟨Z3635,Z7294,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,Z7466,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5653,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2086,Z6311,Z2086,Z2086⟩,⟨Z3018,Z7026,Z3018,Z3018⟩⟩,⟨⟨Z349,(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z7679 u116 116),Z349⟩,⟨Z1375,(R (R Z5797 u38 38) u106 106),Z1375,Z1375⟩,⟨Z2329,(R (R Z6506 u94 94) u104 104),Z2329,Z2329⟩,⟨(R Z3227 u94 94),(R (R Z7126 u10 10) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z671,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z7808,Z671⟩,⟨Z1629,Z6072,Z1629,Z1629⟩,⟨(R u49 Z2545 49),(R Z6619 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7234,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z879 20),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u68 Z1853 68),Z6194,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2796,Z6905,Z2796,Z2796⟩,⟨Z3668,Z7333,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4034 u48 48) u112 112),(R Z7590 u104 104),Z194⟩,⟨Z1265,(R Z5692 u106 106),Z1265,Z1265⟩,⟨Z2135,Z6404,Z2135,Z2135⟩,⟨(R u124 Z3110 124),(R (R Z7050 u10 10) u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4826,(R Z7696 u94 94),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5824 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2367,Z6535,Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R Z7158 u10 10),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z721 u94 94),Z5115,(R Z7850 u116 116),(R Z721 u94 94)⟩,⟨(R Z1734 u38 38),Z6099,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2596 49),(R Z6648 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,Z7251,Z3536,Z3536⟩⟩,⟨⟨Z969,(R Z5533 u38 38),Z969,Z969⟩,⟨Z1907,Z6215,Z1907,Z1907⟩,⟨(R u127 Z2846 127),Z6928,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R Z7351 u94 94),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,Z7394,(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5573 u48 48) u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1972 u104 104),(R Z6252 u94 94),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6975 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4470,(R Z7645 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1303,(R (R Z5739 u48 48) u112 112),Z1303,Z1303⟩,⟨Z2223,Z6454,Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R (R Z7096 u10 10) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4966 u76 76),(R Z7734 u104 104),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R (R Z5870 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6567,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7182,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z5164 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,(R Z6140 u10 10),Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6682,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R Z7276 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3817,(R Z7436 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1154 u24 24),(R Z5610 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,(R Z6282 u116 116),Z2029,Z2029⟩,⟨(R Z2986 u60 60),Z6996,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z4568,Z7665,(R u15 Z309 15)⟩,⟨(R Z1339 u94 94),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2263 u48 48) u60 60),Z6486,(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3202,(R Z7114 u10 10),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5003 u38 38) u76 76),(R Z7766 u116 116),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6043,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6596,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7216 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),(R Z5447 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1820,(R Z6166 u10 10),Z1820,Z1820⟩,⟨(R (R Z2777 u22 22) u38 38),Z6712,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3642,Z7299,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z7488,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5659 u48 48) u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2104,(R Z6324 u104 104),Z2104,Z2104⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7035 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4689,Z7683,(R (R Z378 u4 4) u24 24)⟩,⟨Z1389,(R Z5802 u38 38),Z1389,Z1389⟩,⟨Z2339,(R Z6512 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z7131 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z694 u10 10),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z7823 u104 104),(R Z694 u10 10)⟩,⟨(R u88 Z1650 88),Z6080,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),Z6627,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,(R Z7238 u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z914 u84 84),Z5510,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1885,Z6199,Z1885,Z1885⟩,⟨Z2800,Z6912,Z2800,Z2800⟩,⟨Z3686,Z7337,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4108 u48 48) u76 76) u112 112),Z7596,(R u1 Z201 1)⟩,⟨Z1274,Z5706,Z1274,Z1274⟩,⟨Z2141,Z6412,Z2141,Z2141⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z7056 u10 10),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4864 u48 48) u112 112),(R Z7703 u94 94),(R u65 Z450 65)⟩,⟨(R u124 Z1424 124),(R (R Z5832 u48 48) u112 112),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6540,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3256 127),(R Z7163 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z5128,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1750,(R Z6104 u10 10),Z1750,Z1750⟩,⟨(R u113 Z2632 113),Z6655,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,Z7255,Z3543,Z3543⟩⟩,⟨⟨(R u20 Z985 20),Z5541,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1918,Z6220,Z1918,Z1918⟩,⟨(R u127 Z2852 127),Z6933,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3725,Z7357,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7363 u104 104),(R u1 Z4 1)⟩,⟨(R Z1044 u22 22),Z5550,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1955,Z6227,Z1955,Z1955⟩,⟨Z2871,Z6945,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R Z7633 u94 94),(R u65 Z227 65)⟩,⟨Z1286,(R Z5717 u38 38),Z1286,Z1286⟩,⟨Z2150,Z6428,Z2150,Z2150⟩,⟨Z3124,(R Z7063 u10 10),Z3124,Z3124⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4890 u48 48) u112 112),(R (R (R Z7715 u94 94) u104 104) u116 116),(R Z506 u76 76)⟩,⟨Z1452,(R Z5840 u106 106),Z1452,Z1452⟩,⟨(R (R Z2395 u106 106) u112 112),Z6551,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),(R Z7168 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),Z5137,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1761,(R Z6118 u10 10),Z1761,Z1761⟩,⟨(R Z2645 u116 116),(R Z6664 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3561,Z7260,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3773,Z7422,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5592,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1978,Z6260,Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R Z6983 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4518 u38 38),Z7650,(R u86 Z283 86)⟩,⟨Z1318,(R (R Z5749 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2235,Z6462,Z2235,Z2235⟩,⟨Z3189,(R Z7102 u10 10),Z3189,Z3189⟩⟩,⟨⟨(R Z562 u76 76),(R Z4979 u76 76),(R Z7749 u104 104),(R Z562 u76 76)⟩,⟨Z1506,Z5935,Z1506,Z1506⟩,⟨(R u49 Z2515 49),(R Z6576 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7187,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5183 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,(R Z6150 u10 10),Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z6691 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,Z7285,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R Z7443 u94 94),(R u65 Z68 65)⟩,⟨(R u88 Z1162 88),(R (R Z5628 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2051 u38 38) u48 48),Z6288,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u124 Z2995 124),(R Z7009 u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4634 u48 48) u112 112),(R Z7671 u104 104),(R u79 Z331 79)⟩,⟨Z1356,Z5780,Z1356,Z1356⟩,⟨Z2316,(R Z6494 u94 94),Z2316,Z2316⟩,⟨Z3214,(R (R Z7119 u10 10) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5017 u48 48) u76 76) u112 112),(R Z7780 u104 104),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6060 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6607,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z7227 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5457 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1829,Z6174,Z1829,Z1829⟩,⟨Z2787,(R (R Z6890 u10 10) u94 94),Z2787,Z2787⟩,⟨Z3651,Z7306,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3881,(R Z7575 u116 116),(R u68 Z180 68)⟩,⟨Z1242,Z5671,Z1242,Z1242⟩,⟨Z2121,(R Z6338 u116 116),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R Z7042 u10 10) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R (R Z4712 u48 48) u112 112),(R Z7688 u94 94),Z406⟩,⟨Z1395,(R Z5808 u38 38),Z1395,Z1395⟩,⟨Z2344,(R (R Z6523 u94 94) u116 116),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R (R Z7138 u10 10) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z5103,(R (R Z7831 u104 104) u116 116),Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2574 113),(R Z6636 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3510,(R Z7244 u94 94),Z3510,Z3510⟩⟩,⟨⟨Z936,Z5521,Z936,Z936⟩,⟨(R Z1896 u38 38),(R Z6206 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6917,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3694,(R Z7343 u94 94),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7378 u104 104),(R u1 Z8 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z5555 u38 38) u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1959,Z6232,Z1959,Z1959⟩,⟨(R Z2884 u24 24),Z6965,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4405 u48 48) u112 112),(R Z7638 u94 94),(R u65 Z238 65)⟩,⟨Z1290,(R Z5722 u38 38),Z1290,Z1290⟩,⟨Z2192,(R Z6439 u116 116),Z2192,Z2192⟩,⟨(R u127 Z3151 127),(R Z7067 u10 10),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4908 u76 76),(R (R Z7724 u94 94) u116 116),(R Z510 u106 106)⟩,⟨Z1490,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1490,Z1490⟩,⟨(R Z2399 u106 106),(R Z6558 u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3268 63),Z7173,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5141 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1770,(R (R Z6128 u10 10) u94 94),Z1770,Z1770⟩,⟨(R Z2668 u60 60),Z6672,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3575,(R Z7265 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,Z7426,(R u65 Z30 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5598,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2015,(R Z6267 u104 104),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R Z6987 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z289 86),Z4532,(R Z7657 u116 116),(R u86 Z289 86)⟩,⟨Z1328,(R Z5756 u38 38),Z1328,Z1328⟩,⟨Z2240,(R Z6468 u104 104),Z2240,Z2240⟩,⟨Z3195,(R (R Z7107 u10 10) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R (R Z589 u4 4) u10 10),(R (R Z4984 u76 76) u106 106),(R Z7753 u104 104),(R (R Z589 u4 4) u10 10)⟩,⟨Z1513,(R Z6031 u10 10),Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z6583,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z7194,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z760 15),Z5419,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R Z6156 u10 10),Z1812,Z1812⟩,⟨Z2750,Z6699,Z2750,Z2750⟩,⟨Z3620,(R Z7290 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z7453,Z88⟩,⟨Z1181,(R (R Z5643 u48 48) u112 112),Z1181,Z1181⟩,⟨(R (R Z2056 u38 38) u48 48),Z6302,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u124 Z3006 124),(R Z7021 u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z7675 u116 116),(R u79 Z343 79)⟩,⟨Z1369,(R Z5791 u38 38),Z1369,Z1369⟩,⟨Z2326,(R Z6500 u94 94),Z2326,Z2326⟩,⟨Z3224,(R (R Z7123 u10 10) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),(R Z7795 u116 116),(R u79 Z659 79)⟩,⟨Z1619,Z6067,Z1619,Z1619⟩,⟨(R u49 Z2542 49),Z6612,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7231 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5469 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1843 u4 4),Z6186,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u86 Z2792 86),(R Z6896 u10 10),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3663,Z7328,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z3886,(R Z7583 u94 94),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1260,(R Z5679 u38 38),Z1260,Z1260⟩,⟨(R Z2131 u106 106),Z6347,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3101 124),(R Z7047 u10 10),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4764 u48 48) u112 112),(R Z7692 u94 94),(R u65 Z434 65)⟩,⟨Z1400,(R Z5817 u106 106),Z1400,Z1400⟩,⟨Z2354,(R Z6528 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R (R Z7154 u10 10) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z5108 u106 106),(R Z7846 u116 116),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6095,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u116 116),(R (R Z6643 u104 104) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3522,Z7248,Z3522,Z3522⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5528 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,Z6211,Z1901,Z1901⟩,⟨(R u127 Z2837 127),Z6923,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3701,(R Z7348 u94 94),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,Z7390,(R u1 Z18 1)⟩,⟨(R u86 Z1059 86),Z5565,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1969,Z6246,Z1969,Z1969⟩,⟨Z2912,Z6972,Z2912,Z2912⟩⟩,⟨⟨(R Z268 u22 22),Z4450,(R Z7642 u94 94),(R Z268 u22 22)⟩,⟨Z1297,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1297,Z1297⟩,⟨Z2217,Z6446,Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R Z7074 u10 10),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4920 u76 76),(R Z7728 u94 94),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R (R Z5859 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6563,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7179,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5153 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,(R Z6135 u10 10),Z1787,Z1787⟩,⟨(R u49 Z2713 49),(R Z6678 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3589,(R Z7273 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7431 u116 116),(R u1 Z41 1)⟩,⟨(R Z1150 u24 24),Z5605,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2025 u104 104),Z6276,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R Z6991 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z293 86),Z4542,Z7662,(R u86 Z293 86)⟩,⟨(R Z1335 u94 94),(R (R Z5764 u48 48) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2246,(R Z6482 u116 116),Z2246,Z2246⟩,⟨Z3199,(R (R Z7111 u10 10) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4998 u48 48) u76 76) u112 112),Z7761,(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),Z6036,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2529 113),(R Z6591 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,Z7198,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z766 15),Z5433,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R Z6162 u10 10),Z1817,Z1817⟩,⟨(R Z2774 u38 38),(R Z6707 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3637,Z7295,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,Z7467,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 Z1216 88),(R Z5654 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2095,Z6312,Z2095,Z2095⟩,⟨(R u63 Z3031 63),(R Z7028 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,(R Z4669 u106 106),Z7680,Z353⟩,⟨Z1376,(R (R (R (R Z5798 u38 38) u48 48) u106 106) u112 112),Z1376,Z1376⟩,⟨Z2330,(R (R Z6507 u94 94) u104 104),Z2330,Z2330⟩,⟨(R Z3228 u94 94),(R (R Z7127 u10 10) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z691,(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z7809 u116 116),Z691⟩,⟨(R Z1630 u24 24),(R Z6075 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R Z6620 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7235 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5499 u48 48) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u68 Z1859 68),Z6195,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u86 Z2797 86),(R Z6906 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3670,Z7334,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4046,Z7591,(R u1 Z195 1)⟩,⟨Z1267,(R (R Z5694 u48 48) u112 112),Z1267,Z1267⟩,⟨Z2137,(R Z6408 u94 94),Z2137,Z2137⟩,⟨(R u124 Z3113 124),(R Z7051 u10 10),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4834 u48 48) u112 112),(R (R Z7698 u94 94) u104 104),(R u65 Z446 65)⟩,⟨(R u20 Z1408 20),Z5825,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6536,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7159 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u94 94),Z5116,(R Z7852 u116 116),(R Z722 u94 94)⟩,⟨(R Z1735 u38 38),Z6100,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2597 49),(R Z6651 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,Z7252,Z3539,Z3539⟩⟩,⟨⟨(R u20 Z972 20),(R Z5535 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1911,Z6216,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6929 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3716,(R Z7352 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7395 u116 116),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5577 u48 48) u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z1973 u104 104),Z6254,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2927 49),Z6977,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4478 u38 38),Z7646,(R (R Z273 u22 22) u38 38)⟩,⟨Z1306,Z5740,Z1306,Z1306⟩,⟨Z2224,Z6455,Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z7097 u10 10),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4968 u76 76),Z7736,(R u79 Z551 79)⟩,⟨Z1499,(R Z5883 u10 10),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6568,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,Z7183,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5168 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1796,(R (R Z6143 u10 10) u104 104),Z1796,Z1796⟩,⟨(R u113 Z2731 113),Z6683,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3602,(R Z7277 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R Z7439 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 Z1156 88),(R (R Z5613 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2036,(R Z6283 u116 116),Z2036,Z2036⟩,⟨(R Z2987 u60 60),(R Z6998 u116 116),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4574 u48 48) u112 112),(R Z7667 u104 104),(R u15 Z315 15)⟩,⟨(R Z1340 u94 94),(R Z5773 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u124 Z2276 124),Z6487,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3203,(R (R Z7115 u10 10) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R Z7767 u116 116),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6044,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6599,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,Z7217,Z3397,Z3397⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5450 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1821,(R Z6167 u10 10),Z1821,Z1821⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6884 u10 10),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3644,(R Z7300 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R Z7567 u94 94),(R u65 Z128 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5660,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2105,Z6328,Z2105,Z2105⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7036,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z4694 u48 48) u112 112),Z7684,(R u88 (R u68 Z385 68) 88)⟩,⟨Z1390,(R (R (R Z5803 u38 38) u48 48) u112 112),Z1390,Z1390⟩,⟨Z2340,(R Z6514 u94 94),Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z7132 u10 10),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,Z5091,(R (R Z7824 u104 104) u116 116),Z695⟩,⟨(R Z1655 u94 94),Z6082,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2550 49),Z6628,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7239 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z917,(R Z5512 u38 38),Z917,Z917⟩,⟨Z1886,Z6200,Z1886,Z1886⟩,⟨Z2806,Z6913,Z2806,Z2806⟩,⟨Z3689,Z7338,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,Z7604,(R u1 Z213 1)⟩,⟨Z1280,(R Z5708 u38 38),Z1280,Z1280⟩,⟨Z2142,Z6416,Z2142,Z2142⟩,⟨(R u124 Z3120 124),(R (R Z7057 u10 10) u94 94),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4869 u38 38) u106 106),(R Z7707 u94 94),(R u65 Z452 65)⟩,⟨(R u124 Z1427 124),(R (R Z5834 u48 48) u112 112),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2382,(R Z6543 u104 104),Z2382,Z2382⟩,⟨(R u127 Z3257 127),(R (R Z7164 u10 10) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5129 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1751,(R Z6106 u10 10),Z1751,Z1751⟩,⟨(R u113 Z2633 113),Z6656,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z7256,Z3553,Z3553⟩⟩,⟨⟨(R (R u20 (R Z991 u4 4) 20) u24 24),(R Z5544 u106 106),(R (R u20 (R Z991 u4 4) 20) u24 24),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1919,(R Z6222 u116 116),Z1919,Z1919⟩,⟨Z2855,Z6934,Z2855,Z2855⟩,⟨Z3726,Z7358,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7367 u116 116),(R u1 Z5 1)⟩,⟨(R Z1045 u22 22),(R (R Z5552 u38 38) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨Z2873,Z6959,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4174 u48 48) u112 112),(R Z7634 u94 94),(R u65 Z232 65)⟩,⟨Z1287,(R (R Z5718 u38 38) u106 106),Z1287,Z1287⟩,⟨Z2153,Z6430,Z2153,Z2153⟩,⟨(R u63 Z3127 63),(R Z7064 u10 10),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4894 u48 48) u112 112),(R (R Z7716 u94 94) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1469,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1469,Z1469⟩,⟨(R (R Z2396 u106 106) u112 112),Z6552,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7169 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),Z5138,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1762 u106 106),(R Z6120 u10 10),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2654 20),Z6667,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3563,Z7261,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3774,(R Z7423 u94 94),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5594 u48 48) u112 112),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z6984 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z286,Z4522,(R Z7653 u104 104),Z286⟩,⟨Z1322,Z5751,Z1322,Z1322⟩,⟨Z2236,Z6464,Z2236,Z2236⟩,⟨Z3190,(R (R Z7104 u10 10) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),(R Z4980 u76 76),(R Z7750 u104 104),(R (R Z586 u4 4) u10 10)⟩,⟨Z1507,(R Z5942 u116 116),Z1507,Z1507⟩,⟨(R u49 Z2518 49),Z6579,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7190,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5187 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,(R Z6151 u10 10),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6692 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7287 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,(R Z7446 u104 104),(R u65 Z69 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6290,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z2998,(R Z7013 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4636 u48 48) u112 112),(R Z7672 u104 104),(R u79 Z335 79)⟩,⟨Z1362,(R (R Z5783 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2317,(R Z6495 u94 94),Z2317,Z2317⟩,⟨Z3215,(R (R Z7120 u10 10) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),(R Z5020 u76 76),(R Z7781 u104 104),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6062,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7228,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5460 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1830,Z6176,Z1830,Z1830⟩,⟨(R u86 Z2788 86),(R Z6891 u10 10),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3653,Z7320,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z3883,Z7577,(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨Z1256,(R (R Z5673 u38 38) u106 106),Z1256,Z1256⟩,⟨Z2122,(R Z6339 u116 116),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z7043 u10 10),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4718 u48 48) u112 112),(R Z7689 u94 94),(R u1 Z420 1)⟩,⟨(R u20 Z1396 20),(R (R (R Z5811 u38 38) u48 48) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2345,(R (R Z6524 u94 94) u116 116),Z2345,Z2345⟩,⟨(R u63 Z3244 63),(R (R Z7142 u10 10) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,Z5104,(R Z7832 u104 104),Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6090 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6639 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3514,(R (R Z7245 u94 94) u116 116),Z3514,Z3514⟩⟩,⟨⟨Z961,Z5522,Z961,Z961⟩,⟨Z1897,(R Z6207 u104 104),Z1897,Z1897⟩,⟨(R u63 Z2821 63),Z6920,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3696,(R Z7344 u94 94),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R (R Z7380 u104 104) u116 116),(R u1 Z9 1)⟩,⟨(R u86 Z1053 86),(R Z5556 u38 38),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1960,Z6234,Z1960,Z1960⟩,⟨(R u88 Z2889 88),(R Z6968 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4406 u48 48) u112 112),(R Z7639 u94 94),(R u65 Z239 65)⟩,⟨Z1292,(R Z5724 u38 38),Z1292,Z1292⟩,⟨Z2211,(R Z6440 u116 116),Z2211,Z2211⟩,⟨(R u127 Z3152 127),(R Z7069 u10 10),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4909 u76 76),(R Z7725 u94 94),(R (R Z511 u76 76) u106 106)⟩,⟨Z1491,(R Z5851 u106 106),Z1491,Z1491⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6559 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z7176,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5144 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,(R Z6130 u10 10),Z1782,Z1782⟩,⟨Z2700,Z6674,Z2700,Z2700⟩,⟨Z3577,Z7267,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7427 u104 104),(R u65 Z31 65)⟩,⟨Z1129,(R Z5599 u38 38),Z1129,Z1129⟩,⟨Z2016,(R Z6268 u104 104),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z6988 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4534,Z7658,(R u86 Z290 86)⟩,⟨Z1329,(R (R (R Z5757 u38 38) u48 48) u112 112),Z1329,Z1329⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨Z3196,(R Z7108 u10 10),Z3196,Z3196⟩⟩,⟨⟨(R Z590 u4 4),(R (R (R Z4987 u48 48) u76 76) u112 112),Z7758,(R Z590 u4 4)⟩,⟨Z1516,(R Z6032 u10 10),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6584,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z7195 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z761 15),(R Z5422 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R (R Z6158 u10 10) u116 116),Z1813,Z1813⟩,⟨Z2753,Z6700,Z2753,Z2753⟩,⟨Z3632,(R Z7291 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,(R Z7461 u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5647 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2083,(R Z6308 u94 94),Z2083,Z2083⟩,⟨Z3009,Z7022,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4658 u48 48) u106 106) u112 112),Z7676,(R u79 Z344 79)⟩,⟨Z1370,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1370,Z1370⟩,⟨Z2327,(R Z6503 u94 94),Z2327,Z2327⟩,⟨(R Z3225 u94 94),(R (R Z7124 u10 10) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5026 u38 38) u76 76),(R Z7798 u104 104),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z6068,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z6615,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7232,Z3456,Z3456⟩⟩,⟨⟨Z864,(R (R (R Z5477 u38 38) u48 48) u112 112),Z864,Z864⟩,⟨Z1846,Z6188,Z1846,Z1846⟩,⟨(R u86 Z2794 86),(R Z6900 u10 10),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3665,Z7331,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z3978,(R (R Z7585 u94 94) u116 116),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1262,(R (R Z5683 u48 48) u112 112),Z1262,Z1262⟩,⟨(R Z2133 u106 106),Z6348,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3107 124),(R Z7048 u10 10),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4809 u48 48) u112 112),(R (R Z7694 u94 94) u116 116),(R u65 Z437 65)⟩,⟨(R u20 Z1402 20),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2355,(R Z6531 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R (R (R Z7155 u10 10) u104 104) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R (R Z5111 u48 48) u112 112),(R Z7847 u116 116),Z719⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨Z2594,(R (R Z6644 u104 104) u116 116),Z2594,Z2594⟩,⟨Z3524,Z7249,Z3524,Z3524⟩⟩,⟨⟨(R Z966 u84 84),Z5531,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z6212,Z1905,Z1905⟩,⟨(R u127 Z2840 127),Z6924,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3703,(R Z7349 u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R Z7392 u116 116),(R u65 Z19 65)⟩,⟨Z1075,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1075,Z1075⟩,⟨Z1970,Z6248,Z1970,Z1970⟩,⟨(R u49 Z2917 49),Z6973,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4454 u48 48) u112 112),Z7643,(R (R Z270 u22 22) u38 38)⟩,⟨Z1299,(R Z5735 u106 106),Z1299,Z1299⟩,⟨Z2218,Z6448,Z2218,Z2218⟩,⟨(R u127 Z3163 127),(R Z7081 u10 10),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4954 u76 76),(R (R Z7730 u94 94) u116 116),(R u15 Z525 15)⟩,⟨(R Z1495 u94 94),(R (R Z5863 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6564,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7180,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5156,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,(R Z6136 u10 10),Z1788,Z1788⟩,⟨(R u49 Z2718 49),(R Z6679 u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3591,(R Z7274 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,Z7432,(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),Z5607,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2027 u104 104),Z6278,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R Z6994 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z295,Z4550,Z7663,Z295⟩,⟨(R Z1336 u94 94),Z5765,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2251,(R Z6483 u116 116),Z2251,Z2251⟩,⟨Z3200,(R Z7112 u10 10),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z5001 u76 76),(R Z7763 u116 116),(R u15 Z622 15)⟩,⟨Z1553,Z6038,Z1553,Z1553⟩,⟨(R u113 Z2530 113),(R Z6592 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z7201,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5439 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,(R Z6163 u10 10),Z1818,Z1818⟩,⟨(R Z2775 u22 22),(R Z6708 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3639,(R Z7296 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R (R Z7471 u104 104) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5656 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2096,Z6320,Z2096,Z2096⟩,⟨(R u63 Z3037 63),Z7030,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4678 u48 48) u112 112),Z7681,(R (R Z374 u4 4) u24 24)⟩,⟨Z1381,(R (R Z5799 u38 38) u106 106),Z1381,Z1381⟩,⟨Z2331,(R (R Z6508 u94 94) u104 104),Z2331,Z2331⟩,⟨(R Z3229 u94 94),(R Z7128 u10 10),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z692 u10 10),(R (R (R Z5047 u48 48) u76 76) u112 112),Z7811,(R Z692 u10 10)⟩,⟨(R Z1631 u24 24),(R Z6076 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),Z6623,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,Z7236,Z3488,Z3488⟩⟩,⟨⟨(R u86 Z907 86),(R (R Z5505 u48 48) u112 112),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6196,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u86 Z2798 86),Z6907,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3680,Z7335,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4070 u76 76),(R Z7594 u116 116),(R u1 Z199 1)⟩,⟨Z1268,(R (R Z5702 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2138,Z6410,Z2138,Z2138⟩,⟨(R u124 Z3116 124),(R Z7052 u10 10),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4845 u48 48) u112 112),(R Z7700 u94 94),(R u65 Z447 65)⟩,⟨(R u20 Z1411 20),(R (R Z5828 u48 48) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6538,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3254 127),(R (R Z7160 u10 10) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5120 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1736,(R Z6102 u10 10),Z1736,Z1736⟩,⟨(R u49 Z2598 49),(R Z6652 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,Z7253,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z974 20),Z5536,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1912,Z6218,Z1912,Z1912⟩,⟨(R u127 Z2849 127),Z6930,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3718,Z7353,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7397,(R u65 Z23 65)⟩,⟨(R u86 Z1108 86),(R (R Z5581 u48 48) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1974 u104 104),Z6255,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2930 49),(R Z6979 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z277,Z4494,Z7647,Z277⟩,⟨(R Z1311 u10 10),(R (R Z5743 u48 48) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2229,Z6456,Z2229,Z2229⟩,⟨Z3175,(R Z7098 u10 10),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4969 u76 76),(R Z7738 u116 116),(R u79 Z555 79)⟩,⟨Z1501,Z5907,Z1501,Z1501⟩,⟨(R u49 Z2509 49),Z6571,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7184,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1797,(R (R Z6144 u10 10) u104 104),Z1797,Z1797⟩,⟨(R u113 Z2732 113),Z6684,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,Z7279,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3827,(R Z7440 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u88 Z1158 88),(R Z5620 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2037,(R Z6284 u116 116),Z2037,Z2037⟩,⟨(R Z2989 u60 60),Z6999,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4593 u38 38) u106 106),(R Z7668 u104 104),(R u15 Z318 15)⟩,⟨Z1341,(R (R Z5775 u48 48) u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6488,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3208,(R Z7116 u10 10),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R Z5011 u76 76),Z7768,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6052,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7220 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5451,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1823,(R Z6168 u10 10),Z1823,Z1823⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6885 u10 10),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3645,Z7301,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,Z7568,(R u65 Z129 65)⟩,⟨Z1235,Z5662,Z1235,Z1235⟩,⟨Z2107,Z6330,Z2107,Z2107⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7037 u10 10),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4696 u48 48) u112 112),(R Z7685 u116 116),(R u68 Z390 68)⟩,⟨Z1392,(R Z5804 u38 38),Z1392,Z1392⟩,⟨Z2341,(R Z6515 u94 94),Z2341,Z2341⟩,⟨(R u63 Z3235 63),(R Z7133 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R Z5095 u106 106),(R Z7825 u104 104),Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6083,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6631 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R Z7240 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u20 Z922 20),(R Z5514 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1892 u38 38),Z6202,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6914 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3690,Z7339,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R Z7617 u104 104),(R u65 Z221 65)⟩,⟨Z1282,(R Z5710 u106 106),Z1282,Z1282⟩,⟨Z2144,Z6420,Z2144,Z2144⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7058 u10 10),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z455,(R (R (R Z4872 u38 38) u48 48) u112 112),(R (R Z7709 u94 94) u116 116),Z455⟩,⟨(R u124 Z1433 124),Z5836,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2383,(R Z6544 u104 104),Z2383,Z2383⟩,⟨(R u127 Z3258 127),(R Z7165 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z5131 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1757,(R Z6108 u10 10),Z1757,Z1757⟩,⟨(R u113 Z2634 113),Z6659,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z7257,Z3557,Z3557⟩⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z5545,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1920,(R Z6223 u116 116),Z1920,Z1920⟩,⟨Z2859,Z6936,Z2859,Z2859⟩,⟨Z3727,(R Z7359 u116 116),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z7374 u116 116),(R u1 Z6 1)⟩,⟨(R Z1046 u22 22),(R Z5553 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1957,Z6230,Z1957,Z1957⟩,⟨(R Z2881 u24 24),(R Z6960 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),Z4186,(R Z7635 u94 94),(R u65 Z233 65)⟩,⟨Z1288,(R Z5719 u38 38),Z1288,Z1288⟩,⟨Z2189,Z6431,Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R Z7065 u10 10) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4898 u48 48) u112 112),(R (R Z7720 u94 94) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨Z1470,(R Z5846 u106 106),Z1470,Z1470⟩,⟨(R (R Z2397 u106 106) u112 112),Z6555,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3264,(R (R Z7171 u10 10) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R Z5139 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1763 u106 106),(R Z6122 u10 10),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u20 Z2657 20),Z6668,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3566,(R Z7262 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,Z7424,(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5595,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2002,Z6264,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R (R Z6985 u94 94) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4526 u106 106),Z7655,(R u86 Z287 86)⟩,⟨Z1323,(R (R Z5754 u38 38) u106 106),Z1323,Z1323⟩,⟨Z2237,(R Z6466 u104 104),Z2237,Z2237⟩,⟨Z3193,(R Z7105 u10 10),Z3193,Z3193⟩⟩,⟨⟨(R (R Z587 u4 4) u10 10),(R Z4981 u76 76),(R (R Z7751 u104 104) u116 116),(R (R Z587 u4 4) u10 10)⟩,⟨Z1510,(R Z5943 u116 116),Z1510,Z1510⟩,⟨(R u49 Z2521 49),Z6580,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3327,(R Z7191 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z758,(R (R Z5189 u48 48) u112 112),Z758,Z758⟩,⟨Z1809,(R Z6152 u10 10),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6695,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z7288,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3845,Z7447,(R u65 Z70 65)⟩,⟨Z1167,(R (R Z5639 u48 48) u112 112),Z1167,Z1167⟩,⟨(R Z2053 u38 38),Z6291,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u124 Z3002 124),(R Z7017 u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4637,Z7673,(R u79 Z340 79)⟩,⟨Z1364,(R (R Z5785 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2318,(R Z6496 u94 94),Z2318,Z2318⟩,⟨Z3217,(R (R (R Z7121 u10 10) u94 94) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5022 u38 38) u76 76) u106 106),Z7787,(R u79 Z657 79)⟩,⟨Z1606,Z6063,Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z6610,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,Z7229,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5461,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1832,Z6182,Z1832,Z1832⟩,⟨(R u86 Z2789 86),(R (R Z6894 u10 10) u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3660,Z7322,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3884,(R Z7578 u94 94),(R (R u68 Z189 68) u76 76)⟩,⟨Z1257,(R (R (R Z5676 u38 38) u48 48) u112 112),Z1257,Z1257⟩,⟨Z2125,(R Z6340 u116 116),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R Z7044 u10 10),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4733 u76 76),(R (R Z7690 u94 94) u104 104),(R u1 Z423 1)⟩,⟨Z1397,(R (R (R Z5813 u38 38) u48 48) u112 112),Z1397,Z1397⟩,⟨Z2347,(R Z6526 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z7144 u10 10),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,Z5105,(R Z7843 u116 116),Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6091 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2576 113),(R Z6640 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3517,(R Z7246 u94 94),Z3517,Z3517⟩⟩,⟨⟨Z962,(R Z5523 u38 38),Z962,Z962⟩,⟨Z1899,(R Z6208 u104 104),Z1899,Z1899⟩,⟨(R u63 Z2826 63),(R Z6921 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3697,(R Z7345 u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3742,Z7388,(R u1 Z12 1)⟩,⟨(R u86 Z1057 86),(R Z5558 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1967,Z6242,Z1967,Z1967⟩,⟨(R u88 Z2900 88),Z6969,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z244,(R (R Z4407 u48 48) u112 112),(R (R Z7640 u94 94) u116 116),Z244⟩,⟨Z1293,(R (R Z5728 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2212,Z6443,Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z7070 u10 10),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4910 u76 76),(R Z7726 u94 94),Z512⟩,⟨Z1492,(R (R Z5853 u48 48) u112 112),Z1492,Z1492⟩,⟨Z2401,(R Z6560 u116 116),Z2401,Z2401⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7177 u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5145,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R Z6131 u10 10),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6675,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,Z7268,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,Z7429,(R u65 Z34 65)⟩,⟨Z1141,(R Z5601 u106 106),Z1141,Z1141⟩,⟨Z2022,Z6270,Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z291,(R (R Z4538 u48 48) u112 112),(R Z7660 u104 104),Z291⟩,⟨Z1330,(R Z5758 u38 38),Z1330,Z1330⟩,⟨Z2242,Z6474,Z2242,Z2242⟩,⟨Z3197,(R Z7109 u10 10),Z3197,Z3197⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z4990 u76 76),Z7759,(R (R Z591 u4 4) u10 10)⟩,⟨Z1519,Z6034,Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z6587,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,Z7196,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5427 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R (R Z6159 u10 10) u116 116),Z1814,Z1814⟩,⟨Z2755,(R Z6703 u116 116),Z2755,Z2755⟩,⟨Z3633,Z7292,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R Z7465 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5649 u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R Z3016 u106 106),Z7025,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4659 u48 48) u106 106) u112 112),Z7678,(R u79 Z346 79)⟩,⟨Z1371,(R (R Z5796 u38 38) u106 106),Z1371,Z1371⟩,⟨Z2328,(R Z6504 u94 94),Z2328,Z2328⟩,⟨(R Z3226 u94 94),(R (R (R Z7125 u10 10) u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z669,(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z7799 u104 104),Z669⟩,⟨(R Z1628 u24 24),Z6071,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),Z6616,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7233,Z3458,Z3458⟩⟩,⟨⟨(R u20 Z878 20),(R (R Z5484 u48 48) u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u68 Z1848 68),(R Z6190 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u86 Z2795 86),Z6901,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3666,(R Z7332 u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z4006,(R Z7587 u94 94),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1264,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1264,Z1264⟩,⟨(R Z2134 u106 106),Z6402,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3109 124),(R Z7049 u10 10),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4822 u48 48) u112 112),(R Z7695 u94 94),(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),(R Z5822 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2358,(R Z6532 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z7157 u10 10) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z720 u94 94),Z5114,(R Z7849 u116 116),(R Z720 u94 94)⟩,⟨(R Z1733 u38 38),Z6098,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2595 49),(R Z6647 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3525,(R Z7250 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R Z967 u84 84),Z5532,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,Z6214,Z1906,Z1906⟩,⟨(R u127 Z2841 127),(R Z6925 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3704,(R (R Z7350 u94 94) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,Z7393,(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5571 u106 106),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z1971 u104 104),(R Z6250 u94 94),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2920 49),Z6974,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4456 u48 48) u112 112),Z7644,(R (R Z271 u22 22) u38 38)⟩,⟨Z1301,(R Z5737 u106 106),Z1301,Z1301⟩,⟨Z2219,(R Z6452 u94 94),Z2219,Z2219⟩,⟨(R u127 Z3164 127),(R Z7095 u10 10),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R (R Z7731 u94 94) u116 116),(R u15 Z531 15)⟩,⟨(R Z1496 u94 94),(R (R Z5865 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6566,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7181 u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R Z6139 u10 10),Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6680 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R (R Z7275 u104 104) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7434 u94 94),(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),(R Z5608 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2028 u104 104),Z6280,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2984,Z6995,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z308 15),Z4566,(R Z7664 u116 116),(R u15 Z308 15)⟩,⟨(R Z1337 u94 94),(R Z5768 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2257,(R Z6484 u116 116),Z2257,Z2257⟩,⟨Z3201,(R Z7113 u10 10),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z631 15),(R Z5002 u76 76),Z7765,(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6040,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3394,Z7215,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z787 79),Z5443,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1819,(R Z6164 u10 10),Z1819,Z1819⟩,⟨(R (R Z2776 u22 22) u38 38),Z6711,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3641,Z7297,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z7479,(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5657,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2099,(R Z6323 u104 104),Z2099,Z2099⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7034 u116 116),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4680 u48 48) u112 112),(R Z7682 u116 116),(R Z377 u24 24)⟩,⟨Z1388,(R (R Z5801 u38 38) u106 106),Z1388,Z1388⟩,⟨Z2338,(R Z6511 u94 94),Z2338,Z2338⟩,⟨(R u63 Z3232 63),(R (R Z7130 u10 10) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z693 u10 10),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z7822 u104 104),(R Z693 u10 10)⟩,⟨(R u88 Z1649 88),Z6079,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2548 49),Z6624,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,Z7237,Z3489,Z3489⟩⟩,⟨⟨(R u86 Z908 86),Z5509,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨(R u86 Z2799 86),(R Z6910 u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3684,(R Z7336 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4106 u48 48) u76 76) u112 112),Z7595,(R u1 Z200 1)⟩,⟨Z1273,(R (R Z5704 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2139,Z6411,Z2139,Z2139⟩,⟨(R u124 (R Z3118 u116 116) 124),(R Z7055 u10 10),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4855 u48 48) u112 112),(R (R Z7702 u94 94) u116 116),(R u65 Z449 65)⟩,⟨Z1421,Z5829,Z1421,Z1421⟩,⟨(R (R Z2372 u38 38) u48 48),Z6539,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3255 127),(R Z7162 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5127,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R Z6103 u10 10),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),Z6654,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,(R Z7254 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z5538 u48 48) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1913,Z6219,Z1913,Z1913⟩,⟨(R u127 Z2850 127),Z6931,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3719,(R Z7355 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,Z7411,(R u65 Z24 65)⟩,⟨(R u86 Z1109 86),(R (R Z5583 u48 48) u112 112),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z1976 u104 104),Z6256,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2932 49),Z6980,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4498 u48 48) u112 112),Z7648,(R u86 Z281 86)⟩,⟨Z1316,Z5744,Z1316,Z1316⟩,⟨Z2230,Z6459,Z2230,Z2230⟩,⟨Z3177,(R (R Z7100 u10 10) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4970 u38 38) u76 76),Z7740,(R u79 Z556 79)⟩,⟨Z1503,Z5914,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6572,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z7185 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),(R Z5177 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,(R Z6147 u10 10),Z1798,Z1798⟩,⟨(R u113 Z2733 113),Z6686,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,Z7283,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3829,(R (R Z7441 u94 94) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1159 88),(R (R (R Z5621 u38 38) u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2040,Z6286,Z2040,Z2040⟩,⟨Z2990,Z7000,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4606 u38 38) u48 48) u112 112),(R Z7669 u104 104),(R u15 Z320 15)⟩,⟨Z1343,Z5778,Z1343,Z1343⟩,⟨Z2295,Z6490,Z2295,Z2295⟩,⟨Z3209,(R Z7117 u10 10),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5012 u38 38) u76 76),(R Z7777 u104 104),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6054,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6603 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,Z7223,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5453,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1824,Z6170,Z1824,Z1824⟩,⟨Z2782,(R Z6888 u10 10),Z2782,Z2782⟩,⟨Z3647,Z7303,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7571 u104 104),(R u65 Z130 65)⟩,⟨Z1236,(R Z5665 u106 106),Z1236,Z1236⟩,⟨Z2108,Z6331,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z7040 u10 10),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4705,(R Z7686 u116 116),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1393,(R Z5806 u38 38),Z1393,Z1393⟩,⟨Z2342,(R Z6520 u94 94),Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R Z7134 u10 10) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R Z5098 u48 48) u112 112),(R (R Z7827 u104 104) u116 116),Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6084,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6632 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3496,(R (R Z7241 u94 94) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5517 u48 48) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1893 u38 38),Z6203,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2811 63),Z6915,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3691,(R Z7340 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R Z7631 u116 116),(R u65 Z225 65)⟩,⟨Z1283,(R (R Z5713 u48 48) u112 112),Z1283,Z1283⟩,⟨Z2147,(R Z6423 u104 104),Z2147,Z2147⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R Z7061 u10 10) u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z491,(R (R Z4879 u48 48) u112 112),(R (R Z7713 u94 94) u104 104),Z491⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5838 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2384,Z6547,Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R Z7166 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5134 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1759 u106 106),(R Z6110 u10 10),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2635 113),Z6660,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R Z7258 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u24 24),Z5546,(R (R u20 (R Z996 u4 4) 20) u24 24),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨Z1922,(R Z6224 u116 116),Z1922,Z1922⟩,⟨Z2862,(R Z6939 u104 104),Z2862,Z2862⟩,⟨Z3729,Z7360,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36379 ok36379)
