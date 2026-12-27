import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s25514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 85764591550488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 1008926169741606976) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016824881924623630630956) (lf 129749620490252) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 110510650499205) (lf 100066497314840) (lf 110510650499205) (lf 110510650499205)) (node (lf 102816485367955) (lf 963883575726948376) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 945830694914506760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 138554908639412) (lf 6272640672762163413028) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3556974613) (lf 963865988708352046) (lf 3556974613) (lf 3556974613)) (node (lf 135801968418983) (lf 113254932512808) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 1099008064269221996) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 9002839861568947552294) (lf 1056863) (lf 1056863))) (node (node (lf 270363) (lf 1080987066810892384) (lf 270363) (lf 270363)) (node (lf 68723839311901) (lf 138552156323884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 945830694042075144) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 9002893916859104002108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 129205167022219) (lf 117653515862040) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410282221707) (lf 963880279473832008) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 8707610881700160389140) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 13087211544) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 900805692213231644) (lf 64324987412517) (lf 64324987412517)) (node (lf 761877) (lf 1062954525352886292) (lf 761877) (lf 761877)) (node (lf 8389615707) (lf 9002776810074652622884) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 100066497396790) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542169) (lf 113254932676648) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057693) (lf 7231790284410349322248) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 8707691958588081111082) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 112159849906192) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 516151) (lf 8265123225404600696878) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 765702099425329164) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 1098986069003206724) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 112162266054680) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464516) (lf 1008926176989413466) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723024) (lf 7231952420594004721684) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13892706443) (lf 10939269160) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025331) (lf 837755300651417628) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 891817740720455718) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329235005) (lf 7305757420083579682852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 117658683621440) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 117655797940264) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 8707610875103090622472) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050865) (lf 9002839868166017318962) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 900799095143497744) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1008905280631341108) (lf 1663171) (lf 1663171)) (node (lf 1892519) (lf 828755793682972684) (lf 1892519) (lf 1892519)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 16174669969) (lf 117653516058648) (lf 16174669969) (lf 16174669969)) (node (lf 53331750412305) (lf 8265123247394833252438) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7453367392674450538516) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 13691543596) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1080976071224852508) (lf 134702322458773) (lf 134702322458773)) (node (lf 991305) (lf 107757508788287) (lf 991305) (lf 991305)) (node (lf 141304224719037) (lf 990882084149657636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736280076) (lf 13691543672) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 112162668757036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668572) (lf 7453331357280361742344) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 846777890384609336) (lf 3244301) (lf 3244301))) (node (node (lf 125356406513826) (lf 8265042144118633463824) (lf 125356406513826) (lf 125356406513826)) (node (lf 127008023060679) (lf 8265105217603160948794) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 990893079265738764) (lf 7181262891) (lf 7181262891)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 112160655245336) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 131949449314368) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314358828) (lf 6272631656766815633428) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 109960357789828) (lf 13086752792) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 981902372551442456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 105014500835340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 747687703466000420) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 1080959579020197934) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 8053424168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 747672307484426248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 882796791798988838) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 1135030262339436640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 1135020364117164076) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 9002956938666584981512) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 7748542341442337062972) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 138546786926616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 8855446071655795523656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 6936741465019331723284) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652997286160605194) (lf 837759151358033948) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64325524332597) (lf 810733698323677212) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499013) (lf 860280998322323492) (lf 7852499013) (lf 7852499013)) (node (lf 16980599019) (lf 801730898994544676) (lf 16980599019) (lf 16980599019))) (node (node (lf 963870385950048390) (lf 107214598504502) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279119897) (lf 138546787123240) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218715) (lf 9002677715489687502856) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 8707709972986590625834) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 4362346525) (lf 4362346525)) (node (lf 1564847) (lf 112162266153012) (lf 1564847) (lf 1564847)) (node (lf 1876133) (lf 882795691481792524) (lf 1876133) (lf 1876133)) (node (lf 3260715) (lf 9003074065242245660740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 100059853537304) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 123158993502304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974511) (lf 7748461254658811691028) (lf 1974511) (lf 1974511))) (node (node (lf 7600842263877932630150) (lf 119857706909736) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 927827290380304412) (lf 99517816152213) (lf 99517816152213)) (node (lf 712777) (lf 990896932522786854) (lf 712777) (lf 712777)) (node (lf 114852675792889672658288700) (lf 8117414159328276348964) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 123158389325888) (lf 14698111123) (lf 14698111123)) (node (lf 67623924949035) (lf 123153356161064) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 765686708812726280) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 9002857882564526833714) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 1008885487811002384) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 927841584031465526) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 93463857414156) (lf 15503777959) (lf 15503777959)) (lf 3391803))) (node (node (node (lf 1122313) (lf 89619861700624) (lf 1122313) (lf 1122313)) (node (lf 16107552912) (lf 138546787123224) (lf 16107552912) (lf 16107552912)) (node (lf 62127843385361) (lf 1008923972329013334) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 8707745989688981749780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 123156241842220) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 8043708243428550230044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510157849) (lf 1062957271447494724) (lf 6510157849) (lf 6510157849)) (node (lf 139104664527069) (lf 8707854084876131860516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 1008919579315667022) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 138546787123244) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 8707709954294892953608) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 882806687403638840) (lf 3375377) (lf 3375377))) (node (node (lf 1368103) (lf 981896878617214992) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 109959216431168) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 103359462211596) (lf 15906726059) (lf 15906726059)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1134992876326060056) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 981896882375311432) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 7231862348601457147924) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033271307) (lf 113262784528408) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286643) (lf 1008926169741606936) (lf 33538930286643) (lf 33538930286643)) (node (lf 679957) (lf 115455096930316) (lf 679957) (lf 679957)) (node (lf 16577781943) (lf 6936741473815424745508) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 819754099167117364) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339772813353) (lf 98964099989544) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321755) (lf 882780298318807048) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 1062940778772955174) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 138551552344184) (lf 1564833) (lf 1564833)) (node (lf 139100906021021) (lf 1080987063388209196) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 765693303332175884) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 9002956967253887303740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 13690568728) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849541) (lf 1008919579919646798) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 6789203541226405904404) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 927831143905607708) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 85769960390684) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1062954526426628132) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 7231952429390097743908) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825410069) (lf 981886984287633466) (lf 3825410069) (lf 3825410069)) (node (lf 66524279021593) (lf 113263388508200) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766813) (lf 6936714436824497684488) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 9002893906963499352106) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 79167790317584) (lf 6509830169) (lf 6509830169)) (node (lf 11806492703664705601568) (lf 1008918478797406260) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 990882084149297164) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 1098989367538090058) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 100063611633688) (lf 11745452199) (lf 11745452199)) (node (lf 999912930287337614) (lf 8265105228598277226574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 7231970434992514236436) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512728584) (lf 95668450738220) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916265447573) (lf 1134992876326354972) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967255) (lf 93464864358442) (lf 8120967255) (lf 8120967255)) (node (lf 139105067245805) (lf 8707745998485074772004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 138551552344128) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 819754091852234796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 7231925392399170682888) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 9002893911361545863218) (lf 3178761) (lf 3178761))) (node (node (lf 1351717) (lf 810727105817378832) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 927841586850152502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16108011748) (lf 828760191729549324) (lf 16108011748) (lf 16108011748)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 107212047908880) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439150206995) (lf 109959216431128) (lf 32439150206995) (lf 32439150206995)) (node (lf 12396716473473078722576) (lf 1008926171352268890) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389566517) (lf 9002920916466635718676) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161436819) (lf 13087211564) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 104575551798932480008470554) (lf 111057050402890) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513900345131228) (lf 8707628905994274553894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719763613) (lf 1008923975214694486) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064438813) (lf 1080973869248479276) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 882780299124572168) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 1062950674377605176) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 1135019265948090384) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 131955086458944) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 107757508788236) (lf 16846250155) (lf 16846250155)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 90068884532266470469812234) (lf 4295295000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416455883) (lf 8265069196502723313736) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135037413930598604) (lf 6789149498030877360148) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476885643) (lf 123158389325848) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834789) (lf 1135030259721961496) (lf 33538661834789) (lf 33538661834789)) (node (lf 5570600981) (lf 882786897200971796) (lf 5570600981) (lf 5570600981)) (node (lf 70926621122617) (lf 765702101975515172) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691192343) (lf 1080962877555081268) (lf 3691192343) (lf 3691192343)) (node (lf 31339772715033) (lf 102258876825640) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241869853) (lf 6051198663690790535176) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 9002812842170206535722) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 810727101253746704) (lf 1826971) (lf 1826971)) (node (lf 138551150198940) (lf 138546787581996) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 81369229328396) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 9002920942854914785348) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 131948911886360) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097464516) (lf 981902380201885782) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 8117369114535909539860) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 107212853674012) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 810733702887145500) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 860285396503117862) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298289549712696230074) (lf 7748461263454904713252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 13691543616) (lf 3959660571) (lf 3959660571)) (node (lf 12416630964) (lf 13691191336) (lf 12416630964) (lf 12416630964)) (node (lf 139103053652125) (lf 8707601867903835865096) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034753) (lf 8707854088174666743850) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813393) (lf 112159850037264) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 927840487338524724) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 828753594659684364) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1098999263142838352) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 1135009369000722456) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 981897976518230094) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 7748479269057321205780) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 10939269164) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 8265042150715703230492) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120885273) (lf 101161445752888) (lf 8120885273) (lf 8120885273)) (node (lf 139105067180221) (lf 8707755005684329529380) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 113263389204558) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393243) (lf 1135006070465789996) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 828737103596027912) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 9002956961756329164850) (lf 3293449) (lf 3293449))) (node (node (lf 88255274378863047984037892) (lf 79172890787856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 112162668806202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16107995336) (lf 882806686598234124) (lf 16107995336) (lf 16107995336)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 107212852920344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92487031319406406267060242) (lf 123158993305624) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361377491) (lf 1135030259722158176) (lf 133605361377491) (lf 133605361377491)) (node (lf 138554908754148) (lf 8117513229723985657876) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677893651) (lf 95668450885678) (lf 1677893651) (lf 1677893651)) (node (lf 135802102669491) (lf 102258474057768) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 129749620613200) (lf 138003542139091) (lf 138003542139091)) (node (lf 9335178535360133824700) (lf 828753596270444582) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 1008926174237950042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738221977629) (lf 119860458373164) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 9002893888271801679880) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 9003074058645175894072) (lf 3375385) (lf 3375385))) (node (node (lf 127005875364007) (lf 981863891657768976) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 981897974504865856) (lf 5436416071) (lf 5436416071)) (node (lf 62129722712109) (lf 1062958370958917644) (lf 62129722712109) (lf 62129722712109)) (lf 3342667))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 85764859985944) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 1080983764853276736) (lf 4899512329) (lf 4899512329)) (node (lf 13429734148749317144620) (lf 134148203872268) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79174032212100) (lf 107214597963800) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213615283) (lf 981897974504865816) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 1098953083654496264) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 3557007381) (lf 981880387217866798) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 117653515894824) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 1099008059235991647) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 7453331373773036159014) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 1080987068958376032) (lf 778273) (lf 778273)) (node (lf 33538661785629) (lf 1008919572671741996) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 990866690986868744) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 7453376421863937851452) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 837765199679471754) (lf 123151745089560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243915) (lf 8265123239698251857992) (lf 129206375243915) (lf 129206375243915)) (node (lf 7449731119) (lf 9002758786880050085908) (lf 7449731119) (lf 7449731119))) (node (node (lf 80999653353768227677749252) (lf 89620666974236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987412501) (lf 1008892084880736284) (lf 64324987412501) (lf 64324987412501)) (node (lf 958533) (lf 1098983322371915796) (lf 958533) (lf 958533)) (node (lf 8389615675) (lf 6789203550022498926628) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023605) (lf 123151745286184) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369885) (lf 666607517010395144) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 9002839863767970807850) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 927820693310210064) (lf 1318945) (lf 1318945)) (node (lf 516143) (lf 6863008549512073887796) (lf 516143) (lf 516143)) (node (lf 1941733) (lf 801730896981164044) (lf 1941733) (lf 1941733)) (node (lf 3162411) (lf 8117513256112264724548) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 1008905279020367896) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129757137707204) (lf 1080983771027472474) (lf 129757137707204) (lf 129757137707204)) (node (lf 1657395039200706640) (lf 7305739396888977145876) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 11745222791) (lf 13086752808) (lf 11745222791) (lf 11745222791)) (node (lf 103915996995749) (lf 9297996768450533867548) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568553853078) (lf 909832139229970470) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68726792364093) (lf 7453331372673524531236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 119857706909760) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 1135024762163740712) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763637916) (lf 6789167505832317108232) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050849) (lf 7231970451485188653106) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 112159850070032) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1080962874669400116) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 846770192460890124) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 1425552) (lf 123151745286168) (lf 1425552) (lf 1425552)) (node (lf 62127843434513) (lf 981902374564741206) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 882786896194338836) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 113260637044780) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 112160655999004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 598041) (lf 107758515519556) (lf 598041) (lf 598041)) (node (lf 141304224653533) (lf 1062939679261327396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663780156267462668) (lf 13691805816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 109955995140140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709958095008) (lf 846751502105542664) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260685) (lf 7748479288848530505784) (lf 3260685) (lf 3260685))) (node (node (lf 125355399856260) (lf 9298059812248247402512) (lf 125355399856260) (lf 125355399856260)) (node (lf 118210990497927) (lf 8855446063959214129210) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1062950674377408524) (lf 16040960235) (lf 16040960235)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1008892084880637976) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 138546787582016) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 6567779561946705330196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 109960827576454) (lf 13691543576) (lf 109960827576454) (lf 109960827576454)) (node (lf 8929061900174174208146) (lf 1008923970718318616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 761939) (lf 107764957872140) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 8707610890496253411364) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 95668451344430) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 138546786959400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 765686706262343688) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974943) (lf 8707745999584586399782) (lf 974943) (lf 974943))) (node (node (lf 1319067) (lf 1135030264486920288) (lf 1319067) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 1008923970718318636) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925315) (lf 9003001974662858768392) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 990895278289190972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3260781) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 98959536521240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 1008916275747618888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 7231889370199221420052) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997285959254020) (lf 89620667170844) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638464533) (lf 819740897712635932) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241689621) (lf 882810541331480612) (lf 6241689621) (lf 6241689621)) (node (lf 16980599003) (lf 8707664933691781955620) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214797333) (lf 102265520652346) (lf 2214797333) (lf 2214797333)) (node (lf 35737953443865) (lf 112163608395816) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977949) (lf 6272631650169745866760) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 9002857878166480322602) (lf 2105473) (lf 2105473))) (node (node (lf 6509830173) (lf 79172890460176) (lf 6509830173) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 98964100087860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 891802890870751244) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 1062958370958999622) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810471) (lf 112162400288792) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 1135030265090900064) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974509) (lf 8117396136133673811988) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 123156241842216) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 1008892084880932892) (lf 134702322573477) (lf 134702322573477)) (node (lf 991319) (lf 1062954526560845862) (lf 991319) (lf 991319)) (node (lf 114852675792889672121417788) (lf 8707709969688055742500) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 131952334995520) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1135030259721961512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 8707628889501600137224) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 7453367409167124955186) (lf 3187075) (lf 3187075))) (node (node (lf 1368227) (lf 79172890624016) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 1008906378532094006) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175128777) (lf 990885382684229644) (lf 16175128777) (lf 16175128777)) (lf 3277117))) (node (node (node (lf 22541129293831) (lf 79169333854224) (lf 22541129293831) (lf 22541129293831)) (node (lf 16107552912) (lf 112163608395800) (lf 16107552912) (lf 16107552912)) (node (lf 62128917192721) (lf 9298167937122211463254) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 9002893894868871446548) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 123158389325868) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 8265069172313467502620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967193) (lf 1098986069003329604) (lf 8120967193) (lf 8120967193)) (node (lf 139104664527037) (lf 9003074047650059616292) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730843) (lf 113260637388878) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 112163608395820) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 9002857859474782650376) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 7748515317645549535288) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 1008918476381487120) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 113263388508224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 990895278289027084) (lf 16040943819) (lf 16040943819)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 2953117720) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 1008918480139583560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1135039063399416036) (lf 738671708118220820) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 117658683621400) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 1080983764853276696) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241804357) (lf 134148203995148) (lf 6241804357) (lf 6241804357)) (node (lf 16577650871) (lf 7231889378995314442276) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 98966985769012) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558569) (lf 100059853537320) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 74772159496200) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1098969576328790054) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 702640708586242064) (lf 1269911) (lf 1269911)) (node (lf 139100905971869) (lf 123153356161068) (lf 139100905971869) (lf 139100905971869)) (node (lf 8929278100447367282850) (lf 828743699054886924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 9003074060844199149628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 113254932512792) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871749) (lf 1080977173957705806) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 6936777493816350752788) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299813) (lf 1134992876326191132) (lf 64325524299813) (lf 64325524299813)) (node (lf 5839151175) (lf 1062972118612672548) (lf 5839151175) (lf 5839151175)) (node (lf 16846250203) (lf 7305739405685070168100) (lf 16846250203) (lf 16846250203))) (node (node (lf 3825410057) (lf 1008908582051905594) (lf 3825410057) (lf 3825410057)) (node (lf 94300641436780481642561560) (lf 117661435084840) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103322218701) (lf 7231862342004387381256) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658067521) (lf 8707755008982864412714) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 810727101253877776) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705568800) (lf 112162266611764) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547813) (lf 1062939679260966924) (lf 16443547813) (lf 16443547813)) (node (lf 3359023) (lf 990907372917112912) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 102258876825624) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998050958) (lf 963883578008715342) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679219) (lf 7305757411287486660628) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956873) (lf 98966985670700) (lf 9731956873) (lf 9731956873)) (node (lf 134702859493557) (lf 918844285615931420) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510272537) (lf 1062954526829281322) (lf 6510272537) (lf 6510272537)) (node (lf 139105067245789) (lf 9002893903664964468772) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 112163609141320) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 98960341893164) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 9002812823478508863496) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 9002902918560800620594) (lf 3211529) (lf 3211529))) (node (node (lf 29140078370853) (lf 819734301314039824) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 8265123229802647207990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131956832239816) (lf 882803388063301644) (lf 131956832239816) (lf 131956832239816)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 112161125957648) (lf 40134926082057) (lf 40134926082057)) (node (lf 92487031319406406334308386) (lf 113263388508184) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 1080983765390327898) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 990873288056635412) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7748434236364146507923) (lf 138549404860460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 8855446047466539712540) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 1098989367538212938) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131196) (lf 6936777503711955402790) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730837) (lf 1008923977362178134) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 109959216431148) (lf 68723570860077) (lf 68723570860077)) (node (lf 876611) (lf 7748515291257270468616) (lf 876611) (lf 876611)) (node (lf 3227925) (lf 1098979471933440056) (lf 3227925) (lf 3227925))) (node (node (lf 88859811120682653817520134) (lf 9298086833846011674640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 13691191360) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 945863679390810124) (lf 15772246187) (lf 15772246187)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 102816082649227) (lf 109955994943512) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509478091) (lf 927851482454802504) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135039063399366860) (lf 6936723450620822208532) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 13624369291) (lf 131952334995480) (lf 13624369291) (lf 13624369291)) (node (lf 33538661834773) (lf 131949449314328) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852417045) (lf 81370236452884) (lf 7852417045) (lf 7852417045)) (node (lf 8121131065) (lf 7748398213060121411620) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838675991) (lf 98966986227764) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136297) (lf 1135009369000722472) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 6567707497755597504520) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 6936804527508742930474) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 819734300642705424) (lf 1237135) (lf 1237135)) (node (lf 138551150149788) (lf 6715425586424339398702) (lf 138551150149788) (lf 138551150149788)) (node (lf 7315693605) (lf 1062930883167813644) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 945863679390908484) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723173) (lf 8053424152) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960038027460) (lf 1008923977966157910) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657395039200723052) (lf 8707664924895688933396) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745239183) (lf 1134996726765027356) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447603) (lf 9297969746852769595420) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 860288695038050342) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 8117396144929766834212) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 13691805760) (lf 6107144219) (lf 6107144219)) (node (lf 12416630964) (lf 113257751363624) (lf 12416630964) (lf 12416630964)) (node (lf 1135030266232520908) (lf 9002749773083725561864) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8657969249) (lf 9003074050948594499626) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 1008885487810969616) (lf 15100813469) (lf 15100813469)) (node (lf 680003) (lf 963869284357554228) (lf 680003) (lf 680003)) (node (lf 1958119) (lf 846767993437601804) (lf 1958119) (lf 1958119)) (node (lf 3227955) (lf 1099008059235991632) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 109955995140120) (lf 16040452239) (lf 16040452239)) (node (lf 62127843434569) (lf 9298140911126400680014) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 8707709960891962720276) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 13086752812) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 927853683893977116) (lf 103915996881045) (lf 103915996881045)) (node (lf 794697) (lf 103360469008444) (lf 794697) (lf 794697)) (node (lf 139105067049149) (lf 909817290051633188) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 119860458971226) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001260109995) (lf 963870381587218476) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321745) (lf 8117396129536604045320) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 9003001997752602951730) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414891845003001860) (lf 918844284810625040) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 102262634971194) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 891813885987192844) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 79791760605869319544422404) (lf 10939105304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816619602099) (lf 131955086458904) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 860278797419986952) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754100) (lf 9002956945263654748180) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 29139004465171) (lf 900815593925050414) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 4295327784) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 134148203995216) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872510601273245884) (lf 7748461264554416341030) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 990895282853224602) (lf 1008926176385433690) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311925) (lf 123158993305644) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 891787498379329544) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 882808886426894396) (lf 3424537) (lf 3424537))) (node (node (lf 819750800901554310) (lf 9298140877041540218896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 113257751363648) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 111056043720716) (lf 68726792478765) (lf 68726792478765)) (lf 3490127))))) (node (node (node (node (node (lf 90119) (lf 3162451) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 837755296490422296) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436416009) (lf 1080987063388209216) (lf 5436416009) (lf 5436416009)) (node (lf 13429788193594314407980) (lf 1062970465587003404) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 900799099506311300) (lf 102265520603160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 1008919572671741976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 105013292728332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 6936723459416915230756) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 1008901984982138926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 123151745122344) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 666607512983797768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 846767994779959334) (lf 1007727) (lf 1007727))) (node (node (lf 778267) (lf 123156242038880) (lf 778267) (lf 778267)) (node (lf 68723570810925) (lf 1080977167783411756) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 1062924286098538504) (lf 1892547) (lf 1892547)) (node (lf 3490077) (lf 891816085681651772) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 1053944579064422562) (lf 131948911853592) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 981894677983346760) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 6567806583544469602324) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 89620667007004) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286629) (lf 85769960357916) (lf 33538930286629) (lf 33538930286629)) (node (lf 565269) (lf 1098959680724262932) (lf 565269) (lf 565269)) (node (lf 8255135803) (lf 6936777502612443775012) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 963870386754863158) (lf 14429642887) (lf 14429642887)) (node (lf 31339638497305) (lf 131948912050216) (lf 31339638497305) (lf 31339638497305)) (node (lf 12839492374438441861148) (lf 7748299118475156291592) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958111) (lf 7231970447087142141994) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 963849490866044944) (lf 2214830105) (lf 2214830105)) (node (lf 1564859) (lf 819754096281436212) (lf 1564859) (lf 1564859)) (node (lf 2007269) (lf 828752495148040204) (lf 2007269) (lf 2007269)) (node (lf 3195179) (lf 9002956971651933814852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 98964099989528) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1695823) (lf 119860458618970) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 7453313349478921994260) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706439) (lf 13691543592) (lf 13892706439) (lf 13892706439)) (node (lf 103915996995733) (lf 900805692213428252) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 105014501179430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419804) (lf 846766895268331556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 119859854393408) (lf 14698127515) (lf 14698127515)) (node (lf 67624059232299) (lf 1008926169741606952) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232406172) (lf 6936741458422261956616) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17248952545) (lf 846774591849726002) (lf 17248952545) (lf 17248952545))) (node (node (lf 352291) (lf 927820693310373904) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1135006070466347060) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 882798990016725004) (lf 16040911015) (lf 16040911015)) (lf 3277113))) (node (node (node (lf 13356032135) (lf 89619861536784) (lf 13356032135) (lf 13356032135)) (node (lf 1966254) (lf 131948912050200) (lf 1966254) (lf 1966254)) (node (lf 62128917192777) (lf 9298140915524447191126) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 7748515297854340235284) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 117658683621420) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1135019266753396764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 991257) (lf 945863680263340100) (lf 991257) (lf 991257)) (node (lf 141304224653501) (lf 1098968476817162276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736230924) (lf 981897979403911246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 13690732588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 7748479262460251439112) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 8707709980683172020280) (lf 3293453) (lf 3293453))) (node (node (lf 1026919682161262724) (lf 927853683088670736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023109831) (lf 1135009369001230394) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1098979471933243404) (lf 16846266603) (lf 16846266603)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 1333096278779019272) (lf 1080949679992307736) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13490495625) (lf 927853686846767176) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 6789140490831622602772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960827576452) (lf 13691805720) (lf 109960827576452) (lf 109960827576452)) (node (lf 8929061901273685835922) (lf 1080981565829988376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680005) (lf 107758515421196) (lf 680005) (lf 680005)) (node (lf 16577880247) (lf 6567806592340562624548) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 107214061633582) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 98960341893160) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 828737101985054728) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 9002893904764476096550) (lf 909407) (lf 909407))) (node (node (lf 1319063) (lf 131954482544752) (lf 1319063) (lf 1319063)) (node (lf 103916399665309) (lf 117655797940268) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925283) (lf 9003074032256896827400) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 1062952873400860732) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 4295327768) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058123378647646346) (lf 9298167929425630068808) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 765693305882492948) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887652997286160605188) (lf 107212853215260) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325255864357) (lf 85766202294300) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852498965) (lf 882795693293994020) (lf 7852498965) (lf 7852498965)) (node (lf 16980598971) (lf 9002812838871671652388) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 112162669617210) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 1008916274136809512) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766861) (lf 6567779555349635563528) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067577) (lf 882798990822244394) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 702640711002193936) (lf 2214797329) (lf 2214797329)) (node (lf 11806492703664705601592) (lf 1135006070465888308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 90165322481676) (lf 15906676933) (lf 15906676933)) (node (lf 3375405) (lf 1098987168514834502) (lf 3375405) (lf 3375405)))) (node (node (node (lf 882795696851320965) (lf 3539321) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 11142328850567594852366) (lf 927841584031383576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131405532684431) (lf 131955086524528) (lf 131405532684431) (lf 131405532684431)) (node (lf 2105585) (lf 8707691946493453205524) (lf 2105585) (lf 2105585))) (node (node (lf 44531361882121) (lf 131952334995496) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 1080949679992602652) (lf 134702322573461) (lf 134702322573461)) (node (lf 712729) (lf 1098983323579875366) (lf 712729) (lf 712729)) (node (lf 114852565098911132447113276) (lf 9002857874867945439268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 131954482479168) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 131949449314344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 9002776794681489833992) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 882803388868755506) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 1134986279256424464) (lf 1400995) (lf 1400995)) (node (lf 1026932878649893058) (lf 100063611715638) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175112393) (lf 1062942977795899404) (lf 16175112393) (lf 16175112393)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 783715955024183312) (lf 22541666230281) (lf 22541666230281)) (node (lf 1966224) (lf 963880277192015896) (lf 1966224) (lf 1966224)) (node (lf 12396644407632502259728) (lf 1080981566367072342) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389599349) (lf 891794095449096212) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013756563) (lf 131952334995500) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 8043744272225569259548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120770585) (lf 108858027147334) (lf 8120770585) (lf 8120770585)) (node (lf 139104664395965) (lf 6789167522324991524902) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914654638229) (lf 113262784872526) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311931) (lf 927851479636181036) (lf 68723839311931) (lf 68723839311931)) (node (lf 827459) (lf 7305793433487435923464) (lf 827459) (lf 827459)) (node (lf 3490065) (lf 8707746009480191049784) (lf 3490065) (lf 3490065))) (node (node (lf 56628540153895) (lf 1080976070419546128) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466154191170060422) (lf 117661435084864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1062952873400696844) (lf 16040943787) (lf 16040943787)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622626) (lf 98959536488472) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12175328513094792527882) (lf 1080976074177642568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080994218402152652) (lf 8707601874500905631764) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11476787339) (lf 117660831105048) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 1080987063388209176) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241804309) (lf 860278798225293332) (lf 6241804309) (lf 6241804309)) (node (lf 1112522164304265398) (lf 7305676355290286866468) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 98966516703364) (lf 927840490224205876) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558553) (lf 112162400288808) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 1062924286097981448) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 9003074048749571244070) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 79167521751056) (lf 1269903) (lf 1269903)) (node (lf 103916332548252) (lf 1135030259721961516) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876069) (lf 846758097832804364) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 891820483728162884) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723179) (lf 117653515894808) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629963) (lf 113263388852302) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040714415) (lf 7231925398996240449556) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 1008895937198424092) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299797) (lf 810733699129049116) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 1098968476817285156) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 7453313358275015016484) (lf 16846250171) (lf 16846250171))) (node (node (lf 84626873552489231146975240) (lf 102265521111098) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416630964) (lf 123158993305640) (lf 12416630964) (lf 12416630964)) (node (lf 123709890863261) (lf 738665111048454152) (lf 123709890863261) (lf 123709890863261)) (node (lf 8658034801) (lf 1062942977796210730) (lf 8658034801) (lf 8658034801))) (node (node (lf 6509830161) (lf 79169132494864) (lf 6509830161) (lf 6509830161)) (node (lf 565315) (lf 1135019268364009524) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1098968476816801804) (lf 15369543845) (lf 15369543845)) (node (lf 3408175) (lf 1062964968028782672) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 981886979388424216) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998018190) (lf 9298122896727891165262) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 7453331363877431509012) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 100066497314860) (lf 10805715081) (lf 10805715081)) (node (lf 101716973625493) (lf 7600959364060951412764) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885321) (lf 1098983323848310826) (lf 8120885321) (lf 8120885321)) (node (lf 139105067245757) (lf 891802891542118436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944730714125) (lf 981894680869027912) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 112162266054700) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 6936804508817045258248) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 9002920932959310135346) (lf 3227913) (lf 3227913))) (node (node (lf 88253503491431971867082756) (lf 819734305072136208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 1008906380142968886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15436906696) (lf 1098976173398310924) (lf 15436906696) (lf 15436906696)) (lf 3473729))) (node (node (node (lf 79790579942186610048679940) (lf 1008895936393117712) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92487031301390908245950482) (lf 117661435084824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6107619411) (lf 9298239996915272777818) (lf 6107619411) (lf 6107619411)) (node (lf 139104664576181) (lf 1062930883168305172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 810743601377476654) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1134992876326813724) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 115455096930384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 9002812839971183280166) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 846764701413228692) (lf 117658683899990) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723570860061) (lf 113263388508204) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 8117450172732132589576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8707809059874974351416) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 8265105194513416765456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 138552156323904) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 1062957271447273484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 129205167055019) (lf 13690535960) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455051) (lf 9298086864632337252424) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 131954482479128) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299827) (lf 85764860084252) (lf 64325524299827) (lf 64325524299827)) (node (lf 761925) (lf 945837291984273428) (lf 761925) (lf 761925)) (node (lf 13872528070710259515448) (lf 8117333094534983532580) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 107214464286772) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 109955995140136) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 6789068426640514777096) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 7231952432688632627242) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 79169132363792) (lf 1564823) (lf 1564823)) (node (lf 532543) (lf 810743598491795502) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1098959680723648524) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 990899676335702084) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 98960341893144) (lf 59926403915789) (lf 59926403915789)) (node (lf 129756131049668) (lf 117661435363414) (lf 129756131049668) (lf 129756131049668)) (node (lf 1657386792662171728) (lf 9002812830075578630164) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13892722831) (lf 10939105320) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740197) (lf 837755296893321244) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 860290894061338662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 8707691955289546227748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 113260637044800) (lf 6107389979) (lf 6107389979)) (node (lf 1515702) (lf 1135020364117164072) (lf 1515702) (lf 1515702)) (node (lf 1008927827197264028) (lf 6936723444023752441864) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8657969217) (lf 6936804531906789441586) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813457) (lf 79172890591248) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 9298122882434240004148) (lf 1614019) (lf 1614019)) (node (lf 2023655) (lf 91264834125836) (lf 2023655) (lf 2023655)) (node (lf 3326259) (lf 9003002015344788996178) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 13690732568) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523123217) (lf 1008919574282502222) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 9002857866071852417044) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 109962102112300) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460773) (lf 963882480913006620) (lf 134702859460773) (lf 134702859460773)) (node (lf 991329) (lf 891820484734795844) (lf 991329) (lf 991329)) (node (lf 141304224719085) (lf 8117477209723059650596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 123158993854560) (lf 51131384569869) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 1008906378532012076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 8707691939896383438856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 9003074055346641010738) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414894044026257412) (lf 7896107262643771342864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393167559) (lf 1135009369000771642) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 909828284765110284) (lf 7315742795) (lf 7315742795)) (lf 3178821))) (node (node (node (lf 79791760605869320014209028) (lf 13086588952) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 100617462112403) (lf 13691191320) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605092909203) (lf 882780300131205128) (lf 133605092909203) (lf 133605092909203)) (node (lf 134706416615604) (lf 9003001981259928535060) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 112161864310830) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 109955994976296) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 1098993765584724050) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 8117396146029278461990) (lf 1056891) (lf 1056891))) (node (node (lf 990895282651873428) (lf 1080983768276009050) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221912093) (lf 131955086458924) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 909801896888844296) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 7748515319844572790844) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981531652258) (lf 1008885489422041104) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528713) (lf 1008923970718318656) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930605) (lf 115454224498700) (lf 68727060930605) (lf 68727060930605)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 85766202163224) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 123153356161088) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 1099008059235991564) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 900799099506311300) (lf 10939269144) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8929061901273753084066) (lf 113257751363608) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 105014366601228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 7231871364596804927524) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 1008913530592428078) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 131948911886376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 738665108095467528) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 8707709970787567370278) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 123158389522528) (lf 778255) (lf 778255)) (node (lf 68723570810909) (lf 113257751363628) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 1098953083654373384) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 909830484191166524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 1053937981793255562) (lf 8053391384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058124478226456770) (lf 9298140907827865796680) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194343) (lf 6789167512429386874900) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 783715955829489692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538930286613) (lf 1134992876326158364) (lf 33538930286613) (lf 33538930286613)) (node (lf 958485) (lf 860278799299035172) (lf 958485) (lf 958485)) (node (lf 16980599027) (lf 7231925407792333471780) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 14429905047) (lf 14429905047)) (node (lf 66524279119913) (lf 8053588008) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977997) (lf 8707529810309797806088) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958079) (lf 846770193803214890) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1008885487810838544) (lf 2214830097) (lf 2214830097)) (node (lf 1564855) (lf 837768494790950964) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 846766893925957644) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 9003002007648207601732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1135006070465789976) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 1080987069562355808) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194349) (lf 828743700665794580) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 113260637044776) (lf 13892968591) (lf 13892968591)) (node (lf 134702859460787) (lf 112160655540252) (lf 134702859460787) (lf 134702859460787)) (node (lf 794711) (lf 945860936248999974) (lf 794711) (lf 794711)) (node (lf 114852675792889672658419772) (lf 7748479277853414228004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 123156241842240) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 119854821228584) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7231889363602151653384) (lf 1826911) (lf 1826911)) (node (lf 141304157569248) (lf 8707709977384637136946) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 417827) (lf 963849490866208784) (lf 417827) (lf 417827)) (node (lf 11953940559313576148996) (lf 112162400370742) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 891806189405683724) (lf 16577781927) (lf 16577781927)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 89619861667856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 8053587992) (lf 16107552912) (lf 16107552912)) (node (lf 53331750363153) (lf 8855446079352376918102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 8117450179329202356244) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 119857706909740) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 7896134290838605381660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967241) (lf 990899676537126980) (lf 8120967241) (lf 8120967241)) (node (lf 141304224522429) (lf 8707809048879858073636) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186389) (lf 1008919577168183374) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 8053588012) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 8117414143935113560072) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326221) (lf 9002857885863061717048) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682161262724) (lf 963882480107700240) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118211393151111) (lf 1008916274136809536) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 882808885621522444) (lf 15906726091) (lf 15906726091)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 1333096278779002888) (lf 85769960259608) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 110514207752328) (lf 963882483865796680) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091597) (lf 6936714443421567451156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2885787659) (lf 113260637044760) (lf 2885787659) (lf 2885787659)) (node (lf 1482805) (lf 117655797940248) (lf 1482805) (lf 1482805)) (node (lf 958547) (lf 6375997452) (lf 958547) (lf 958547)) (node (lf 16577781975) (lf 6789167521225479897124) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 1135002774548742190) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515577) (lf 900818886352863272) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 846751500762972168) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 891803991053746214) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 1135039058432458864) (lf 1319055) (lf 1319055)) (node (lf 139100906021045) (lf 1008926169741606956) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990851) (lf 738671705165299724) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1098981670956695612) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 109955994976280) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 981897982155374670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 9002776801278559600660) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 112161126055964) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 900805692213264412) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852302357) (lf 90166329475108) (lf 7852302357) (lf 7852302357)) (node (lf 16846315739) (lf 6936804524210208047140) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677893641) (lf 927843788759089210) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023577) (lf 109959216431144) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733389981) (lf 6789140484234552836104) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067569) (lf 8707746001783609655338) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346521) (lf 7379400270195359711248) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 900818889574252596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676901) (lf 945846087204503564) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 1062960569982255178) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1008906378532012056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998051014) (lf 138552156323960) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 138549404860456) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916265447589) (lf 85769960554524) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272585) (lf 1098969576328912934) (lf 6510272585) (lf 6510272585)) (node (lf 114852675792886373586534460) (lf 882795692287361060) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 138549404860480) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648939) (lf 138546787581992) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 6936777487219280986120) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8707746006181656166450) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 918844288368394372) (lf 112162400829494) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131956832239816) (lf 1098971775351734284) (lf 131956832239816) (lf 131956832239816)) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 837759150552727568) (lf 40133852274697) (lf 40133852274697)) (node (lf 32439284441139) (lf 1008916274136809496) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716465226540187664) (lf 8855446081551400173658) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121131061) (lf 9002902902068126203924) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 10939727916) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1098987168514957382) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 6936741474914936373286) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682645) (lf 1135020366734786638) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504365) (lf 1008916274136809516) (lf 33539064504365) (lf 33539064504365)) (node (lf 876647) (lf 7453367386077380771848) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 9002893914660080746552) (lf 3522833) (lf 3522833))) (node (node (lf 88858040197222780681601030) (lf 112159850692624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 123158993305664) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1098981670956531724) (lf 16846250187) (lf 16846250187)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 100059182333976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519691862294538) (lf 112163608789064) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416012) (lf 9002749779680795328532) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13624270987) (lf 123156241842200) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 123153356161048) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852417093) (lf 860280997248581652) (lf 7852417093) (lf 7852417093)) (node (lf 66528440393785) (lf 7453250307880231714852) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237015) (lf 1008905283517022260) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 100063611633704) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 1098953083653816328) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 7231925411090868355114) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 79167790186512) (lf 1564827) (lf 1564827)) (node (lf 138551150198964) (lf 131949449314348) (lf 138551150198964) (lf 138551150198964)) (node (lf 7852630117) (lf 882786895388639244) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 909834882237677636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 123151745122328) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 1135020369486250062) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855513644349823500462) (lf 801722102901522452) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 1080953531236483100) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 918833290499489820) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 860280998456541222) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 828752496758816804) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 12416630964) (lf 131955086458920) (lf 12416630964) (lf 12416630964)) (node (lf 139103322218653) (lf 7748371176069194350600) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 1098971775352045610) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 900799095143464976) (lf 6510092321) (lf 6510092321)) (node (lf 581699) (lf 8265069185507607035956) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 765703198936973324) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1062970465587003472) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 1080966172666970136) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 8265123242996786741326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 846758099175309332) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 102265520603180) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702591025317) (lf 8043681221830785957916) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839069209) (lf 97862910869554) (lf 5839069209) (lf 5839069209)) (node (lf 139105067180253) (lf 8117459195324550135844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 1008916278633300040) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393259) (lf 98964099989548) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 7231952413996934955016) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 1098976173398556722) (lf 3260681) (lf 3260681))) (node (node (lf 88255274414894044227608610) (lf 900799095143661584) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98530627489893313900199942) (lf 900822184887844922) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108011720) (lf 846777889042399244) (lf 16108011720) (lf 16108011720)) (lf 3506497))) (node (node (node (lf 79791760533807327459983364) (lf 89619862323216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 119860458373144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222074355730) (lf 1080987063925211232) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461493) (lf 1098959680724140052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29138736029715) (lf 837765199141748782) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 98959536521256) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 120952655151184) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 7231952430489609371686) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990879889489084564) (lf 117660831383638) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221977645) (lf 117661435084844) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 9002956965054864048184) (lf 3293461) (lf 3293461))) (node (node (lf 100617059360903) (lf 963849493148254224) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 963883575726948416) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1098986069003108364) (lf 1941613) (lf 1941613)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 129204361715851) (lf 113254932480024) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314784459) (lf 8265105225299742343240) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 747678907372978196) (lf 7584211023) (lf 7584211023))) (node (node (lf 909820593553129611) (lf 10939727896) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 29140480991253) (lf 85766202261532) (lf 29140480991253) (lf 29140480991253)) (node (lf 958557) (lf 990873288258060308) (lf 958557) (lf 958557)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 837769597188259894) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542185) (lf 13690732584) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321693) (lf 6936642379230459625480) (lf 6510321693) (lf 6510321693)) (node (lf 2056383) (lf 828755795293700138) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 900799095143333904) (lf 1564815) (lf 1564815)) (node (lf 516155) (lf 8265042160611307880494) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 747687700647411724) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 1062957271447371844) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723149) (lf 900818886352863256) (lf 59927477723149) (lf 59927477723149)) (node (lf 129757137707210) (lf 1135024767532761174) (lf 129757137707210) (lf 129757137707210)) (node (lf 13577380161132323242064) (lf 6936804515414115024916) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 102265520603176) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 7379535384781250838556) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 882810541465698342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 9002839860469435924516) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 113262784528448) (lf 10537361555) (lf 10537361555)) (node (lf 1515700) (lf 1008923970718318632) (lf 1515700) (lf 1515700)) (node (lf 1135030266232520860) (lf 747672310303211528) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 8707691962986127622194) (lf 8657838145) (lf 8657838145))) (node (node (lf 123156108116112) (lf 810727101253910544) (lf 123156108116112) (lf 123156108116112)) (node (lf 1630403) (lf 981883682867068980) (lf 1630403) (lf 1630403)) (node (lf 1892551) (lf 1062940778772611084) (lf 1892551) (lf 1892551)) (lf 3424565))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 113254932676632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 9298167932724164952142) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 7305793440084505690132) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 109964249595948) (lf 5570453523) (lf 5570453523)) (node (lf 134702859460757) (lf 1008918477186793500) (lf 134702859460757) (lf 134702859460757)) (node (lf 794649) (lf 909834883244310596) (lf 794649) (lf 794649)) (node (lf 141304224719069) (lf 945846087204864036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280084) (lf 131955086876784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 900822184887795756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345474209) (lf 7231970428395444469768) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195149) (lf 7231970454783723536440) (lf 3195149) (lf 3195149))) (node (node (lf 98967120789636) (lf 8043681215233716191248) (lf 98967120789636) (lf 98967120789636)) (node (lf 113812943986823) (lf 1135019268766662714) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 101160438923276) (lf 7315742763) (lf 7315742763)) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 95668450738200) (lf 110510650499207) (lf 110510650499207)) (node (lf 133602945179827) (lf 138552156323864) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361344659) (lf 74773166686216) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135041812513980596) (lf 9003074038853966594068) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1946361877) (lf 927837191689322542) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669463) (lf 13690568744) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1098999263142862940) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 8707691956389057855526) (lf 1056879) (lf 1056879))) (node (node (lf 990895282853224596) (lf 119859854639194) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723839311917) (lf 13691191340) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 9002920909869565952008) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 8707746011679214305340) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583015338118) (lf 9298167898639304491024) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 117655797940288) (lf 5436416069) (lf 5436416069)) (node (lf 13429788193594314408036) (lf 120952453726220) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p25514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80e0e58202845307341144681839a1a02142c1cf05090a260e7828889130f0c24444838786120a0fdc1cb03f50fb61df83ec898b155426244c38aaa130a260c55509810c161d3830486130e9c184428d839e0a32143c1cf050d0a2e0e7828a8457073411543ef877e0fba1f5c3bf07d50fa61df83e888570f04215442d878210b2243c3c3090d12f62aa84bc897f155425f4fd18c523f42286c5530a1914262a985088a0f154c283450b8aa6142a7e4c3c11f91158e2a885628ac315442b045658aa21592863c3bf218d423e0e6908ea0bb16cc82e41e583920792802c555200940361d3900c8c13072c30450d380923f82868c17301191dee425877aa19f170410041ff8b9207fa866c4d31775432e70e8e23094a3c323d0c84b0f411f0e42587c2a193094c04a82269fd316b47f4425d8e5209740d050c780ca17241f750c5818602fc01450c3802a15f40f14e65891e129c2518e64890b0f0c2424e1d894e128c70e50c1839217047ee800d040142fe0d4836b0272057a85ec5a30ba91e1e3ed8786a1771ab41af50b9843a0d7a589c4dd09962cfa1e9c04507a529262e085d48c4f139426e84cb1515189631386250b2521264258848942f29245898a19062e285a589c32f063a2c4a524c33106360cb452450b78b82174285ac05b2167010404150b184a2089283dc5b520f52c5e73584911f491216333848494a32c5c52850af8aaa1a3c1f084c2890b03c42424bcd878217cc2c949fd952e2d2403689fc86c30e941b043d588620f5258bcbcd06560c5458b4bcd964e0c645e650ad80960f52528ca51144e0c4c53350ab81ce121a854c015003a020a853c041021a429600c8082a1470a34014821b02960d8a850c05b0401427e2e385c50e5109d60e38274a13b0f0c0738484a1371ab41b050338e8240ca84cc3c30909425e2d781e28eb3204c3ac509580820222849c1cb0b8207f21b1c3a506c542460a1817aa11f17cc04e8228a11b4204844508b8c6618bc2c95089838a023c10c45678e8a159a569c9db15a602845b5508789da307a26bc4d909a6135c6155085826604bc6c950838bbe07140479069043242067f6875ca0ff350c0978e268fcb204c3f241e58b6a012c0f2477790261dda83ec64d0c921ca283dc04b03c541e62bc857b0d713f4e2e48fd2a0ef040c0af44538aa202f42295075902e41ce41c88370c8141c631083a301620932837c733075d41b62a4873b08d6157282ec1c905c24172835c3b50b320f1a834c08f2039419e2cb86bf0c0d41962cd85df038a023c80c821720c73fb43c747b9909e1ee2830cb7b0bfa312a82fc1c905aa417602381e49def02f406b4e879dee082c1048e869def3bdc1038eb0a0b7416c2cf859b1f51416e76885971da5416682c8f9f0b3a3eea82cc5970b323e8282bc033078e01dc82ac7530fbd414e01983c6a0a30efc03080c707dd07fe0e5806504b207fa827c2f51fa541362aa861b005204fc0d0504b8f9e1ece43087b2a09306440cf80d68f0321543c050478d521a9c2c95045839607fa7e9c1cb1fa5410e1038ee2a08316942e8503f8d5614c437b503d827613d237dc557018e1bea81dc5a30bce185281cc7d71033206c40c50378d4a04f41a55035874a1ad4819c6250e5105fe32b867c82fb05f40c5817ea06316e402a83daa05f081c816c1d9205701e4814c7910ea721443a95027856608ec0ee5025848e032c13350238d5a1ca2810c8290f25407e35e8606a03b00b406680a6a0371d2c3ee5019838200dc11e81dca02f177430150158d7e1812809c3c70c0e40463f08829908e20a2807c57f0af2089a805c15302191e8e80587a2a01b1a4c09383088fe71fcc805c84f0fb9402600b800f010d401e2cf82b703b94016349812709811dd64188774a0071fcc427875c822b1aac284410f8b520782046c1150022043a045c08d001a022a800c5510acd3ff61e08ffc8c13170417d806304011816304856b0c09042e071810a9fff17743034ffd8be602742154ffb82661a6c4d54ff99ff2397416b8e3e9ff30b741678e4e9fef1ad41af40e381c603840d046fb8c6a114a1e7c3bd079d1be637c87110df53fd62ab84528fdf204c3f74ff38e1e190442f886110653fc642787f28fd30ef41ea474b8e961fa27f7c3bd0b6a0f527f0c3bd1fc13fb642787a29fd70b4419f4fe9886e0f520efc1c905aa077a7f3c3bd07a53f9630387f3109e20927f1c72f0c813f862d883d49fbf00c40168dac8f4b0394089479d8f3a21443d241e38392078a3cdc84f0f353f760e485a903c51eee3dd87a7908e1e9a0f3c1c903cd3f660e48fd89fb7039c0894fd98b52079a3b5c8390ed5186e09081250051185e30d85790c2d3f5e091811f00513f5635581450a113f4e03282009fa3154c20c845287630e741d84681812a094c115467b8d0215ec33d4fcf89be13742638a8e9f9b06340c9817a9f9729f462484d318793f260a0814508591c5e38c871702d205bc0d04fc7831e06540bd4f3d85ea0ce20ecc1c103b10a461488f3d1f923b341498f4885233f1c1548291054a3ab27e4c297055a3a9279ecf3d1f8f3f1c14e82b31d453f1e75f82991e813cf67578f3d05423d9a7e2cc1308d6276a7e1c46508b630c27e0cfc11f8600b40188d8e9f873f0468c80371a093f0601780350076341a7dfc1b7075d) (q (ReplayFast.packedGroup 6 0x1f343c288232221207640e87d921ee2eaa872c2311e4d1a9e5d9826d203e457c5d5916713a2459485c8bc1036a2d5c872860f0d4e1be48a88442a2cf457c8b28539176545965ab8bc5175627440d9915f219a2f045d38bb2a2c71bdc37c86a722c3169433e515f96ae274455c80a1203e2eac1be8de8a12306ec29a9136974f06ec80f853502f642440a28ba7177e0db428b8f8aa2bb0ec40b0915b8f0a1f5a8acc5231f1542e63a190b8a27316a42ea4141827244e209fc13f028200a289cc3752271455e32d909ca2ab01c43b75153888245462d8867ca29f181c8a6c767105d43963a0901f21ca183c37b50e58a1e14e4872837f1789452e3458728a2931ac41b086618cc21ca28a3c623049943361bf90cca28b00e405551438d6a0d8a8a0c6ab0a521bda89fc7490f1e077289ec13906d6058287bc38121ed44ee390825ea2371484398855ca0e30e0488d4211842241c289cc6a3069944de3a28564a26b17a411251338e6644c61d8912f8d9644b641187d0a257051487f5129836e4392893c1b706ce4392224c411089144963a1853321b5448e3cc87e6a2433f5c185511b8352148488d511f8d6e143288ec5450a15446e23590e4a23320f431f47878f0e2172826c23d1b91407e82690e2898f2ecc5dc8629203e113c1ee84c6a03f104420c901f177d445e2e0805b208941be837855ca22b06041a651138b82411287bc73307614136826874521ee43ec5d950f7a09a1d145d990f7073544462878527177e04ec35084f302be126c3644a45834a2912887c5af03c144360a2850aa09b4134871510b8b920fb2826cbb3209a442629a91078376158a882c19501ad41368268743073513d609d851b0d4213d2725cab917562c44522833f011a0cac07f85231c95440e0d78a44a09b413487151018a3e439287fc4190a1543f62cd823d20324084303504d9766413487dc5330ac143e6382863aa09b2ecc1b38bc5073643dc5e08bab036e4134866c51d21c941365e1891d12361194235845f175e27445dc81b9017a3bdc03f8081148a0e5c13283a50df6107482690cca1ef06ec29a8564a1eb053c35b850aa1e70f7422850f181fe057a3bec3dd08aa1c8426146438efa203a31ec6430dfe18f2877c1a921db1cf41d850eb8a5615920bfc17f0e5143a63b687d6a17314dc85c50e78e7e0ec2872c73f076240e681c855ca1c72f04870c4df1489437e2d285d4907b1f6441e50dd8e921f7286dc1bd0ac943660508b56a19f06f480050b983761592858c47509e520ee40c883aa147188c12750a18b8242823b7c0d10ede1902841c6a109e541be3658823102941a60dd9000a0cb011c7ec4bbb888610f420c853e898f131c5dd405780ae01640d050578b461742829c1890e1d1dbe3b7883ca07b18a422a50338b4642da817c3dd0985407e350880ca02702cc068500780863f627dfc0f10cce0a2a58bc00d0032044a528c1cf214509761d4825c942f0ed480948638396433a430c3b520ad217e018902e90ab399458b48538b2e407a428c3a92171213e11b908290971aa48194847839642c21eac3c107a9210e50b8a5090730e748374837847a419240dc3b520a5204e11b9068901b152c81e47db8076401a0eac1c103a90ece1ce83b2849b0e8c1264215838a085210cc1c50431085e0e282168abb15242ae43db876e0f6a179c3a105e507ce0e181f283e3070c0f841ef838607ba0fac1c303e9093e1d1824e882b0ee420a41db8382076a0ebc1c103ad07760e081dc84f3071c13c4277838e09da139c1c704e511de1ce8fbe875f0e741d743ad873a0eb21d5c39d07550f1e1da83c687af0edc1eb43d9876e0f621ddc3bb08ed13c62a584f089eb152c27a44498a9e11223c4c7db0f111f663ed87d88efb1f6c3be476f8fb61dba0c4c81b03111e1640d87848ff7206c3fd47cd903620323b6c81b0ed9002e3e6800a8f331f343cc47678f9a1d9a3adc7cd0eb51ef63e687bc8e9b204c3a6476590261d92418c839106d1ec641c87b08f7f212c3df482390aa214a405c85510151f2642a87c88f5f21543d7481f90c2207a3a7c8610e9d202643088088f8f21843e347c190c21f02410c8311085204641888108f9720c43e547c590621f12400c84710011fde42387f68ec3211c3b047ff90a21ffa2bac84f0ae91d264278748900b213c402470f90c61c3a40fc85f0e1d15d640f85748f1b208c2ba478b904215d20c4c78b03111e263c681888e9f1e240c4400b8e9e002a3a6c74d00151d263a4800aa1af110c21650278382165c81350d580921fa21a5c39f06950d361cf834c89e7152c27944138772104a20bc3b9082d43260e690c89fd30ef47f450bb874a42ea1e9c3bd07a504562a981148acf15442b350a183964282856c3bd21592f360e68bcca1370e9484d50ab878642aa827c5c9209d41b60da906ca033166c80c5037873e40da087c1c9021d40c61db90309fef0e947fb4fd58a623f520efc04703bd097e1d4825e83c307240f044578aae115a111c1cd0445089e0e68226844b073411243d1877a0f42282c5530a090f361de83cc885f0f042174429878210a2213c3c1084d11462ab8450889f155c22744558aae1152183c3a7060d0c2e1d3830a861b0e9c1864481878612021b2c3a506c90d7e1d2835e86bb0e941ae4201839608020fec1cb03f9) (ReplayFast.packedGroup 6 0x412214ac40907a5037664491751556329c2cd891b1992037464a8295051e08f480c87931052181c42986c31979246e06e8c951556329c14a828f196e3314661891b197d331e02e8088997b32f416f8ccc9987330c06e87771929330e6628cb701ba32545558ca7052a0a3c63d8cbf00923fa42188ccb198632242cd9175006e40640488cc18f1e1e5c3c98ff10eca20a420a80a708c6180a63dccc5196e037464a8aab194e0a54147891b8b4200fc0ee87970fca0f1c1f883f30802330448d8c7a997704cc03d47778b4e43523acc0910f2e1d9405540dd81ba129c66640dd81ba128466445e180ba0fb2049c0930bc2105a06ec0dd052a0a3c6638aab194e00ec8b687970eee04143b28759196e129465f85b11912055c65e82d31976462c63d820b20ca0f342188cc3198a4636048901ca31710341e95187812202aa8b6ccb71556329c01d8295051e07742ca85a10b3632fc665916d086e460a8b6cc7b1556329c14a828f074e32dc0ea820b067a32ea65bcaab194e45b465b822f191145be3ca88210ce545b65558ca7226a45ba663c12f094a45b463d4cb98cb619e206ec0dd01b6331c8c38cb8a313169c1e65187874a0e9c8c2c0f10cce0a328c1c40d008a0f428c0c64b04c945d62ef9175196d45f64148600a2f745c40535179844a088c2bc800f03c52aae14a8aab05b6325416e917b19992aae6448cbd22f245f465d8191032e0e9c8bf8c9502ea055c5558aad06262a728bfc0471fb945e611f823322f145f614a82d705aa333464a917b895e41ec65f5179999632dc89ac3a5075244d28bbc08f015545d61d283a90bb61774115809d198545ce1a185df211145c63b08792a2cb1ba433d506587e201f40668cc4974716b421b83cc973716c41e94b518b7e0fb214bc0e702210a5614b8cb922ca0a5214bd065194e0e9c14b8295874e0ea414a8b9b074a2e8c8328ca716a2084c65b82250bd245be665823d1911419680781e5197e333483284af192945b665f9167881a45aa14ac3a7066a0a548b38cbaa2d7169c1e951698cb642aa8b3d16706260c6451e5167942a0c545864295a2ca32e41d38295194e0a5e1499166852b459465c83a7052a333414b9166852b459465c83a720ba325414a9167866a32ea8b2c3a5074e0a1c1428bc50af619740088c9503ce333415b8ca6873f0e7c351881ea2c7448c0ec447d88fa1312330c6650cc1457e7238f73056e3ada0eac03b03a9436e3a290daa2b306f42b35151812e10f28a4c1b902f544de0a786b70a1102e605b80b9005143a687483b2869704e4351834aa2231a4418651038e62144c2ae50ff8d12047417950e79aba04bc7264a5582762952843c31d02321a1c1795061a0c2311a26bc4d7152e29bc26a8a8a89af135c8438c68a1c32e4c5b784ed146d136e26e84db14e1437687084e921b91b3e2fe86cea1c7049c26250e1a1c230842758a6ca1c313442698a70a1bb139c2678a8e96b7046408d8b5aa1b313ac7e540eb81de03ac0d050cd8c6a031c22a5077836e084c1b486a5027a439c1a687c90fa141be2f482268f63412c12647ad836e439a121c21306d2090c3d687b10f661f5412686ff076140de0a1909aa03f197433e45d98276146483b45d78bae15dc2ec4fc78be208a2725c6a10d9537ae08d818884df09bc81b4bc581ca0a125e1c12709852f06398906e977f0f0c1e08506977310840a6850a9767106438887150a162ebe0ca8ff48f0f1e1c0b04bab8f0e1b225d3c1950a152e960538b9d8ece1f9a5abd0dd078d27463a687aa8d4f02f431484550372183c77b817d0df2110c02085a508163f9a263c17d1f8e05ec5d280d682ff05fc26386a721c624760dd91368d4f2f0c263817f16ae27440dc86a70ac62f0248dc05d21291a9e5ce8bb902fe06e426386a7203e247448d8465175e3bdc0be817b174b010403f813e973b05fc0dc84c70d4e407c22f8bc121b6154438c817d1f8e038c52280d696af131c0bf86a708d6441c5e044c7898e2eca588c3a522912ae602080570051131e0bf853521c505fe0bf84c721c22f040de85650e86392c5e244c782fe131c8708bc1224a2eca263cbb315722eac0d48bc507024544871417f898e05fc5d989d1203e2c445e187410c1e458a588c6a708d62f043a18560903b1aac87f417f898e27445d98bab0d4e14cc5e0846b08ce2f0c5d7874102fe0ea41d385cb173a2e9419b81fd16220c4c0f58cba898f2f144e884c715722eac1c0852313a2407c86c8dea898f131c5e08ab9175606a487b87d110461f5c3c287cd0e660e048888bb2898f2ae45d581a921ee1f5c3e686a708d6119c23085211786131c5d7417f8d4e407c48e891b08ce11845d78bb91766155c314860f0b961734823817f0de51a9e40e86a72172438a522c04102211a9e5d58b570d4e20740dc901f178a1ccc1bf8de9219a2f048ac8bbf0d422e9c5e182610e8a29142b2850f220644c25d3cbc5219a2f045d58b5706fe207480f86390bfa3e345d38616a19b2eac5ab81b7219945660a2852b02f520765d98ab916ae20741be8baaa20315e42c4867ca01f16cc0f0481d95721a9c40e9125178206ac8808baa948b08f411b8ec51e4e3f640f0800f201d20765e28bb3103a2ae480f8b570712456240ecab9148a2ae440e911b17822d5c1c48bab22a343dc39987d70fa2))) (q (q (ReplayFast.packedGroup 6 0x64c18650398a1614140a4909888ef1cfc81c8476a4d714a428542f38f860bca934c0ed0341499e22d846517050f4e06d83d2a4cb053c0a38486a4c7049c1855261a0ca1e3a92fc019010949761c886f6a2c700fc8b1517da2fa1e4a8dcc5b92371496e0c684c2a4b3063480047ef8fde1e721a8c0ed06a120e60d4838110714686278880b90161f428b1d163245145c622f8b049a3700dc68d8aaa9c9700dc0008d1ba2e207623c3c13b0f0e392a0c0c1d11a3634a414f8d5282cb0d3c174416382c606040b24c778e3a1c548d04c6d98ee2a6c2698c6ca4af0d3c1cc525586622992929c063040149461518e08a49f14b43785247a48e2a6c26f8c76a49b053c1b2505580ca411203ed05500f9490e0319242a497014491b52499a3634ea923c4e509ba2a521a8c3510515136e26f84daa48b1d4403c523f844e414e007801701111a1e343811920a5016602d805906192e36758923f1a5d2e2e51b84d114691fbe27584d917151e7651d8b9309a62e320f8c79d03e11e7e3cf87ef2061490e17d8200a4831a5c40f523f87ee3aca91ed22321022aaa91dc355045102b62738a2e81532c1450984d3160500060568001015148de0199236a473102c02e91b4a46f01e491ad055103548ce0a1836095f32bec585836d15f119be338866f17312ca60dc817496332ca41b98b18a4632ca41c48a9e953b2c2c54e838115f548be00b8226a44346ec3ee51a38af615dc17a91a300320a32353c5390d4d435e2f590d6942f166450b52138d1648827f4c2091fd146b601691ac8d9f1cbc3674fcf8b76484a313c6271f9d332601b8cc8a3ff16ac8ff5023874a408a6a5c1c11a9548b62cc8ffea2e708d48b952298b4248a2911c2372445466e01f919a88fb1a2c23e434b86ea0d2a875c1bb21d543de0d490f6a23706ac88d481d8a5a2072895c52f2255214635a88508fb707043ed44778e7e11da915c0431fb93f5605e903c8aa7154c7ea5229807e0f1a913d227245224dc1b588baa4530db41c088a8a44f24ac4a78375115548960a1836496632cc42308b34a447023c2ef821685b713dc2164113808e05cc16d8112a44316442c7861b00520f8c26144c78372131a90fc41d018211425e1c693178548762dd85bd0e51486e32e82c10cf946be2e091aea307169c8c1491d8a56247290cc1450a11485e390871d0cd2189290ac5eb085d484e2f185a30b2538de297848693cb27944f5845d18612796233845913c927b671b846708ca27b271bc9eb08d2311a6a4c11102ed31a66a48d131b0a20dc69a4c0398060a7c15b8f56980738dc73b49938cc20a2a44ac1cb077e17248234893912622542c94985835206cc0d7899292eb25d42698984959b15242a68c689593300c28a8acd08be2b22601cbf908be300a7e7cfcf152e3f3c2668c68a423187c839520f8c5a164a906c52708322ecc2b2818b031e142c38e8ff4a41706e477b52098356057a903c1b508c2440a89ec1a92279481618b8315152d42b62da90aca407117c5b6520185a60cfa8ffc6eb0c2547f61f88fe6a3f7010c0f151bb8f72071c2ba82770bb646ea8fcc2d703c947de15f91caa3eb0bd414351f3859e3f628f8c04703c547be00f800f02192e262308b88a0bf16d482f485f80a2217a8f6c44723b9473e0a991cea3d70b8416d86f2a3d30b441cd51e78bd208a28cac65d059a46525cecb9d078d47962f48612907720ec31f51e3806e07720f3c5b305ba079a8f0c65d01ca0b34145519d8b4246728efc6bb0a75477602a85b907b1476e2758c52a3b31fdc8d251d7886e47562d690d490a708dc42951d3813a17cc21751d18cba0a2a8e7c6bb0a7d473622f8a7aa39703940885147816a451a8e4c1ab20eb41d42ae47b1816a188c3d851c7a0e60eca8e2c73d075941ce83987d4a25b44b436451c3859e07828e0c043212d46fe15b81da86c71adc0a7836294a70e041ba8a52a2631ccc3509130a217019488551bd871e426a811c741204544160c59104a3770d0411451b980aa07c28dbc5c12345352e11e87da9a5b08bc6a547bb84ee1eec8444d1b9a360a841518d189a37346c15b8d2c998302442ee8cc0a36b16fc1f551b38d1e164a8d8c5f3085946be1289044a35b033405651ab8122029a8d4c00f044d469e0a2850c9c6f0a8471b51a58122177420a50898bbe08dc84451a385ea08028d0c6770de5467e04d809d06c5438e34990e2a33b00fc0ee4fe5812217747f28414a33700dc0188d10a03f0b3480f51998cb6322e27b90aa990b321464551978f721e3a642c4a5190945760d4915ca32b1ba42d5867ea32704bc03d484d801209da3dec7d910991e3613b87bd0f19464639c83b2a31f0dfc55e518b81ce04328bac5790b1219e28b6c5a50cf143663258614a0cb1e6c0f8502988160fb2810c5df0c053fa6028812d00e93f2e3258268999b177c3004ccb8af6160c2ea4cc9847a0762429c5df10a533168108602998700347f34cbf8cb6426265ec1db22460f1a65bc1730219329e2d586e90cf1325627b84809913014c03d4c7b850e0a142c1801904052aae04780a693370e941d4822b8be60274115426b933630ec86c8a7481bb09ac06e499b89623f2c26884d914f1246e81481d88e9b266c18b899c87a71d343cb426b874e0ea484940dd81ba332c63d8cbf0b5a0ea4325826b2316) (ReplayFast.packedGroup 6 0x3a2c6854eff960a137c5094e8ba3d64c1c725ce8f210236925b1d30d16c538862d4929896c73a2c31981c921864b7c725929b04ca2d8c16e92c920f60fc48778eff1c420824785cd771a4e12bc6c64e219e1638842578f149dff378c6ae8f211dfe3db47268f3f1ef22d5e01681c5011e01441da80db0b3a2d5a877ce8b0c66072486192df04ca2d8c16e92c920f60fc4065930b1aba3bfc7b68f7900a243ba94dc71d0e2a0b2c94d4e8b9d164c3612a82649d174b7c31992c904ca18d405d930d261e35066a08ebd1d1634e26a0d3111d1608146a053119aba081c77f530f81ae06f4319930b160e45c47b8530da5be18cc964930b26113a2e10582091d154c269848ebca6171c8497553099bc608bc79051eb847a47aa695c237047e3a42685cd2b1a15410e78890431b094c1e9838237047a3a62983d1eb1b5934ae11b823d1a5545c68b88b00a103204c8409222a5bf4b24319872125be31dc94c52dfa5960aec96f5305907a4b3a975d2cb25d543b698290ec964b2d34592832f14494b6696c8c14a60b20f496b5303892212847de4e79894e127c2478e78a5ff4bfc980c4a3094a34a297fcd7924d3129c69047aba4d21eaa97ec677253118ce132863320ad4bee2bd85d09a6f34ec69984971a6d3c0610582071e014a5621b85ad25294bc6978833ca5f31c9c38e87250e4241f297bca1d16720cbc58f52f59c82393c24b8e48a24746748919228a5ab0bb496a82e4a5e70bb4978c2f505d52afe22f8abea55b1c9c38e87250e4200a4956908a8b8b171482252ef8b8a09648224ee79dce126c77552eda5da12bc24c8f76a5db3dbc24d8f6a955f0cf45574d899dfe08c47764d259b12348469284971a51362697684af09323622976cd79093635ca003c00700ed4bae1858842a057081c81552df861a0cf283ac10d05d53be61b592de967f2574232895e89ab1cec83a44cf899e13542738b3e96272c4c5974d599ab234fe77c8d3f1a693be6104820b1d11356677c8eb7040e3562974c33d057649da69fc2051a7d4b9e97384e709d2289a973ca2309da2d22972c5a30c294b8e60b84dd18254b8659784dd16594b2612c82649a17342c1188d06949b0c5c52651eba05608c46db4d2d9a2a34b469c502b80a2166c018902b03b501f640d803300f9453e01c8be4a1df167491b46678a5a0b8c33384868ca3194433940f18cce03c2839c03b1a413c3e2cd81da9c971c7438a91ea85c70b8c37682e897cb177c11b808f229e029a5ebc59920b52f5602980511e1d2b16390928d158a12f25b1c71d0e2a1bcc63b8bd4958b11e48454aaf97ca0ba2536caaf158a2d8c1b88bd6899313245364b5fa592392a55fc73d20e643ba557caaf06fa0dac5af4aaf955e0da455f52df827245725e4c31d17914b7696e8c48a57b2dfc2758a309c97392c95e52dd89ca29e26f6cded1e5208bc76552058e4e1c94610c0eb090529b653684e5099a308257ac1af112d293e9028af5065e293a956c0eb0cd1136e26d92ad14de138454b52db8e7a0eca8b1c5a122c54b6622f8c0c94970c5c1978a4aa5af1cf431f52d581ca0432969c8b5126626041b59284a5a31ecc127463b906218ea967c73d0c754b360978e3e96e728ec2748b72a50b1cf431d883d21d9346e1178d1aa13742ec942909aa59706340cd80d6815b438427580aca593392c0d781a914152f967a2828c97ab19d48454af5a40a2f52560caf506da0e045604af595ea0dac5f241f380aa07ca878c52321e14b1e8578592a58b0ac473b49ad835e06944d640f181e2121a92dc5290de127564f289da93a7496c800474d93aa1d34197831d13a527564ec89ab062a2752961c18b0ac9246e48d807aa55b139495652698eca029a7a2c7270e4a03a49344eab9eae0a647724c6d9d8a3d141508f8e951b31b47558a8d15293aae27584d918cd2a362688a8c9c2b38541518eaaa58302f42284e3b854238ea816c0312059392e0db81ab0362281a547c1591c9529b653684cb14e1132627184e109922a3a95fc519180149fe5e184d6a1bb49fc53c44d7a1ba135a943d28d250d4af653181a515952fc65f88bef08be2faa95dc5a3252d4ae62868542a56f166491b42038e4e1c74392871504052cc659889b8a56b01841f552b38bda089a267cb49099e2d02958c0990341080e84f8202a55f164424352ad89be138c61552ab824e4a2c18652a9832a0d9229bc53721b54a9e2f68224a54b13545105233871a0a0c91948df86f2176246ec8df11ba164a951c46713890c86190817ea5430c24183812320894a160a5822697274a1451d84df17254a7e2f18612a53b072c0e78306a5370b0c37952998b76174294bc5bb0b9d4a562f18614a41f18c4907529385060d82948c7270e4a038c0864aad870e2ab2947d28f16e6138c51d528f89ca1384517528d87860efc25e528b839e0f0c333859290fb21ec43e859291e323bc478859291d723a44758592a51309fc1845249a49228ac0818a02a50f186c261528589ca137451b52838cda1b224e2c9c508b22702938c4c324e212f2940c095044d49fe60984ed189149f6338817ea4f70d3c112527988ba2dd293bc12706192cc62ac8b30a49303fc0808aa89807300c7728e1305463aa20c0c18124911e7e3cf91b8a4eb2f0c19e527383161422938c121090d49be13d91bca4db)) (q (ReplayFast.packedGroup 6 0x153c2a58ff1082602446494c51996a33ac62884310eed314665a8ceb0092314467ec5a70fd1314667f8cb519d601241de854f0a9a15248748421083e1064877896718a2186c2458cfd08f23cfc88cc3bd07924b1a877ccb519d601242b091070ac61c448c59272a1d333fc65a8ceb009243a4883918b091633f2874ccff196a33ac2a7854b0a9a15246308c57083a01242458cfd01ce42ac2bd92131fcd428e3a28560a12b33bc1ebc05307ad340e02485ad08661fa265acd03196a425464184050a9e152491487df0ffe418c236509587fe01046818cb50a9e152491487dd0fbe1d2c3ff846d0196020c2a7854d009e01741eb8ceea11719541dd4d039926340c9158c829a0700e4023854f0a921014066846d0ffe1f7c83590971a05418e0668c9284eb195413a5055805a01e281dc433207540de203843125812e2e30f851f08be2e2a300c6bf0b2e180223bc1b708ed27564ea8c1308c23032753c09d23610fae03283ea947f3a9c15b82a11c6926ce4d9806f1429273e51f806d139d0fae2e483eaa007418c0ee499980e601c44cc4fe98d1e130a7e3c3571f8d3a9e70882a31d4d3d162c085790ba93a3633082868f3f12cc3cf465f8cda49f20eac6630cbe1ca207bc07501ee07526d1c2cf021d29ae53589db00da2caa6c7c47110021f82680c6590cae1ca266ac1a7071202840b04cd38d5a0d92666cc6b06da2f82655c0b5214532a630f84630c7d2d560d98b5499430f748178c9783361152643d1ab20064692642c1b300da2d5687480d0852b0f7486640a39faa482c05185390c1e110c2d382948aaf363c1518da28977494474640a3817a3f54905805d1e8a18a47fa85570e8218e4065864b0b7e1784051909521be12ea4cdc021085912ee0dc8b55097605dc4cd86f096ab2ca4379899b8d523f2225dc6db02d61ca425d81a0814748ac8c186bb02a61c7c4cd8c8721be1bc43798173072632140518cd5192e334c15b823d16a9028e6428037045e023c05187670eca20bc3cb8ca1162a3332650cca10fb63402643cca9190e32ac6588599229d3f0e0dc80d69e8b02f47ea81b90816035a122c1d304893cfe2d38fe69d27179c2174da1a43a173a695c5b51fcd33262a986ab22ae1bc263bc1cb04bd31be89d830c8c8318843204c4783660ec2320c7350c8130ce2c185ce87d315dc2c0861280c30fa41f680611fe9301602e80868f0f069c1c480a10f0d0f3e02483ce8bcb17943094be38b96173482347b18f621eb25ebc73d22320eb25e7c64b0bad2f1e2d185810ba12e2e39d91c885c70efc1714b7d985a2f9c1c08ad8963b00bc7f44b158bee2f5a4d6c1ad13592c4e355926a95e71a349444acb8b363322564c6b124652b163499262955f172482a447d824211f23f7c391206d1e360e3878c8f3b11a48aa46678e3a1c542dd86670f3a1bca18dc6350c52099218bc3170fde0c6c5f947ef86260cb45e7431b86362f1a08bc1170c92175a3cec6770ba9133e2678b128ccf191495d4117962a103408b46338f3a1fbc5c545c3a13211ca171c5c30b25045e38a90cf0c662c5408b80810e423f7455780d301aa110c29c90ef05c63d14333840b097a189a557c633022e2c5438a90cf010201fc06980d525de1c8432492990af619dc135926318ee0e3c1c99291155d25d697b8ac512ea2fca562c32d06622972323c23d1d1d18ce3238632952705148a44975865629f208bd2f9022d227e5498975113d2a4e549889709b225c2549c4eb09a2224a532c6e91bd9295e7458f3f1c0208bc77148eb8b2621f447584d311c92836506823d046e3a4a506cdc5046236a208bc71d0e2a045c2dd90410de64b24867872125d2189a42acb7516f6117c5be46eb841a1e843e946e98dd61ba2377c5eb084d1bae11f823504763682374c6431b4e08c46e14643847a34aa31bd2ab2009178e6238fc308b230ca08bd2bb162a470408b44f187ba2f0a08bc5e30b762c5420581170b46185421a86e90dde14e494a92c10c6e02ec58a80d521de0bac945847390aa3994252848d1cf5045e38a871d022e4bf437a4117962a020403f8715219e178c2fb830f00d21c7430e8367071e0e4c37582bb05a22d7c2d1840b081a185406980d504ca10ec31a83c10822045c8b892ad177211cc24f849d1f4111ce239855b250a2bcc28c8c6e88e72b2458e41178e3a18743909171255a422c5dc8669240a045c7dc8e73095e3e7208bc721097a11cc26181170c6a2d7c30e9171158a13c450684df15e630145f1864318dd28365328a0d14ae2a4c321c3ab02724682278cb5f165e47ac5658c0114c604ec27880ff0c8604d28f5c4df08be297a8b8cb5f22e24a14969889b89be226a8b8c94709be221a623cfc3188d43be0209290a18708bc7934cbd8b4200fc65e4b07a2e22c1a0fac05503e9413697392e09e2b3c549844b158c922c52815c32d152d3cfe7458f34965f4c1496d4b1da57e2b2a50dcb1d165e0cbc50d483b8e7620ec2ae4f159d1e08dc6d24b7196e2480c5b74e8b9d1608c48264e8b9b5a08dc74c4b15962a175a5b1c2391b992c7e160830c962b38845b1431796722c7c18b8b149c972bec509832f16112d8e5b192df01961c849648265261a091c05d80d7037a4bac1f8828f1d1635647258d2f1a1a20dc6a14e4b9c9640ac77690811b713a2e1f8828f1dfe) (ReplayFast.packedGroup 6 0x160c2c383e513f111fe10881910a9e153423f8c5312e3483461e4669830a060c2a68bed15ba29d41c090f722b643c223fc21103223234628854f0a9a11fc33686690ac24004294818f18aa17847fa466998a219b410881910a9e15343a18c55241a30fa2f0c97308f111fe108819118a2153438a85610a4e14a48b54211889615342a4821108fe0f7454584e5159911fe2258c51032211fc23c82110a9a152422784510e42066c8179251246511fe108847f081a178223fcc51191a064422589730422101c22784510e42066c06080c5205e112c1de8211032232342a6854912e2483c23f8029079630ea2f0cc51191a06442258973042215342a486690a0e43542f0848f1902101c81b80cd096e27d24b9c4190fd2012424f8c9f09ee19a6253848f193917862478c9089c3052401444798946127c2478ce709ee3392225c54f0a922a142728c5c842315242a7821118ba15242a784e1183108460c88c8d18a21c340c187010a92112c1e185e108f225cc4ab920f13f212d41f286af0b26109437d8ff5173e06540cf80bd0a1627843348c29182633bc40e8be716fa4a1462385f70f9e17d43d982108cd3151c2a4884b0cd127e6907844f08aa10940cd8fe90b2525ce22581910bc211e41e18c8d12e627a41e68fe70832004c907844e93d30fe41ff8cdc92e7309c2f0c1910a9a152460f9183083227a44b985bf0bc2266a4b9c54d0a92307c0c89183083225cc4f4c54d0a922eba4b9cc8d0b7e330c1f6444b8322112c4b984192305266e20283ff18f925ce0c88c8d12e614340ca920292e706442a68549089625c44b98c8d0e3a1abc2df844e8cd330ac3368c2c8897309c25b4203832a112c28641918a92080c2a581910a9a31842a78c57096e418c61344b7897e12f40cd872108a9080e2a5854d040612dc4f48c64896f080c0c88c8d18a212dc1df8c5b07ba0f9461185cf0ace1d14314818d037615847fa84c10a86106c20e84310e36331c64980130cd10ebe89783ae92b7266c2c942038322323462887430ac24004299818d234212dc260868f04060f742ea42038a9e152c4ad41918a961534101819113f231943a185610a6630e24fcc54d0a9606444f4d1b118a10646101819118a212dc1ee8c5b0a96153c0c88c51040612dc1ee87430ac214cc61744b78a9e152c25b818d031e130c390845512b731642728a82896f400438987150e86130c64b8c5a8323080c6118c510a9627e425b89fb20d206442a185608323152c4fc8c510406308c25b89e913f640040c88c8d12b6153c2a58c2e92b70f0c2a585470c52075422a8481096a0f944ad8c1c93d330444f48469188512de2a390cf037a1c5438c87430ac603ac62d85430906121c22984550b1212dc7e481a093f3080c6118c8d0a8e27e48679159037a1c640758c33090d27e61018c510a9627e42b089fb8e8a1d0c5e98c2493f3080c6399001032214cc6118c8d18a2152c2a38c2518b627e42348c750c5227ea63ac3c303aa11547fa8481090e0f9420d80250b2531ce10185331846323462885470e2a1c642af874518b603ac22a848307ca173a611cc510a96063c80087450e86309462d80bd17a727e423489fb98e619b463a49f993f219b44fd42038a9615241018ba19846138463842038a92152c6468c51188215242a5854f18ae418c8668ba10a9a31845e18bd312f20f0c90f91550336186c09284550796080c2078041168a07ac70e51559fd240bc390868b089e106c2c94c93992645546724c93892e324a935c44f08a21c84931c19b098949462a6854918ce2e9a919cc6b0cda2b32633c52d18752ebe22792c10c5227d42348c66974f113c228871d174d141e28285070e3a2eba909ccc12031447e0a7911ea3fb1d0c8fe52058e8a173a62dc54f0a96316a901d1571fe947f629492c31625307682387289837306c3368c1c8d5f1abc3598592a3d718a47fa51c9817a11528d9c0491fcd46c63368c62a343152c2a68c38a30715348b8c549187545ae61f866d1879309e64683e50ba93096613866d1849455e3149296a2ab12bc64e4669a2aa331c30d810d098a03942df86690b254556009802502192cfe59f8956a29f16fc2e750ef986e19b461a4c5b98b219b462d50e984a22aba64fc4a7193d200640087eaa12b00e420987f3078d0b2616491caa0c7153c2a5854d0a9231841ee8c56a02b1d0c8674cc78d1646ca021c043198d32362d38c8c8feb1ffc3fa4cff80320432679c44b256933be2a585490a5e14d46114ce981b20432646c5a3191932d60b982c50119326611d9066991b32d464c8c8c995b08fc80a4c99996a33a46778c510b5232646564cdf801e020a64cc037047a15ec2ca854f094e123c64c8ce5215613dc66f8cc11fca19c480c4cef996a314424f8ce699d701048c54ccf886a185a209c54f0a96104a652c0cb194932d62518c50994b18e41364c9389363262641c00f0fd131466528c83196a153c2a48c93194a320c6288ceb196a153c2a6909518a233ac2d38cb50a9a29242ea8ccf0b7e40c46774ca598a2459c6754087808a10340434c5198a212946524c9399261fac066880108d9104e0488412996b32d41ff8cea996b32d42028c82996b0fc48b54c51996a33ac02485a723fa31446798cff0ffa153c2a4846d196a33ac8b3906319054256203909499ff)))) (q (q (ReplayFast.packedGroup 6 0x29d40cd85e10d9e0cf40908057251a1c44229867905ca29441324a8b847e3692229c1bb217240048ac91070a6a1f6438989f5251a138402e81730aa21c640b4805714ea04840cd85e10a1e1cac367895324e21c54388857f151600a48cf845324711b3e5648a8b0d9e2fd45b2837317b12a2e3678a4b94962e041b68b6094970dfc1b48bde80bb138488385350376400438987d913ea1c64395850f22b242e42a8805d024e064c0ba83670d9f03bc367895397e6139452e46cf8d9e31346228a7d189e06bc2fe91308d9f292c1d687d11046139453d8a7f0cda1b3a077cb7f09ca28c202ed28d0982130c02e895301de4abc09f4a75898229d42c890aa94eb4a3426081a101ce02e2522c1d1147e3d4414f8e6a941b0cb492a49fb95360cac60449f5a20e14d4280499b806e08f490945018a0230f42668a7c8a03132c28049718b0215e42e849558b0e15fc2e8495381a6068242ec25f04c920760e68c768fb3456404085d68e1740147e9470797862abc562427d84fa0c12345c5a70b7e101c2ea4669827e05d2318ca0d1e5e3b441178df487a3012c2da83d08c5b00d40ab80aa8bc3038c52245638bbe181a295d1c101ad07160e2808f0e91138e0258d2a88f3005c66f4469974a206a0f8c5a30c96184a0a4c08f03e103ce0a480f283e311a42b5856903e2085a234c1d908a21e3c2b78fed042d114693081d8889706ec2b343e5a1f21b1a0cfc4e31439064623f85b10ac6062c65c8450830b196c6534085830a153c042854b17f22a0c1f28c58830b06442d2844b09c211fc04281910e0e153c0c281830e02153423c846917ee067c57344e18a56441a0cfcc550cd6067a234c1910cae196c32c844b08fe021433587070a9e06140c187010982064c284852b0a4e11a456d4479889611e423fc7430a52158223cc6790321067e0cf8a8088d32fac61b819f14e5114628487110ac105360a684e088970214225420385960d82042c469010a1c4c2f0928d13f211fc22882030e2a15244b9862d08f22cfc2c984251fea02f44f68c1288f302141018479032118b60428451040606445d986df0cf1178623f8451010a1c440c8866b0e0e06140c187010a9a15242f08bb322561b7c5778c6b17fa067c54545e18a9a11fc8b844798e8219e21f2c32f07c91146042845108f1141e80680f1200911e62a4854b08f2141c600832d1689141e23f84790a96152460083e5832219ac38581830e020f92228c743040611440c8447988f211fe101808503221d0c228c4690cf1080e10184510a9a152c2838c628407178404287110e2a064432d8203083211fc28481930e2615342a484c11875178604287110e2a064432d8203083211fc90c8509032a11543a287430bc20f742e7c5830af6173a23fc08503221b7c38887150cb6080c20c870703061c042a6854908a218b42a28c6b0cd619ec5fe8ac9199a11fa101c44f04063fd2316d20d010a064436f84510a5617862a68669187d114604281910cb615ec2c187150e2611441ee920509b511469318454889b0f7425b408588a21784906844d010a153428045e1889a02142a5854d0a0f1394544450189ca29d2228c08503221404228854d0a92152c6308c3b0832141c32d86790b6210ea228c1910b4a064428080850a9a1524635854b18c219ac383818503061c0433c865b18761064297911f15de2f841ba8451151514062a585490a9a0214630819118ce14022a3c54715dd14062a585490a9a318435585008a8f03fc54545018a02106461d4501a072196c28344c5829e1adc1b0447f88fe21743ec83b0889b02142268acc88ff1b24363850f0bee30ec20c843e889b02142a5854d12e2318a0cfc38108a10216042818f033e113480084798a961524638444d833e152c2a4844d09ca2a42226c08505c7063c800419f810a067c0c781910a8e113468082e30aca14a48b643e587661ef434e42e3889a021417183e508fe113c21283c10d1e067c2a381911a0211e223fc71b096a080a1f2c19f0336151c394847f077e0f940c8854912ba1694357447f898a140422742e3889a02140ca881d033e0b8a226c721010a066c22684c288f306442a4895d0b4a164a228c523175643c2171c1910a8e34048b642118b620f32042c1910a96152410884510e42021432d84b709820f740c6900117410216390928d0c5a064493883dd07ce02142d88fe700260b8a042c191010a16949074451832211541ee83e521bd02162a58549002625544bc899b219e0212108c4511fea106422a83dd08d20f3422a83e707ca0f747fa842508320f040c885470a9211e410885930d16195c0ce84c084231524009821112ba254c8ac8085133511e61e0865b09ee164c2b0895c88d316940c844518c5218c48208190842325744af8953219e11a4439419198a232340c8821108fe11e4800818f13ea17847fa845107ba455a345c6af0e523fd434584250b2527d6108847903221584294852713f527a620383cc88f311fc108819118a21c4c38889e913ea158c0c5818d0a16130c203847893eb0644108852713ea1d0c4fdcc510a9e43ba4f4c21113ea1d0c628854f13f6306c4f49239133527ee0c8821108fe1c4c4fa8c8d079a3f9c293800d0ac606348da84c293eb11fc4fa89f98e2a1c4c65049f5991a064423f8713251a25cc902821092e7) (q (ReplayFast.packedGroup 6 0x5060d4836b0d4605048998237247918be0d4836b07621f3c3e387d70f0a04e40659125121e1a8c0a0858f22ba44cc85f82372446023c01a87aa8b1f4494291890e8b1718bc12f45858b0a12342488e408b0b39242528f6a8afb1ce45aa455d836e117c30f83a087f3094413243ad8e6644b41d643f587f215741ff83f51af515961bd8ae487f315746b683f91ae115761fe840508063e5222bc4a3091e3e8a220c49f093a122c7d243c39bd23e2c0ac8e568783073c0e686b706c90efe29086ca877b26141d543a18e7a471a0bad10502e90c967598eb5088e3ada09bcd0b1a5901ee019807a8047382471282a11c5d0076192833102fd005601183bf0786007425f818d002a4a343898565113213944c3401d8b1e15f42c58585003a2052068c38115cd009e60884a3091a3dda011c4df10b5005600a801d89961f6200ac817002a00743c387f2803b007427284dd113100764c384df114100561df928d0e420f041e184bf0336115c0c9871b0a1a1dfc1d086830a1e054c00a87810a8200740118137004e261c4bf896d1322263422085490d42117c3878819145d009e0d283bf0782115c1d084eb063a25ec4b489831316152c09d861f0d421a1c40f80b50f9e03444834023877a0f04325843c803b0ef41e08899112206ac21e85f70aba192c44e4015804e0074011801510e214cc39583bf078612fc0c983c1251a1c6c286876f0a8521c63b7889910b7137445048178b1e15f42c58585102b224c27289768fe722e429a89628fb31334450478789ca009c00e8023002a21e429a872a8f034a3438983bf0786496425f40d1a32203423bfc3bf0786438c44184e512511dbe27284df130e14cc4b1476d8d421ccc364476b8142457239bc4bf0e2649620ccc1990e511cd61f9844717fa1fcc8d2473182860d72366c2a523391b160e08037012244fa0a4c03702911106310861f12da30ac48644398b3208dc3019011103501ee91a807a83e716e40f940d18872110413080d08abb187c249c45f107510e60688439224a24ea21cc949087222b4615893f01a209845c5894c887303441308439088324ec2c5857d0c261dba21cc0d104c2110421c893a888315f42c583bd0782185429c843a88730ef41e08539088105563b68154836b0bf41004137826e261c39d898c826f1cd439b898281a324ec24986cd12920f041de80d110e230ac49f8461087206d41de83c30bee183c46d89510e62157440a8823026e22b45df89450a261a843628f9d092e3eca09bc521026d157688d910318590346615893f10e2124c366894908c206d4059850f0ede183c4a887310aba205c3b580d110e104de0da87310aba20543c083c107860e2466a8787178204dc4a2869f0a19034646180d08edf0ef41e0843c8d9b21c41de83c10ede10f429989510a4e25143509091115a04ec2878027077a00542fb88db0712028466a877f0f0a202442d84f30d9a043424d84971b2d1dbe1de83c10875124e615893f129a187c43884630166124c4a8872f11861f643b74493a15221c4461894d185624fc23180b3185e124c4a447d9835a2222249c027003a008c00a87d90a660ef41e18d711b02124c6c14c2f985e25140da80d10ed6205c288906c985f0f041e186ab0a0a14b449d4c2b8c6a30aa616c945177e22b2615c3bf0782031c22b4179832606340bc48c390e2222403688c2977f05145df4c298c52113a08ad1d11f7e03b408a416582ca0bb2613cf731dca0a947c746e39c6e05da14dc29b0566055214dc29b1c2e0a74705429b85360ad475646d78dc61b5c3944c2584f60cfa5e0c52103562f02522c09b085d28fe51f8a44961b0ca458646378d2618da33fc65b0cfd1c2e37d870a98474af45bd4c1f8cb6121a60ecc1d1ca2128c72e4c1d894a129c7c04c1b875202fc04d81a098332cd450e84eb167130467b5848f1edd3026735849f1ccd300625284a31cfd16ce2d982e10cfd2ff601c83c697f31d0c87d484d8686213410c4bf78072023c053875d0ece3fb43f382170ad60f1a5f6c0bd23d528be0d585150ab927064e08a2f136201cc4cb4a2f80e201bc50949c195fa27040368a2e97d71a4c93b4a45948a3b4a5f3c4f701e12f861ee91c895373de454d8de497bf04cc6444bd380a22f4a385c70b218d2f4e1048cba976717bc27e842c975f02742f98226975707542434ba58cb62e8627b84868edb0a8415982b71c6505560aa829f05623d220aace5d053238f2067c0b30a9e1f4c3eb877b0eda062409a8155019d0f9e31483e708a91fee8b982991fda1e3c80c44498fae1fec231861f016611243ea8831195217dc21f4b9f8aaa452a5c0c66105192df612b90448efb02f4965877c8f130e8408c8788968b29e459fd1cd14e52b9e399813b0a36457213fc68d06160c3413f833e959b1ac494943e987d2415a54dc2371e452a46111809525611c9638e87250e2a48748204a7589f212024cdc59b1335294697692f493eb160c97d488d857e0cfa3ecc93b127200a2395c88d111600a238cc719064229f238cc323065e290213ac0df04e91b3e06f919704e917862c6857f0c31114e6d9822d1b990b9621d8e93088501760dd8551220e400427087130e321f644fa805d02d229d4093922b09c2441c02e81bb21724564287853520021cac3ec871313ea05cc2a8871902d2) (ReplayFast.packedGroup 6 0x145428988b10fde25ba0ddc3670d9622fa07ec0af0782232a057c3c101fa091405788e9039207343258a56815f09bc122813d01fa0dbc0e581cd0c56097c39f864b015e0efc2c8857f0b1a161c0dd887c86df03f40e682450c96072452b88d884df04f407e8261078209bc43a4245827a03f413083c1048a21d4130826f90ee13ac4324245827a0d3407e8245078209bc474889700da192c3bf42b999a60e52137c0fd027a0984343424588c2223c275896a81fb03f428b83c1027a0d344ae895908be257a0a0c947110e134c4a040fd84da0f042bf858d04de03f430985d9027a0ae41e0834d028209141b788e311b2229447988e908be1484894436f827a02ec40e861d07820d342fe894f12de262455f88ba848b04f405d824485730d9c1b741418176207430e82b902820dbe3c3852f15250ae60a78399048b06e429780d722ce110a0a0c1c9039607347658f07040a14446f688d881fb09bc0a7813d0176207438e871507820d340e481170a5a0dbc22185f708121e1c1ca86f50cd603f449e894b11b2251c48981d308be3b1207ec13d0f0e02ec40e87210782073c0e5824501fa0c3c18f8313060e244207ec13d0f0e02ec40e861d07820d348e28bd70fa61f543df883101fa0ae422f88e30282245215cc8e9122e05060e982b881fb04f41e0834d0c7e050445a891701fa225a31fc8b1122a03f444742458392260447688b712321eb40e9831f0fa61f4476487bf0f5e0ae40ac8244881314b409e80bb103a045c2044511a59e20f48e2436f84de14b409e80bb103a045c0a7871d0e2a0dbc37b8395081306e40a2872a86df09bc296813d0176207408b814f0e3a1c54219850b221a44141ca840d17361bd2137c13d0176207438e861d07820d340e4857f0b1a073435085110372124c204892b127a252c46c8943128e1cec22f863f14ae20cc30987c7022e14e4489836f04de1cac3b68920881304f405d881d0e3a1a8428884930372035c010834d0afe004c204850f0fb20b92395c02500263522249c1cf039a4892204c13d0176207430e86a10ede124c20481b72509102609e80bb103a187435085110ede124c1e088e912f224cc352840913122bd48994409878204f41a68967017606e406b80210b1a10bc40e861d0392045c29c891705ca0c7c0e98bd71dba116c223895708123b5a249c3c1027a0d341b386cb0e56124c47483691265124e0db84928edf0f042ecc89b1301144609e80bb103a18741e087870ede14443f981a9102a26044be87ad22621f5c4c78785022e176448c4815835204f405d881d0c3a4a123f9c3c1027a0d3445888b5116e117c8944511878214423b7c3c1027a0d3449e894b1156250c4a3845f0a2a06ac41d45118a2225e428c88b48a23147c28888b28d4317dc010858d027a0d34217843d087e02ec40e83c10392072c0e687f301ae06e4350876f0a7e045c1ca83350dd2356447188ed08be23a23f9c57f00261f662068fe68b1f0db446b43c1827a163c1e047ab835e0cac1d0478786ce1b2c3c088d911560dc449547818f0222941b588d68f030da41be88a88eff07240e681368edf073c0e581cd031a063c637476d839e072c0e68193032a31ba350c1cf039a062c0c786a106c91cf646c894f06e624aa395c8e306d224ba365c1cf039a0d741af81950d431c7440e43c1827a09b40e581cd07811a1e00d8013010518be6dc8da5040e34322f0c2052611163e05d881d0e2a433a28bc1c90afe16340e6861514ae23821e0c62b04be063c2b343bf865632121a6c0c70c6a207209ec13d11f906ee0e481cd14ad04f609e873d17f224120a0c61f08be4b5a09ec76f121e04f4481814f11ee1a8c0a083970b1e14bc0a288f90e660d341df83b10fa2208c3e788d1073a07242bf858d039a42440dd920d1212184c0bb88ff0bfa0f04168854f0c3e4c24920890a827b243c28b890f11f21ccc1a683bf07621f4441187d70f9a163c0a0876d027a23dc1c6867111e904f6487813d091e420a2c7c90f0282229c1cc814f11a223e41a68733120604ec28d876b10da0efc2c880250392073424390f70c5e44c43eb87d1046e08f43c288231d36057c24d86a0877f23e40d7887e82831b2c7e586cb0afe163486c85e1114e163c48283bf0d0e073c2c6858f120a0efc487909b11ee23e439f85e1114e050477c458f91f2178445381a90d9617dc1a6857f0b1a163c892890f0c2644c486d852712050efe1a688f90f5a1f44411873f0bc2229c36585f7039e07343178521077e050434f835e8bc31b2c2c6872b0afe184c2f090910edf241439ec4df10fd1cae36582650c1e23f2387d0c31bd118be1a688f90e662b9c481814f11ee3be4317852112091b2e0e6834d11a20724532434d91a223e41b4837f06ee23dc487834d11e91a8628d876c87831cbc2fe86c6829f053c1e04687921e147c47e912512090d360e781cd071e42ea0a0c8f7114e032c1a6890f21ee1f5c3e787850f8e42fc01a8140869b23dc453836b224a24143d691290fae1f3c3c287c7217e1a8434389090c1e0d34468468788be119447f88fb10fe03f426988f51202045c5f0434d91ee229c09c8025039207345328395022e0d341178ee9196232cc29686e70dda2eac773434d839a3ce4343834c8d4304e40e481cd11a208dc11e834d1d3a1a1e352852d1205))) (q (q (ReplayFast.packedGroup 6 0x3a543d782410bee295c2238e97027b04f42174189839e1fbc0588367015e164401281cb0f5a1f3c3e887b30f5e451c120892f12b2248c2fb90770a722fac4b28553028a3324371411981620d9c057891712261ec448a40b1816225540dd8118827b42642a940b1873e02c409e801b002606240d885392292022488241b18232073409e81cf217624e41b4892c8313046405781b1027a073c0e690bb12aa24b4109864b031106c6058813d073e008429c9149028a44140d8840d05c906c61cf80b1027a02bc12386a704c904661cf80b1027a238429c9149220a01a40be80f5217223a40578591039e15fc2c681cb0b0e22f443d81b104862fac46a81eb0632046409a87790f82421c4784243802a02c409e90b9036f16442bf858d0b0e23aa0c4c1c9039a1ba41d84139817a3fd2058c0b11156062409e8139015e091c0db9125048506de05881b71149090e13380b104de22920c4c1cf039a04f485d8780816304e409e80b1224a238409c813d016244940e781cd217607243748189069206de0e4857f0b1a073486c8a64831302bc2bf858d039a084c1b88f2903761852058c0b1039e073409e90bb015e21a4125886e81630d340e781cd027a42ec0e481b70162235c1d18a64816309341df834d016204ec2a581a7039e073409e90bb0312073c0e5840911aa2fac121424d836e04e412683c08813046443d43c1827a073c0e690bb12620f041d1c60f125909361df80b1036e04e409e88e70782183c470424391ca046c43d40b1834e02bc05881c9039a02843748242831302bc05883a30e9e06243e787b7188e1bfc39c824d126a084c47743c18e8645021dfc0cb039e073409e90bb125602bc46c824b8426092a1a6c34d06d60dc446c434d839e073409e90bb06931e04495424f810a3342122c08519ad06de81280ae82871eb4825824e827306dc09c81cf039a04f485d878111b104e60db88e9114a06ac0e781cd027a42ec46b81390286072c1cf82451de60d2445280af11b21eb43eb87cf0f9a1ecc65588e3017a25545f68411069a239c7e888e0869b1454406424591b222f43d682450fad06de0a183bf039e073409e90bb015e084c454837d1255050e0a181cf039a04f485d80af048e072c46c88e9117a098c13287810e7e3bbc1a581b703d61f3c6a288d50f662fac8a3834d1faa238a0a1c1cf039a04f485d814312561e041df414382860dc41dfc0af048e09940ddc1cd0392192c5324143828622d405781bb039e073409e90bb015e15fc2c388ab0f021eb43e787b31146451c0db88b11a8a3f5420585d48287050c12588aa876307240e68b631d3d09be09e81c9039a299430788ae849704f40578247039207341b88a651b860284439860f04cd050e0e781cd027a42ec057824703921e045328dc304d2183c45780a110e504f609e824b0286073c0e6837f07121cf439888aa8497050c0e781cd129e04f41b4837d126e1cc445d413d827a050a124c08519b5050e45e839f11c2050c1258153244e23cc4aa88d911ae092439990f703521a8c09c90db0fae1f4428785270f0a1f3441186c902be239c24d84f2849723cc0a183b111c20e7c1378411028602bc12388d911ae0994452873317da42441a588e30f9e188c05a824b25a10ec62c788d8873f02bc123826284df0e7c137814311b223cc45288d706da073c0e580af117a0ec40f588d517d623941238265002a1644012857f0b1a161c3a2909121d6121c4ad88e708ea3e221d8c015015e091c2c8857f0b1a072c2c38f0304ca424448e895a873f09bc0a180af048e16442bf858d0b0e236447988bd114a235c474873306da1eb43e787b312aa098c1258cab11c63f541cf83dd075b2374274887c873f482c1a6c01b0b0e40a2125c7b3015e073c00d81cb0b0e07340f588d517d6092c0db91471a8a238c8148fd48497073c0e580af03d623545f588e511d215242c8857f0b1a161c125839f0d0a23c21a5c3b10f5a2bd2137c14302a6489c479826f0493073c0e488d911ae23a439990f70d4604e429087d70f9e1f443c287c710464824124834a84df23cc0a18153244e02bc12381cf0392236446b873321ee1a8c3eb87cf0fa21e143e388230696255413190db0a1e42fc124c6c901ea0a8c33582eb11a5091605783a3039e072c0f5824911aa2fac472887b0a9a37aa0ddc24704c9050e47981cf039a0d740a188a503760e0446c41bb815e06ec12281eb117906ee0dd88d4848b072c0e48e85039e3bcc0e68eef06ba050c1af869f029e0d0446c88bd11ce2294189851b03522b9c1d69131006e0a842cf9003211106ee0e781cb039a0d7c1ae871b24d906de0e481cb039a3bbc1038e90827b07242c681cd03e2299207ec1cf03962fac2c8857f0b1a161c44f40af827a02bc07e81b7037609bc230886683770d3413088c708be23320dbc0fd015e04f40e481cd0376219c13080bb103a22f446088cd0c3a1c740db8245117e0da474590ec848b053c365849311920d9c4518515225106ee0dd80af118106ee0dd80af01fa3294122436f819609b2122c8cd0392073445e83692252231452b860f0a3a233a0ddc0af027a06ec09e80af01fa091413781cf039607343d687d710321dbc31588bf04be053c0ca88c919a6481c467426f869a231a122c73f069a073c0dd91290f5a4844497814f12ca) (ReplayFast.packedGroup 6 0x27a3e0cdab1db208dc74a47bf9d3a36c411b8ee88a6f052c0a3c147005105560aa85371c1d1ede22b92868f6b2f342f4843c8f670d3c7df47b1827a097a3d7c251175d1eb6031805f03411e1e22f89a68aab00cc2aa410b8082042a3c0c0c720791dfe3bf8133025e38323bfcd2f026234623bccc330cf115462a88e8c8edf154460d476d8aa22eaa36bc5510dad1d3e2a88a908e7f15445c0473d8aa2308239dc55113251cd62a88da083ab15440ea47318aa23402396c55124391cae2a8907c8e53154481146618aa21982075c55101d5084e2a882128e4f154458840578aa2015a12ec55104b91c962a8884a8e33154484f46ff8aa240d2085c5510215038e2a880e28def154439441a18aa20682053c72d2505000e0048003014d1bd633e91bd0cf110562b784148dc730d44f7846118911b2e80c803722f51b268f6844723b21faa357c0cd10c11a9e20785bf0ba11a8e167839a8d4342dc186469f8b7e103a344c23d22c51a1e32583e88d0b16fc1f746698c96415a259c4b32061155606684688aa315442aa86268c7f003c00f81108c6f035c13643298e322fcc52e83291751146e6258c410a362b7a1b6ca53140a0db450346259c2a0adc71d46239b360adc6d9461d9c0e08bc79d420385ba080a30ac61509ba186e26f8a268c2b288c2728b488c1f18dc2f0caaf178513462f08a8709a22a022f0c4d323b517663c78f0e8b270adc71845918d56493a2c7c2371dd5145628d85148b0f009445e457f8b46184a2abc52f084210ea2a9c13f02ed14de76682a31d49145e06280288a2b04ec841880b1071144e55786fb07d513ce35586f2898f0a940eb429780920a5a24dc02f2325005600a86ae892700544b94457802a331a0a6c015029910fe00a8668827f005409f4409802a44821f3c01517c50eae00a920e8633005490b4313802a131a188c0151f9d02e600a80b88427005455c41eb802a18920a7c015208d050600a8fd681a3005430d4029802a00a2051c0150b2502262ab8db4804b02bc123826303d6028c2c8857f0b1a161c012831910f9009605181410112032c06881eb01620d9c05782470afe161c13288d9004a084c452811703520eac3e987cf0f861ecc87f8cab11ca238c5f085d481a302c41b380af071a0e3c0a788a511e6239c46c81a921ee146c068913102761f5c3e787850f9a1ecc0af84f5195600d4643408983d6028c0588367015e091c469831104ca098c46c8025072a22940a781a911ce0eac04487d683d7028c0e581cf03d5084e0588025073102263c2808883d723545f588e510f613644774141814602bc0f588d5048e09940a082628333367c11b8e80814702bc123826504c6028c19e8141a2b203f2051c43f08ae02bc0e481cb039a05047418e81042610240518199065622020a0c0af087e115c0f581410626028c440832b07cd0c4e0578247039e072c2c381cd0625050605781eb087e115c0e781cb09262fac05782470282098a249c0af03920734051891f1102084c1958e8e887f02bc123826308ae02bc123843f028305048ac826488af02bc1239180887f072c0e68457087e08c411e8dc1040a36da21fc1c9039a178421f44578396073c1e0443f83960734778822f1b7d0506057824704ca192c07e8141087e0cf40cc443f910224942698926881302bc12381cf0396161c0e683052542064c38d8365126a0cc444243e78392073478a4313860a4a840c9871b06c9066605781c9039607340f5831307cd028e05781c903960734490888703d60c641f340258c96009484880a3015e073c0e481cb039a189c5f5833d108606640f583e79b123a0a012c025111613ac4b043c197d60cf20ccc92709be22020cbc19703310efe24f84568763166439a429b86ce0a6a1d6c7270e490e8e4f289d4869b0b7c868434b8cc629d21a4c0c507cd0bce2d389e884fb047c13e4085810a326a137c08519c509360428c7e8497021467b4243810a3362120c085195d083e0428c8e8377021467c41b7810a33c20d8c08519e906260428cfa82870214676413d802a091c05790c4823b0694878411987e24a8a05ac4a7260502260d488de804b456405181b9004a02c405781cf039626244a380b50fa61f3c3d087b30112259c8a38cab042607ac499892709260e3438d8917061a0c7c0e992cb00d2083a044c01b00263f5477b840b011102d605883670e660d2a051c0a311d2424447040a381620d9c05180b50f5a236205ac0af039e072c5f588d503d616442bf858d0b0e1f3c3d98cab11c618a45f083ac8147028c0588367015e239446a81eb023a1a2446c87ad06260bcc3e940a38ab204f2012c0b106ce02bc08c839f0a6e028c012821311b223a44718623016a050c0f588d5027b00540e781cb17d606da012c39f014614dc0e787ef01620d9c05781cb125624cc4978623016a050c0f5891f17d6073c3f780a30b220094010858d125a14e4307813d087d0466057824704c6073c3f780b107260d9c0578537014604640d8818911b21ec447141898162073c3f7853701460e4c08c81b1015e07240e581cd03a63a040f58188836302c41b380af1266251c4b3831f228e1ed43d987c90f9e0d2c1d586fd2229062605181b90e8202c41b380af0b22073c012801b039200842c681cb0b0e07340c48921127a2fac8a383ef0f6a)) (q (ReplayFast.packedGroup 6 0x1f9c3f0875b105217fc2a0837106e6463a2a0cdd70a82365458e8dba8bdf14f411b823f1dde3c946a2887500a2166435743b1876208fc11a8dc88a83351411b8d0e876337a411b8f26833b098407e8fdd001a444c023802b245641ec0a380cb10860cf40ce82210a3610041d8451b9eda376411b8f1c876306741d884a51c990ec683587e70eb6146c11b8db9113e0ec228dceed20fe0ec6028807684433c7c6ef82371ee106766a18d5d046e343207ec1470442067452b8137080a456488290492596193432482610762172c2e680fd0d16080a07ec0fd081e2abc13f80a30a361a4c313451b8dfe22bc39286f714ca17bc21e88a68333191c09b820b041206646a043b189ae230c93f8693067e2abc457830d04f6299415f88708443051c0ce915909b6102c101cbc30c4d0676421833d0c8d051e130814722f219347ee800f044e1bfc087922b220a00342f882031e8a16040238baf20f62fb420783ef096a11ca0a3c261175e2fb40ce8147044217342e5864d0c9245641d8862688df344c1038dbc87630e9c349860f0be21bda1c6c447234a1fd42374325a056298a112cd8504163b8a110cf45044e4a0400b80d7236a06f493f414784c22ebc8b3843d222e034c06a819d0c9a192447985cb0b9a01fc0408147158a45641354147839a230419f822504f6233c38d889906c208840a3419d8c9a433c0ce88850b9a172c1f8826121262ebc5f6864d0c9218e40658843067a23d41c6843d0d1618541d883251d063acc237880123b90e3619e838c87630ec46a08207047a36e21c6d0930fbe1a2c1d888f5220a41249658baf04d6306426184bf1a821c6c28d838d11f9146e391829703a623bc1928a72871b2ebc1c6851b071e320c111451ba23a150447c855b0a351f7e1d888f5220a41241f88baf039a032c207826b11be30647438d410b32206c3ef87e10ffe20a4238855b11f223ec47ec4b91b4a08fc75748fb839a22fc37b84570bb6477c2ff48f99bc208f475d43b19a1a34bc11e8d5c833b09845d78bed0c9a192406a80d322ce48e421e8843067a456447a8c190762067425c8f65111308e46f144b9847608f46eb419d975e10f447a83b103a61c8c135819d09710ec66d28eb31d6a3ac41d88ebc8e4705fc52084eb176112e626187231111067645f8baf087a09ac0ce86f70972009c16f858491eb3adc6ef823d1ee122161308baf17da3d141139281002e46d447a92cb01ae06f4421833d110a169c47bc5d511a2135a442c43d25c6221c442823d171923d613088f39e8a48fa2a2c099005114f629e823f04663c8229ecf65046e3c6a279c53d09e61512478c1e11fb215e4007842a91871c1c26b48c1844a0e9c45f835511851d3e5f583eb178508961d382250e9e17c4460432386462852477d085047a1dfa191ca190646289a323d30911de08dc32348ef9b4a08c46e048ed85860b3c18448eb8b7a1a52474c3051085239e1b4837f158523961b68a10914f292c5ec837317e90dc61be838906e22f72438cb2914d90e163a086f287071cc433082ea86ef0ddc1c1838515a10e360dc838d0e9d1b0643886c1055a39da44fc8a7113d238e04c923a91c3110c29391d291bf005428688dd896a1bda2fac5f5014523261cd88c90731236e04c82288db30fa436c905691b3292488848d78b3a168458a8eea91ab226c73e48d384f60e62443c8871ab923462df8fe8919f0e9437b88ab8dfe22aa466c723033a130a465c5f508ad231e38d88c6911322243a748c985760d9245fc5f1117d231e2fa8898918b1adc92648c38342230617f86f6917f0d5c11248bd83aa426245dc365073122e620e8ff491431b6c45048b791321bda459c71b06a60c22458c399022e0e52151cebf1d460a8c70648af86160c3415d833e915b0bf437b48ab8d62028a347cb9f0d1e028a454c76d08e50c765e5831d180d04c609981311a4d229e84281311a09229627b91d2914703ac84c48a18dce1bda44fd0851a19227686691d29137129425384a11f4d2266348868d0145225e00a814d0a15224e2f786f691230874051488f9d623aec2558e0c911741e437b488986aa068218ec31d14c5221e7b684011ee122166868dd907ee376a441c117253d22066a18f1f08023c7243fc3b707723e0a43ecd951bce12bc6f7487b81621d0443cc3e70de506d62e381b490ef4b346aa48759a8a04b471448739e8a08a22b4c03300a215a224dc75b093521c63608e1290df4bc419f486da4620df41bf8aa68ad301e491b87510ad24192434c9ef0cda27c2433c129034121967b382b71c7d1f3e3e78f8e90c31b74398485b84fe0cf2425cec3088e3b02157c2af1d9920ee09f81a08cff16c433f4839a11a2aaa378c14f0de1207e00a87cc8233046440f48338736495c1744819874a0e3c1ab87470e5914260a685088db31b6439646c185560abc772431597f60c545e8445d8d861b047dd4119823220645b64119823211745c1481f938a272240ec5d5067e0cf42de8b1e903311845b748178b3e00ec8df48158b36167c73f480d81a212fa3f9c5e924f51f6601b91aa8d9708f436547d5955607143ae478d8b721e323e7c2b71cad188e3118e068513198414447c18f821f3c6fc822f1e651f3e118823d1b8d1f362f7842e8dd71bac1d947c9888e321a3e3c0b9005212243e1c14d0842) (ReplayFast.packedGroup 6 0x1dbc17b835d01f9027e04f814b01fb03f446f43138c2e0c4c2a9833f0bd20e4c0f845538c2e00ac1898265048e02bc41d808100fe0354069833d067e22cc1688393199e154a1bdcfa105423d32189c617010201fc06a80d3005602c41bd83131076038c8eb802910ba099412a821b067a0cfc17f8931128e155c29a91e50e8e222a42ec08100fe02c406a80d30c2e0dec0718029062604fc04f84350bce00ac972461790ba185a4acc247015e0e643ef836503421c7417d825e90bb00ac36c4617810201fc06a80d30c2e1346058833d067e134407490748c2f020406980d5067e03a419e802b021a4bcc4ac885d0056185a4acc08101a6035419f80e9067a043497989590056217608b885c92b3020406980d5067e03a419e810d25e600ac4ac90010e2a21724acc0d3010201fc05880d5067e03a4014833d021a0bac17b81a101362564206843a92b302c421a853f029a027c0d08029028203a419a4565820604045044387870e2ea455b838117690a6e015826481d3038c07482ea82ab0a6c0aa43878aca2fd41c38ac68acb0de42b249579e8609d47be495195822b3a385c52d23a5151636e86d1116d134617b80e90a8a06820b8c46109a105ae0b8816b03411b9649392dc88b32e4422c8b848a1b053428646d992e2184e2d186d90dca184a076c70b155d03a607480ec926300ac4a38616897712ec75048938bc6109a16dc2db0b122e822f5c42d0bc717ac449448396562cdc2328b34864713dc24143218bc624c214ec29d05663aa200ec01d06462544197832092a32c34593438987120df45d6478793521e1c4d1494f87d225c45fc92e4927324e45d7494da14e41a438b9106919b233434748b7874e22da4a5cf8b1bfe055c7394949a4e2189a4a3c1170dad25165e392e4928716042bc85890f6925065928a0d13f524fe2c085790ba524be4978a8c927b3ea42538e68927727d48b646918d221a4c44c841b07dd24e68668ffc91a70bb446982e8926f406c8ee493596fe28c426c8b7692672fe42804931a5b2304a452c43d114a110a497c45f09a124b61d5845490fb2b8456d845f15bd06760ce8a1a86c309ec1b0871b10f924ae59c8a1d09b22cca494c9a113de13644f346af80224292204ccb92009016623c80410106102444680588aab10042aa443f88021aba1fec3fd17bd0526117814886f702c421f437786ee0dea441c02b110502de05b80d6892715dc24949158d622452306c02b073d15ee27b84310af210b400f857b090d06b6306860b00560e7c05140dd83d20372067c1ad019d11a601984688d8b0ee436244398bbe10e23b5c37d0ed50c4e0588312924f249c2308c3509d629ca493c9a109d627ba492cb311669248e19889d885630ac41598e4e91df23bc72548d5893a2352490c89b181107ae015839f03d5235625188d4922f12342528e488d831b048af44ff89fe10f2192c325122d236646c85d4923f0cbc54f4919865a0cac5434325864a0cac1988c06922f2c8c5a4832f1445102694e840889830754260431d949e0c72076c0ed03412456141835e817302c405c43af8e660eba2fac5890be223ac37b41eb83d617d2347c68f0ded24265ac890916a50dee1bd8aad16d10b267828ec5040e358a023c0470591244e174838f051924463d69044921f1734051490d8d7e361a30cc5a30c31242e08692f292130e0455449078d5a0e1241dc1b901a601fc040883a920b1ce43998b9886f70dec1bc8ab29207240c10582091d09240e69882051a79240683d840e91ff347c70d82071c1d232e38d88ca91bf237c19e42b985720e6a47ecb7f09da28c247dc59b198a077247ccd7304ea3542479ce871aad00ae8ac802b172523be4778b67065628ea477c32d066228b23efc13f0fbd02b60568b7321c11c668be81dc81bb037438c45e18bc22faa473c0150e55237e5e18632833b067452d832d14e1225e0de80d687c30f841f188969167064c04f8140910b0ddc55a837f15750c361d3814100520684076830c89a72d0c51484d31695219e071810c8a3f015c433451d8a3e1474553432787360e644598884863f1cc433c401d803a237c18f832714cd237e0bf8331065a28f2015c64b005523166b58d5f095e347a461c30b061a0af419f48c18aee16048d481e291770e641cd888584f60d9243ec30b184a0c3243acd8f17f921c616188ba88a72994229823304723a7a400ce011dc608e47c647f5943e2cec1978b208fbf14dc1cc47239b5a08ec6f446ff9b8208d46eb45838aee160c33c44ff885e13fc221460f880217fe2d08207249517be79a822d1f19176e40b8e748a833a6411a8ec484c30cc41958ace81a3034413043b1894e3b4a1b9c4570c4d0dc60a0833c84c30504475419d86620cac5f4414787360e6415d88c481fb0dc4532407d87e618c2015c64d04c218e40a380fd20f6043c91585a91fba4b2c882800d008e444c0ce802b1b460af416b835d16520c34888871b0baa1bcc1f8837110fa01f47948d691efe3c1c72d8f4716ae3e4a03ec2371c523c942578f2a80573f74023802b2456441496585a9021e41ec0e480cb06160c1438d869111320b2c161827b0de617542ed8b2907e20ec41b88f651ad23dfc7838e5b1f260824096859d00f90dc61b888e7157a0dcc56843b1876217bc2a08de7046a37122a0c59920d6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b14313450b8c2a027c18890b70b4e16a4285458fa35e0944917450b87f2142a28dcd411206146c11f8d070412367a285c631026e082c285455b980224f229ec26304da02ec12f451b840a082c11e8d088a17128c098cdb50b1e3a8205bc69f20ad027e05b81d302621694285809f1fba0b2c00784b912e227d42e882290b7a16fc2628948813f027c285c1310b4a02dc058829b0ab625c4710889f07d111d66ec8f5f047e3db2098c5d7016e11d40e9813105d9049625184a51c9d02de0e9853d016e41ec7ee85a905ba003c2858971024a1742285c51b09462a6a05bc53d013f11d430a864707f23504317823d1c1a027c25288f2813f1854317823d1a5e009428580b70b4e175c4b889f50d1643246ac892d013e033459f911925961e1a29ec29b0db112e629e86ff1bc511d68bf855b08a6074c16f917f0ab6142c05b86150c8e0fe46a0862f047a34bc75f8e830b2e014423a88f3087e356223ac95512e2169c34580490c4e12e43db817323dd114e229847511123af2353c6a70bad19660248f3e8c6f0944849455b8b4602dc30a829b07d2415c94c90b70b7a1b5c25c450b89be02da25ccd590ab6196475d40b78bae02dc098d07b0b521a9a092c819045102de05b893b016e16942e885bf0b7a42dc94c895513ea175c14d81d30c4e49c485784bd0d5611ec0c9819b024a1cb436f850b04da098c5f0825f211e02747fe86f500520b341e5804c816f0c4430a8131152a2a5c25c80b7153217f4432869b1b1a082c77544b982620c444fa81d30c6e189c192802710ca29e425c82ed05d20e3c8c280f104c62b1429682511136223c1188e26897342ac2968442892709440fd4131862204c405b9247092617f443281331b1a128c6bb449389ca31e2229c47509722a2a05bc31112aa27d44b885d70c2a169c20385d1216e16f46a08d5920c20f2c313924724e24a1c88c85fd0926063405b845282630c9409844bb845203f2098c3110c6e04c42eb84bb081d130e92984c28977185407e847521d212ea098c627062225c42eb861503a60e4c1c781311116103a098c77f0261222e16291ef201a08a47e981988c6f175c2d385d10c4e18dc85743118bae415c2df890103a60a6c4b8895507d2168c4fa8311113e415c2de86d70b7e1b6444585d6913f1b4436e868f0c4d222e20782ed0092189c96a8fcd215d04c609890e68eff1dfc11e889e90cb3de42518f6c90bb41ec3f482ed0022244a400c24704c5074e0e98b928e0f118454341d3803a21944008707021e185426e802b1486269c0e9885c90cb05fc4008a2703a61c1c01589ab021e21766978eb7019a369241dc2b31ec1200600e84e50c2a1c1c087802b02fe074c69784df13f91c1e5c987071002290c26e817e90031c1c3efc4e502fd1c1e00e810f0c2a074c38387df04da1f3c0468e0d09ba040c50547df8c2a074c38387df1c1a09b413180bb02063f0c50747078e0e18523efc08d04da1f3e13180bb1f851f3612a92b28f4b3c7c7b882311d6d01b6515806d137d18de0c6819b0c6d1dbe7808ebe8e0f09b40e9810f04c602ec383877e8e4702ec13147079f860232374cb2f0e0a0eba2e3d0051fa612f425f85c724a519666ad82071df915160158d2f0a8a3aea30bc23d0c5d155e697823d1a19154e32c872a83f71c1c0fd8aaf03fa04947f445459d6e156c537806d13c10a4614883770f4a14564328eae89a3101417b44bb8c5e08fc6a044759bae3abc11e8f6488d70eac2274059a45601621d4c95117b60dd4605405980b20a6e1d482638536098a011c02309760a7c15b8f1888c72354490405980b20eb604583138056175a186c443087a13f43e6414188ea145202cc40b00b205040158263067a2f0c315864d0e6207e4280820397f245b20fcc2030679050602c826d0282459c19e833f05820fe45f59201016207e4040807f01aa034c4b889f50b4a2264186809d087a09ac80a916c84cb238421e41f98b5617a48f288830a89050613680d300b209940a083ad04bd050602c833d04ca07e4820405980b20cfa09ec2b3258902663e78ec480b3016419e840b1785016604c82630626192432685cd0b96103419e80990d5e01648008561031a063c0a0827f129a170a02cc3130c96103402c844304d50166189840b219a192432685cd0b96103419e80990d5e11e41cf814108c6016409e868d11321ed413544638c960e7c231872b0d1a170a231c5cd0b960f9c40f8015087a14ea17dc27b119e1c6c44c821d2552162a0a0c39f05fa095c17d90b525e6233c450816b073104f63578479073e010485a82bf028204f4637445388a627fc2318c5e88a7117c23589f2862709b404cc33f0816026419e8bc30625026619e80990576034c040807f01aa00ac1328453067a102c5e190150c4d114e12380af12b20e643ef821b06e206820a5c14b09961334533414b97fe139453040e989ca288204fc559125d026619f809f0162020403f80d501a603a401480990342052c19e81270627017431342f790021c8c11e823f1d89052e06a80d3013e020403f84d0813f0c4c07e809f0816017446f40fd8dd2114a04fc33f0056099404080d501a603a419e809f022e242c12f409f81a60354074831308160cf4040807f016200a4015826501aa034c04f90010e2a097c8f792f2813f0cf4132809f0136) (q (ReplayFast.packedGroup 6 0x233c0b282c50e3603d48f7918b06ca203412882fb06122d6c0a5890507661f4c3bd813509ca1bd458443099476132c51a416591a60ba40b28283119623aa148d2d505221f7c5154027803a027c2078263024a09b42a980ef0ace063c0c687450b9a192447785bf04c6161c14d8bf9087a149c18f830904be2f340ea8026861319242df8fd300ca1a44184872b119e178c37f4323979a1c9c847427d94620e1c43b421da19e09b200ec01d04fa0872188c9b701422a8213ec29b04f90c2e2f886b885870374488421d813e098c10e827f824a09b210ec09f04c60a6c00e87450c9240040c7821d04fe3f742d4800f1492175412f8fc70e5909fe10e827f14ae04dc372864684ff09fc4ba809f04c6094413f821d0e8a41a401588f523120b0c0cf8b2a858718bc47983ff15a509fe10e809f0e8a40040c6818b20d2098c14d801d17f20e6c1cc827f0c8e0c9c421427f99962fe4851916d0a4e1d14800818d04a20d3c0b28357060a42ac395884311d612fc3458026843b027c3a29001031e0634851864904c6091c057801d0b9a087483d810f22fe0b7413f825f218223b44638af30d263254239427f843a3f74007907b021e007416e82c304fe173404f8745200206343248263048e02bc14d82511f8e0c143958843061618dc2fa430b88ae140210ec27f043a25d4323421d84fe25d413f809f0616098c14d8649003a428c4508247015e0f9c37685cd0e8a41a44998457173e1a4c10e83950c6e1ddc42e430b8b96173404f87452002062c834864904c6091c057801d0732233c38d830b0b9a027c3a2864904c6091c05785cb20d200741cc88cf04fe00ac128821d0d3e115c47a89290a1624aa13fc5cb0b9a027c3a29001031641a4851864904c6091c057829b003a2fe41cd8399063e233c38d827f20f63f748bf887104ca10f4008821d0d3e0a541918a5084ff173404f87450c92098c12380af0b9641a400e8bf90732233c38d9001031609fc185c8bb1086191a13fc5cd013e1d143248263048e02bc2e59069003a2fe41cc834107360a3c14d831f21460fc431c834f04a2059410e869f0146193c0ea80270d1601241ea8311021a0364185827f1ef2123c7ba427f847a09fa185ce831d661e7c75c427f9b4a37746dc8dd11bb6166c1dc85dd0f1909f632586d8803b007404f819d84c6049605d8896803b027c00e844b04d90076092809f04da154c32585290a6609fc1c286a90d5a00748bf91ef09750076058864b070a0f9c8c4871b013e1d0c800818d053609f400e8843033a0bb446183f50b52225213fc09f024a1d0c1369001031a192c13185a504fe45fc80f80fd08a60944474427f813e04942a9826d0e860a6c299852912ea09f6324864b08a641ec7ee847500221db448b41258d0e027c092917f04da098c2a987452002062c0c6808d23de03f42298251108609f41b08ac5061609fc0868229211e427438d85bd009215e43da92b88aa7428c136412584da0494087801d08a5049604f87450c920a6c2a982ed1fba004432b897505da41ec09284748caf0bb483d809f0ac20a6c29388a88aa7169433c89f50cae154a383ce291b2a08dc72d43e386e603f2033c3e300cd1bfe33086b8843f087c12f46f58ede123c77d82071d7118d6325826c8c2f433413140c588aa031488946159e3e20dc6ef4557824a39042538f6e813f027c5c945458e5a028a28dc5a7216d13c630f8b2089af226418544b98c6a031c12f4493932a26f419789b483a7450c051419984be098a04fc1991fba003c83d809f03a60a6c24990c106e6189c2d48a490c96403434984f105861cac25c830d12e9124e313809f053606647ee801122fe16a483d8ac50926136c2e5840f08e61924326802b073e1db425a88e68927027c325819903a60b7424988430971124e04f864d0c920a6c398819903a60b74325917f0b5241ec015839f09ae17540518493081e1c9425a8843122e11d226bc64b0c9a0a6c7ee800f20f6172c2df872d118243341fa830d25c5124e326864905361cc416582dd0c9645fc2d4907b00560e7c2ea80a3081e17c43da872b096a098c42888a7108611d47b184991c7d06660cc862686e709441314199813e19340cc829b0c921cc42d2802b073e0dcc2e580a3063e146c37f872486e7027c32581990b4a00ac1cf8639209a3d1426b8a490baa23dc6ac8d4108ae155c30b85bf024210142a28311174a12f20fdc1710649066604f837309ae185431384930c9600ac09b8a57033204cc10581fb02620a5434d8ffb0e0e0c9226bc09f09ae1bd4249c493158a210a37fc69310851bd6325813714ae1b96202819c8d3f1734015839f0b96028c34f83e70d620e6234fc6490c9a00ac1cf88b7108518de20784b5004d0dce04f864b0c92193414d802b073e191c22988f509b6189c2e685cb0a360dcc34780a3119e198c45f908f097a1bec203843d0dc9146e26d85cb0b9a0fc431386150c9623d4323829b005618e42c485f30be21cac34986370622101c1ee87b50dc90dce1cf83728a1718bc6a080cd047a34ba188c62f1ab2350411e8d2f1d6a3acc066838c82a3005c0a887ac860f003467f409f813e074c28585a5216e17442de831105960c1a188c1d30c2a027c188850b0d3e169485b851a8d3f16942e885bd216e0b1c183c3071085142e285809f1086) (ReplayFast.packedGroup 6 0x342158c0af09ee14b405f9167005627d40b4d16d08e5034604080d081eb02bc2969167005613f421e85a30bc902be8b3802b0876110c2f3857f01a6459c14d843b088605a421080d500561aac1318247015e03d42eb89f5062a020494388a30a0903d638980f482d3185c8b3843b0886474c069802b062a098a0a2c5a323c902fe14d80be827f414c49f842e821700e45ce9144817f035406980e3021601048b3802b04c6091c05781450b46220c189807f005204fc0b490a10a3e097c05f8457013a108c8f241698b46091c0578169056202748f2889908471b5c21d41698b4642dc12f413f84c6091c0578041027e04320a2c14504c6091c05780d501a6038c020861722ce10f40b4842320a613fc10944238082098c12380af22ce10f47ee805901a601fc014809d0f8603f4309802b13ea23bc85585c70845184e884810c8b8f171c89d84bc828b010406a80d301c6459c65b81448847191c3194169805624fc211807f0051051601581688217459c06a80d30056051414d810b02e605a621d84430bce184a0a2c61722ce035406980b10c7e0a6c071810b042605140b482e480fb295c03e87c08d3f167c34f480d8bba32622ecc79b0bb11de62d287788fbf022c00e45518dee0be42a847cd806e07623c5c031123514ae361860684eb195413a81ed0f1506563258635221e425c00791e7057a16bc8f291bd032a062c29547b78a7205f231ec2d10c7907f617e81fc8be314e437c417b8be2089a05cc1b902f6041c08480b888db111423647b586fa2fc20bac1b902e91eb67728fbb047a380a2b9cfb71bfe08f4770430b8cc20c2c37b447796ca11dc5bd456d8ae615b43034747847a3c4205cc173017205ba381c7030d391b9e6b2848f1ad50fbe5f5911107dd140e3738746832f026c28181968cbf197c3378b588f47235c82d479f9e6e08c4772478d8b6246ca3c4c23f1a611e1e04d842a8a07140c216476f84b222b21c4cff70edd0dde1bb83888eff2d441fa4389871224223bdc247015d188e11782310c45141689b908f04521acc282476f922a028a391c72301ad1c7e38f86f286130694184435b919e0d6a39bc2311b9d1c3e32685e286d30da41bf8b1a88530e9c4498429084e0bf405f46dd972a2e244e6438987122212144c3dd08d50a1614282888d4326145034685949a297a28ec4570dba2332249c51d09262d2a2ddc33d00391456342840e862b19a481985bb04bd025e04b892c8563162428a421f85620c5205fc0bf043d17d62d2881c8bdb17b42fa45158b021ed21efc401256d0cbe15786a0856b43d43558bb923cd0ac61978bc8855f0f7c1d242a78f9a1bda0adc15b1295095e0788481090e2fac12b80ea845b0a9c116870e84d3096c134422d847208b46e442a79b5a3a641198ec4854b0ac415282a7055e383a153c2a9054e385a158c51505623afc15a8e0c85570aac61382a9055a3b12155cc2710763ada152c2ab054a0ab472e40e981d22d042668a2681d3132c0744735948e13345de4351a0a2431c12f417786a205da37fc491094e3e421e1c7370979056e0ad83c28deb039c406405782da059c02b46e58022497a36ec66309791aa617c83530ded0e96060845486f70dec7674285874a0a12274d0dd09ce13a453e46a18052030445c469fa2de075a03ac03100e91a5601390448d1f153c0598789101d1a1e26589a482b7056c0ae8d988cf31b4436e87348a432d3c5a485211549195e24084728a470754291463d857e131231bc08d18390a0614083368c5f05bc183451785ea31ea060c0c10a2d161e6c382071e25154e4f68fc518290a7614e8c6c8a67168c8a7416f82de05a40d04523a15613e446e84408a173b3c78482071ae103d63969056813f03d4272809e89bf369c0668ec48883075484e435f88820d7a260c8990d41123626092da877f0cf41b1d0050c4d0d761b180f106b90d7e1df8fa7091a3ef21aec35f06ba198c93244c39da635e41038f0c898320f431e44bb807236b214ec29d1d5504f68668fd30971026604c813d1dca0ad47094331865a283a0b2c91917f60cc40b2436b86d6180a249c523154511d64dc846716690c461888afc87cf00f40198d1e876716fc86f43a9846238b20e9c72703a50d6e072873a84fb09f4249430b86b60c2a1b6c36d14ad0e1e2ef88fa870b003c7ee436d8c62100409b436ba0220f1a195c0cd13610c9e3d18bfc863f2dec5ba846113850c260d389a685d317cc04e881f0d1d0b1696e84df09ba29f2148c8d10146115c260428383aa120213fc73122d909f613e832b124509f64ce832d1355059648c8a5e82a32f0c2614135a2fa076207ac36d11ca29a41b58a58813f2b041d4401d803a027c325894e804f00640a8401d804e00749474027813e098c13f80f5013e009c00e8587080e0a6c2d3907b0e8a19242e58567214641a40c68777052209f40b2847f0fd200443b6813482cb169c1cd839911a60ba446782830502059434a8ba1097d09f6148809f0e8a00742c38879004e41ec07a809f0eee0a44176874520d20074477827c852303d404f80270e8a159c0c68649080e0a6c2d38fe1063e1cc4008847f090e04d625f893281eb027c131827f004e027c5fc83cb221200742c388ef04c60a6c20385a720f61d1432485cb0ace428c18f81a3031610c4148839b0732))) (q (q (ReplayFast.packedGroup 6 0x6439f864d216d013e2828d29109e033440990810eba091c0278e17009607f2027cfed0682023c2828d29005a08dc2ef82070d96388c14785c10a2e01d4557804f04e239bc1db81c483fb47cc0fe83431cb9183e4278e768c171c3c4b845e5847a36722d5c2310aff0dcc717417588021414694403d807a05d22b5c5df1b3a00f411b836a8a0b14149158e168a0b00843098505088a459c73585a1007e39dc73790cd07e6445c1e389371c45141602c85048a0f22947fe450589fa39fc8b38e6b1cee48e473783f3007e16841e387dd1fda1414711911700b646bc1238e2f24463672282ce4f040a1a246ce449b87e240ec2038e7123da39ba243c0cd080a40b2233c15b017d105e5bd89c308ce2daa20acff10e96014c223841507b10da68fd801c85e7247c552421784da098c315825e83fb07948fc82bd00e9034e2d580d30cf1076e0ed823d047636ea0a6c14d090d076e78382391b7d04b611c82992245040601b822f155503e62b5883881ef0da457c404f800a013c10b82472089037638d871301ba07f2055c71305f20a12052d0190f2e1d943c78ff1006e1774048841721fa02ac27791ce810f167c01882ad0416076a03ac075014a3d4a03dc0cd0c1d01d60438ef500f6354c028812d1d5a081c01880751eae0fec07c8f5101ee01e43a887530e961e448f68f551a063d745658dd481ef01ec6a980f71ead03e603d8d531eae0fec0438ef5025a3ab407b85fe814b021c77a807b1aa601440968ead040e3d5c0528f510b42100491b80f7819a3752052c0750b4e101c8d9407b8a0a021c77a812d1d5a01ec10285e480f701d4010812d1d5a01ec91487dd0f361d2c0208f57010e3bd48b180a51ea647b48dc8f55048e2ebc1338f190462192c7ae40a58042102c602407b80823d5c1f883f30a0d01d671e80751aa6459c2bf40759c7a3d5c0438ef5025a3ab41038051020201ec0438ef500a204b475682071c7a3d5c1798f5500ea3d6c21b8dd51eba033411e80f680eb38f403d82f31eaa0ee40438ef500a204b4756820700763d5c0e08dd5019a02440ac80a50eba1d7c3a4875301f201d2179c0871dea04b475682071eae10cc305407b9c7a0bcc7aa807b1ea2169c3f4800f002212842488f5b05b63d6203dc0871dea01440968ead040e38f403d8f5685e7021c77a8051025a3ab41038e3d1eae0bcc080cf5100f710042d0807b020232f2179c0871dea01440968ead040e38f47ab918905e60fc47a991ed09361fc230bc64b0a65184e205808a8c1710c46ea8f5d1eb603342cd823d151d03de1dc803b038202443ec875d0ebe1d943a487530f2e03da2f2c0591e811636010826c8a3f100c5e940878b82098c1288f19048e04b475686691eba166c28f8d5300b600840438f571ea237541ff8327864e488a28fc5c10cd23d746ea858d04c5115e3b2901c874b19241d2443f88660f320bac3c708ae1f82096c12d20f63d42096c5a90bca37549158d530a3e3d740ba8f410b3204b48f88e3c825b04b421f8f568bcb48ac6a98dd50a3e3d7402980511ea63bd4557858d848e3d5c84083731e31161602883de8aff12947a845458b8219a228fc175238200720bac51f0a8a0b3c7a48dd502ea08cc0ca8f1882eb15141678f4905aa38f428f8dd502ae13f42bf8175017d15fe31a851e8a8b443c28fc10f2456354c7ae828f05aa0b3c71e8f491baa147c7a885450afd001e01780068aff055c11f802f025e3d5c003c0cd235a1d8c3af87750ea6001c082454587e2138a28fc2d5094a38f2286c59908020daa283cc051ea514168b38f5089fb008431a4457811e1e9c3b08829211202ac1ba8562871745cc1a187a90f960e2a01ec03d08ab00e46ce443b812248b48a691448847141c3134421818243ca0b7c6f902de1c5c38f4315867e49bc19e42e38dbe1b4c39685d085631b7c36987310a890a9e39c869c843749c432b421980a2081c3c5421380de26e209ac59b026905ee356925c82ef05dc0be41698b0215e488086f0827f00dc3ac87cc825345dc8a6856281a71d042d286d10c16191443085448103020406940f5827642c206ac02b0115034e1ee89f905c61152068cd87095e348a05fca0309ca2ac2040c3dd0e2a1c844e9407f82f61bda010c02108160c4a02ec23d1d6d008603f85a5053648ac015895512e2034405f802100b2098c07784530c8e238c16280d501a6017480a88330732038c10d821280ff00840778021005642dc94c80d3017e03442eb8081245614f4131805912aa0a6c03f916701aa114c162805d202a0e6410d802901c603ac2c240d1804200ac4a240bf804225d2057cfc7054d00868b3802b053602bc010843d0b4625c433492990b7a1b5c2bf40218c2e03448e9813f01ea00ac4fa8081004201fc4b8842f003e1f1c14d80d501a629140d08129015e02fc0b482190b4a1b4c36f9299116d08668b3847282d3185c06891d3027e03d401589f50102008403f8971085e007c3e380bf22ce05a2010c58d004210ba09fc02b027d03d630b80d1005627d44b8842f003e121c07a41f18bbe086207ac61701a2474c06985c704c5034605780f503e2108427b84bf01a212f20f8c0af0a5a459c01583e9087903d607a80af0a5a0a6c8b380d501a600ac158843d03e216242c6893f1146020403f850c81a300ac2eb89f512aa) (ReplayFast.packedGroup 6 0x2f345668ac90316159c29f400790f60fc404f81530612129c2528fa91bee35e411f800686df047c2df85a90ba1001e0978006823f41ec16a82d7057a48ac2d4811e86970d2c239411f881e332c19e8bc311b2047c2e1403d8b3200f219ac40f0bad0cae01080828613129c2528fa0832b16bc0ca8635110609ce01582728087010c8e085a920f6192c353404385ae0b540218c0120f639a2139d0330a7907b61f885d680870b5416b800109460b54021907b1b2d01de8478baf098a2272021d22b05aa010c83d8d2080870c2402182d705aa000413986bf03da165c2fb82bd051e0cd483d8e63019a1014195809d06de19cc73284e509ba01dc283880308d901de066802d0eb61d9c03b800520390dbe41f884510821d9441480030ada181c2b791ba86d73a9c262908e866b0b5415e907b1c690c2616b82d500020af43298043061238d402585b507aa127c71c404385aa0b5c00084a305aa0b5c00082730d7e41ec0f685971b2e39847318fe51ffe111c4168e5f0eca46340218d20865738d471586bf0b2e177c2b188251fda1ee4329884c863f033472b4273859e0b5413982e9a0f63942139c2cf05aa0b5c113c3c5183907b616b82d5000217dc16782bd051e0ba418f8e3306e641ec70d8e5124563f742d48d1f07ce3654007832b0452089c1a082471cae194c1da81c70b2e0334200906b0ad21f743f187b9104209cc0f685750bf217ec43a84dd0ce50cae6ca80010b0217542e8802b10f6395c4a180cd10d10c7e16a823f20f6365c184c2d705aa128c00042fb8c9a27d2174c2d5059e0b6e2fb8707046a08fc6c842b5895e35da11bc5ef1dc5022673a83a91c2500260048e13005e34d2011c0230c4604c404482370c490abe68387891a7109de1d386930e4909d637e870283fb014c0fe42578af61fa4007801105b508ce42a802b063d03d62cc90168037146407a400d803600320f5c0210ef905d63a1817481571c84055405f80be2df20d5c1ab0611010e2058042816f00ac05b41d38c560bea0e6c1cd05d107161d38256838716641b541a98162074a006c00d055d01862df8060834b028c20f81ea82eb1aac92d414580923f6a04bc42d012e109a06bc1a5034e06a44ce40b78bd202dc0de802101ad02de01085a3226a47940a281750ba2175c4fa85bd0b7e02dc4a3903b056a25220a2c145066a00720a2c175028a184496582630bd20734128833f09ad05d62f492e481af432406b40f98b1a0072027d26708b100ee3cf8fba801300c401d8d228003000470b80f91cfe0cac735804f0a0a34a4201817522c616ac711826d019617fa000c1c51c460cac73585051a52100c11980f91cfe16646ce83c70fce1d6c28f8e4f000208fc6d18e5c8003071471185051a5208cc1958e6b080603e473f8599078e1f9c3ad851f021e3fe40e28e230a0a34a4119832b1cd6100c07c8e7f0b3236741e387e70eb6147c727810f057a01d41478fdd001e0e5c71787670fba0ed4000856f0ae246ec004901d1ced00060e28e230a0a34a4119832b1cd6100c07c8e7f0b3236741e387e70eb6147c727810f057a01d41478fdd001e16a41cb8e2f0fc220a43b387dd0f721f9402881c3076a013c50b852b1cfa0fdc13a8e7b06de46ac00180011ce20dd42f98baf09ee09dc217864f219a16fc5e643f788060dbc95b41c58a0a071400e439781f239fc2ef832b1cd614146948403046616646ce8237011e00f450b810b1cba1aec0a986a284670cac22a8e6a82eb081c1058e23038a393a07ccd9d072e05d42828d29065639ac0278ca31cee03347ee800f01f2393c36c8e5d046638bc1b9906f1c46091c1048568846708cc4008bf681f305d488785051a5239dc0668397065639ac019830f057a3fe40ca80751c5e0d0c047823301f211a21cbc5051a520cac735804f07e20fdc2998e6e82eb14141958e6b1cee05d470b85a11a520e5c727820b197a0a9414980751b3a033403d8d1b1c4638bc12887f2872f34a4027832b1cd639dc0ba85a1038a388c028820706de48da195c04f0a0a34a419583f1080e39dc7378053072e105428681c51c46367406690550ea21d2c24d450d9cfe0e5c2828d290656101c737805307e2013c83d8e17102a17941b7902c882b141400e43978a0a00742828d2920f6385c10381c51c450cae02785d683fb024401680cd082a4912027c04f1c5e36743258e7f0bbe141469481fd1cd600cc31c82370a1a39da027c1fd1cd6013c3258e7f0a0a34a473b83731b3a388c066858483fb013c3258e7f0a0a34a40158d9d20f6385c11e832b1ced013e2828d29009e393c1058e1703fa39dc3258e7f0a0a34a40278e4f0412388c31c859902ea15ac2bf404f9cee192c73f85051a5200ac31c81c51c46081c70b85a91b3a470c01680cd1cba08fc0278e2f20f63f74087886b1cd6003c14782bd0b321554286817520d601d4004856f0ae24882027c5051a52071471182071c2e36743258e7f0b52470c72e823f005a39dc31c85df009e143473541fda0f639aa0e2c5051a52098c1238251038a38bc3258e771cfe42046ce41c583fa0d042828d291946091c12882591c5e071403a83431cba151473f8da304da385c0188815072e0a3c41b8d9c872f032c1cb86bb17ca36720fec26304a238bc6ce85c10a0a34a4334860f1cfd071617a91b72346)) (q (ReplayFast.packedGroup 6 0x19e0fb806685470d3c1ed40b5816a39e4000429f85460f9c000829f00e90f9e150859285370a6c43343df8536182a02bc29b00ad0ac614d82b085c70a6c17140af853602ba05cc29b01710f6e14d855086170a6c18543d185361dba1dac29b0d510d6e14d835a87530a6c34a43a7853611021cbc29b0c5d0e2e14d852285230a6c148428385360a0a13fc29b04fd073614d81cc85870a6c1614383853622f2013c29b004d0dbe14d85ea82d70a6c0b5435d8536178a1a1c29b0bd90c9e14d838286430a6c450431f85361db2184c29b0e790bae14d873a83ab0a6c0ea42e985361cc2173c29b0e590b6e14d872a85ab0a6c33040eb853603aa071c29b01c50b3e14d86f683430a6c0d042b585361d04355872c85332abc2e291c884f31c6c45541a98c561c9c2e685cb112206a211ac32100560e8a115c6750cee028a104c15301fe159452041fd89d24b8a0aac4a3094a0002085c23f20cd037614c91e2818b0bac00382e680f718a486680c4800701ec7288d950006459c68f40039cae01ec72880030d16394a001c0cd0412383c0fe8e5b00062b2c1058e3f00d223fc80c823d006e01ec72885a7021638a406e87c91ca903762e080dd1799042e02983b7019a07f472d82091c1e000c565820b1c7e4064147806911fe08f401b85df109e42040858341048e145c71940dd8536170412890930456037417a86b102aa1cac820400380d207f472d82091c1e08f401b807b1ca2169c2cd878f0f2e1ee43b28e57019a330480e8813000639540028e29046a0fc481688ff059e17041288bcd212608ac32782ef05ea0d0413c8e32846b1e5c3b281fd1cb6395c1048e0f047a4074002859b090e01a403d8e510b4e082452488fe84130ba403dce5707fe07f472d807b1a3e082488b824700b646bc7148d95044f1664193420980f6347c9158e1b046a394c2dc80550412383c15a87dd0e960f6c2588e5723da39542598e59090a0b548918227051e196c8b042d583fa396c11880771c510ad601f81fd20d6396a11ac07b1a3e0ad4309420980f6347c1f883ac80f70b54104807b1c1e07f472d85991b2a206c3f387671cae03342aa8813000a38a41ef8373046a386a104c1fd1cb608241b982da841301ec7078e1b00860c241048e3e8613386c02881fd1cb6365418f92b680f701ec15a826c80f7100c019806903fa396c2cc86390c92193472b801d20d61f8441483091c5201fc70d807b1b290c26118902080ff0a6c8d78251002e037403f42d790f6241c43942d58802395a167c2b51c7e082c0998994857b169c2df84070ba50ad672b81fd1cb60ad4707859b0626008468f83f10056032c6ca823d10be386c15e8e5101960c4c0108d1f07e20ad470781fd1cb6166c42f8e1b0056146a15ec1fd1cb6383c11e859b1a3e155404783f91c510ad618980211a3e0fc406581fd1cb641ec728859910361f9c3b38d95102638a41b98e1b00a24adc11ac209008638fa0fece571b2a07f472884fd1a3e100406681fd046a38fc68f8e510c960af413182470ad20ad215ec64b04120ad68198e1a83fb459c68f8bcf080e394c15a907b1b2a395c325903b1caa07f433485c111fd0ad68b382b481a70a6c0698778856b0fc468f86171ca60fec72b4235979e394415a82351c1d0ad672883f10c6a02dc71480cb24521f9c3b381011b2909c631480611851095e01b859b025108d61b7910e843f09d43634195843e1a1454340d781ae26b4350411f8862095a085c83904e21f52082c0212165036e00381e480e7001c803404b94d601c403989a08087001c087403d80562702003c043094e001a017c02b1449001e021803d02160dbc0258309000e0b3c15e82d7215a04bc017828f01b637dc0ab823f020a1dc43b98fed0ec245cc798836b230e3e62085c36f000e065416b90ad1f51012e167804b05ae0b5460e403d8086001c91582cf05ae00f41e8810b1ad612bc6af410ba4560b5c16a82cf0086001c184803d056a042c08f83d11a9a0d0c11a8d2506ba2d8208fc3d1051e12bc32980db1a8e0d0c3dd8d108217001c01e83d1008648ac16b810b023e12bc2568d74823f35e42558d8a82170ad4003803d07a2010c91582d705aa047c6bc8d171a4a0e246bf823f02ae1664048862d02161d743b38ff1105e469407a845b1b0d047e15a8007007a0f44915804305ae0b542578d25071235bc08f8d10856b0b5c0ca922b1b1a010c003803d07a20ad201ec195245600f400382d705aa42b4785403d800e42b416b922b059e00f416a88c486eb0bbc19e403d8612001c9158043051e0dd401e86bf095e42b46888157047e0e2c2568d471aea0e2408f8d6e807b0dd41f88043000e48ac16b82d51a2e055c11f90ad1af200f46a685990956042c6c58091071235fa1bac2d724560b540258d248613001c9158043057a0b5c18490ad00ea12bc6a84309800e42b41cb8043005e0dd415e82d700ea001c1678f430612055c6e9439780860af416b84af00e90e2627b8ea686eb065415e800706de42b47a7436f894a010a184c6bf0b2e374c11f8129023e3c5c1b58f4a8097012c0038fee8393359c2188d60823f08fc2ee809120ce45343164007823e16a42df85d5023e101c16a82d7059e307408f840705ae0dbc16781950b7e16a49158043057a072443d828f088610f400384c50712) (ReplayFast.packedGroup 6 0xffc891403989fa393411e859900720f1402d8e19032a2ff40e187dd0ade17742ef874b1c8a389c1d6840b1c8601541ec84b3088a141c724419587e20fcc1d98e4280b713f4726805b222e46bc1238e2707fe089a0c8c06900390626152829f051e062471387b314a10626706823d0002167c14f828f0bbe023c3388607104a3fb40f883411f7e2942040c08d000100ce01c8033007e341a027c04f0101061e11680b705ed0616066859b0f9a40b43cb800508ad060e230819482f73edc35f8fb882ef4354884862682d30c3c0b4864d10862b14834862682d30c3c01587df0c9a210c13188ef06e600ac13e864b02ba102c915906917861e040fd8a5682bb0c3c00e41598336085a0abca57138231a20a2ca0909ca2b8a0a1c72f0286212410f869d10b21c2431d41438e5e20d442b83e4825b48ac00e41298b7207d208ccd151a0e08ec687411585760f02089c2cf002a0dba042c9cb010a2722085c5890a39040e0189072814b3e347628de905ee02947c340df850a0ed417540d39dca07947d040c98cba0b1c33e408381060e448f0865d07261bb40bb818f022a0a2c00f80c901be423c14380d30602085a06fc65d039e435c90a85b107550326041865d07260e4414582870032007c37086d501be47d417c83db015e085c12d80c904d103ee129822281bf020c32e83930dda454c04183910cba0e4c376828b0022079c37090b90cba0a2c00f81cf02d208a419486471845020e2d28082819318a40644083a1721974136874101be14e490d867d0596020c13d884308a6308a041c65d04da486c041828d0e8240fc85c84228107004400c80830039037e0bd91e102f9037612a92a68017002c7f940d38dc21b5416740bd84ba0b0a048c3d1067902162758996810304640158b70806b169417480a2802700c410381d88017042c00980850016091432e82cd22c1002e1078091037602040858013010a0d34124823f001616642a780bd01b2037c0d8865b174a06dc84a8fe5006a1aec2d940bd841e02440dd80810216004c042834d049208fc0058599017a090406e812d0f1e00d440280d3233206c2069c54b0a9a422a05ec10b002641740424091817a02440d840bd810206140854091802602040488249021602148ca82450016083c2a5854d01be19541dd88070f32459416c82e10486090411c86cc8123042c1a680848103092c24e800a8027002c040810b002606c4107800b012206ec2cc865b0072169465c86bb0da61b7c37682e7016209240518157047e04a421d824f0be606da048c10b002606c432d8ca702850206255824a80271264005c10b04de16c400583f1041e02041e6810b01221e342188085049606ec0ac85d70c7202f411f823d0492004c12040bd821616c42a5854901a6149424a80bc81a7042c2d888111056125430280bd83621aec65c40918b6210fa040c00b07e202040588091021606ec32580d2812309bc00583f1041e138c01a408184de042c00583f1041e004c0408035836e00d412040818102192c0dd4081821606ec49f91fe808b0b9c2ea40358a9e46947f888250ff21e643b3870d0306061c380859b047a2b2c3ec879d202d004e16e81e48017044c107810b04de02140a2800b049605640098211041e092c0ac80130216153c2a58035008a06445744045841e092c0ac854d01022b7201ac159021616c42a48a0b0fd20114097824c8027042c2d8854f0a9615342a48013079600d457588b515e22bbc20c83e1174d00d6125810b0b622fe465c84950361004e2a7854b0a922b5456c920d15ad002e04280350216153c0098431086e06dc0dd83b90122104c3fc87670f3202f42718b9b048209340e0823d20322b2c8c38c8701f601ac00540bd886206dc20987f90f3210dc0dd810b010a153c2a4815d017a2bac0818157176e406412482dd048102f6218810b0b62062487983dd017a113c935839f0cb60eaa0c4c0850a9a15242a3415d8a961534293815d01022bb407f8a8882bb153c2a58ae901fe2a0a009c10b0b6202147f082110022004c24881b10cb6047c60f8cbf0512057423f8cb882bb153c2a48c30828b042c2d880850a9e15240a2815d1fc208440088013008a093409784910362196c08f8c1f197e13841448a8482bb042c2d8854f0a9615342a48cef086214bc29a83cb12f2315c6309063084211f41444145810a050e250824a8227083c085811304de101c3c64113828609bc08590d322ce093408987ed0fd620443fb842d082606ec0db84310496057412482df0312054c0a2848b03610626085854b0a92149424586bb0cfe06c20aec54b0a92057436185248227153c2a683d68217083c0c48427031206b40dd8403091e06c42a7811f036e17748d28ff1104a1004120810b0492044c25380848227039c08944018a9e46943fc87990ece123c0d88037047a352c80c9187010a0a3c0a98144835b0624200841504de16741f8820f212a06dc0d684350952092a0d6c59d07e242540db85e7092e06c497286190b961d040d6864503a910b62198413036d10560c48415086e109e24f824a882b062425391d50109100620081890807128c1374401831216b42008ba3049510068d984ad01090fee7a28ccb016245b42d291610cce0ac21fbc6ff00050f9e38e8bb31fe906e60dc80210e4507de014847b0a11)))) (q (q (q (ReplayFast.packedGroup 6 0xac1f8805f003618243ef401b8e8200d41f88a490b4e19247a2802b0036110c21e85910f5e008c190802707d610bc80483f4804f09a403d82870279008e01a83f11492169c21e87af17f216a407e80ac8037006c0d081a3004e1be43a086f3006a0fc47a286490036008c423806307e23d1452488470b5203f40f4802b07d60f9c80489c316fe2bfc5b2807102ba1ce43754027806a0fc47a287411492169c324801b0046211c2d4802b004e0b3c19086ab00c6144c13a836f20120db4611406387e229242d385a9005601ec03e89c316ea2dfc57f8b6524f201c4059832d0af9009e01a83f10e8200ac131871b004e0f443ef402787e229242d390a11fa60fd2011c7410d5a1ca4146890706e60d9418081f10375006e3a0803507e229242d386490b52062c00d890706aa020c80080628037062c3a0803507e229242d386490b52332c7a280230b8200ac46d808307d61e1c031807d028a47f45b089c316ea2bfc0d3802707522de40e2927900e2404c87186a50ed22ddc404801a810709a403d86fb027a442c34980fa80c70fc41f5807d16fe139c5bd4023806a170435d83f11e8a292485e90df00be020c423806302b6169c2d4859502a600ac31c83f1011605a4019836d1382025c8d1802302ce077412d8d3282cf1e4c41486051e15056e0b3816e812f0db444388811a1a095c697406382d2018a01ac3f1006a011601587de806b0fc40cc918900560fc4045864b07e2066401a83f50b7e44e447e84d1023100d601a81990c921d041f8809706421b6c02285a702b614c40c8805905a22c5c19c869303c906463a083f10db601142d384730a5219243a083f10db601142d383210a1e13dc26483f1005616f489c83671e8a0c3c3258693096a0ce41fa81fb051a40240aa8477045218c20adc6490e820fc40cc8035012e1b6c02285a70642332c7f5815b0d260cf20adc02b07e211cc24480190dca079204bd1891fd6118a01ac19907e21924015839f1e8a332c32587410412169401a8045056a16fc36a809703220cfc16c817d079a016c0ad85610469066632481990e820fc42d380450d561c6c3458f3f00220c7c25e84c8833300ac1f8808b0c9610f40158649088614b414d841d07e20a147a283f50b7e33cc0cc82d70452238c18a429b87e23d142178017201246d41fa428d871e241a143c69322150a1637683fa84f7272c26589c6838f07040e38ea8842f05f4233420f8c9602dc13641b9837200ac24141818c9a083a011c0231382060200fc2eb23ea007c7e3821684f310942a14275a146175a040c65f010109ce50383311401087e10f8f68805f09b4017811c84df1694171893a84d32abc03d425da14e007202bc0410656015c58b414d826208f439b40eb834203ac0a6425b9a3212bc69d40b7816e095619f8116849f08cc3da887c822f008400e40b7849e045c05b8272849f00ac1f4424d947213945cb424b9e7a0dcc15c839504da0d6432683d1066d092687b880b09e900be272802e848b25c426041cf857e039405581ce8487007c37a42138f7e084c118823d1b9501567dd8fb11dca015470142418c561ec211cc0430039065e388827881f70d740cb40838722020a04ac09501f5040e01f8102825b010c096400d803200320d2c60d0349073e0e7835a846f1bbc21442098b4a0ac205cc0b9165107961f8877e83071d340c1831c83770a1418081ba837311d4595411d8c362d2459c811d04da44940dc81e4823b047459c4067824e019a08ec20921220472104c61b169104765528745023a04ec5a385270ac104765528a27164e04745fc8b4e83cb07945a78aa504120794117c021033908265138b4d164e1ccc4de90f7167208bc1048b46845f149c90684491675082609d811c83cb2d345a78b27154a0e045a4852120e226f4894904d0c4e117c0f58b3a836707944e78b0e823b43dc1c0915b0239050e0d98144814f050c0538a308287082453f866d14f9029e53e820914fe029c53d85fd14ba25d41bf814284130b1480a80a714f632944d041e7816e18d20d9c08d0411020e3f7802b0106241a053c2c50056268452e8a7d12ea1ce40538a7714621d1485190690a1e079c0a240a7805626840d98a7d23221f4441187d3109228c448e814506fa428c23f850f14fe029c3368274845b012414d411982320abc11e82391ad1089e11b854104764392111c59f0b363eea10fc4a5007107ce78481f31f29084e702822f1e7108462e5890e841f192401a40c1818200fc01b8df0818312ec76740338066466c699802d1b51026e060802901363fd2104c2090005037e14780df180508068a8809b813606820fdc55318520e8a049c4ef01250206924808083eb106c23541f18032218a031c5c100c607c41008303005618240c6812d0c961f7c00e91af05b605b4205856708f201ec323830d184507c630480f882db459c00e416782ce05b40d041e782761daa025ca6b0096084c50e41e5933226ca0e1c02b057906ee167835305d506de14e91f7055506c61188386830b08f40c241ad90da2a7207bc0f716322be20cac6bd1f1506468ab844e8313001c7ec4027804e080202dc43d028901562cd823d027d00e672381911a3a00e48b38e408073015401c86390b1900e601c8d9280ab064468e4039803a48ac27e8e4d078a383411e80390312) (ReplayFast.packedGroup 6 0xafc0e38659080e146c015887b067a0bf45e1807506321934467826306e6091c634817702da036c7ef8407067a2f0c10782f7009233f402b810d013e09ec06c8f8d1bd221fc793806b01a101d607390990cc60b6a018c33f02d9004e004800b02da00d48b380db041e410c164803100261afc03a80b10092472c79f8111053a101c121873480eb1ddc2f8808c806305b48b380db059200c419e80b1009233f48848bf9060e043404f853701c20d82018c16d041e036c17b8b92804f36144868d628013002c83d800b22ce098c12380091ab2094410780390d82009c0188c6904161852013ce13094e009a004c0091c2600e42538ee48013002c13182470072002403a8087011e129c789401f85aa0aec1a7801f0545023e34582071b0e35ec3ed878f0f360dd40944075841e410c11e846e8013169c85b803910de1a2c107825104b2193401c81c10012091c03a8d231c5a39b473a8d99076e014c41b80d101b2037a03ac33f041e0aec2538074804f00e40134075838200247dd8d871e6e3eb470180751806023c1db805307a64062043cd2300e3384c1038e1e80af10c42b08626806308947b840279dca361c1058f728027161c069400b8026009c00580591ed1002e0058f2d025a3b3c10283731e11009e08e80391f42009c34d8f68804f0164009c0131f3e04b476780391f42167c6b8803100e216042db85bf0b823e545ea8f090a16015c01382471ed211448dc823b0f363dec3c78feb102e398a038c12d1d9e35c401880131f3e00e47d080710c721924326808701263c2400e805104c6091c0558f7b1fd6398c40b878f0f360dd40f740ab8b3e08ec35f84510ade04d2049c00b06e63cb2043cd7100163cb40968ecf0416142c03f8f6880e3002c796812d0ba215e42c7850b1ae2002c79685d10af2163c784812d1d9e004c7cf80391f42167c2eb811d07e201c4272821880e304b4767823d1be1015e0098f9f00163cb40968ecf175e10f46f8823d15fd009e7848d71025a3b3c043879310521e3c3cd8f9f00163cb47ca80272372091c5d7927b1f2e0bdc7bd85dd20cd004e00581e71e59002e005820f1f3d002e0098f7b001604b47678df1018242247f6878f204e01c2009c0131ae2024c005812d1d9e37c48448fed0f1e40641478056802737c40968ecf0062002c118859b21123fb43c7801303b24064784820b051e00e47b48f3d06f5024e731800b0bbe04b4767823100723e843ed878f1fda200410a400b9be2002c038c0391f41002e1a0812d1d9e08c42cd80fb1cc601c47a680e500160afc055828b178a199417a8f0900b235c428580510292091c16d82670b9e032c1f8902c801701c47a680fb1cc604b476780370bbe08c42cd8ce11ed20ab40ee88370f1e1e543c98ff1104220a44298f9d196a3dec1a286bf0c021884005865101263e6a005c6970d32002a038c12d1d9e0a843fd8f7b01f6398c01b82310b3607743c9882910a63e740b9812b0f2e1d941a3807102be069c0804071806e08c42cd82a103ba1e4c41488370ca6177c3c1883100e2180c3108fe280e3166c0ee8795104201c43208672825704b47678231017d024e5f380f101263e5a07dc12d1d9e0adc400883681a3023c4e8922280e703ec039907b000e077c6b8900f01a103ee10780591a6a08f46c240f982aa0ec4708404180820c1c19540c982aa28fa036c06d15ed02d618480b4815f17cc2c540978d0e26aa041c4cd09ca27da03dc017001e0caa01cc097006a1694015864b0c9a19241cf82e901f20844041801d081600e410181f5087a17cc20f812d0d5e11e413182e5174a01ec3238633097e066c2e3407b908623bc13e8325178605c452b4039810603ec326864905d200ac1cf85a501f200d400e840b08d61abc108864b025a032401c8143068604f201cc317005611e401c8c230d06114c0578646807319ac611845300720b7c02b4039814e00ac10f80390dc6249c095807b17dd050e2b383c3031632e45898c1e819304b407c8035003a102c32585a5178604f44ba893504d6114c2b380c906e60634182413d825a00d4325813c81f703e401a801d00560e7c326864905d20844325835d0be604b407d90a10d2604f64ba8647126903ee096802b073e193432482e901f208442f9835d006a007420586af0c96169407d88eb1086191c61190a3174a0f0a07dc69302b20c1406480fd126903e601580350fbd02ce1d08b22812f00d407c408b875a0072041c03502d901ee15387bd232101c62cd871880c702c40384035806a169403d85c1216e0cf417e80630c56480405885a501060d8c65c814f05b5020e5fc874504fd018e031833d058200d490080b10bc2189c5fc807080f7018c160803500f645d45fc83c10c4d01f62c4841b051101ee90080b100e2018c01a9201016208ac5fc85bf03f1018e01a91610cf6196c5fc8363067500d69008035014e051427280ff17e6018c0a1837902fd018e5f9814505b2000c1be8b7e806b0cfc169803507f600d42d28a4905b20b4c0bc85f4806b0b4c16c817d00c6169413785cb006a112c19e826b04ee1022031c2d905a6018a038c5a50b0645d40c085d080c71edc2c19175208200d616980b10301009e69f8d711d9e3c247a6803105e20a4c2ec81f28047448c65e823b0591006e1f880350b82192c86f80350b82)) (q (ReplayFast.packedGroup 6 0xd40e8818722460264446829c80a7098c477805d145a014c056802b049a18cc51b82950aba024202ec05d04c601cc2728b6680e700ac12687ab0c3e13945c385d700420a54092863280bb23bc015824d023a3bfc57d8a13037a06bc1d084ed09b2187c8008afd160627e458040538042049201dc02b03d9007e00f802b049a00bc4a080b70012014c110833f0086089c169803a80a7098c05d802b04a2014c7b8805d23f607840f18087112e003c11f89710ba208a440c8f6080bb00846ac405384c60944012802b00b20cf4021897111324b2c45782f6803f00ac1268579005e250400485a3010e16a452b82f700ba163c01c8feb00e6007c10380528077089c3d2803b1fd60222016c02d041e3b2a016d1671a6202cc01c80ab22ce34c42d380c1236600b426f8003025e070c4cf40c19d9a127c76440b3880a3b12055c3f1080e02ac764802d9d8a459c6988da709be00b408f8ec70072123c766402d805a3b04761884b071a1b2464386391d0a0fe432140ab893e00e476640939ad635a46a78d0f1ac20a844cd407180e201a45c94091970e13ac519407181aa01c42e580690c9610342e6840b245605a413187810c9a192432381cd087a0b12038c0690c4d01be11a801a80d30354038897500e201a4037802b2122429c32580392456099447781550c6101c60378745005600e4834825d0aad01be20680d480d3102c2b3818f2079015601b802d1a69014e7728041895e384a01ecee31f76410c2ed402780a6009c585401b8036098a00fc7471d11006e096801b003e0f14004840702da0cf45e180e880471394053401f803e192c3a0801b0b9600ac1cf80390b9a1bc443d800b02aa3fac0b9825c803f006c00f864d001600e41f8864b005641a40aa80410046097200fc00b0072006c1f8864b003e0074011c03d04a2002c0aa833f05a20a3c2518fbb00463b9201ec0870946192c31c8fbb1b0e10e479b401f8c96021c034801f00e6024402e401f80360fc401c864b20b20304005840b078e1f8441487dd1fda433432685cd0b9618ac1238639010e007c7dd922301ea3cdc7d881cd0c65007e00d83f10072192c82c80c10016102c1e387e110521f743a58fed219a091c043803d04a2007c005864b0c723b8c76a8e8901ea12cc76d85071dbd00f6325803d1dc6488c74c403d80160fc400fc66f2245006e022864b00b2006c00483c50072091c043833f051e00f405582f700e61eb41288feb095e01c200dc02b010e007c00d831121222caa00dc64b003e006c03781ad00560164123833f051e02ac0498055067d02ae325802b02ad01561b9811500a901be848819e803f047401c862b0c9600ac043864d0156295c17b807306e6094c7f5801f180601bc27384cf022a2c3a037c9bb165a01bc51140ab95fa139c582405d80ba3dc2052c573042e2bec8938b04807b0a3c0968ccb007200f4060800b0c9618e46c28d351b0e23ec25785dd092e12a46918d7d1b02322c6c1409385ee27046b14091805623bc0b4827d014209cc13082f2810f021c25180911b3200e42538e02812300e47018df1012201247ee4091802637a40488ddf05521a6c0138009041e38042cb8dad05ee131c34f87930ae220a464c40919be20024009820f1c02165c6f480911b5a0bdc15981d70f2620a42478dfd093e37fc08f880d1bf5024682f8df0811f376c2238ddc811b26bc4eb89e30492277a036c009005e1354059406580b20234865806500da424c43182590032023c389871b0121023e2e0847302a2023c17d909880db118c17e8bc306960b6c19a406581f24bfc081820f0ab611cc23180650b922abc8278fd3036a490c06491af03fe017c049802b0c9a0b6c0ea80a50156307411d806c815705ac12540a588c600ac31c81cb01f2083c2ad92f3064205ac1cc86b5042206c44e08155047a3712049c5c924863f4c557847308c6017c04989f5067e4bcc281855f034213ec0e240938b92017c0ff924300ca06d47e9847308c60b3c27c833f25e60c840b5821d0a7d023e239846303aa0b3c27c821a811b07a407c8207011a155c02c92690985023607c8557040e01649804089895e0222043c0391c0501d658285fd169501ae8bf80c48003128424f800080c71ae418583570189015e001812f0231015608e84ed2549014e00580090026083c0248cfd17f205b40c482f71dfd009e01380130012002c8b3820f00a6015435d867b05b2007202ac057032a3e3a029c6bb1f1a015c02a82cd00a645a426280f680a7014c7db40559f6e0a5c029c48b1f69009e0358013001600248eb802700a601d42038f850d7e3eb2029c4071f55009e8eb86bb0092009c2d3840d07aa36147d7805300c63eea029ce01005a014c7c6805500863dc409983fd05521a6c3ab87550f8a1d84199838106fe461a02ace011f1a3b8c17b859f0566021a013d1d700aa01d48b3802680eb1aec03140558d7601242d383d500ea01547c386bf00c63ec203ac6bb1bd21afc0318e0280ab1ddc02485a707aa014c8eb907b0d76018c0db82f700aa1afc2cb8ec5014a1b148848ce880ab3b9402a859b00ea1b12043c6c5027e01d606c900a80d71964005405788ba05ea018c5a70ba9004e018800a8013002c004801300633fac0b640138012002c00985c1016205b401a85a722ce036c1078031051e) (ReplayFast.packedGroup 6 0x4dc002804a8013014c01a80131ffa24e48478ea7000a16fc0188ccb001218f419f40099d4e1adc7fe8005013a01340048019069202640148389200a0a04079401987da00642e14053803a004e00d864b075a00147fe80390026016432380690d3601ca00fc06b064a118400f400189b60004313404f8026084c254863080930eb411c40418186019a019c00504e10086325887a801f083c279400d80c20fd2000c5cd0b96001400d816d003a01a4205864d0c922f0c05280ab017200740388069025a006c3258001046605140298c310042191c0508ffd011d0006038807b00d2006c325830d087a250c0d284110c8e01f405f80010106003451b8b8f16ba2e0c09d868f09e900362308090800b00cc19f833d001a010c2e685cb001e18a400290a308961d142b3818f23d601043468327009e0e62020c64b0156021413c400d8b9a172c314800d0e82010402b82cf04c606d437d80c7015d00ce01990a3000b17343148627089a27e40ea80ab000a0b12019c16d0c52173400e840b185200e43268055001e00cc25b80a5174100ce1c18472801f19343258629001a02a4314917f0b9a172c0068105003a073c007868b009240f46148077010e063c07e80b70ace18ca007c6290b9a172c0068105003a073c01c887b22fe0fc420783dd074e01e40078263067a0cfc37d828f021200cc1b580a3036a12e2019c2ef0c5200e400d8639177601742ac804f0066423c07e40798c520034082801d0b9a172c13186fb00f2064c07092430646090203cc629001a041400e833f051e0cf41778263018e1bec01c840f07ba0e9c2e685cb039e45fc00d863907e2026c0c5832301fa01e4083803d0ab200ca03cc0791269026e071809a81533fac082801c810b173405580a908361a2c21e403380661e8c04280bd019a21d423887fd10061ffc3dc8799104e255c0ee8ed1195a3b4a05ec7a3017a448c0ee8dd30d9e37ca05ecdb51b52125c6d7408580661e8c69b912303ba465c47c4051887a0d74100805109fe02f2000c001010903060008416811b0004046407d80021b72002c00500f902ee00081b2817300040c140b7800a090a059c00501d502c6000825c815b00040fd40ab800a0842054c00503e9026e002809a814b001408540a3800a044a04cc00503ed025e00281a8812700140cb40898002035a043c0050749020e00081aa80f300141974075800a0a42039c0010dc501b600089248097000402540178002005a035c00104f9017e00281d280bb00143484057800a22da02ac0010d5d014e000892680a3001440f404f800a233a023c001077900560028014808300140a7403f800209b201ec001037d00a60028028807700044eb40378002278a017c00113bd00ae00089da804b00044ee4021800227aa005c001135d00261b880058ef6098a000c0210f9e08bc002800b04c6009401b8009000200ac017831308be2cf414a84d2806f002c002822f0925002600481170056002c01785fd0002009422f800510da08bc5af830f006e1ba459040378626098c11782950c4d0096002811700160024436822f16be00ac017830f00ea2c8c5a585110e0a124c1d74009801608bc004400b822e010c01280370b4e045c01092cb00560cfc19e82450576002a01bc117006a001401b803b23d20ddc31b4037806e045a01dc11705a2002a01bc035004f0c3c0324005804e09540028116804f009c1178117072a00dc1b981150c4d00de08b8263004e0e5416982d1017622c4015825f067a0bf4190851b08c5009e0109105062a045a002c0070009007e0b287f4802f020c04b4003802e000c698803900d6043a00bc0031a62011c01c88c5000641ec6984003802e000c2518d5e8007000c1078d68800700e46b5801f1ac6169c86a80391ad6000c15b8026803f343c11e8d630b3600dc01d80030fb6330400f81c88077358c0ae8d55007a0afc01d403d8cd617dc0498431093e359a01dc66b052e1b9a013c0031a1e266c6b0801f1ace047c01c83f6803f12b400bc0391ad5004e098814d0c39002e08b8005800a0cf2004c02b049a00045838b05015211940f58afc800b008439181bd2596001442d910506c2083c05c80010056175c4b8800901fa037484782290272005c005843d168a093c2078057057e0fba005c9710162169c05188d10c4d00260108723037a2e4a002c021000a083c55790e901fa04945c94005800a00ac85b40058b4600840ce80050af20004015858f04c603f4866804e800b15dc0108001016e00141e4805f06e6225c07e8233219a0c6c0068298800b00842074001822e010c0008117006a3b94002800900a6061c7f58040800b00843918117006a098c107800100263b8c7728597037a002c1288e890076000401080131a6a0144123802b010e0154065800500f21d443cd91b9057a3b52005ca571dfd0016043820f0002004c77180211a6a032c00592b724960014744846904a2295a009c043022d00060e8803d078a002400f8001030e009c10b4001803e045c01e822f078a002401a820f03a2004c00080a4803f143c0158087004200f41e28009022e070c187801f04c6049486687231dfe068c11e848d09e201b201ec00b007e045c010820f006a088c0e880cb00760f1c3f387670f32021c080805d04aa0a3c16890191e6a0dcc01e405d822e))) (q (q (ReplayFast.packedGroup 5 0x6600585cb0b9a001c002864b1786049c5f58693080e0142004c0cd00110056009803d001600d402c833d0b961734002819b05fe048c09382db0a2a0054116853f0169004e009816d0026002c2038007212207e2009c0190016001c3258013081e10f4221852f067a1934011c00b000a474c324800b0b961734002826306a21a4c09383df00e9006602c801380e20072005c00b09b50046349830b17d5003e10381da801b192c1f1400b80160eb43a28007001e00e484890a3200200340c78033207a10c40098b508017002c1d68745000e003c6658f4500724834314801b17f2192c31c8283215603c418f80110242400403a8f3f031e16a42ad92ff207a3f0406480f9019a12d405d81b102aa0b3c0318dc480170eb43a28007001e332c01c920d0c52006c8488bf90c96002c855831f00223cfc21e8411011a101497f400b80160eb4006400b80d60eb4003800f199600e4906909117f200cc240800b214610c40f28013860e11ca005c03b001600dc01781410049003e2648013001e1a2c1e1400f800e1324851852701e2003a009c00721460eb4325843d001a2f9c007c74f067a022a006d0050b75002602387d30fae1e843c2820d02c6058489e812f14a9001e0048007067a1a2c5e18500800f004c004800d001e0cfc1478043089601641f8801b006a0c3c003864b00b6029c032855b01f24bfc07f8cbd030a365a009c00f001200342b3818f031a0cf4851864d00b2172c2e680050c92001c3bb81cf081e0e5c1c580ed07dd0036007864d0c92002418780070c960eb400983cf20d24004044805b067e0cf44a9818f014e012c15f91eb0e9e0032009c3ad001200d48c4804b25fd00361ce800d0056305c6068c0f2322046c067400f80120cfc004801305a200d4007802103f9003e009800900b20afc168801b0c92001c19e800f015a144c5f58060801f004c00c87770c9a19240048035000e17342e5840f001e14ec1c58015234d00660098777000e008c03791eb003602b400c80130012077c3268649006a192c1af81d5096a42ac16d90f50d661a0402780c080470064009864d0c92002401a800706be075405590ab0d660b6c88684b519d6103a00cc0130c9a19240048035074e0d7a009c0090086189c00480190026101c93a4019a312004e00d8009006a004c01381b88027006c0048035061e0014032806c8013011400e800500d2006c0118072800f03bc00483850012004c4788007085615e41b44013800a0124004c009067a014a004c0130c96002402980fd04c6193401a8237003201bc2e685cb002a0b6c349826a8033192c48e8175028d004e32580090026) (ReplayFast.packedGroup 3 0x1fc04b8119067a004404f80e9001e00b2001c00700022fe409680390026020400180b105d9000e00580070002428c29387450c960cf402c8003087a008c207400380b2004c003800117f2002c2b3818b0e8a098c04b809f00060cf485188ef017e143c293812d0112006c203802d1786052c0748017040e0022000cb93000e002c002803900320084000801504c6193402c833f067a004c01e812d0b961734325800d01fa216c02f83bf0c4e02544528041079602ca00cc0070016006c002801f025a192c5c9801922ce016421e844300021c2c32340198c9a004c00e833f05760cf401e80190c4d0096131837300bd)) (q (ReplayFast.packedGroup 1 0x24c1cd856703161d1419e88c90016172c2e680248007002c00085670316001c851852717f21d140968013000a192c00180fd04ca1924131916702da) (ReplayFast.packedGroup 0 0x1f8001000601a400e40038016172c2e68013000e00045fc80030732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25514 : (runProg 6 (evenMask 217) (s25514,get4 s25514 0) p25514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h42 h44 h70 h76 h84 h86 h88 h96 h104 h106 h116 h124
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z4904 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,(R Z5743 u96 96),Z1831,Z1831⟩,⟨Z2775,(R (R Z7020 u70 70) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z180,(R Z4070 u76 76),Z180,Z180⟩,⟨Z1267,(R Z5030 u76 76),Z1267,Z1267⟩,⟨(R Z2130 u106 106),Z6007,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),Z7173,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u42 Z475 42),Z4346,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1382,(R (R Z5200 u84 84) u86 86),Z1382,Z1382⟩,⟨Z2338,Z6710,Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z7342,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4710,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1516,(R (R Z5389 u38 38) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2530 113),(R Z6863 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3452,Z7696,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1069,(R (R Z4931 u76 76) u84 84),Z1069,Z1069⟩,⟨Z1906,(R Z5777 u124 124),Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z7066,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,(R (R Z4116 u76 76) u124 124),Z261,Z261⟩,⟨Z1297,(R Z5063 u84 84),Z1297,Z1297⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6162,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3127 63),Z7201,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4426 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1406,(R (R Z5260 u84 84) u96 96),Z1406,Z1406⟩,⟨Z2364,Z6738,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z7432,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4742 u38 38) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5499,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6902 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,(R Z7753 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u24 24),(R (R Z4970 u38 38) u76 76),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z1975 u70 70),(R Z5807 u38 38),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7108,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4210 u84 84) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1318,(R Z5136 u124 124),Z1318,Z1318⟩,⟨(R Z2238 u108 108),Z6258,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3196,Z7239,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R Z4530 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5301 u84 84) u124 124),Z1447,Z1447⟩,⟨Z2398,Z6777,Z2398,Z2398⟩,⟨(R u127 Z3292 127),Z7577,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4789 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5582 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6934 u70 70),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R (R Z5006 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2039,Z5853,Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z7129,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4278 u38 38) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1334,(R Z5162 u38 38),Z1334,Z1334⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z6541 u104 104),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3216,(R Z7274 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z695,(R (R Z4614 u38 38) u124 124),Z695,Z695⟩,⟨Z1496,(R (R Z5354 u38 38) u86 86),Z1496,Z1496⟩,⟨(R (R Z2501 u104 104) u108 108),Z6831,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3375,(R Z7636 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4864,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1799,Z5694,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z6978 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R (R Z4912 u38 38) u76 76),Z978,Z978⟩,⟨Z1848,(R (R Z5750 u96 96) u124 124),Z1848,Z1848⟩,⟨(R Z2779 u38 38),Z7038,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4080 u76 76) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1285,(R Z5042 u76 76),Z1285,Z1285⟩,⟨Z2135,(R Z6038 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7181 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z502,Z4358,Z502,Z502⟩,⟨Z1390,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1390,Z1390⟩,⟨Z2344,(R Z6715 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7355 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4718,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R Z5396 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6873,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,Z7706,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R (R Z4936 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1919,Z5783,Z1919,Z1919⟩,⟨(R u127 Z2840 127),Z7071,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z271 u38 38),Z4142,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1301,(R Z5074 u86 86),Z1301,Z1301⟩,⟨(R u42 Z2153 42),Z6174,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3152 127),(R Z7220 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4464 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,(R (R Z5267 u84 84) u96 96),Z1410,Z1410⟩,⟨Z2377,Z6747,Z2377,Z2377⟩,⟨(R u127 Z3263 127),Z7442,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5533 u38 38) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6907 u70 70),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3522,Z7768,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z4980 u76 76) u96 96),Z1141,Z1141⟩,⟨Z2001,(R (R Z5812 u38 38) u124 124),Z2001,Z2001⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7112,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z349,(R Z4234 u84 84),Z349,Z349⟩,⟨Z1322,(R Z5140 u96 96),Z1322,Z1322⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6278,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3200,Z7244,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4540 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1465,(R (R Z5308 u84 84) u124 124),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6786 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,Z7587,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4795 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1750,(R Z5600 u96 96),Z1750,Z1750⟩,⟨(R u113 Z2636 113),(R (R Z6939 u70 70) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3591⟩⟩,⟨⟨⟨Z141,(R Z3986 u86 86),Z141,Z141⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5011 u76 76) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2049,(R Z5858 u124 124),Z2049,Z2049⟩,⟨Z2961,Z7135,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z446 65),(R Z4298 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,Z5167,Z1338,Z1338⟩,⟨(R u44 Z2260 44),Z6563,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3220,Z7288,Z3220,Z3220⟩⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨Z1502,(R (R Z5372 u86 86) u96 96),Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z6837,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R Z7645 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z917,(R Z4871 u38 38),Z917,Z917⟩,⟨Z1812,(R (R Z5715 u96 96) u124 124),Z1812,Z1812⟩,⟨(R u113 Z2733 113),(R (R Z6985 u70 70) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z4920 u76 76),Z1023,Z1023⟩,⟨Z1871,(R Z5756 u38 38),Z1871,Z1871⟩,⟨Z2796,Z7043,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z201 1),(R Z4092 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1289,(R Z5047 u76 76),Z1289,Z1289⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6079 u70 70),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3062 127),Z7191,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4370,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1396,(R (R Z5233 u84 84) u124 124),Z1396,Z1396⟩,⟨(R u42 Z2349 42),(R Z6721 u70 70),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3248 127),(R Z7381 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4732 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1536,(R Z5412 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z6886 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z7722,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R (R (R Z4943 u38 38) u76 76) u86 86),Z1083,Z1083⟩,⟨Z1955,(R Z5792 u38 38),Z1955,Z1955⟩,⟨(R u127 Z2849 127),Z7095,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4158,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,(R (R Z5086 u86 86) u124 124),Z1305,Z1305⟩,⟨Z2189,Z6226,Z2189,Z2189⟩,⟨(R u127 Z3163 127),Z7228,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4494,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1414,(R (R Z5277 u38 38) u84 84),Z1414,Z1414⟩,⟨Z2384,Z6753,Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z7452,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4768 u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1630 u24 24),(R Z5555 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6913 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3531,(R Z7802 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),(R (R Z4989 u76 76) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2025 u104 104),Z5824,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2920 49),Z7118,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4254 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1326,(R Z5147 u96 96),Z1326,Z1326⟩,⟨(R u44 Z2248 44),(R Z6323 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3208,Z7255,Z3208,Z3208⟩⟩,⟨⟨Z669,(R Z4552 u96 96),Z669,Z669⟩,⟨Z1479,(R Z5327 u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6808,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,Z7596,Z3351,Z3351⟩⟩,⟨⟨Z864,(R Z4824 u124 124),Z864,Z864⟩,⟨Z1761,(R Z5630 u124 124),Z1761,Z1761⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6959 u70 70),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,Z3615⟩⟩,⟨⟨⟨Z160,(R Z4008 u96 96),Z160,Z160⟩,⟨Z1241,(R (R Z5019 u76 76) u124 124),Z1241,Z1241⟩,⟨(R Z2056 u38 38),(R Z5864 u124 124),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u42 Z2984 42),Z7151,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4308 u86 86) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨Z2317,(R Z6603 u104 104),Z2317,Z2317⟩,⟨Z3224,Z7305,Z3224,Z3224⟩⟩,⟨⟨Z713,Z4678,Z713,Z713⟩,⟨Z1508,(R Z5379 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R Z6841 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R Z7671 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z940,(R Z4875 u38 38),Z940,Z940⟩,⟨Z1818,(R (R Z5722 u38 38) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2744 113),(R (R Z6994 u70 70) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1048,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1048,Z1048⟩,⟨Z1899,Z5764,Z1899,Z1899⟩,⟨(R Z2804 u86 86),Z7056,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4108 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1293,(R Z5053 u76 76),Z1293,Z1293⟩,⟨(R u42 Z2145 42),Z6131,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3084,(R Z7195 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z518 15),Z4410,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1402,(R (R Z5247 u84 84) u96 96),Z1402,Z1402⟩,⟨(R u42 Z2355 42),Z6731,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3252 127),Z7422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4737 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5417 u86 86) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2547 49),(R (R Z6894 u70 70) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z7747,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R (R Z4949 u76 76) u86 86),Z1093,Z1093⟩,⟨(R Z1971 u104 104),(R Z5802 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2859,Z7103,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),(R Z4184 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1314,(R Z5113 u124 124),Z1314,Z1314⟩,⟨Z2231,Z6242,Z2231,Z2231⟩,⟨Z3175,Z7232,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4518 u38 38) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z5283 u38 38) u84 84) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2394,Z6762,Z2394,Z2394⟩,⟨(R u63 Z3271 63),Z7484,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4775 u38 38) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5564 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6920 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7829 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R Z5001 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2035,(R Z5830 u124 124),Z2035,Z2035⟩,⟨(R u113 Z2943 113),Z7122,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z406,(R (R Z4270 u86 86) u96 96),Z406,Z406⟩,⟨Z1330,Z5153,Z1330,Z1330⟩,⟨(R u44 Z2252 44),(R Z6467 u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3212,Z7263,Z3212,Z3212⟩⟩,⟨⟨Z689,(R Z4590 u38 38),Z689,Z689⟩,⟨Z1483,(R Z5339 u86 86),Z1483,Z1483⟩,⟨Z2454,(R Z6822 u104 104),Z2454,Z2454⟩,⟨Z3357,Z7622,Z3357,Z3357⟩⟩,⟨⟨Z887,(R (R Z4857 u96 96) u124 124),Z887,Z887⟩,⟨Z1788,(R (R Z5654 u38 38) u96 96),Z1788,Z1788⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R Z6972 u70 70),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,Z3619⟩⟩,⟨⟨⟨Z164,(R Z4052 u76 76),Z164,Z164⟩,⟨Z1261,(R (R Z5025 u38 38) u76 76),Z1261,Z1261⟩,⟨Z2121,(R Z5871 u124 124),Z2121,Z2121⟩,⟨(R (R Z3012 u106 106) u124 124),Z7159,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4326 u96 96),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1371,(R (R Z5196 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2327,(R Z6647 u104 104),Z2327,Z2327⟩,⟨Z3228,(R Z7336 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z720,Z4694,Z720,Z720⟩,⟨Z1512,(R (R Z5385 u38 38) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2526 113),Z6847,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z7687,Z3432,Z3432⟩⟩,⟨⟨Z961,(R Z4896 u124 124),Z961,Z961⟩,⟨(R u44 Z1823 44),(R Z5727 u96 96),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2757,(R Z7007 u70 70),Z2757,Z2757⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z4905 u76 76) u86 86),Z969,Z969⟩,⟨(R u44 Z1833 44),(R Z5744 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2776 u38 38),(R (R Z7021 u70 70) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4072 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1268,(R Z5031 u76 76),Z1268,Z1268⟩,⟨(R Z2131 u106 106),Z6027,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3018,Z7176,Z3018,Z3018⟩⟩,⟨⟨(R u42 Z478 42),Z4350,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1387,(R (R Z5202 u84 84) u86 86),Z1387,Z1387⟩,⟨Z2341,Z6711,Z2341,Z2341⟩,⟨(R u63 Z3237 63),Z7345,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4712,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1517,(R Z5393 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2531 113),(R Z6865 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3455,Z7697,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R (R Z4933 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1907,Z5779,Z1907,Z1907⟩,⟨(R u63 Z2826 63),Z7067,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z268,(R Z4122 u84 84),Z268,Z268⟩,⟨Z1298,(R Z5069 u84 84),Z1298,Z1298⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6166,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3128 63),Z7215,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4438,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1407,(R (R Z5264 u84 84) u96 96),Z1407,Z1407⟩,⟨(R u42 Z2367 42),(R Z6741 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),Z7433,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,(R Z4743 u76 76),Z758,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5509,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6904 u70 70),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3517,Z7755,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1100 u24 24),(R Z4975 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5808 u38 38),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7109,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4212 u84 84) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1319,Z5137,Z1319,Z1319⟩,⟨(R Z2240 u108 108),Z6262,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3197,Z7240,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),(R Z4534 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,(R Z5302 u84 84),Z1452,Z1452⟩,⟨(R Z2399 u106 106),Z6781,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3293 127),Z7578,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4790 u38 38) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5584 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6935 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5008 u76 76) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2040,(R Z5855 u124 124),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z7130 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4282 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1335,(R (R Z5163 u38 38) u124 124),Z1335,Z1335⟩,⟨(R u44 (R u42 Z2257 42) 44),(R Z6543 u104 104),(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3217,(R Z7276 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z696,(R (R Z4616 u38 38) u124 124),Z696,Z696⟩,⟨Z1497,(R (R Z5363 u86 86) u96 96),Z1497,Z1497⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6832 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3376,Z7637,Z3376,Z3376⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4867,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1800,Z5702,Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z6980 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R Z4917 u76 76),Z984,Z984⟩,⟨(R u116 Z1854 116),(R (R Z5752 u96 96) u124 124),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2781,Z7040,Z2781,Z2781⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4086 u38 38) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1286,(R Z5043 u76 76),Z1286,Z1286⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6062 u70 70),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3056 127),Z7186,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4362 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1392,(R (R Z5207 u84 84) u86 86),Z1392,Z1392⟩,⟨Z2345,(R Z6716 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3242 63),Z7360,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4720,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1525,(R Z5404 u86 86),Z1525,Z1525⟩,⟨(R u113 Z2535 113),Z6880,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3465,(R Z7714 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3814,Z35,Z35⟩,⟨Z1075,(R (R Z4938 u76 76) u86 86),Z1075,Z1075⟩,⟨Z1920,(R Z5784 u124 124),Z1920,Z1920⟩,⟨(R u127 Z2841 127),Z7072,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4146 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1302,(R Z5075 u86 86),Z1302,Z1302⟩,⟨(R u42 Z2154 42),Z6194,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3153 127),Z7225,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z578 44),(R Z4470 u96 96),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1411,(R (R Z5268 u38 38) u84 84),Z1411,Z1411⟩,⟨Z2378,Z6749,Z2378,Z2378⟩,⟨Z3264,Z7443,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4749 u76 76) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1627 u24 24),(R (R Z5540 u96 96) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),(R Z6908 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3524,(R Z7780 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1142,(R (R Z4982 u38 38) u76 76),Z1142,Z1142⟩,⟨Z2016,(R Z5813 u38 38),Z2016,Z2016⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7114,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z353,(R Z4238 u84 84),Z353,Z353⟩,⟨Z1323,(R Z5144 u96 96),Z1323,Z1323⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6286,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3201,Z7246,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R Z4542 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1470,(R Z5309 u84 84),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6791,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z7589,Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4797 u86 86) u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1751,(R Z5604 u96 96),Z1751,Z1751⟩,⟨(R u116 Z2679 116),(R Z6942 u70 70),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3602⟩⟩,⟨⟨⟨Z147,(R Z3987 u86 86),Z147,Z147⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5012 u38 38) u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2050,Z5859,Z2050,Z2050⟩,⟨Z2965,Z7136,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1339,Z5168,Z1339,Z1339⟩,⟨(R u44 Z2261 44),Z6567,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3221,Z7292,Z3221,Z3221⟩⟩,⟨⟨Z707,(R Z4642 u124 124),Z707,Z707⟩,⟨Z1503,(R (R Z5373 u38 38) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6838,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,Z7646,Z3395,Z3395⟩⟩,⟨⟨Z922,(R Z4872 u38 38),Z922,Z922⟩,⟨Z1814,(R (R Z5717 u38 38) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z6988 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1025,Z1025⟩,⟨(R Z1893 u38 38),(R Z5757 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2801 u86 86),(R Z7046 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4098 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1290,(R Z5048 u76 76),Z1290,Z1290⟩,⟨(R u42 Z2141 42),(R Z6099 u70 70),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3063 127),Z7192,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4378 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1399,(R (R Z5236 u84 84) u96 96),Z1399,Z1399⟩,⟨Z2351,(R (R Z6724 u70 70) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z7382 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4733 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1545,(R (R Z5413 u86 86) u124 124),Z1545,Z1545⟩,⟨(R u113 Z2540 113),(R Z6889 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z7732,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,(R (R Z4944 u76 76) u86 86),Z1084,Z1084⟩,⟨Z1956,(R Z5793 u38 38),Z1956,Z1956⟩,⟨(R u127 Z2850 127),Z7096,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4170,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1306,(R Z5087 u86 86),Z1306,Z1306⟩,⟨(R u44 Z2191 44),Z6228,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3164 127),Z7229,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4498,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1420,(R (R Z5279 u38 38) u84 84),Z1420,Z1420⟩,⟨Z2388,Z6754,Z2388,Z2388⟩,⟨(R u63 Z3268 63),Z7459,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4770 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1631 u24 24),(R (R Z5557 u38 38) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2576 113),(R Z6915 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3536,(R Z7819 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),(R (R Z4991 u76 76) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2027 u104 104),(R Z5826 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2921 49),Z7119,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4258 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1327,(R Z5148 u38 38),Z1327,Z1327⟩,⟨(R u44 Z2249 44),Z6342,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3209,Z7256,Z3209,Z3209⟩⟩,⟨⟨Z671,(R Z4554 u38 38),Z671,Z671⟩,⟨Z1480,(R (R Z5329 u86 86) u96 96),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6817,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩,⟨⟨Z875,(R Z4827 u96 96),Z875,Z875⟩,⟨(R Z1762 u106 106),Z5643,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6961 u70 70),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3616⟩⟩,⟨⟨⟨Z161,(R Z4014 u38 38),Z161,Z161⟩,⟨Z1257,(R (R Z5021 u38 38) u76 76),Z1257,Z1257⟩,⟨Z2083,(R Z5866 u124 124),Z2083,Z2083⟩,⟨Z2987,(R Z7154 u104 104),Z2987,Z2987⟩⟩,⟨⟨Z455,(R Z4310 u86 86),Z455,Z455⟩,⟨Z1366,Z5187,Z1366,Z1366⟩,⟨Z2318,Z6627,Z2318,Z2318⟩,⟨Z3225,Z7321,Z3225,Z3225⟩⟩,⟨⟨Z716,Z4680,Z716,Z716⟩,⟨Z1509,(R (R Z5380 u86 86) u124 124),Z1509,Z1509⟩,⟨(R u49 Z2519 49),Z6842,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3415,(R Z7672 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z941,Z4882,Z941,Z941⟩,⟨Z1819,(R (R (R Z5723 u38 38) u96 96) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2745 113),(R Z6995 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1063,(R (R Z4927 u76 76) u84 84),Z1063,Z1063⟩,⟨Z1900,(R Z5766 u124 124),Z1900,Z1900⟩,⟨(R Z2805 u86 86),Z7057,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4110 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1294,(R (R Z5054 u76 76) u124 124),Z1294,Z1294⟩,⟨(R u42 Z2146 42),(R Z6143 u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u44 Z3087 44),Z7196,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4414 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1403,(R Z5257 u84 84),Z1403,Z1403⟩,⟨Z2358,Z6735,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z7423,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4738 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5418,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2548 49),(R Z6899 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,(R Z7748 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1094,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1094,Z1094⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5803 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7105,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z334 79),Z4186,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨Z3177,Z7234,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4520 u38 38) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5290 u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2395 u106 106),Z6763,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3272 63),Z7488,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4780 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5575 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6921 u70 70),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3557,(R Z7832 u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1165 88),(R (R Z5002 u76 76) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2036,Z5831,Z2036,Z2036⟩,⟨(R u113 Z2946 113),Z7126,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4272 u86 86) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1331,(R Z5157 u38 38),Z1331,Z1331⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6507 u104 104),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3213,(R Z7265 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z690,(R Z4602 u38 38),Z690,Z690⟩,⟨Z1491,(R Z5346 u86 86),Z1491,Z1491⟩,⟨(R u44 Z2465 44),Z6825,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3359,Z7629,Z3359,Z3359⟩⟩,⟨⟨Z888,(R Z4859 u38 38),Z888,Z888⟩,⟨Z1789,(R (R Z5661 u96 96) u124 124),Z1789,Z1789⟩,⟨Z2700,(R Z6973 u70 70),Z2700,Z2700⟩,Z3620⟩⟩,⟨⟨⟨Z165,(R (R Z4058 u76 76) u86 86),Z165,Z165⟩,⟨Z1262,(R (R Z5026 u38 38) u76 76),Z1262,Z1262⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨(R (R Z3014 u106 106) u124 124),Z7162,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z465,Z4330,Z465,Z465⟩,⟨Z1375,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1375,Z1375⟩,⟨Z2328,(R Z6651 u104 104),Z2328,Z2328⟩,⟨Z3229,Z7337,Z3229,Z3229⟩⟩,⟨⟨(R Z721 u70 70),Z4696,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1513,(R (R Z5386 u38 38) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2527 113),(R Z6849 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3434,(R Z7690 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z964 u84 84),Z4897,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,(R (R Z5730 u96 96) u124 124),Z1825,Z1825⟩,⟨Z2762,(R (R Z7009 u70 70) u104 104),Z2762,Z2762⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,(R Z4909 u76 76),Z972,Z972⟩,⟨(R u44 Z1836 44),(R Z5747 u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2777 u38 38),(R Z7032 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4074 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1282,(R Z5032 u76 76),Z1282,Z1282⟩,⟨(R Z2133 u106 106),(R Z6030 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z7177,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,Z4354,Z480,Z480⟩,⟨Z1388,(R (R Z5204 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2342,(R Z6713 u70 70),Z2342,Z2342⟩,⟨(R u63 Z3238 63),(R Z7346 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4714 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1518,(R Z5394 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2532 113),(R Z6867 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3456,(R Z7698 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R (R Z4934 u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,(R Z5781 u124 124),Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z7069,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4126 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1299,(R (R Z5071 u84 84) u124 124),Z1299,Z1299⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6167,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3140 63),Z7216,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4446,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1408,(R (R Z5265 u84 84) u96 96),Z1408,Z1408⟩,⟨(R Z2372 u38 38),Z6742,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3260 127),Z7434,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4745 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6905 u70 70),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3519,Z7758,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1102 u24 24),(R (R Z4977 u76 76) u124 124),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1977,(R (R Z5809 u38 38) u124 124),Z1977,Z1977⟩,⟨(R u116 Z2886 116),Z7110,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4218 u38 38) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1320,(R Z5138 u96 96),Z1320,Z1320⟩,⟨Z2241,(R Z6266 u104 104),Z2241,Z2241⟩,⟨Z3198,(R Z7241 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z4536 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1456,(R Z5303 u84 84),Z1456,Z1456⟩,⟨(R Z2400 u106 106),Z6782,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3298 127),(R Z7581 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4791 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R Z5586 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z6936 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5009 u76 76) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,⟨(R u113 Z2956 113),Z7131,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4290 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,(R Z5164 u38 38),Z1336,Z1336⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6547,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3218,(R Z7277 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z697,Z4630,Z697,Z697⟩,⟨Z1499,(R (R (R Z5364 u38 38) u86 86) u96 96),Z1499,Z1499⟩,⟨(R Z2504 u104 104),Z6833,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3378,Z7641,Z3378,Z3378⟩⟩,⟨⟨(R Z914 u84 84),(R Z4868 u38 38),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1808,(R Z5707 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2731 113),(R Z6981 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4918 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u116 Z1860 116),(R Z5753 u38 38),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2790,Z7041,Z2790,Z2790⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4088 u38 38) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1287,(R Z5044 u76 76),Z1287,Z1287⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6063 u70 70),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3057 127),Z7189,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4364 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R (R Z5224 u84 84) u96 96),Z1393,Z1393⟩,⟨Z2347,(R Z6719 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3244 63),Z7361,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4724 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1532,(R (R Z5406 u86 86) u124 124),Z1532,Z1532⟩,⟨(R u113 Z2536 113),Z6883,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3467,(R Z7716 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1081,Z1081⟩,⟨Z1922,Z5785,Z1922,Z1922⟩,⟨(R u127 Z2846 127),(R Z7075 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4148 u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1303,(R (R Z5077 u86 86) u96 96),Z1303,Z1303⟩,⟨(R u42 Z2155 42),Z6195,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3154 127),Z7226,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,(R Z4478 u38 38),Z579,Z579⟩,⟨Z1412,(R Z5273 u84 84),Z1412,Z1412⟩,⟨Z2382,Z6751,Z2382,Z2382⟩,⟨(R u63 Z3265 63),(R Z7446 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4757 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1628 u24 24),(R Z5541 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),(R (R Z6910 u70 70) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3527,(R Z7781 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3864,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1153 u24 24),(R Z4983 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2022,(R (R Z5814 u38 38) u124 124),Z2022,Z2022⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7116,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z366,(R Z4242 u84 84),Z366,Z366⟩,⟨Z1324,(R Z5145 u96 96),Z1324,Z1324⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6290,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3202,Z7247,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z659 79),(R Z4544 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5310 u84 84) u124 124),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6792,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R Z7590 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4798 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1759 u106 106),(R (R Z5606 u96 96) u124 124),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2685 116),(R Z6944 u70 70),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3613⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5015 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2052 u38 38),(R Z5860 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u42 Z2977 42),(R Z7138 u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4302 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1340,Z5178,Z1340,Z1340⟩,⟨(R u44 Z2262 44),(R Z6575 u104 104),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3222,Z7295,Z3222,Z3222⟩⟩,⟨⟨Z709,(R Z4644 u124 124),Z709,Z709⟩,⟨Z1504,(R Z5374 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2512 49),Z6839,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3397,Z7650,Z3397,Z3397⟩⟩,⟨⟨Z926,(R Z4873 u38 38),Z926,Z926⟩,⟨Z1815,(R (R Z5719 u38 38) u96 96),Z1815,Z1815⟩,⟨(R u113 Z2739 113),(R Z6990 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1045,(R (R Z4923 u76 76) u84 84),Z1045,Z1045⟩,⟨(R Z1894 u38 38),(R Z5758 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2802 u86 86),Z7051,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4100 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,(R Z5051 u76 76),Z1291,Z1291⟩,⟨(R u42 Z2143 42),Z6106,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3068 u124 124),Z7193,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4390,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,(R (R Z5238 u38 38) u84 84),Z1400,Z1400⟩,⟨Z2352,(R Z6729 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3250 127),Z7397,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4734 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5414 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2541,(R Z6890 u70 70),Z2541,Z2541⟩,⟨Z3493,(R Z7734 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1085,(R (R Z4946 u76 76) u86 86),Z1085,Z1085⟩,⟨Z1958,(R (R Z5794 u38 38) u124 124),Z1958,Z1958⟩,⟨(R u127 Z2852 127),Z7097,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4174,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1307,(R Z5104 u96 96),Z1307,Z1307⟩,⟨Z2229,Z6231,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z7230,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z586,(R Z4506 u124 124),Z586,Z586⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5281 u38 38) u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2389,(R Z6757 u104 104),Z2389,Z2389⟩,⟨(R u63 Z3269 63),(R Z7472 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4773 u84 84) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5558 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6916 u70 70),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3538,(R Z7821 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z4997 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2028 u104 104),Z5827,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),Z7120,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4262 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1328,Z5149,Z1328,Z1328⟩,⟨(R u44 Z2250 44),Z6346,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3210,(R Z7258 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z676,Z4570,Z676,Z676⟩,⟨Z1481,(R (R Z5331 u38 38) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6818,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3353,Z7611,Z3353,Z3353⟩⟩,⟨⟨Z885,(R Z4836 u124 124),Z885,Z885⟩,⟨(R Z1763 u106 106),(R Z5648 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6970 u70 70),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,Z3617⟩⟩,⟨⟨⟨Z162,Z4034,Z162,Z162⟩,⟨Z1259,(R (R Z5023 u38 38) u76 76),Z1259,Z1259⟩,⟨(R u42 Z2084 42),Z5867,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2998,(R Z7156 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1369,(R Z5192 u124 124),Z1369,Z1369⟩,⟨Z2319,(R Z6631 u104 104),Z2319,Z2319⟩,⟨Z3226,Z7331,Z3226,Z3226⟩⟩,⟨⟨(R Z718 u70 70),(R Z4686 u124 124),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1510,(R (R Z5382 u38 38) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6844,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,Z7676,Z3417,Z3417⟩⟩,⟨⟨Z943,Z4890,Z943,Z943⟩,⟨(R u44 Z1820 44),(R (R Z5724 u38 38) u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2750,(R Z6999 u70 70),Z2750,Z2750⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1064,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1064,Z1064⟩,⟨Z1901,Z5767,Z1901,Z1901⟩,⟨Z2806,Z7058,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1295,(R (R Z5057 u84 84) u86 86),Z1295,Z1295⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6147,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R Z3093 u52 52),Z7198,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4416 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R (R Z5258 u84 84) u96 96),Z1404,Z1404⟩,⟨(R u42 Z2360 42),Z6736,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3254 127),Z7424,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4740 u76 76) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5429 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6900 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,(R Z7750 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4968 u76 76) u96 96),Z1095,Z1095⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5805 u38 38) u124 124),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7106,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4190 u84 84) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1316,(R Z5127 u96 96),Z1316,Z1316⟩,⟨(R Z2236 u108 108),Z6250,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,Z7236,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R Z4522 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5291 u84 84),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2396 u106 106),Z6768,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3273 63),Z7567,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4782 u84 84) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5576,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6925 u70 70) u104 104),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3561,Z7839,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,(R (R (R Z5003 u38 38) u76 76) u96 96),Z1174,Z1174⟩,⟨Z2037,(R Z5833 u124 124),Z2037,Z2037⟩,⟨(R u113 Z2947 113),Z7127,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4274 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1332,(R Z5159 u38 38),Z1332,Z1332⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6535,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3214,Z7268,Z3214,Z3214⟩⟩,⟨⟨Z691,(R Z4606 u38 38),Z691,Z691⟩,⟨Z1494,(R Z5348 u86 86),Z1494,Z1494⟩,⟨Z2478,Z6827,Z2478,Z2478⟩,⟨Z3372,Z7632,Z3372,Z3372⟩⟩,⟨⟨Z889,Z4862,Z889,Z889⟩,⟨Z1796,(R Z5662 u96 96),Z1796,Z1796⟩,⟨(R u49 Z2706 49),(R Z6974 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩⟩,⟨⟨⟨Z167,(R (R Z4060 u76 76) u86 86),Z167,Z167⟩,⟨Z1264,(R (R (R Z5027 u38 38) u76 76) u124 124),Z1264,Z1264⟩,⟨Z2125,Z5991,Z2125,Z2125⟩,⟨(R (R Z3015 u106 106) u124 124),Z7169,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z471,(R Z4334 u38 38),Z471,Z471⟩,⟨Z1376,(R (R Z5198 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2329,Z6671,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z7339,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4698,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1514,(R (R Z5387 u38 38) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2528 113),(R Z6856 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3439,Z7691,Z3439,Z3439⟩⟩,⟨⟨(R Z965 u84 84),(R Z4899 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u44 Z1827 44),(R Z5739 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2768,(R (R Z7016 u70 70) u104 104),Z2768,Z2768⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z973,(R (R Z4910 u76 76) u96 96),Z973,Z973⟩,⟨(R u116 Z1847 116),(R (R Z5748 u96 96) u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2778 u38 38),(R Z7036 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4078 u76 76) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1283,(R (R Z5034 u76 76) u124 124),Z1283,Z1283⟩,⟨(R Z2134 u106 106),(R Z6034 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z7178,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,Z4356,Z491,Z491⟩,⟨Z1389,(R (R Z5205 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2343,(R Z6714 u70 70),Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z7351,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4716 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1519,(R (R Z5395 u86 86) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2533 113),(R Z6868 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7705 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1918,Z5782,Z1918,Z1918⟩,⟨(R u127 Z2837 127),Z7070,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4130,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1300,(R Z5072 u84 84),Z1300,Z1300⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6170,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u127 Z3151 127),Z7217,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1409,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1409,Z1409⟩,⟨Z2376,Z6746,Z2376,Z2376⟩,⟨(R u127 Z3261 127),(R Z7437 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4747 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5530 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6906 u70 70),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3521,Z7765,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1129,(R Z4978 u76 76),Z1129,Z1129⟩,⟨Z1978,(R Z5811 u38 38),Z1978,Z1978⟩,⟨(R u88 Z2889 88),(R Z7111 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4222 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1321,(R (R Z5139 u38 38) u96 96),Z1321,Z1321⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6270,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3199,Z7242,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4538 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,(R (R Z5305 u84 84) u124 124),Z1464,Z1464⟩,⟨Z2401,Z6783,Z2401,Z2401⟩,⟨(R (R Z3316 u96 96) u124 124),Z7586,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4793 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1735 u38 38),(R (R Z5599 u38 38) u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6937 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3589⟩⟩,⟨⟨⟨Z139,(R Z3982 u84 84),Z139,Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨(R u113 Z2958 113),Z7133,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,Z5166,Z1337,Z1337⟩,⟨(R u44 Z2259 44),Z6555,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3219,Z7281,Z3219,Z3219⟩⟩,⟨⟨Z703,Z4634,Z703,Z703⟩,⟨Z1500,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1500,Z1500⟩,⟨(R (R Z2505 u104 104) u108 108),Z6835,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3380,Z7642,Z3380,Z3380⟩⟩,⟨⟨(R Z915 u86 86),(R Z4870 u38 38),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1809,(R Z5713 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2732 113),(R Z6982 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z4919 u76 76) u124 124),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5755 u38 38),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2793,Z7042,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z200 1),(R Z4090 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1288,(R (R Z5045 u76 76) u124 124),Z1288,Z1288⟩,⟨(R u44 (R u42 Z2139 42) 44),(R (R Z6075 u70 70) u104 104),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3061 127),Z7190,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4366,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,(R Z5225 u84 84),Z1394,Z1394⟩,⟨Z2348,(R Z6720 u70 70),Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R Z7363 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4726,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1533,(R Z5408 u86 86),Z1533,Z1533⟩,⟨(R u113 Z2537 113),(R Z6884 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7717 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z4942 u76 76) u86 86),Z1082,Z1082⟩,⟨Z1923,(R Z5791 u38 38),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z7081,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,(R Z4154 u38 38),Z300,Z300⟩,⟨Z1304,(R Z5078 u86 86),Z1304,Z1304⟩,⟨(R u42 Z2156 42),(R Z6207 u104 104),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3162 127),Z7227,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4482,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1413,(R (R Z5275 u84 84) u124 124),Z1413,Z1413⟩,⟨Z2383,Z6752,Z2383,Z2383⟩,⟨(R u63 Z3266 63),Z7451,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4758,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1629,(R Z5549 u124 124),Z1629,Z1629⟩,⟨(R u113 Z2574 113),(R Z6911 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3528,(R Z7801 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R Z1154 u24 24),(R Z4987 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2024 u104 104),(R (R Z5816 u38 38) u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z7117,Z2912,Z2912⟩⟩,⟨⟨(R Z374 u24 24),(R Z4250 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1325,(R (R Z5146 u96 96) u124 124),Z1325,Z1325⟩,⟨(R u44 Z2247 44),Z6291,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3203,(R Z7250 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R Z4550 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1478,(R (R Z5312 u84 84) u124 124),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6807,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z7595,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4816,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1760 u106 106),(R (R Z5623 u38 38) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6945 u70 70),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,Z3614⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,⟨Z1236,(R Z5017 u76 76),Z1236,Z1236⟩,⟨(R Z2053 u38 38),Z5863,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u42 Z2981 42),Z7144,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4306 u86 86) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨Z2295,Z6599,Z2295,Z2295⟩,⟨Z3223,Z7296,Z3223,Z3223⟩⟩,⟨⟨Z710,Z4646,Z710,Z710⟩,⟨Z1505,(R Z5378 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2514 49),Z6840,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,Z7651,Z3399,Z3399⟩⟩,⟨⟨Z938,(R (R Z4874 u38 38) u124 124),Z938,Z938⟩,⟨Z1817,(R (R Z5721 u38 38) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6991 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1046,(R (R Z4924 u76 76) u84 84),Z1046,Z1046⟩,⟨(R Z1896 u38 38),(R (R Z5759 u38 38) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2803 u86 86),Z7052,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4106 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,(R (R Z5052 u76 76) u124 124),Z1292,Z1292⟩,⟨(R u42 Z2144 42),Z6110,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3075,Z7194,Z3075,Z3075⟩⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨Z1401,(R (R Z5245 u84 84) u124 124),Z1401,Z1401⟩,⟨(R u42 Z2354 42),(R Z6730 u70 70),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3251 127),Z7413,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4735 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5415 u86 86) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2546 49),(R Z6891 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R Z7741 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,(R (R Z4948 u76 76) u86 86),Z1086,Z1086⟩,⟨Z1967,(R Z5795 u38 38),Z1967,Z1967⟩,⟨Z2855,(R Z7100 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z4178,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1308,(R Z5106 u38 38),Z1308,Z1308⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R Z7231 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5282 u38 38) u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2390,Z6758,Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R Z7473 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4774 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5562,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,(R Z6917 u70 70),Z2594,Z2594⟩,⟨Z3542,(R Z7828 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z4999 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7121 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4266 u86 86),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1329,Z5152,Z1329,Z1329⟩,⟨(R u44 Z2251 44),(R Z6423 u104 104),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3211,Z7261,Z3211,Z3211⟩⟩,⟨⟨Z688,Z4574,Z688,Z688⟩,⟨Z1482,(R (R Z5338 u86 86) u124 124),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R Z7617 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z886,(R Z4849 u96 96),Z886,Z886⟩,⟨Z1787,(R Z5653 u96 96),Z1787,Z1787⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6971 u70 70),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,Z3618⟩⟩,⟨⟨⟨Z163,(R Z4042 u124 124),Z163,Z163⟩,⟨Z1260,(R (R Z5024 u38 38) u76 76),Z1260,Z1260⟩,⟨Z2109,(R Z5869 u124 124),Z2109,Z2109⟩,⟨Z3009,(R Z7157 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z462,Z4322,Z462,Z462⟩,⟨Z1370,(R (R Z5194 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2326,(R Z6639 u104 104),Z2326,Z2326⟩,⟨Z3227,Z7333,Z3227,Z3227⟩⟩,⟨⟨(R Z719 u70 70),(R Z4688 u124 124),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1511,(R (R Z5384 u38 38) u86 86),Z1511,Z1511⟩,⟨(R u113 Z2525 113),Z6846,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7677,Z3418,Z3418⟩⟩,⟨⟨Z960,(R Z4892 u124 124),Z960,Z960⟩,⟨Z1822,(R Z5726 u96 96),Z1822,Z1822⟩,⟨Z2753,(R Z7000 u70 70),Z2753,Z2753⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R (R Z4929 u76 76) u84 84),Z1065,Z1065⟩,⟨Z1905,Z5775,Z1905,Z1905⟩,⟨(R u63 Z2814 63),(R Z7061 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4114 u76 76) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1296,(R (R Z5062 u84 84) u96 96),Z1296,Z1296⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6155,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3124,Z7200,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),Z4422,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1405,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1405,Z1405⟩,⟨(R u42 Z2361 42),Z6737,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3256 127),(R Z7427 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4741 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5469,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6901 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,(R Z7752 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z4969 u76 76),Z1096,Z1096⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5806 u38 38),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2883 u24 24),Z7107,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4206 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,Z5128,Z1317,Z1317⟩,⟨(R Z2237 u108 108),Z6254,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,Z7237,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),(R Z4524 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5299 u84 84),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R Z2397 u106 106),(R Z6772 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3274 63),Z7576,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4785 u86 86),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6930 u70 70),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,(R (R Z5004 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2038,Z5834,Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z7128,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4276 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1333,(R Z5161 u38 38),Z1333,Z1333⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6539,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3215,(R Z7272 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z694,(R Z4610 u38 38),Z694,Z694⟩,⟨Z1495,(R Z5353 u86 86),Z1495,Z1495⟩,⟨Z2496,Z6829,Z2496,Z2496⟩,⟨Z3373,Z7633,Z3373,Z3373⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4863,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1798,(R Z5679 u38 38),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R (R Z6975 u70 70) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩⟩,⟨⟨⟨Z174,(R Z4062 u76 76),Z174,Z174⟩,⟨Z1265,(R (R Z5028 u38 38) u76 76),Z1265,Z1265⟩,⟨Z2128,(R Z6003 u104 104),Z2128,Z2128⟩,⟨(R Z3016 u106 106),Z7172,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u42 Z472 42),Z4338,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1377,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1377,Z1377⟩,⟨Z2330,Z6699,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z7341,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4704 u124 124),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1515,(R (R (R Z5388 u38 38) u86 86) u124 124),Z1515,Z1515⟩,⟨(R u113 Z2529 113),Z6862,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3451,Z7695,Z3451,Z3451⟩⟩,⟨⟨(R Z966 u84 84),Z4900,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1829 44),(R (R Z5741 u96 96) u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2774 u38 38),(R (R Z7018 u70 70) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25514 ok25514)
