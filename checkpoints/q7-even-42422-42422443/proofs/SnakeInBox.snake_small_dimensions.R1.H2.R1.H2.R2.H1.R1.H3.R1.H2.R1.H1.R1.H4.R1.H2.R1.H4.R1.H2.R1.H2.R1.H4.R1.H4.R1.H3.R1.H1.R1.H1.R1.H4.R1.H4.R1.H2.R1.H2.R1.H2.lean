import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s44826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 109964249989192) (lf 87421577519247) (lf 87421577519247)) (node (lf 864792845361676440) (lf 806222408020246540) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14363033752) (lf 7674566187574735667212) (lf 14363033752) (lf 14363033752))) (node (node (lf 9740205152083657170948) (lf 3522875) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 6641602578041397330052) (lf 954865385248292922) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 990876586591281178) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 7674737325460087685134) (lf 15504007331) (lf 15504007331))) (node (node (lf 114910844690577) (lf 3211631) (lf 114910844690577) (lf 114910844690577)) (node (lf 11611185293) (lf 7822230220953321111580) (lf 11611185293) (lf 11611185293)) (node (lf 98531217821735768159698950) (lf 1071955129416925232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 8781641058972081029152) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 102814874558611) (lf 878307490923020316) (lf 102814874558611) (lf 102814874558611)) (node (lf 864788446912512144) (lf 900818889037381684) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027448519) (lf 6493947543058389352456) (lf 14027448519) (lf 14027448519)) (lf 8389615675))) (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 53330676293657) (lf 1135033563021803622) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 882782500765073420) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794203) (lf 7305757406889440149516) (lf 1794203) (lf 1794203))) (node (node (lf 122891) (lf 3342661) (lf 122891) (lf 122891)) (node (lf 15503515811) (lf 117657408766038) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 891800695136108576) (lf 35738221944865) (lf 35738221944865)) (node (lf 16443547845) (lf 7674584209669826576410) (lf 16443547845) (lf 16443547845))) (node (node (lf 3556974611) (lf 3375481) (lf 3556974611) (lf 3556974611)) (node (lf 26941189316623) (lf 756691605259616286) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399367) (lf 936856486645727300) (lf 14027399367) (lf 14027399367)) (node (lf 1007667) (lf 7674737337554715590692) (lf 1007667) (lf 1007667))) (node (node (lf 33537051025421) (lf 107213658914856) (lf 33537051025421) (lf 33537051025421)) (node (lf 93091568025198314593337380) (lf 1144019866925072448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199944) (lf 6936714436824497684488) (lf 114912791199944) (lf 114912791199944)) (lf 1711436585662906428))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 864779649745649808) (lf 963856091828633628) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 95509714816837451367415836) (lf 1112477078420455438) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103053766813) (lf 8117261024846317568014) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 9961593097067773902854) (lf 3342673) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318121824393) (lf 711652310450946072) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953559201) (lf 882795691481915428) (lf 12953559201) (lf 12953559201)) (node (lf 15504023753) (lf 8117459189826991996954) (lf 15504023753) (lf 15504023753))) (node (node (lf 2080563219) (lf 107212585435160) (lf 2080563219) (lf 2080563219)) (node (lf 16040583343) (lf 7379508369780556333096) (lf 16040583343) (lf 16040583343)) (node (lf 647235) (lf 990906273405468723) (lf 647235) (lf 647235)) (node (lf 1728691) (lf 8117459201921619902512) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186381) (lf 878307492533633076) (lf 103914386186381) (lf 103914386186381)) (node (lf 93696104730989123072213014) (lf 693629112828510216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1744981) (lf 8781496930589865377800) (lf 1744981) (lf 1744981)) (lf 16980353213))) (node (node (node (lf 13355786375) (lf 3506473) (lf 13355786375) (lf 13355786375)) (node (lf 55528894275619) (lf 810742500590780460) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472861) (lf 990869989521514510) (lf 139101174472861) (lf 139101174472861)) (node (lf 119861130412190) (lf 8781388847497343172622) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 114908697059469) (lf 3490145) (lf 114908697059469) (lf 114908697059469)) (node (lf 102266259734690) (lf 83570400690200) (lf 102266259734690) (lf 102266259734690)) (node (lf 11953940559313576148996) (lf 1112492473865175088) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980222125) (lf 8117360113933724549152) (lf 16980222125) (lf 16980222125))) (node (node (lf 88520954929289) (lf 13087408248) (lf 88520954929289) (lf 88520954929289)) (node (lf 11215908654132681343016) (lf 7084387488397454164012) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832771277) (lf 6936606350433440595976) (lf 14832771277) (lf 14832771277)) (node (lf 16443547861) (lf 8117459212916736180292) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121423) (lf 107214866874426) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362543157) (lf 882803942382665736) (lf 4362543157) (lf 4362543157)) (node (lf 1540295949585793046) (lf 7305550241306580729868) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2080960)))) (node (node (node (node (lf 286727) (lf 3178765) (lf 286727) (lf 286727)) (node (lf 12819095707) (lf 1026937276360065108) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124558541550665754) (lf 1112473779751305228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 7231862344203410636812) (lf 1794139) (lf 1794139))) (node (node (lf 92918464454789) (lf 3309885) (lf 92918464454789) (lf 92918464454789)) (node (lf 8412526040113556504708) (lf 1135009370343440442) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 1112479278651703328) (lf 12953575599) (lf 12953575599)) (node (lf 64328208785445) (lf 8781587005880947834894) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1417357) (lf 7084387479601361141788) (lf 1417357) (lf 1417357)) (node (lf 8486466154191170060422) (lf 891816085010481203) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139654017630414) (lf 7674638258362913259556) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 981871590655615122) (lf 107212853477404) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 483379) (lf 98964100350004) (lf 483379) (lf 483379)) (node (lf 1695943) (lf 7674539163777948139528) (lf 1695943) (lf 1695943)) (lf 16980599003))) (node (node (node (lf 872488965) (lf 3293461) (lf 872488965) (lf 872488965)) (node (lf 10625756967207516209176) (lf 702645114417414168) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860085) (lf 1112497969007476748) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 7674728317161321299980) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 1206988890263601156) (lf 3260743) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8486285992611741450374) (lf 1144039659342381156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238511067168) (lf 936836691409895456) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443547813) (lf 7305703371390492999706) (lf 16443547813) (lf 16443547813))) (node (node (lf 3557007385) (lf 3473785) (lf 3557007385) (lf 3557007385)) (node (lf 11142328850567662002214) (lf 6862999530218191224862) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13490512009) (lf 1071964470836232243) (lf 13490512009) (lf 13490512009)) (node (lf 2023669) (lf 8781587017975575740452) (lf 2023669) (lf 2023669))) (node (node (lf 4093911069) (lf 878304193461829676) (lf 4093911069) (lf 4093911069)) (node (lf 9002857885867424759972) (lf 135800021213210) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912791167120) (lf 8117306057544056471560) (lf 114912791167120) (lf 114912791167120)) (lf 16980599005))) (node (node (node (lf 882795696314450053) (lf 3178785) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 2617548835) (lf 1134992877669023772) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 806241099852414990) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135028616763703500) (lf 6936696425724523053070) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 96216999387271) (lf 3424599) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879653541) (lf 756688306724732952) (lf 11879653541) (lf 11879653541)) (node (lf 12953460897) (lf 891802890870874148) (lf 12953460897) (lf 12953460897)) (node (lf 15436906696) (lf 8781641055673546145818) (lf 15436906696) (lf 15436906696))) (node (node (lf 14429659287) (lf 107213927612460) (lf 14429659287) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 7822257249148155150376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 876611) (lf 1071971067906097203) (lf 876611) (lf 876611)) (node (lf 8121131109) (lf 8781641067768174051376) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682637) (lf 1026927929504596020) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515671) (lf 1112477078017802248) (lf 1515671) (lf 1515671)) (node (lf 6241820741) (lf 8781532959386884407304) (lf 6241820741) (lf 6241820741)) (lf 1720444884563640382))) (node (node (node (lf 13355901063) (lf 3178801) (lf 13355901063) (lf 13355901063)) (node (lf 55528894341157) (lf 1035922481959714860) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 806232304564568090) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1144034166482518174) (lf 7674638246268285353998) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 97317584773263) (lf 3391845) (lf 97317584773263) (lf 97317584773263)) (node (lf 12483674274) (lf 6346436651858344083484) (lf 12483674274) (lf 12483674274)) (node (lf 125908377182341) (lf 1112496871911751728) (lf 125908377182341) (lf 125908377182341)) (node (lf 16913105068) (lf 7674692299359418548256) (lf 16913105068) (lf 16913105068))) (node (node (lf 10805780617) (lf 878296495538143256) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333661736) (lf 864785692898099244) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1679557) (lf 8117197971152999383048) (lf 1679557) (lf 1679557)) (node (lf 991351) (lf 8781641078763290329156) (lf 991351) (lf 991351))) (node (node (lf 10551681742394114621454) (lf 954870336271843392) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 4362543145) (lf 891811141637423112) (lf 4362543145) (lf 4362543145)) (node (lf 1761479) (lf 5903651734897633214476) (lf 1761479) (lf 1761479)) (lf 3227907)))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 1144030866671910996) (lf 1318945) (lf 1318945)) (node (lf 138001394393243) (lf 806234502648332300) (lf 138001394393243) (lf 138001394393243)) (node (lf 6107586587) (lf 8781388846397831544844) (lf 6107586587) (lf 6107586587))) (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 6912548903) (lf 105562780926016) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 846764694902824992) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 6936696432321592819738) (lf 1876195) (lf 1876195))) (node (node (lf 221203) (lf 3391859) (lf 221203) (lf 221203)) (node (lf 103915728511117) (lf 8412580074508629049372) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 936852084572684348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712428351662) (lf 7305757420083579682852) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1286173) (lf 107212853674012) (lf 1286173) (lf 1286173)) (node (lf 1532083) (lf 9298023806540972556346) (lf 1532083) (lf 1532083)) (node (lf 1695887) (lf 6493974564656153624584) (lf 1695887) (lf 1695887)) (lf 16846119099))) (node (node (node (lf 106501) (lf 3473689) (lf 106501) (lf 106501)) (node (lf 106113677910169) (lf 83572548173848) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977645) (lf 1112503466565697548) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786663433) (lf 138548129792120) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 1112510064977739808) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 7231970438291049119770) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10182836931263069306884) (lf 3219847) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 16040468655) (lf 900806793335734302) (lf 16040468655) (lf 16040468655)) (node (lf 114912455598217) (lf 936857582130823238) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007219) (lf 7674692308155511570480) (lf 2007219) (lf 2007219))) (node (node (lf 51131384602653) (lf 1026927928967725100) (lf 51131384602653) (lf 51131384602653)) (node (lf 466995) (lf 135802302988339) (lf 466995) (lf 466995)) (node (lf 6107619411) (lf 7305703361494888349704) (lf 6107619411) (lf 6107619411)) (lf 16980549853))) (node (node (node (lf 1543626759) (lf 3195173) (lf 1543626759) (lf 1543626759)) (node (lf 15235063971) (lf 86871083057182) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021045) (lf 882803942785318926) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298154428528259072156) (lf 8117288046444081840142) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 783713206245908614) (lf 3178845) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 101716705222793) (lf 783709904489005080) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 1112503468176310308) (lf 1614019) (lf 1614019)) (node (lf 15436677288) (lf 7305649331493499338784) (lf 15436677288) (lf 15436677288))) (node (node (lf 1253401) (lf 107215269789760) (lf 1253401) (lf 1253401)) (node (lf 62125695688749) (lf 6641611587432091074604) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695949) (lf 1071977664975962163) (lf 1695949) (lf 1695949)) (node (lf 8389566549) (lf 8781532987974186729532) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889489084556) (lf 1135014320561684532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1466519) (lf 1112479277041090568) (lf 1466519) (lf 1466519)) (node (lf 14295916741) (lf 8117504215927661133832) (lf 14295916741) (lf 14295916741)) (lf 17114718399))) (node (node (node (lf 22541666164743) (lf 3473717) (lf 22541666164743) (lf 22541666164743)) (node (lf 88255274414891845003001860) (lf 95667176210478) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9298010295745849426076) (lf 792718200235491354) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 193520556703776) (lf 7305757407988951777294) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 97316510998665) (lf 3359079) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538393350157) (lf 6862963500321660567580) (lf 33538393350157) (lf 33538393350157)) (node (lf 8412670170696942895236) (lf 936845484885434416) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929895) (lf 7674728328156437577760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 106114751783057) (lf 94566053838892) (lf 106114751783057) (lf 106114751783057)) (node (lf 1679501) (lf 6051171642093026263048) (lf 1679501) (lf 1679501)) (node (lf 2089207) (lf 8781641085360360095824) (lf 2089207) (lf 2089207))) (node (node (lf 88521357615255) (lf 107215269527616) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 1112503466297262088) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 7305604284502109274124) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 53328528793625) (lf 125357412712548) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227824150620029082) (lf 1112485874379390988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846135515) (lf 7674638245168773726220) (lf 16846135515) (lf 16846135515))) (node (node (lf 7379454317793297612932) (lf 3195205) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745435815) (lf 1135017066924834888) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 882793495881351200) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 8117288053041151606810) (lf 15369789605) (lf 15369789605))) (node (node (lf 14161207443) (lf 3228021) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 954848890963263516) (lf 12684992677) (lf 12684992677)) (node (lf 114912455614661) (lf 1071960072789655603) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723467824) (lf 7305793448880598712356) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 51129505521691) (lf 1026927928028200990) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538930286629) (lf 900825486107148352) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716473473078771784) (lf 7674566185375712411656) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 68727329235005))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (node (lf 106113677893777) (lf 837755302262030364) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570810909) (lf 1071955127001006092) (lf 68723570810909) (lf 68723570810909)) (node (lf 12839366271999406669852) (lf 8781641047976964751372) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 918828892453732493) (lf 3178833) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10920724719606218145828) (lf 6198817661073102192664) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557171361) (lf 806241101328810020) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 7674728324857902694426) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645553180676) (lf 3441021) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 131403519221903) (lf 6641602578033813061672) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712329) (lf 1112510067527876678) (lf 1712329) (lf 1712329)) (node (lf 2056403) (lf 7674728336952530599984) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569869) (lf 878300895061114926) (lf 51131384569869) (lf 51131384569869)) (node (lf 417831) (lf 1112466082901360648) (lf 417831) (lf 417831)) (node (lf 14698602707) (lf 7231970428395444469768) (lf 14698602707) (lf 14698602707)) (lf 16980353213))) (node (node (node (lf 79187223900077411688054791) (lf 3375401) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 24741763391523) (lf 837761899331797032) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138589) (lf 936826793187762190) (lf 106115557138589) (lf 106115557138589)) (node (lf 17114521807) (lf 7231862345302922264590) (lf 17114521807) (lf 17114521807))) (node (node (lf 927837191354310790) (lf 3342685) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 6789194545579406164104) (lf 837753100017549336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 1071946878650048548) (lf 1613893) (lf 1613893)) (node (lf 1630370142700265570) (lf 6936768493214165762080) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 3825475609) (lf 13087408224) (lf 3825475609) (lf 3825475609)) (node (lf 35737416605737) (lf 7822230229749414133804) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794255) (lf 5682227753418909384712) (lf 1794255) (lf 1794255)) (node (lf 112434676557187076642734132) (lf 8117504244514963456060) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 990895282853224588) (lf 954870335869190202) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2023591) (lf 846751500763291656) (lf 2023591) (lf 2023591)) (node (lf 1098999269653364932) (lf 6051171644292049518604) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2081020))) (node (node (node (lf 9740205143286557491204) (lf 3506487) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517413531813) (lf 954862086713409588) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 1112492472388780058) (lf 8523358271) (lf 8523358271)) (node (lf 7181492323) (lf 7305793436785970806798) (lf 7181492323) (lf 7181492323))) (node (node (lf 114910844559501) (lf 3506535) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685025453) (lf 783712104586002460) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768226848834) (lf 990888681219186736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 69826572574767) (lf 8117459193125526880288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590957989897477251082) (lf 107212585238552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751733905) (lf 7084387492795500675124) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436465167) (lf 7674485120582419595272) (lf 5436465167) (lf 5436465167)) (lf 1693419988264583224)) (node (node (lf 10805829783) (lf 109964249792584) (lf 10805829783) (lf 10805829783)) (node (lf 12416622745) (lf 1071931485487259656) (lf 12416622745) (lf 12416622745)) (node (lf 14430052505) (lf 6493974566855176880140) (lf 14430052505) (lf 14430052505)) (lf 3424519))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 1135017070347386952) (lf 10671579287) (lf 10671579287)) (node (lf 1531963) (lf 639588120886624268) (lf 1531963) (lf 1531963)) (node (lf 117661972889752) (lf 8117288045344570212364) (lf 117661972889752) (lf 117661972889752))) (node (node (lf 84122371432583) (lf 3178813) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 102264245846074) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 1071941381091909658) (lf 8523341871) (lf 8523341871)) (node (lf 1035953273856082082) (lf 8117459183229922230286) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 6493974569610265067656) (lf 3285391) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1417381) (lf 810733701276532764) (lf 1417381) (lf 1417381)) (node (lf 8486466157489772093634) (lf 1112519961656279088) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110621361578709332567638062) (lf 6936768495413189017636) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 120409073885339) (lf 900827138327379996) (lf 120409073885339) (lf 120409073885339)) (node (lf 864788446778294416) (lf 9298059832039456702516) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712335) (lf 6936669400828223897608) (lf 1712335) (lf 1712335)) (lf 8523833435))) (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 10625612834976808796184) (lf 13087211632) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311931) (lf 1112496869495832588) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 7674692288364302270476) (lf 14698569883) (lf 14698569883))) (node (node (lf 221195) (lf 3162439) (lf 221195) (lf 221195)) (node (lf 11745419399) (lf 9664659552) (lf 11745419399) (lf 11745419399)) (node (lf 11806208975238779568176) (lf 1112497970349654048) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 8117306067439661121562) (lf 16443547813) (lf 16443547813))) (node (node (lf 5704458259) (lf 3408249) (lf 5704458259) (lf 5704458259)) (node (lf 61026184060943) (lf 6641602572536254922782) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399367) (lf 1112503470323793988) (lf 14027399367) (lf 14027399367)) (node (lf 811091) (lf 8117459195324550135844) (lf 811091) (lf 811091))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916265447589) (lf 109959216627784) (lf 103916265447589) (lf 103916265447589)) (node (lf 941365585509941392) (lf 7231862342004387381256) (lf 941365585509941392) (lf 941365585509941392)) (lf 2072827))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745617040) (lf 85771571429404) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 95509714830349899516968988) (lf 738668407637180430) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053717709) (lf 8781343811501069385742) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879653543) (lf 8412426949922274918424) (lf 11879653543) (lf 11879653543)) (node (lf 106115288670369) (lf 882803944261713956) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023721) (lf 8781541976481743814682) (lf 15504023721) (lf 15504023721))) (node (node (lf 5838725143) (lf 107212853870620) (lf 5838725143) (lf 5838725143)) (node (lf 16040452239) (lf 7822230227550390878248) (lf 16040452239) (lf 16040452239)) (node (lf 745551) (lf 990906279244038224) (lf 745551) (lf 745551)) (node (lf 9224480056518695862450) (lf 8781541988576371720240) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230797) (lf 900827139937992756) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515699) (lf 1112473779482869768) (lf 1515699) (lf 1515699)) (node (lf 51132995625029) (lf 7305793433487435923464) (lf 51132995625029) (lf 51132995625029)) (lf 2089087))) (node (node (node (lf 10134610055) (lf 3391789) (lf 10134610055) (lf 10134610055)) (node (lf 29140078370853) (lf 864785696119324716) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100905971885) (lf 1112510063769780238) (lf 139100905971885) (lf 139100905971885)) (node (lf 139652608213150) (lf 6936768483318561112078) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 88520417992841) (lf 3514795) (lf 88520417992841) (lf 88520417992841)) (node (lf 11678351522) (lf 83570937561112) (lf 11678351522) (lf 11678351522)) (node (lf 97926681115941660810297348) (lf 882802288551682096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16913301708) (lf 8781442900588476366880) (lf 16913301708) (lf 16913301708))) (node (node (lf 10805780631) (lf 138551552508028) (lf 10805780631) (lf 10805780631)) (node (lf 11216124826914795126824) (lf 837764095133827116) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1712333) (lf 7231754255613330292744) (lf 1712333) (lf 1712333)) (node (lf 16443547829) (lf 8781541999571487998020) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044242358287) (lf 107214866939962) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825639465) (lf 882780301741817864) (lf 3825639465) (lf 3825639465)) (node (lf 1761491) (lf 7674485122781442850828) (lf 1761491) (lf 1761491)) (lf 2064576)))) (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 10671546511) (lf 116561319690324) (lf 10671546511) (lf 10671546511)) (node (lf 12819341499) (lf 806232303625043980) (lf 12819341499) (lf 12819341499)) (node (lf 6241869907) (lf 7305649320498383061004) (lf 6241869907) (lf 6241869907))) (node (node (lf 110510650499205) (lf 3350935) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412526040113757855876) (lf 105562780729408) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 792721498770374688) (lf 12953575583) (lf 12953575583)) (node (lf 1603345245797105732) (lf 8781641049076476379150) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915728511141) (lf 837755299040804892) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466157489704943750) (lf 891816092325429308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407076245678) (lf 8117360116132747804708) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 981886983952629915) (lf 1026927927893983260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417827) (lf 1135006070466150452) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 8117261021547782684680) (lf 16040714439) (lf 16040714439)) (lf 16980598971))) (node (node (node (lf 73733) (lf 3326229) (lf 73733) (lf 73733)) (node (lf 88521357631633) (lf 774702708455473176) (lf 88521357631633) (lf 88521357631633)) (node (lf 33539064438813) (lf 936825693676134412) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 8117450174931155845132) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 1206988891270258698) (lf 3342663) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1384489) (lf 9664659568) (lf 1384489) (lf 1384489)) (node (lf 11806208974138999439392) (lf 1112503467907874848) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15369543845) (lf 7674638252865355120666) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704491033) (lf 3506553) (lf 5704491033) (lf 5704491033)) (node (lf 11879702695) (lf 810734802398773278) (lf 11879702695) (lf 11879702695)) (node (lf 13490512009) (lf 1071964475467087940) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 8781641061171104284708) (lf 2056437) (lf 2056437))) (node (node (lf 6241394717) (lf 878307491996762156) (lf 6241394717) (lf 6241394717)) (node (lf 1098981675520925874) (lf 135800423866400) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 114912656949392) (lf 8781388844198808289288) (lf 114912656949392) (lf 114912656949392)) (lf 16980598973))) (node (node (node (lf 1105927) (lf 3244321) (lf 1105927) (lf 1105927)) (node (lf 6644080675) (lf 1144000076923781148) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472891) (lf 1112485874513608718) (lf 139101174472891) (lf 139101174472891)) (node (lf 995415378645057692) (lf 7231844330904412749838) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 96217938927759) (lf 3473751) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716168319113) (lf 6641602569237720039448) (lf 101716168319113) (lf 101716168319113)) (node (lf 7121298999747529801888) (lf 891811143516471332) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15436906664) (lf 6493992592248802672672) (lf 15436906664) (lf 15436906664))) (node (node (lf 14429642899) (lf 107214061830190) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 864783495485456424) (lf 1450033) (lf 1450033)) (node (lf 876635) (lf 1071971072536854608) (lf 876635) (lf 876635)) (node (lf 8121131093) (lf 7305793462074738245692) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719763613) (lf 1035935128759353396) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023609) (lf 738665109102297096) (lf 2023609) (lf 2023609)) (node (lf 7852433477) (lf 7674737322161552801800) (lf 7852433477) (lf 7852433477)) (lf 17114816751))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 88253503491431971867082756) (lf 94567664582700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697964) (lf 720660610760835098) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555735073) (lf 8117360104038119899150) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 114909770817679) (lf 3424613) (lf 114909770817679) (lf 114909770817679)) (node (lf 1417261) (lf 6641584557038233780252) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 891809487940640816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 138553767592108) (lf 8117414157129253093408) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 12416458905) (lf 878300893584719896) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783085) (lf 9298023798844391161900) (lf 106114751783085) (lf 106114751783085)) (node (lf 13758931085) (lf 8781280757807751200776) (lf 13758931085) (lf 13758931085)) (node (lf 1040503) (lf 8117504250012521594950) (lf 1040503) (lf 1040503))) (node (node (lf 10551816850933027127318) (lf 107215269396544) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362543129) (lf 1112497968739041288) (lf 4362543129) (lf 4362543129)) (node (lf 1761431) (lf 6493947545257412608012) (lf 1761431) (lf 1761431)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 18144022470681) (lf 125357412614240) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325083) (lf 738667312688955404) (lf 12819325083) (lf 12819325083)) (node (lf 8255135771) (lf 6936768482219049484300) (lf 8255135771) (lf 8255135771))) (node (node (lf 6198790635083801870468) (lf 3522881) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154436131) (lf 1135012668878323776) (lf 3154436131) (lf 3154436131)) (node (lf 17114325179) (lf 846775146974248992) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 7231844337501482516506) (lf 15369789637) (lf 15369789637))) (node (node (lf 679955) (lf 3424627) (lf 679955) (lf 679955)) (node (lf 12685025453) (lf 864776897878818844) (lf 12685025453) (lf 12685025453)) (node (lf 44535120453641) (lf 1112503469786923068) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 7674692301558441803812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214830107) (lf 1135014318951071772) (lf 2214830107) (lf 2214830107)) (node (lf 1466531) (lf 954865383637680186) (lf 1466531) (lf 1466531)) (node (lf 16040714383) (lf 6936696422425988169736) (lf 16040714383) (lf 16040714383)) (lf 1144052860663316666))) (node (node (node (lf 2483134469) (lf 3490073) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910161) (lf 756690508969213980) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738221977629) (lf 990890333708189708) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 8781541968785162420236) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 774704907479523460) (lf 3244363) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339370061861) (lf 6346382606463792283672) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575601) (lf 1071944679626792992) (lf 12953575601) (lf 12953575601)) (node (lf 16040911075) (lf 7674692296060883664922) (lf 16040911075) (lf 16040911075))) (node (node (lf 10182981046451145162756) (lf 3375485) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 97318524477583) (lf 954849990474891294) (lf 97318524477583) (lf 97318524477583)) (node (lf 1646789) (lf 1112503470458011718) (lf 1646789) (lf 1646789)) (node (lf 2056439) (lf 8117414165925346115632) (lf 2056439) (lf 2056439))) (node (node (lf 4093878285) (lf 107213927350316) (lf 4093878285) (lf 4093878285)) (node (lf 516153) (lf 103366106472508) (lf 516153) (lf 516153)) (node (lf 14430150867) (lf 7674638242969750470664) (lf 14430150867) (lf 14430150867)) (lf 16980549821))) (node (node (node (lf 2617368583) (lf 3227941) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 86871083253790) (lf 1368227) (lf 1368227)) (node (lf 103916399599773) (lf 1112496869630050318) (lf 103916399599773) (lf 103916399599773)) (node (lf 1135028616360984732) (lf 8781370833098833657870) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 927828394321764486) (lf 3195229) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416589993) (lf 6862999526919656341528) (lf 12416589993) (lf 12416589993)) (node (lf 1630403) (lf 990882084149420068) (lf 1630403) (lf 1630403)) (node (lf 15302459560) (lf 7674584212968361459744) (lf 15302459560) (lf 15302459560))) (node (node (lf 1677910025) (lf 109964250185800) (lf 1677910025) (lf 1677910025)) (node (lf 35737416622121) (lf 9371729710346070769708) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679555) (lf 1071977669606621276) (lf 1679555) (lf 1679555)) (node (lf 8389566517) (lf 7674737350748855124028) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853224602) (lf 1144021519816441908) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564839) (lf 792708304630841352) (lf 1564839) (lf 1564839)) (node (lf 14832804037) (lf 8781587002582412951560) (lf 14832804037) (lf 14832804037)) (lf 2089151))) (node (node (node (lf 40134925950983) (lf 3359031) (lf 40134925950983) (lf 40134925950983)) (node (lf 88255274414894044026257412) (lf 837768496401563700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 806241100657721370) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401323032608) (lf 7674692289463813898254) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 114908697043081) (lf 3408231) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538124849165) (lf 7084324429206577840156) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 936847140595564592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929839) (lf 8117450185926272122912) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 32437673631771) (lf 107212585041944) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751766697) (lf 864786792409727022) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 6493893499862860808200) (lf 1695823) (lf 1695823)) (lf 2023655)) (node (node (lf 88521357615247) (lf 107215269593152) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 990866690986631176) (lf 8120639513) (lf 8120639513)) (node (lf 14430036119) (lf 7674539165976971395084) (lf 14430036119) (lf 14430036119)) (lf 3547567)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 53330676293663) (lf 125357412778084) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548349) (lf 846775145632071692) (lf 1548349) (lf 1548349)) (node (lf 14832853147) (lf 8117360102938608271372) (lf 14832853147) (lf 14832853147))) (node (node (lf 7379454317793767399558) (lf 3227973) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342766215) (lf 116557897007188) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 1112496870838009888) (lf 1581121) (lf 1581121)) (node (lf 2007269) (lf 8781370839695903424538) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 3309941) (lf 14161240211) (lf 14161240211)) (node (lf 11611185293) (lf 9298113862040845713436) (lf 11611185293) (lf 11611185293)) (node (lf 13490512069) (lf 1071960077420576828) (lf 13490512069) (lf 13490512069)) (node (lf 958515) (lf 7674728330355460833316) (lf 958515) (lf 958515))) (node (node (lf 1946378253) (lf 107212987826206) (lf 1946378253) (lf 1946378253)) (node (lf 3825639461) (lf 105561170116672) (lf 3825639461) (lf 3825639461)) (node (lf 1513262256791076936) (lf 8117288043145546956808) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1711436586065756252))) (node (node (node (lf 4630814725) (lf 3244315) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 864776900026302492) (lf 106113677861009) (lf 106113677861009)) (node (lf 95507501207548606221221916) (lf 806229005224329230) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839492374438441861148) (lf 5903651735997144842254) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 918828892453707908) (lf 3211601) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10920724719606218145800) (lf 6346391613663047041048) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559225) (lf 1112485875990003748) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 8117450182627737239578) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 11745419407) (lf 7379481348182792060968) (lf 11745419407) (lf 11745419407)) (node (lf 14027399305) (lf 1071965570347876403) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 8117450194722365145136) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397517) (lf 900827139535339566) (lf 88521223397517) (lf 88521223397517)) (node (lf 417815) (lf 639585917299965960) (lf 417815) (lf 417815)) (node (lf 14430134419) (lf 7305757404690416893960) (lf 14430134419) (lf 14430134419)) (lf 16980549853))) (node (node (node (lf 9597689991) (lf 3408169) (lf 9597689991) (lf 9597689991)) (node (lf 29139809902627) (lf 864783497096069160) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472885) (lf 936847138313863182) (lf 139101174472885) (lf 139101174472885)) (node (lf 17114521759) (lf 7305649321597894688782) (lf 17114521759) (lf 17114521759))) (node (node (lf 79724190736521) (lf 3318163) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550791341) (lf 9297996766251510611992) (lf 12550791341) (lf 12550791341)) (node (lf 55531042054213) (lf 1071955128611618852) (lf 55531042054213) (lf 55531042054213)) (node (lf 16980418765) (lf 7231916398394055458848) (lf 16980418765) (lf 16980418765))) (node (node (lf 3825410057) (lf 125357412974692) (lf 3825410057) (lf 3825410057)) (node (lf 62125695672361) (lf 810742497369554988) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794243) (lf 5903588682303826657288) (lf 1794243) (lf 1794243)) (node (lf 16980549861) (lf 8781587031169715273788) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 107214866743354) (lf 1302559) (lf 1302559)) (node (lf 2023575) (lf 846775145363636232) (lf 2023575) (lf 2023575)) (node (lf 1761367) (lf 6493893502061884063756) (lf 1761367) (lf 1761367)) (lf 17047716032))) (node (node (node (lf 9740205152082650513412) (lf 3522871) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 125905692598437) (lf 98965710962740) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341807) (lf 936833390257528858) (lf 4228341807) (lf 4228341807)) (node (lf 6913024035) (lf 7674728318260832927758) (lf 6913024035) (lf 6913024035))) (node (node (lf 97317584773257) (lf 3539303) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686285) (lf 6862999529118679597084) (lf 11879686285) (lf 11879686285)) (node (lf 98530627489893313900199942) (lf 990890336124108848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856700463) (lf 8781541979780278698016) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85232590957988797898440714) (lf 1135014318682636312) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864788446912544936) (lf 837768493180338228) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449731143) (lf 8117206978352254140424) (lf 7449731143) (lf 7449731143)) (lf 206716307161144)) (node (node (lf 105014166282383) (lf 1026930679290298440) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 1071955126732570632) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 6936696424625011425292) (lf 14295834777) (lf 14295834777)) (lf 3490055))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 286725) (lf 286725)) (node (lf 105014032031887) (lf 1144024269602144328) (lf 105014032031887) (lf 105014032031887)) (node (lf 11584834534455804051482) (lf 1112467182681440268) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14362935448) (lf 8781370831999322030092) (lf 14362935448) (lf 14362935448))) (node (node (lf 110510650499207) (lf 3195197) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412490009117514285188) (lf 1035930178541109306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 738678303241830432) (lf 8523341855) (lf 8523341855)) (node (lf 1876069) (lf 8781541969884674048014) (lf 1876069) (lf 1876069))) (node (node (lf 7674566190327676371080) (lf 3309935) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992653) (lf 810733702350274588) (lf 12684992653) (lf 12684992653)) (node (lf 7896134315035445444742) (lf 882808893070671932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110621361578709332299202606) (lf 7231916400593078714404) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073901723) (lf 954870333855924252) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466419) (lf 954862083492184116) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 7231817306008113594376) (lf 16040730831) (lf 16040730831)) (lf 8523833403))) (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10625756950164884652056) (lf 138551552344176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504365) (lf 891789696731340812) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 8117414146134136815628) (lf 16846119067) (lf 16846119067))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 15503581351) (lf 138548129792096) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568160) (lf 936836688792412192) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15369543845) (lf 6936768489915630878746) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704491027) (lf 3424633) (lf 5704491027) (lf 5704491027)) (node (lf 61026049777679) (lf 774706003769131038) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 990899682174271556) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 8781541981979301953572) (lf 811059) (lf 811059))) (node (node (lf 51131384569883) (lf 1144021519011135528) (lf 51131384569883) (lf 51131384569883)) (node (lf 134702591025317) (lf 8053981280) (lf 134702591025317) (lf 134702591025317)) (node (lf 941365585509941392) (lf 7305649318299359805448) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980599005))) (node (node (node (lf 13221601413) (lf 3490079) (lf 13221601413) (lf 13221601413)) (node (lf 864779649611399312) (lf 85771571560476) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115557187765) (lf 806234502782550030) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053717661) (lf 6051252710184853962766) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 9961593105864873598986) (lf 3359063) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11342766217) (lf 711652312061558808) (lf 11342766217) (lf 11342766217)) (node (lf 12953526449) (lf 882795694904606756) (lf 12953526449) (lf 12953526449)) (node (lf 15503794345) (lf 8117504225823265783834) (lf 15503794345) (lf 15503794345))) (node (node (lf 10671562903) (lf 107212988088350) (lf 10671562903) (lf 10671562903)) (node (lf 131403384938639) (lf 810740299420041256) (lf 131403384938639) (lf 131403384938639)) (node (lf 647179) (lf 990906275217506384) (lf 647179) (lf 647179)) (node (lf 2007157) (lf 8117504237917893689392) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730843) (lf 954870335466537012) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564857) (lf 720650710592782344) (lf 1564857) (lf 1564857)) (node (lf 5704933445) (lf 7674728314962298044424) (lf 5704933445) (lf 5704933445)) (lf 14093884496544902529086))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 55528357437477) (lf 900814493138354220) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971869) (lf 1071934784022142990) (lf 139100905971869) (lf 139100905971869)) (node (lf 139652608147614) (lf 7231916388498450808846) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 97316511015049) (lf 3539297) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483674284) (lf 83570937692184) (lf 12483674284) (lf 12483674284)) (node (lf 11953940565910645915652) (lf 882803945067020336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16913301676) (lf 7231970441589584003104) (lf 16913301676) (lf 16913301676))) (node (node (lf 10268893321) (lf 139651064135806) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333678124) (lf 9297996777246626889772) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027432077) (lf 7305541231908302716936) (lf 14027432077) (lf 14027432077)) (node (lf 16443416757) (lf 8117504248913009967172) (lf 16443416757) (lf 16443416757))) (node (node (lf 34636696870927) (lf 1135014320964337722) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825639449) (lf 1112496869227397128) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 8117206980551277395980) (lf 14430134471) (lf 14430134471)) (lf 3162371)))) (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 12819095695) (lf 116561319755860) (lf 12819095695) (lf 12819095695)) (node (lf 12685107355) (lf 1112477078286237708) (lf 12685107355) (lf 12685107355)) (node (lf 8255152219) (lf 7674584201973245181964) (lf 8255152219) (lf 8255152219))) (node (node (lf 92919001391241) (lf 3375425) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782947) (lf 1026926277821235264) (lf 2751782947) (lf 2751782947)) (node (lf 17114341567) (lf 806241101060374560) (lf 17114341567) (lf 17114341567)) (node (lf 1603345245797105700) (lf 6051252716781923729434) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 7674638256168252833928) (lf 3482023) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 7822284264148849655836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 936852081955274803) (lf 1646665) (lf 1646665)) (node (lf 139654017433774) (lf 8781442902787499622436) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417811) (lf 864793389479493690) (lf 417811) (lf 417811)) (node (lf 13893165199) (lf 8781343808202534502408) (lf 13893165199) (lf 13893165199)) (lf 17114816731))) (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910173) (lf 810731505474502680) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 936847138179645452) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555816989) (lf 8781532961585907662860) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 9887652997285959254020) (lf 3539273) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26940786663461) (lf 138548129792112) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421857) (lf 990879885126164512) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 8117360110635189665818) (lf 1892455) (lf 1892455))) (node (node (lf 5704687641) (lf 3539321) (lf 5704687641) (lf 5704687641)) (node (lf 12819243183) (lf 837756400163045406) (lf 12819243183) (lf 12819243183)) (node (lf 14027399365) (lf 1112519962998456388) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 7231970450385677025328) (lf 2007267) (lf 2007267))) (node (node (lf 33537319477261) (lf 900827139401121836) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098979476296319140) (lf 135801497608240) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728595) (lf 6936768480020026228744) (lf 1728595) (lf 1728595)) (lf 139105067049149))) (node (node (node (lf 1006706695) (lf 3277089) (lf 1006706695) (lf 1006706695)) (node (lf 11208532131) (lf 756691608480841758) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 846754799298174990) (lf 103916399665325) (lf 103916399665325)) (node (lf 1135028616763703452) (lf 7305631307199385174030) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 113810124972175) (lf 3490135) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416524453) (lf 774702705234247704) (lf 12416524453) (lf 12416524453)) (node (lf 565315) (lf 936838887815667748) (lf 565315) (lf 565315)) (node (lf 126459139653800) (lf 6936714450018637217824) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 14429708439) (lf 107214464483380) (lf 14429708439) (lf 14429708439)) (node (lf 26941189365801) (lf 954855486422417448) (lf 26941189365801) (lf 26941189365801)) (node (lf 745483) (lf 1071971068510322768) (lf 745483) (lf 745483)) (node (lf 8121131061) (lf 7674728343549600366652) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730829) (lf 107214464221236) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564851) (lf 806234502379896840) (lf 1564851) (lf 1564851)) (node (lf 12544308438262509879364) (lf 8117459179931387346952) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2089211))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414894044227608610) (lf 1144008873016803372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697948) (lf 1112477079225761818) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 193520556802128) (lf 8781442890692871716878) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 114910844559503) (lf 3457381) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538393350181) (lf 7084306414808068325404) (lf 33538393350181) (lf 33538393350181)) (node (lf 7822338331541218279556) (lf 891811144321777712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 138553767592108) (lf 8781496943784004911136) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 12416393353) (lf 878304192119652376) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783081) (lf 963864885774172204) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810637) (lf 5682236760618164142088) (lf 1810637) (lf 1810637)) (node (lf 974951) (lf 8781587036667273412678) (lf 974951) (lf 974951))) (node (node (lf 10551816850933027127310) (lf 1026927930309902400) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8120705081) (lf 936823494652878856) (lf 8120705081) (lf 8120705081)) (node (lf 14430036119) (lf 6936669403027247153164) (lf 14430036119) (lf 14430036119)) (lf 3260675)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 53328528793629) (lf 13087211616) (lf 53328528793629) (lf 53328528793629)) (node (lf 16845889723) (lf 1112479277309526028) (lf 16845889723) (lf 16845889723)) (node (lf 1810651) (lf 7231916387398939181068) (lf 1810651) (lf 1810651))) (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154436103) (lf 109960827240520) (lf 3154436103) (lf 3154436103)) (node (lf 12819226783) (lf 882793492458659872) (lf 12819226783) (lf 12819226783)) (node (lf 15369789605) (lf 7305631313796454940698) (lf 15369789605) (lf 15369789605))) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 11879686285) (lf 9298023790048298139676) (lf 11879686285) (lf 11879686285)) (node (lf 44535120437257) (lf 990895278289027123) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 8117414159328276348964) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 18143888236557) (lf 900827138461597726) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466515) (lf 102262635233338) (lf 1466515) (lf 1466515)) (node (lf 1712209) (lf 7231844327605877866504) (lf 1712209) (lf 1712209)) (lf 2072701))) (node (node (node (lf 4630618117) (lf 3522841) (lf 4630618117) (lf 4630618117)) (node (lf 88521223381137) (lf 774704907478728732) (lf 88521223381137) (lf 88521223381137)) (node (lf 68723839311925) (lf 1112510063635562508) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 8117504218126684389388) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 918820095555379332) (lf 3260747) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26940786647049) (lf 6641530511643681980440) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575585) (lf 1071944680231256096) (lf 12953575585) (lf 12953575585)) (node (lf 15504007367) (lf 8117414153830718210074) (lf 15504007367) (lf 15504007367))) (node (node (lf 10182981059645553180690) (lf 3391869) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 105015240155279) (lf 86868935573534) (lf 105015240155279) (lf 105015240155279)) (node (lf 13490495625) (lf 990900775847247923) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 8781496952580097933360) (lf 2023603) (lf 2023603))) (node (node (lf 6241361933) (lf 107213927415852) (lf 6241361933) (lf 6241361933)) (node (lf 466967) (lf 135804450734131) (lf 466967) (lf 466967)) (node (lf 14698586323) (lf 8117360100739585015816) (lf 14698586323) (lf 14698586323)) (lf 2072797))) (node (node (node (lf 4764852231) (lf 3260709) (lf 4764852231) (lf 4764852231)) (node (lf 1859747) (lf 774711504548495400) (lf 1859747) (lf 1859747)) (node (lf 139100906021021) (lf 891811142040076302) (lf 139100906021021) (lf 139100906021021)) (node (lf 17114554583) (lf 6493992582353198022670) (lf 17114554583) (lf 17114554583))) (node (node (lf 927837190414786694) (lf 3244381) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11879653513) (lf 810731502253277208) (lf 11879653513) (lf 11879653513)) (node (lf 1728707) (lf 990890335318802468) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 8117306070738196004896) (lf 7449960547) (lf 7449960547))) (node (node (lf 18143619768329) (lf 116561319952468) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 6862999537914772619308) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794253) (lf 1112519964609069148) (lf 1794253) (lf 1794253)) (node (lf 7852564565) (lf 8117459208518689669180) (lf 7852564565) (lf 7852564565))) (node (node (lf 8117414157133615939724) (lf 878307492936286266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564823) (lf 806241099449761800) (lf 1564823) (lf 1564823)) (node (lf 16443482325) (lf 8781641045777941495816) (lf 16443482325) (lf 16443482325)) (lf 17114718399))) (node (node (node (lf 40134926082057) (lf 3424567) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044227608580) (lf 864790094165835828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592303) (lf 846761396367941658) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 8117414147233648443406) (lf 6913040483) (lf 6913040483))) (node (node (lf 97317584773261) (lf 3424615) (lf 97317584773261) (lf 97317584773261)) (node (lf 1351112876781576228) (lf 7822194192156302082076) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 1630279) (lf 936845487502917680) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 8781532972581023940640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85231410240267290920763402) (lf 1026927927625547800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97318390276241) (lf 864786794020339758) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465223) (lf 7231763262812585050120) (lf 5436465223) (lf 5436465223)) (lf 2023639)) (node (node (lf 10805829787) (lf 1135014321366990912) (lf 10805829787) (lf 10805829787)) (node (lf 12953526453) (lf 990890333439754248) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 8117261023746805940236) (lf 14430150857) (lf 14430150857)) (lf 3358983)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 1144039662764933220) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026805) (lf 882782497342382092) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794259) (lf 8781442889593360089100) (lf 1794259) (lf 1794259))) (node (node (lf 7379454317793767399556) (lf 3260741) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15503532199) (lf 1135023663994601556) (lf 15503532199) (lf 15503532199)) (node (lf 35738356260913) (lf 891800691847618592) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876165) (lf 7231862351899992031258) (lf 1876165) (lf 1876165))) (node (node (lf 945853788618670227) (lf 3342709) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12684992653) (lf 1134992876326813724) (lf 12684992653) (lf 12684992653)) (node (lf 13490512069) (lf 891820490371940420) (lf 13490512069) (lf 13490512069)) (node (lf 1007715) (lf 8117450188125295378468) (lf 1007715) (lf 1007715))) (node (node (lf 4093878299) (lf 878304193193394216) (lf 4093878299) (lf 4093878299)) (node (lf 4094074917) (lf 1135012667535917120) (lf 4094074917) (lf 4094074917)) (node (lf 1513271052884099144) (lf 8781370829800298774536) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1711436586065756220))) (node (node (node (lf 9463472261) (lf 3277083) (lf 9463472261) (lf 9463472261)) (node (lf 725166411895472272) (lf 900805697045331996) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 95509714830349899919687708) (lf 720654009127665678) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 12839492372788973043740) (lf 6493947546356924235790) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 1171471) (lf 3244369) (lf 1171471) (lf 1171471)) (node (lf 92919941079177) (lf 6641539518842936737816) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115557105825) (lf 846766893926080548) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 8781532969282489057306) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1677910023) (lf 3359103) (lf 1677910023) (lf 1677910023)) (node (lf 16040452263) (lf 6862999535715749363752) (lf 16040452263) (lf 16040452263)) (node (lf 14027399305) (lf 1071965574978715718) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 8781532981377116962864) (lf 1859795) (lf 1859795))) (node (node (lf 103914654638235) (lf 1135014320159031342) (lf 103914654638235) (lf 103914654638235)) (node (lf 516135) (lf 806222407751811080) (lf 516135) (lf 516135)) (node (lf 14698569875) (lf 7674692286165279014920) (lf 14698569875) (lf 14698569875)) (lf 16980549821))) (node (node (node (lf 10134560903) (lf 3424553) (lf 10134560903) (lf 10134560903)) (node (lf 55528088969251) (lf 900812294115098664) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557073053) (lf 936826795805245454) (lf 106115557073053) (lf 106115557073053)) (node (lf 17114456223) (lf 7674584203072756809742) (lf 17114456223) (lf 17114456223))) (node (node (lf 88520417992845) (lf 3375457) (lf 88520417992845) (lf 88520417992845)) (node (lf 12550774947) (lf 864774697781821464) (lf 12550774947) (lf 12550774947)) (node (lf 11953940565910847266882) (lf 846773490995847216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16980418733) (lf 7305703374689027883040) (lf 16980418733) (lf 16980418733))) (node (node (lf 31338296188937) (lf 126456924602470) (lf 31338296188937) (lf 31338296188937)) (node (lf 62126769446957) (lf 810742498443296812) (lf 62126769446957) (lf 62126769446957)) (node (lf 119860593524930) (lf 6051162634893771505672) (lf 119860593524930) (lf 119860593524930)) (node (lf 16980549845) (lf 8781641074365243818044) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 1026927929907249210) (lf 18144022454287) (lf 18144022454287)) (node (lf 9076653869361316282518) (lf 1112492471180820488) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1540295949585891398) (lf 6936615359831718608908) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 17047716032))) (node (node (node (lf 79791760605869319544422404) (lf 3359035) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229469349) (lf 98965711093812) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341791) (lf 936847139119169562) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 8117450176030667472910) (lf 15504023779) (lf 15504023779))) (node (node (lf 114909770817673) (lf 3391851) (lf 114909770817673) (lf 114909770817673)) (node (lf 1450157) (lf 7084360458003596869660) (lf 1450157) (lf 1450157)) (node (lf 98531217785703672605851654) (lf 1112510066051481648) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 8117504229121800667168) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 102815008792731) (lf 878300893853155356) (lf 102815008792731) (lf 102815008792731)) (node (lf 797232803100295312) (lf 864790090944610356) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5302181903) (lf 8781289765007005958152) (lf 5302181903) (lf 5302181903)) (lf 2056315)) (node (node (lf 10805829775) (lf 1035937878545055816) (lf 10805829775) (lf 10805829775)) (node (lf 12953526425) (lf 1112519958971924488) (lf 12953526425) (lf 12953526425)) (node (lf 14363033800) (lf 7231844329804901122060) (lf 14363033800) (lf 14363033800)) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 155655) (lf 155655)) (node (lf 10671579279) (lf 116561319559252) (lf 10671579279) (lf 10671579279)) (node (lf 11585104751533025091634) (lf 806229005090111500) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14228717720) (lf 6493992581253686394892) (lf 14228717720) (lf 14228717720))) (node (node (lf 84122371432581) (lf 3277117) (lf 84122371432581) (lf 84122371432581)) (node (lf 8412526037914533249156) (lf 102264246042682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 806234503990509600) (lf 12953575611) (lf 12953575611)) (node (lf 55531981545509) (lf 8117504219226196017166) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 7674638247921714299016) (lf 3375473) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1548461) (lf 810733702887145500) (lf 1548461) (lf 1548461)) (node (lf 8486430125394151096454) (lf 1112496872717058108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 7305703376888051138596) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 837756402579759250) (lf 963877533110681628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 434227) (lf 1035926877187604532) (lf 434227) (lf 434227)) (node (lf 14027448463) (lf 7305604282303086018568) (lf 14027448463) (lf 14027448463)) (lf 17114833147))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225564) (lf 138551552344184) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504349) (lf 891811141905858572) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 7305793435686459179020) (lf 1810525) (lf 1810525))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15503515783) (lf 125353990160484) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779502624) (lf 936847139521822752) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443547845) (lf 7231916395095520575514) (lf 16443547845) (lf 16443547845))) (node (node (lf 5704687635) (lf 3449251) (lf 5704687635) (lf 5704687635)) (node (lf 61027123585039) (lf 774706005379743774) (lf 61027123585039) (lf 61027123585039)) (node (lf 1646791) (lf 1112510067393658948) (lf 1646791) (lf 1646791)) (node (lf 111830139851395718072385586) (lf 8117504231320823922724) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214830093) (lf 878300894926897196) (lf 2214830093) (lf 2214830093)) (node (lf 846777897163571364) (lf 135798813253640) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 114912791199888) (lf 7674584199774221926408) (lf 114912791199888) (lf 114912791199888)) (lf 16980598973))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 85771571626012) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 792711603165724686) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053652125) (lf 6493974567954688507918) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 81605370723245044522893318) (lf 3408215) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318121808009) (lf 9297870665461944008728) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526433) (lf 1112496871106445348) (lf 12953526433) (lf 12953526433)) (node (lf 15369576617) (lf 8781587012478017601562) (lf 15369576617) (lf 15369576617))) (node (node (lf 10268893319) (lf 107213659177000) (lf 10268893319) (lf 10268893319)) (node (lf 131404458745999) (lf 7084387486198430908456) (lf 131404458745999) (lf 131404458745999)) (node (lf 745539) (lf 1112510068198965328) (lf 745539) (lf 745539)) (node (lf 8389599349) (lf 8781587024572645507120) (lf 8389599349) (lf 8389599349))) (node (node (lf 103914654638221) (lf 107214464090164) (lf 103914654638221) (lf 103914654638221)) (node (lf 1515687) (lf 806232303356608520) (lf 1515687) (lf 1515687)) (node (lf 64327672045637) (lf 8117450172732132589576) (lf 64327672045637) (lf 64327672045637)) (lf 1720444884832141374))) (node (node (node (lf 13355835527) (lf 3440943) (lf 13355835527) (lf 13355835527)) (node (lf 55528894308389) (lf 94567664451628) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905906333) (lf 720660606197432346) (lf 139100905906333) (lf 139100905906333)) (node (lf 139652339712158) (lf 7305703364793423233038) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 114908697059465) (lf 3375461) (lf 114908697059465) (lf 114908697059465)) (node (lf 12483657890) (lf 6346391615862070296604) (lf 12483657890) (lf 12483657890)) (node (lf 117111747289221) (lf 882802291974373424) (lf 117111747289221) (lf 117111747289221)) (node (lf 15302492332) (lf 7305757417884556427296) (lf 15302492332) (lf 15302492332))) (node (node (lf 101715631349897) (lf 878287699444989976) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124835161333678120) (lf 7379562415175108132908) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14832738501) (lf 7674476113383164837896) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 8781587035567761784900) (lf 2023543) (lf 2023543))) (node (node (lf 86440483642843358226989070) (lf 900827140743299136) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8120639541) (lf 891787497708085256) (lf 8120639541) (lf 8120639541)) (node (lf 14430134423) (lf 8781289767206029213708) (lf 14430134423) (lf 14430134423)) (lf 3195139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16845873339) (lf 738667308125552652) (lf 16845873339) (lf 16845873339)) (node (lf 6241869851) (lf 8117306059743079727116) (lf 6241869851) (lf 6241869851))) (node (node (lf 110511187435657) (lf 3440961) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154452519) (lf 105562780860480) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 1112485875721568288) (lf 12819325103) (lf 12819325103)) (node (lf 1603345245796859940) (lf 6493974574551758274586) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 864776896805077020) (lf 11879686309) (lf 11879686309)) (node (lf 44535120453701) (lf 936852088599216188) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712428351662) (lf 7231970443788607258660) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983952621714) (lf 107212853608476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482931) (lf 864793391090106426) (lf 1482931) (lf 1482931)) (node (lf 1958095) (lf 6051252706886319079432) (lf 1958095) (lf 1958095)) (lf 17114816699))) (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 837753103238774808) (lf 88521357598865) (lf 88521357598865)) (node (lf 68723570860061) (lf 936825696293617676) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398294557) (lf 7674737324360576057356) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 86321394720901) (lf 3162443) (lf 86321394720901) (lf 86321394720901)) (node (lf 22542605918217) (lf 139647641436272) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575613) (lf 990890335050367008) (lf 12953575613) (lf 12953575613)) (node (lf 61029808365639) (lf 8781442897289941483546) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 5704687645) (lf 3187075) (lf 5704687645) (lf 5704687645)) (node (lf 11879702671) (lf 864777997927317534) (lf 11879702671) (lf 11879702671)) (node (lf 14027399365) (lf 936857586157355078) (lf 14027399365) (lf 14027399365)) (node (lf 2007251) (lf 7305757426680649449520) (lf 2007251) (lf 2007251))) (node (node (lf 51129505521677) (lf 954870334929666092) (lf 51129505521677) (lf 51129505521677)) (node (lf 1098981675319574692) (lf 98418102820912) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167571) (lf 7231916385199915925512) (lf 5839167571) (lf 5839167571)) (lf 2072821))) (node (node (node (lf 4764803079) (lf 3326241) (lf 4764803079) (lf 4764803079)) (node (lf 1351843) (lf 837756401773658142) (lf 1351843) (lf 1351843)) (node (lf 103916399665309) (lf 846775145766289422) (lf 103916399665309) (lf 103916399665309)) (node (lf 1135028616763637916) (lf 7674566188674247294990) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 113811198713999) (lf 3539287) (lf 113811198713999) (lf 113811198713999)) (node (lf 11342749833) (lf 774702706307989528) (lf 11342749833) (lf 11342749833)) (node (lf 581699) (lf 936847139790258212) (lf 581699) (lf 581699)) (node (lf 126459139653800) (lf 7231862355198526914592) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 7895918115861830975622) (lf 107214867136570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622125) (lf 92367030583336) (lf 35737416622125) (lf 35737416622125)) (node (lf 12175328519692063621130) (lf 1112519963803762768) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8389566565) (lf 8117450201319434911804) (lf 8389566565) (lf 8389566565))) (node (node (lf 846764701413228684) (lf 107214464286772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1466535) (lf 738665113665699848) (lf 1466535) (lf 1466535)) (node (lf 14832804051) (lf 8781541966586139164680) (lf 14832804051) (lf 14832804051)) (lf 2089199))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 810743600102408238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401632412) (lf 738675004706947098) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 193520556802080) (lf 7231970431693979353102) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 88520417976457) (lf 3506533) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941055082509) (lf 6641602571436743295004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 891809491229130800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1957999) (lf 7305793446681575456800) (lf 1957999) (lf 1957999))) (node (node (lf 828750302635278472) (lf 900827138058944536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318524493969) (lf 963864886311043116) (lf 97318524493969) (lf 97318524493969)) (node (lf 14832738445) (lf 5903597689503081414664) (lf 14832738445) (lf 14832738445)) (node (lf 974935) (lf 8781641079862801956934) (lf 974935) (lf 974935))) (node (node (lf 10551816850933027094542) (lf 105560633008192) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 3825541145) (lf 936847137911209992) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 7231817308207136849932) (lf 14430134471) (lf 14430134471)) (lf 3326211)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 35736342749209) (lf 138551552344160) (lf 35736342749209) (lf 35736342749209)) (node (lf 16845856923) (lf 806241099718197260) (lf 16845856923) (lf 16845856923)) (node (lf 14832853203) (lf 7305703363693911605260) (lf 14832853203) (lf 14832853203))) (node (node (lf 7379454313395251101828) (lf 3178821) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6912598055) (lf 109960827371592) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 882803943993278496) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 7674566195271317061658) (lf 15369789637) (lf 15369789637))) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 954848890426392604) (lf 103915460010125) (lf 103915460010125)) (node (lf 1477224663142154248) (lf 990895284127760444) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 202317723713584) (lf 8781496945983028166692) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 33537319477275) (lf 954870333990141982) (lf 33537319477275) (lf 33537319477275)) (node (lf 1482805) (lf 1135009369001033786) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 7305631303900850290696) (lf 62128917192777) (lf 62128917192777)) (lf 68727731888189))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (node (lf 106113677893785) (lf 810733704497758236) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 1071933684510515212) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556701) (lf 8781587004781436207116) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 918828891648401540) (lf 3342667) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31338833158153) (lf 702645111196188696) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 792723697793630244) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 7305793443383040573466) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981059645553131524) (lf 3416479) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131404458762415) (lf 86869472444446) (lf 131404458762415) (lf 131404458762415)) (node (lf 13490495625) (lf 990900781685899334) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 7305793455477668479024) (lf 2056419) (lf 2056419))) (node (node (lf 6241624093) (lf 1135014320024813612) (lf 6241624093) (lf 6241624093)) (node (lf 516147) (lf 806221308240166920) (lf 516147) (lf 516147)) (node (lf 14295916691) (lf 8781442887394336833544) (lf 14295916691) (lf 14295916691)) (lf 2072765))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 810740301567524904) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 1112497969141694478) (lf 106115557138605) (lf 106115557138605)) (node (lf 17114554527) (lf 6936714440123032567822) (lf 17114554527) (lf 17114554527))) (node (node (lf 927837191354318991) (lf 3277149) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524425) (lf 9297969744653746339864) (lf 12416524425) (lf 12416524425)) (node (lf 1859779) (lf 1112510065246175268) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 8781388857392947822624) (lf 8255299691) (lf 8255299691))) (node (node (lf 2214797321) (lf 117660831580246) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446959) (lf 7084360466799689891884) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695939) (lf 5239505895649074839560) (lf 1695939) (lf 1695939)) (node (lf 7852564533) (lf 8781541995173441486908) (lf 7852564533) (lf 7852564533))) (node (node (lf 990895282651873420) (lf 900827140340645946) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2023615) (lf 1112485874110955528) (lf 2023615) (lf 2023615)) (node (lf 16443416773) (lf 5903597691702104670220) (lf 16443416773) (lf 16443416773)) (lf 17114833089))) (node (node (node (lf 9740061028098481635332) (lf 3473719) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 99517145063587) (lf 900818891184865332) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592287) (lf 846775146571595802) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 8781496933888400261134) (lf 6778806307) (lf 6778806307))) (node (node (lf 114909770817677) (lf 3457383) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879686309) (lf 774704905331245084) (lf 11879686309) (lf 11879686309)) (node (lf 56630687899719) (lf 1112503468981616688) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 7674737335355692335136) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85232590831888008332066826) (lf 107212585173016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751766673) (lf 95665565466670) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 7305550239107557474312) (lf 7449747535) (lf 7449747535)) (lf 206716307161204)) (node (node (lf 88521357582479) (lf 954873085252239432) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 1112510063367127048) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 6051252709085342334988) (lf 14430150809) (lf 14430150809)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 53330676293661) (lf 126456924405862) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026797) (lf 882803942651101196) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056411) (lf 7231970430594467725324) (lf 2056411) (lf 2056411))) (node (node (lf 106507) (lf 3293509) (lf 106507) (lf 106507)) (node (lf 11745419427) (lf 117657408634966) (lf 11745419427) (lf 11745419427)) (node (lf 35738222010417) (lf 891811143248035872) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876133) (lf 7305649328194964455450) (lf 1876133) (lf 1876133))) (node (node (lf 1946361875) (lf 3252619) (lf 1946361875) (lf 1946361875)) (node (lf 1433647) (lf 7822176178857304195102) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 1112497972765573188) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007699) (lf 8781532974780047196196) (lf 1007699) (lf 1007699))) (node (node (lf 6241361947) (lf 900827139132686376) (lf 6241361947) (lf 6241361947)) (node (lf 7852171301) (lf 1144019866924875840) (lf 7852171301) (lf 7852171301)) (node (lf 1513271053890756686) (lf 6493992579054663139336) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 14020088513050675216444))) (node (node (node (lf 11074084997) (lf 3326235) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745649816) (lf 954848892573876252) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899919622172) (lf 720654013691068430) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492374438441811996) (lf 7674539167076483022862) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 9961448981879698046982) (lf 3293521) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11342766245) (lf 7084261376612771282968) (lf 11342766245) (lf 11342766245)) (node (lf 12953559217) (lf 846775147242684452) (lf 12953559217) (lf 12953559217)) (node (lf 9076870067985174806694) (lf 7674737332057157451802) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 12819226767) (lf 7084360464600666636328) (lf 12819226767) (lf 12819226767)) (node (lf 1646729) (lf 1112519963132674118) (lf 1646729) (lf 1646729)) (node (lf 1859763) (lf 7674737344151785357360) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 878304193998700596) (lf 121506840682651) (lf 121506840682651)) (node (lf 516119) (lf 1112467182413004808) (lf 516119) (lf 516119)) (node (lf 8043744303020015894674) (lf 8117414143935113560072) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104664395965))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (node (lf 29140078338083) (lf 783720902826508332) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472877) (lf 1112503466699915278) (lf 139101174472877) (lf 139101174472877)) (node (lf 139652608213198) (lf 8117306060842591354894) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 97316511015053) (lf 3440993) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550791331) (lf 864774699392434200) (lf 12550791331) (lf 12550791331)) (node (lf 11953868501719538221060) (lf 846775148047990832) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15369609389) (lf 7674638256163890004000) (lf 15369609389) (lf 15369609389))) (node (node (lf 10330428900450345598984) (lf 13087408240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62126769446953) (lf 9297969755648862617644) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027432133) (lf 6493884492663606050824) (lf 14027432133) (lf 14027432133)) (node (lf 16980549813) (lf 7674737355146901635140) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 1035935129162006586) (lf 18144022421519) (lf 18144022421519)) (node (lf 1515577) (lf 882780298319126536) (lf 1515577) (lf 1515577)) (node (lf 1540295949585891350) (lf 7231763265011608305676) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17047716032))) (node (node (node (lf 9740205152083657170950) (lf 3440955) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 125906229502117) (lf 864793392700719162) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 1112503467505221658) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 8781532962685419290638) (lf 15369789603) (lf 15369789603))) (node (node (lf 114910844559497) (lf 3441003) (lf 114910844559497) (lf 114910844559497)) (node (lf 12684992677) (lf 7379508363183486566428) (lf 12684992677) (lf 12684992677)) (node (lf 98531217821732469624815622) (lf 1071953475719815216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110621361578709332567834702) (lf 8781587015776552484896) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 120407194837147) (lf 878304192388087836) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446912544912) (lf 9298023803242437673012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731087) (lf 5903651732698609958920) (lf 7449731087) (lf 7449731087)) (lf 8523849851)) (node (node (lf 12819112095) (lf 109964249923656) (lf 12819112095) (lf 12819112095)) (node (lf 12416524441) (lf 639588116323221516) (lf 12416524441) (lf 12416524441)) (node (lf 117661972889752) (lf 7305631306099873546252) (lf 117661972889752) (lf 117661972889752)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p44826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ac0dc81a51bd144ae70181a11d3144a61c88418a24f0d0c1714837906e04cc4978820a24b12841b251238c4241da890c301223f093c17348f5924e23d288ec1b3036e38d288dc7cf0fc144660a88132a22f16cc3a1491192221c9a88ac01b050943861a190e0908b238c422511380421572888c50d0da5443e46988baa21b074c05a510b8f2a4392884c13310471ffc040c931104501fe040800100fd441e29c85a8a207157c881510587aa132a881c52d0b414406201843aa1ff04dc87ec91f104943ee49288dea1f320dc49788969193249c46450f78bea198287ac24f050d43ce26b855ca1e3016c07380d2a1df016c06d80d4a1db0d0c38650eb8c2a193a874c05b007a036c04b50e78c36193a427c88b109d43963e787d8a1c7128411350e185d2006c06c50dfa0de1f8a86ec40305d1436e26880410a6a13ba86cc207039d435e0fa9092a1ab044409850d38c3e1572868c40305cd433e310818aa19b1f5433250cb8a7a16a2864c7cf0e19429e02190a6a18f1574862c4d70e85430e1ce8442a1830c047f250bf849e0b8285ec24f050142d60dd90b5016922164988884a1770ff426550b9a0de090a85bc1fd01a542d62aa8188a167006c17450b180260632857c561203942b62e0863ca14b010c12790a4a15718840c748879206221a409c88b102542a62e9864aa06f006c06a45458a8a150c81b50a7860202ea426c9031099234e49888d2a1230374848801101a542961808280a147035c850c0d9213f016c086509d8c2a41da84dc3431fc9426602d80db01a5425e268856b008a1a94277509580b6038c06950938c420622848c56f01ba423e0e480b4a11b00a4054508b90da22fa844c7750ee2197a843c33b04a60b8a842c24f0049420e19c80d4a10300a403d507f881a062a83ec19520aa0444817483d920620f283dc24f05d141e60fe90778f9e19923d9c04101311e9e3d387b30e8541d60b58604a0e70bfc838c24f050941be25a84c707b941b62a9906b872a0e4c0125069856a09aa20ac4150f25419e35b851d0a0d41961a180d8a0c70544110809905560da2830c34301a921b646d886ca0bf07f4330505d918223642cd85430c7140ae01a902aa0b7004c82cc5710175415e2b6855ca0ab027c01881a7014d414e0fb81fb07b93dce1488f72a0a315ac05d4667808e13c2331c6670ab2198a827c38f07f20eaa826c079102b205449787fca09737e40d18ee0916f22dc2a75049913222ea823c035208b02a42cd90439026222c46050418152203403d8801923e2002805c5c10c9124f6805893ca07f06bc7564409871205cc204503d8712102281dc3c9078a083a81cc93f127940de0888176a06b40a40545033902e22664988898a063174c276502f82ee40b67c88808a057029c26f90299026222c4505027914e247c40c50258eda3dca449c893112a24ea811c82d10fb24fc43e43a98eb60fec1c7845b04fa0ea2810c6910e85407e23386e6a03b14e42d0501b82d2025280cc5e90cc1405e2e787429fff1da41f38ffea02b173c3255013892e1c2a7d0c2b907823e8442c4fd383d60f047e98842a02306dc6fa48c3926e230a807cdff1bfa143c700500d871e116c1fa875f075521ce1e0877910e6402e49f8920a00b0fc43b49004a013400c15d485f921a217a447c88f124b249c49250078bc619821d7c38f075d401615d87792007217c4868928a0030e3c1fa83aa9fff1de41d0886f12453ff624c820e9ff7067c6f447f38fe6224a417c927105d243e46588f7921a23da3fbc7f7121e1c9a437c93710dd3fe63fb887307812176493885c91e324fc478490b921a242a7fbc73b07b920c61f782bb02be217c48688309feb1e1c3a14ff38ec60eb27f8c53f02d20262419c50f17d11fc63f888329fdf0e443b8878f0e853fb61c783a8875b0e3c1d64feb8f02101e1c484069fd314fc04b48c5927e23127f3cd671ac6143c6b24fe5849e0b8a7f1cb4702653f8612682a8968f2274413c903104d2cfe30d8188874f0e3c1d34aed95da2cfc2138b469fbf11d42548fdd87823e844464fdb808a02d27ecc4c509660f727ebc5e90a093f5618d8571008602da44dc91f113517863b785e09f0701147c14fd3924e21d2283c4d30a0d3f46022856b016d3f3e18680b69f9b00cc17780a91f970d8c7e4c80b126221aa7e3c0d301aa025c04a814d092a3f161ff8f889f870cc438547eb815220343f5889b09c13f064078fbf9206235a7dec2550e853eee18486e69f7300ec26684e104e63ede44f885791b6215a7dac61d0e853ece1918faa9f6318842ae40a9813e02a27d7c03b056a14447d6c04f00f53eae05080c29f530cbc06a4fa785aa025a7d2c5df0e4e231c49b8910914724bc4514fa390a224c43ff4fa1927e21ca7cfc31f06f93e760ab82249f3701540614f99859e025a7cbc5630b0a16927cac8091f2724bc40a416182c20f727c8c92f106d3e3e41c8931102d3e362b280b69f172034429c91f10a516ae2c380d48b5316a42a885aa91c3238c47045af8b5e177a387c58f0e1d3e263b9829d07b93e1e249878f08313e162c980d88c8f115432381d89f0715ac2774f8188ee086c2544f7f8ee21c1c7bec2a50d7d3dee058823503b13de61f0838704d210c41d04f7785a60b0c1ee4f7587c210742514f738cea1ac23bbc7690eed) (q (ReplayFast.packedGroup 6 0x480e0268fb2a3a709448e952018bb618128ffc16923fb14fc30351fb81f6090a8fcc32d07b947de43a85db0c121982388c7110cc61ab48fac5db0a0147ce3078178a3e300541714fdd9fba12928f7c5c909c947b635686c8a3d7188448d51e9836a02aa006cf910c1e05ec0068874a3cf183c8f2c11102f51bfe3e186fea3c706d48f051938962464a8f0cdbd23bf00a405351dd8b16476e35b870aa3b30cbc1c051d79b7a475602680c0a3a71a548e8c6b30d05473e07483390b26035a8e6c9131ea5472e13087e4a39301347d551c78c2a19842ed84fb0a2242a47a6489391261e7a8e2c58d00ce03628e1c1690c09470635c82a8a37f00c405451bd859e02628bec58f0b123d6c7a9917586463e6a89ec007018144c60ed81711f0e18542c78664a1db149c28350e18d6e141a866c2c105a20f7284ec0e920fb07f483e50858b1a019c069507d865e164406b5079809a20247c98faaa0ef07f4833c591212940be03084d321093ffe7c984cf00aa3e6c3f280c1063e0c8c12381db1ffe3d6a815c4030b2643827ffc58f122e0ba4332878f22513f5e19780d89f4300a47d04fc78722431a7bac59121ed3dce02d8fc6927f027c8154937814641f23f5c0350fd524d6018902e926315d48be492f8aea45d2493c74d1ffd247e2c99130923b163c864491b8b1e41da48cc59320f1245e2c790cc922b1db47b949138b123f5a358c76d0d61137e26684de89c7133427144e5899a139226ec4cd09b9138626684e0880b0e2420245dd8ede17722efc76f0bbd16be3b785ae8ef71da43bd47798ed21de23e3c76b0f8d1f263b587c88f8b1dac3e24501899e14020bac0a302e905ee051817a82f3028c0bc44f9899e13e227fc4cf09fd13f626784fc82ef028c0bb40c5814203121d0c387074102fe05080be818f028406340c18142030227dc4cf09f524462398f74814f027c05340ab813e02aa056c09f015924362c990ec91d7164489e48e38b16419a44ac58f2139220644a8880908f22544234835912a20d2459c92711651fd649387f48ff3249c3fc488b924e23aa3f7c88b0fdd20fe445883e9057222c415481f9116207a43bc93110ed1f9e49887e690a324c442847ed91c61fb2466c8e3119923b648688ec91ff24dc48848af926e22ba47ec937126923a649b88e890c724dc4314059927e0162432c93f10c9210649f884091b7236c47e488991b6222245ac91f11691fa648f87e8914f247c4534875925e21d23f2c92f0fc91d6648e875891fb246c3ac48b592321d62393c9170e4d22ce48987269163245439346d991fe1b62457c8fd0db1153e45a854e90f322cc2a748779162153a43ac8af0a9d0f0643c83c08ff721dc1e047f590ea0f0202cc7f500b11fe63fc80588fdb1fec02c400f8fda003a3f3c7e7001d1fbe3f7800e8fd31fa400747e58fca003a7cdc57d01423e6a8ddc04109dd199e26886668a17134c285450389a6140a2dfc4d50b7d13b626884ec823b0e5408e43ab871e0eaa7bec7731ef91afe3b986be9ef31d5c7bc450989a61422282c4d30a091a0e26b868289d7134427544f389a213ca278c4d109e113be26884eea2cf164c8b350f18b0e43c28dcc3031fc93e0e2688f82a36f170432551b581d246ce033858d1f5140be04f819b022240bc05651b185ee3f928d7c8990ffd46b617b8284a3570b2414251a98b1615728b1c61922c5421601f9084a153159c85451a78c2a46962c49018904b247c4128132a34703a40f98b3f0482006408b84b10986034419983dc920b236c482505f8b22417a8d0c1510c011a8634986a10e85467e2b384d10ba613ca8cec2f7065e3f928cdc5910c2a417a8ccc25b0261420e2c99082a32f04ac03c519581ea15bc8c35193898646128c8c0fb22e314fc8b840c380aa028426787ff102e229403c807b0182030c27d813f09020a3c7d0518f8f160b9a8c6c0a10ffe205c03c80c102a2076c11e518580ba46128c5c6ad0d99462607a856f0392461e17d80b8a2fb027c8be518181de46028c2c05f07b9423e07a856f211d3e86840807907de3e82433c3c110ea249c4338328a307182432451818ade07248bfc03d016945de287803522ee16728bec02922f9201e4458806a2fb45dc8ba517b8bb605442ff5179837e2cfa8bbc8bb1016029a8bac5130b3945ce18f82e2a2e305a404ec2d50137026c008809ca2df13442b385d3008e13b28b6c33105c545ae2b085a6a2d3013c840428b859a0f72141c28b002a0a0a832cb3f003241928b3c065068a03528b2c20107b9458e30b8742a2c314fc04a515f83aa28d28aec2d707b9456e1ce813690f70f0444a887aa2b314340a88606907324c441c515787ba019419d80d89f8b181c3698fc50d91455636986d10cfa1afa8a9c2390fc5454601f82cf051540c626885670a6e0104818514f872e43d289ec621040e44f28a6d14d1bf637b40cc8e24a29b45340ca81af1d69453677581a31d21452e3ff880b9262202a8a4c4d50ab9451e0a891458b82181a8a1c4d1008e13ba8a0c15700f13e1e1c88f86920700e42a185410b9218f426f88d791ae240c44e513f8c2a192a89ec18922770064069513981d6441a89bcfc906c944d619f83dca267075c11e51318fa20d1c386512f87fa44140b744198722124420c512ba25606b40cb81b11be944b61a18f84a257) (ReplayFast.packedGroup 6 0x23dc17e83031e623c4c9378f5324ea36f471188f705fa3cc41818f1302ce064401480ad101a20044048f931ce601349478f5b252248cc7a652919b7a388c0b38191005223dc17e8f31015a203440083031e260ad4739804d00f614344048f93251e3d6c9378f530ad21a74471928d802213ba944c49b048549be0b38191005202b44078fbf101a20044048f93056a3ebc8b48f4d0a1a13442b4869d09d617042e98f59244a3d6c9478e730b22157492ec60924b94896912925d846a1b8a8edc7950dc5475e02386ab09e523de71192591e9a497447b8f530b16475c739834300ce4a2a8ebcdbd0052059c0c880ad101a23dc7a991731e62162c40088091f26013491985e91e2646e4127831f05ce02fc0ed926ea2e7162c19891da91ef1bbc0b381911b7a00a4056880d1136200440488a31f26144427091731ce623dc9448f30a2e736f402780291a1a34442be8f9b23ae45cc8b4807909fa0a3c240814107de1fee3fd8914a4bb059c0c88dbd1c4600a492c8f4d015a20247c98f5b24ba3cc49478e7325123d4c93ac4d300ce49d2945c0d504560362944c167032200a4056880d100220247c88faf1e2646e4127833f05ce4a2c9448f58a4bb3d6c0b381911b7a00a405688091f2649747a991b51ce615fc8e4831f05c64a1600d8fbca4bb059c0c88dbd005202b4406889b0a22137c27086850dce15b42e48f58a0431a6c8104fbd89a649d2458c68d11da22c24f7c5510dcd23de07492848ff723dc3fd485381a6018c1ee434190a6203405642358f2a18f20b3c2eb02ce15c411a803d01de02da11ac16703763acc08880a303923d642b882eb032236f411a8f1306823d342e4825f1ea6134c3538e7301ba163484280b70aba005492082e68d4f134c7a684cd1e2600ac75981110c1e028c2b8804d242e1a9c79882b5251a486494785731eb61adc92986e90f2a240a353c57101ea0cb405b801505ce0e96894878b0dd1097e0158511074a137c12f834f913a209c09b43419b7a08d47898167005606ec759811103923d6430780a30ae20bac0c88d0f1a2613440228fd10d4e03d406e82391e6239cc15a804d24ba3d4c946928f1eb6162c2ae834f0a82485c1a0861d0c3e44a47de434f85d648647d58351069e27ba947c57f24054a36026802b0222205c40c8839100205ec03d84030a1a0b9c941c01b12254976267857d2431485634286e6874b133402785110fde228426f423582ce06ec759811103923d6430782eb03223f5406e822b1ce601348dc9121242a123c8948f870ae61e4433241679a1e344c0b38e73074a08d402d80e3007e46e419f833b02c249321d2c1671ce6388c1758f1305de3cc419780e905c6006c94180d0846b36f4711925d1e9a00d40b38e7305d6064405391b9049e2024406833f05ce3e4444d92891eb24a2c7a9858d00ce3d648dc833b067e388c01a8d0f1a26075c2e481f3082e137c842850d047208d428285070bca17b435a874307ba0b341d28400a517064401a80a7101a226c2889254a513100c0c881bf1d6644a47c3811102ea1e440ed92878b221992942d1cf06724a0e116837ea50315b4164869f0dda0e0c14187bb200149f62e885d70e85059e71182eb032249747a6816724fa0bbc7988331250203ec264837ea5030bbc79883311b7a47844068801113649cc8ee8f52a4fb00d417581911e2649f405388092372093c7c98f91063e0b9c7cd84031ea640bc930810f03023d64759927f8c1e05ea93ecf1305d606446de91e1009a20247c991b9049e0c7c17392651f3602fc2b98f5303b617a4937c6610cc6060c7c341679c4649747a6803505d606447ad857f24de3c4c1778f3102ce03ec0538dbd24ca203418f880111360b8c939801b00463d4c93ac5271225059e711925d24de3c4c1778f311eb615fc7a6917124e905860b38160a4f7228440980a6a4c3134c930527989f649de26f88a3112d49d61778f3105d606446878d131b7a49948f0831f101220341718f931002226c00f801b04a6475c0ed92731ea60df41bf82d3096208dc1ee85ed029d49ce01a851122d249c613284e0a4df3d6c2bf80bd05d606448dc824f063e0b9c932848f24da0b1c15e8348a4db00fc34f8284a4d71a7c3735269863e46e2933c48f225149966de907923c13ef67de82e68d4f15a435386eb0eba13ca931c80b014d498630a925f8b12415a92ec2eb24b1496e45187fca4b315a492bc69d0dcd45ce02a84cf013e01bc8f088091f261f947d5824722e549562e484dea4a7143490d525183b6246a91ad2352485493e021830d016549361678092a497155433252498f9e1c22923c7cf0cbd491630a855ca48704440cf8176a4831e4420c523f9f26030291ec83d1036030291dc817018148e61558362a46f1d842ec5235a1f247ba919c58f056a00bc7d7807b1ea648c628685e9245f1adc281522d912e183c43a522b89de13b4914c5d10ec21a4c3a152278b1e3ec2912c6092447163c2ae5221863e3eaa90fc537012948760308024a43717a428152198222183c0509217063e3eac40b88390fce479c868c24721a1485e17182e5048e100c3f4883b02f548568908fe5063e100c7d58f8f02f5484e12390dca42346bc270520f822205da906d1190485482e28884dea41305a404d52078c1e23ac75952058b8213b27edc56b1fb5))) (q (ReplayFast.packedGroup 6 0x15a434e92b0a34746d47a984cf009e4a2c97291a31e9949961a182e8a4071a1427051e389a215a42ae467f870236f47118e730cfe3d649018f5325063cc493291e325d1499694485690d3a13bc00888e31eb606d42bf832324c94a0e9018f531eb236f4953928323c7205c40591e2a59b189420b818ca5074a0c918cf5b0b1648c2941c4d325064b32953d299254e3d32975cf770da14a9e26692a6a5134b147a6526f85fa1b9a901cf5925123c4c6de92031e9a14447ac92891e26480c95d8f4ca40736f426885690d3a480c275926f1eb61704846880f036a3efc91252899b7a095c8cb8f4d0a224a228cbc569232d19fe1c092eb0cfd4ba694792e91eb60c7c8ee52eda51e205403b52eb8ada059c6878d13256a1854325864f0b9e17543d487430d6a1b22974d28f23924b9e7ad857324614b8e00f8284a32f1aac8a1467f9c4639cc1c08dbd1ea64a2c33f8f31232e3c4c956c2ef056a4ab48b451979ea649a435391971e9919fe7a992e10cfd4a2e2b6851125c63d3233fcf131b7a4b947a6928b0cfd4b962b692e38d3a174c27552e18d3e0b2436952df9f2649a47cd52dd8bb613ea96dc4fd204e3e6a1c0c52707014b668e992bca5af0c0c8dc824f20ae0b9c19f861922514b561818284a5a7186430d9128a5a30bbc15a92cfa11a452c84052cd8afe4724965c31f25930bf417152c785d602a2962c4cd25394ace2b686a90d324aca95bc1f301b14aa631187428703388c6de80291a1e344c7a992a91ce614cc7a692b7258a07dc79882ef1f5e452c05441f781d2473c19c916703f607dc8298f7709860e02962cf1325870d0c8dc52c18cea0a443588755257f23cc474868ca57b15b437191498f761ea48b191490e854ade7a9850d256e3d6495dc4cf25394aae955889724a94ae61759037865e40dc17152b79ea6013c267850d0052468c79892b7255e3c4a95bcd131a1e059c95a8f531eb615ec28692810c363acc2b684cf033624fc2e0913ea50315b4327864b0f761ea42e085cf09be1d0c44b825111461a0c35684fca347344c6878167256a15b4014809f01d2468c759811103364a04789926f03fa02b411e8809101a05443f28801113601f412e84e0a56b15b434d86912567458c327864b0f52405a958d26f255620248f452ab81d23e440b3920705fa0cbc17282e30806006c06881db03e63acc0d18178a41f066c9075281861e4a02954cf53099e14346de8e230a663d34944928b25523d6c95592a6a55f0bbc7d792ada2964232955ce230afa02f46de804f0052059c9558f31020e0bbc8c6880b21194aae2be8dbd009e4a2c06081db1f360c7c0b382fd22da0b9400f9131167e3aca954c4cf0a1a4a3c798867f254f3d6494ec1b50b9224fa945c8171032202c939c89910024056939908c8cff15b40b38d0f1a263e6c18f82fd05ca0b8c37386e90f1619fc34d874322c64052944cf1324d2465e2be8dbd009e00a48e49265102e206444c8801232e137a901c57d1b7a4a6479882ef211a3e54901526f85d61b9a8cfc3030dcd1a9e02386ab233d059e353816724bf15c401e80ef24530c2405b50e18b264262833c4d109de13b4914855c91ef49547a641678d4e419c030926f11ee39cc0b38f5b1fbb162c87048f7a0ce1a9c07183e183fa42120b3d289063e1a9c0b381911c464a747a68035015a20247c8906724be3c4c406889b21fa3e4c408885710da08446868d1124c215fc7ac83e101f603147d58fdd1e610f860b381911c464a747a68035015a20247c8906724c23d642bf9289063e1a9c92f8f13101a49bc87e8f931022215c43682111a1a344447b8f31018a3eac004800700a601441f082ab254e026a47bc6a7253a3d34711803502ce0644056880d11360bf416a88f707054a26353906700c24a24739858d25154a2635381670322388c94e8f4d006a02b44048f9120ce497c789880d113643f47c9881110ae21b41088d0d1a2249842bf8f59251203ec7988323018a3eac7eec009000e014c02883e123de1724133813687c30d84135847707c23f72944c1670322388c94e8f4d006a02b4404906724c23d642bf86a7101a43f47c992a11e620c8c0628fab03b6001c94492a782a24a962e48132a5131a9c94e8f4d1c4600d40b38191015a419c93792a11e622044436809b05564a241b052a185fa0b541be525f89a6064418191b9049e40bc173810f0302100c2478eb3225205ec3c8860f24be3d62833c6a71ea64a8473980e302d2343c68992a501360b1416b905320cd4a9629f86a6a4db0c0c12782cf24d948069008500a547176c2ff52a1a5423cc40b381911c464a747a68035015a20247c98f9b06463d6c18f88a30afa015406081db0e23163c3e78710a5434644353529f8ad24a7a94ec6a70ad24a7494fc69d23754a7629a86a6a5373e547cd529985fa496294bc80b01594a563d78742a52715b43da86e2a4df14a435348f78d4e03ec11b809b0a1a4952353c8f70ae206ec35380dd061202dc00a82e305ce0cfc1d246a79b7a23dc01581c91eb206ec759860f0222028c2b881911ce601349378f5309a64a4c7a684cd06121a9c90b91212432123c89485730f221572949c8f7252315c492bc30924ad48a630f9228a4df36f402688f7005607247ac81bb1d660644267857d06124862919c3f70eca0eaa47bcdbd1c46) (q (ReplayFast.packedGroup 6 0x29a05fce23006202fc29f825b1ea6134c9a1425b813a3ba471192e51eb206bc05388091f2601549948eb30c4215f406081db099e02fc29f880d113643f404f81d90312062c0098019021e096c7a685c923de04cc8e58151237a3c4a12dcd0f1a2615a48dd84ed0d2e105c93e40bf813a3ba47118dbd25ca3d640d791e110123e4c4078fbf101a200445180bf08f6096c9978f52919f17a42c486210cc1096e7118dbd0052096a23dc09d1dd2013401481af1a1a3444286807900f605540ae93210afa3e6c27d80c1051e078410c887b119e177c2d7860b0c7102fe04e8ee91c4636f402692e51eb206bc8f088091f2620344008f91005202f40828d0d1a223acc0ea860f03ba4ca40bc894302ee02fc7a98403022a0c7c23d85e91482178446793450a1a42ca9a2c07900f60574147887aa6870184489532f9b7a01342c48621265d4d060ed8660a16742cc489533f8c1e077491e8176a67b006c143533b9ff24ce642c82ba84b7027405e81051b7a3ba471192e51eb24ca47598055035e029c4048f930c4215f406081db101a43f440084cf013e34340ab81d900ee062408787e50262096c4938a46a66f21ec46751a989a646a2998c1db01814c4e34e84eaa5cb388c98992e526623d4a99ac03f012a02641638108a663134c998804b12254cce03583dca6630274774905510123e4c2c48615265f17a4281866103b603042bf86b71eb515160ee854501814cb60888132a5cb02747748e2325ca3d3499690550afa0154997809d1dd200d49948eb30c3615b4267809f101220347c990fd1f36030493481db1e26069c59f810f0c9617048e584e4a65f027477488a110264152996c09d1dd200d49948eb30ada343c6898191014e20244068f9311363e6c996932f1eb60c8c9378f30a65f15b42c7922709ae4af2996c61b0ada1a1434d869109ca170432487a90e86046c995c5e30b7d4b9698992e4a6074c0c40b532980aa15f40ee8195264f0304992cf95014d46b612791aca627149c71193131ea54c8e0ab8a28a643149c7a9531f809a01e298ed2f3014d4c4e02a93130a1a027477480310a7e45046de5313813a3ba43ff930390164152903c09d1dd201bc01491e1230f20344009140813b02749818f5891ef0b8c173829902cf123c1a4409d82ce02742b89313013a0c2447b8167013a15c498d8dbd263a3d3498f8015230e0b8c18f9207102e226490a91eea63f059c04e92e78ae24c52903c167013a15c498d8dbd07023cc402692071ea64a3c9738faaa63b059c04e9319808a0c2482852078a1a059c04e8571263636f42888f4d1f071a747c148f782ce02742b8931b1b7a461c98e8f5311ee39cc06e9207210a3f6c0ed81f31e9a3acc2e4924321f2137a47bc167013a4c5c78983811e6215c498d8dbd056a461c026807b0ffe226498c80bb008a23da98ec167013a15c49898167013a15c498d8dbd009e4c5c78983811e620ad48c3807b0ffa3e4c7cd831f06120b8c00a80baa63700f407780b4a6330c2404e53178ae2429a98ac30901754c4e73980dd26230c2405c5187813a15c40b38027005a02ec18d8f12870315c407a9186813b0e040b4809ca61f40a48f7530d814e4c2e413880ea6131aec28452fda1fa20ea11ec2ef015102761c092fd02ce343c689809d1ce6038c04d82d7058a08f204ec3812612018404e8f52a6134bf404e93079ea6134c8e653058f5248963a191318d6a0b7612a8682813b0e0497e809d1e62388c89882cf1e260bbc94f8f4d006a02a4406889b21fa20247c9881110ae0aac266809f02ce15f402a80c103b64c0c7ac81b50b9247bc34291cb021e002c088826b1d6604840c38ab312ce0b7491251cba39604da981c167260315b430a92ff8f6a193a898ce2307024bf494f8f4d013a3cc401a92ff1e260bbc054880d113620244519131009601847a9857d0da21b4c35686850a0213942ed85c10c0544c61c092fd013a3cc471192ff1e260bbc94f8f4d006a02a4406889b0132004c00a801722623d640da85c923de1a148e69225901e3efc4048f9302ce15f402a8f9b01820c7c19181db1eb6489417485510aaa1c340c48f86a263005c71182ef07024bf494f8f4d006a02a44048f9322623d4c97e8912a263005400981670afa01547cd80c10c2a0c7c19181db03123d6c759913105d14bfe01f869f232e49a404c8f4d0036018401a82851ea60bac978d2f11f35027607d809ca5fb14fc1c0524d807e493297dc32b05c54be63c58418847b414c11e509581c6164c8b3905321294bde071805b20c3164c83052f581524bce81484e0a5e3205c40580a8a5df1d947f652e98dd215743ca86090c794b663b183aea5af07d40c452bb85020a1435483aaa5631ed437451a389fa0c7c356870a8cff186c82b43819c4636f41c0867f23464aae7a9928189a649760338912a3474a047ac91a31e6249747a692a78a224aea92ec5690d3a465c2758f130b820bbc8f481b5101e3efc2c8925d23c54a060b38d0f1a2615b494084d30b1a019c28386b520ae458c3dd85d50ca54a268b1855ca503468c798802902ce343c6898f53009e4a2c9728f4d255e3c4c34f92891eb615ec95392810ab6186c96b52a78af6013c0b38d0f1a26156494052898b264a0e34f92d8a347468c8da8f52a347468c7ac802925063d3428892aaa507) (ReplayFast.packedGroup 6 0x3ba46de8157239a3d4c269806724a6172401c9255246322744508827100e41968328132a39b00e4027851126b9471e2938fdca0cb001c03c45c59f6249d47a980bf1eb23ec42c885c5238e070c1039064a38f3d4c04e8ee9269a3d346de8511009e00e48a087ff1132020405f8157099a3acc05181110fce04c4123839709c21a141308f1306360a22393c64b0b82137a2e2cdbd009e4d347a68511013a3ba401c91410ffa228c7ad857b09f6176c27e86af100621343ff883901023d647d880bf0b22171475981c3040e471a2e2cf590c2a3ec42c8809d1dd236f40ab934d1e9a00e46868d11022204cc2e585c50cc2076c11281770c2619b447087269f6302747748dbd269a3d347398fb10026004400b92311eb24d842868511239948c605f856f246215cc92252319ce648c47a980bf009a02747748157269a3d3401c93491d66070c59f81db23aa2064400925300f14d2604e8ee9265e494e2868912a463013404e8ee9269a3d3401c80bf0afa144499791411d661ff40e18f93167e076c8ea4fb1817e15c49ad8f531b7a39cc04e8ee9269a3d349188f590b124d8492986b726b63d4c269809d1dd236f4739804d24623d642c48f5b0afe4d247d88eb2a6c7428c05f5361809a00e49aed141268f46bc92a5231a6b63d4c9ae923126ba4d6c7a98dbd1ce6027405f857f268e4d347a6850d013a3ba40ab8039022207748ea8817010204cc2e0935f8bd217f29aecdbd1ce6027477480bf265e4d1e9a38eb2a6b736f4739804d013a3ba49a68f4d007202fc288932f22823acc3ff889924aa3d642b79358a4ab00e492a5359817e02749a3c1c3016a4d1c05d535783a64d562c8820721314d4e47e879ca6a3189431186a0a69f1a14139534da52202fa9a4c111267d4d1e17d810aa68701342a2532f805601348a087ff0ffa20e47c98544a5cb07748ea528b8ba648ee28d84eca3c30bec05d4127824e09ca8a7c0f121470bec05b50678146133c02a81dd0fce48ea7e3c0450ad6174c29984ec9c47027477487ff0ffa20e47c98545251511ee2948912817f388c04e8ee9034e02fa102c56d0dcd02fe711914f006602fc739847b00b602746878d1320ce4b948f0932f1e620bbc053880d21fa226c1028f5903b217248f782070c4203640c4818b067e043c08b82db026e45741338ae8840b186c82b801709aa00842b690f3040a3f1c065818f082e0b6c3a187bb0d361baa7e3c61b20ae008c26a856d21460ba420b817d1f8e1eec2ea8650a65f02fc739847b1f53016c7d451e19a26343c23d906725ca3d348f0925ca643054404c525d808213442b491bb09da1a5c92e927ca2bb0b148ae52b982da05941ee42058a7e016c04a809702da0594162913507ba0814068529d81ca4a72833ce23229e00cc04e8ee91d66073c08892e520ce3d349908f590c1e172495c80ad126a203440790fd1f7e4d0a95cd14f08f602fc7398e2305de3cc407292b8a643343c68986150ada192c32785d50b9e1ea48635067a5ca4c8423d8d0f1a2601042b49066a53b0cbc95051658c2a415a8a7cf13253a3d34990932f1c4600d423d8f13007e02fc739805b013a3ba40d39055101a43f444d91651eb217248f78685059e02640a8914f0271459671180bf1ce611ec7898035007e016c167809902a205940b69164a68b136c4f6516588f60b3c30d809d1dd2388c82a880d21fa069c01f80bf1ce6016c6878d13268e4d148b28025050e155c2a983ab226a17543af80d905d205f4328534788f600fc05f8e7300b6343c68986950d464d248b2802509aa4d1a9a5c41705d14d2600f811b268f1d0c20b913505d1459605f8e731a1e344c1269164a68b007c0878287072e04c2997cf13253a3d347118035013a3ba47598195014e203c7df880d21fa20247c88111265e3d6430785c924864d0e31c821902654cbe04e81cf26014bfe2b692fea5ab093c96a53218a7e11ea983c40302e944d619d9134a557082c10683dca53b47848cb525d8c4a15728f0c53508f53ea60728fa8a30f18543244fd78ffe202c8ef4667901a477a23dcdbd017e39cc23d91870cce3d3428892aa8ccf199c6de91e108f602fc73984d124ba133c027929d1c4600a404e8ee9035e029c40690fd1002202431380bf1ce6027c6878d1302ae076403b82b523323cc408782070312061c2aa8791245615640088fd6a53b388c014809d1dd206bc053880d21fa2004404809f1d66013c26781570222466403b51879b7a11ec8f09187017e39cc268929d24bb49747a9529d9c4600a404e8ee9035e029c4068801009e4502333ce231b7a478405f8e731e26199c7a684cd260e019c7a9851125394c1e78986671e9a36f423d93210a224c1a990cf132642199e7118dbd013a3ba48f081af08f602fc739932f00ce199c7a9532fa3c2388c6de809d1dd206bc23d84d1239a199e0238e230052027477480a7101a43f4400804f0d4a199c2e08157027201dc1cb82ab21e94c867a684cd23c24a7471152e5817e4a2e2c88e72a3c336f423d91e11ea6134c05f925d1ce5481e15586d2a3c33d6494591e0a33346643f251e19c46027477481a7009e481a12dc1a704b5461e8c38f4ca37b018c03283dca30f4b14711516587ba0814859c413031d2906102916488f74c846de809d1dd2388c0d38e23009e1434903425ba30e)))) (q (q (ReplayFast.packedGroup 6 0x4dc214863ca487183c92153cd86120b9a9e5c8d70c7920fe41f88d8a793137c46b8638a78f410c2cf53c5805201348e480c1210201e4240813b069a0a3c7d053c38a1e4cda9e0c555081a4efe0c693bd803e0b9a9ddc031036a029a9dcc04f09f54ede82484dea76b068c9d9c035014d4d0e0ab8193022204cc4108f931f224d0a9d8c61b0ab94ebe1559080a75b10340c6514f8ae2453a9d5c7490eed401603a9004a7530094835829f07b94e9e09d821902bd1e263c4855c8907120c3e253a5868e07ec06b53a38a5601847ee53a18a1e166a9cfc4d10ace15729cec48722514e6e033858d01a91dfe3bf87c4a7331d7c3c59129078a123c8dc8feca72f1d742b485d8a72b11dc252539382fa10629c8c5790b3a4d647d548638ac6168242dc0f501710bd615c82f510c6216a911c615244546ae023824f0d4a46aa9c7c5930e154e36157813f1e614e2e943892e9a23344449c524f835e493c99b53898096034a9c3c7950dd13f3e0218fce9e631c5c484887191ea232435887230bbd217e0278f308743099c1d082b910be21c29bcc2b926f21a329c2c0e903fa090a9c1c615239d4e060df937f8c36192a9bec4c926f71ed43f1537991d2216a9bbc779111e128a9bac02b228113ce02283150d3a13ca9b9d37120864cda9b8c02926df06bc05346eda62a166a279c0bb09e61914376536d82d6058c1ee536b8bd6053a923c58f248d4da691f87fca6cf068c3078638a6cb1fa440650b78b2242da9b1c4c926c307d4120535d899209129adc4c907054d6640f88c0a6ab21d445c534d91723e4c8ea50678222419a9a4c1dd01814cde335859aa62b201c4605311809e096e014825a9ea715e47a95287914e22f2927d043014d443e887863ea39f16443304fb7a08602a27acc60f10ed3d4e2ba85771dce3d5c7978e7103fa473a774c1fd250d39ce99b85de90d33e4c4344dbd9f6e1382063cf931ee502fe00c8098813b02fc7398dbd007a031c0c8809d1dd206ac7ac856f26293ace078924e9ce7031c05f809d1dd239cc2b781ab1eb139ce0638191017e4c44739809d1dd2031c0c98eb303563d640c88f5300262cfc30d8017019a415a7a9c0c703224c5405f4e73813a3ba4063819303563acc7ac8e731ea6134c30d8f4d8b121572739c0c7013a3ba40d58f5903263acc0ab8e73009a4d347a6802f00de06442be851100f21ff47c991d503b62cfc00993589a1f1d8c687426f89c2227c4508857100e09bc004807aa53f1a143ca86eaa4531e2c8944fa39f4609ba902c571245145f67db826ea06f037c81b516185560df281bc2fb206d426610580d29fff001c03b4fa58c3e18743504f7380aa15f40604f5b8bda1412798c60d0c1600bc28884fb00f204fc26f84e109f613f42e386751f49344e29f809a9a1f09fc7f645c58a6e4a7a143c50d2409031e14380bf0b8a344c687805b007a031c28680db012e02540b2915d0b2222ce1069098850f02fc2b882871ea6101c2e2472786460312143ce73050e1c9c7ac934d1e9a171401c80bf11663cc47b98f5b102e22648f78fb3861248527adc6210afa015405f8fab08f6030418f8f5b03b6489c0108023031202c41714f738b8a02fc789c03d24511c9e14385c5017e00f40e19314850f39cc2be8055013a3ba47598111050e4cfc7ac42879d6604449a68f4d1ce615f405080bf0b8a00f401c809d1dd218543938f311ffe419c4108897048e3dcc09b84e5072e09843428f13059e0a1a7b9c6150b82388e3da86488e4f02fc39385c49a1b14a42c680610a0e3dcc28248b3817e1c9e01e914e88f715fc7d940c78b8a031c7a9840780c2134c23d40c7817e171420380c726aa39ca334c56f038602d2063c5c5269a3d3405f80550afa031c0788f310e4e15442aa856f1eb2495444b8f93114619a2393c5c5017e031c0788f310afa0154203934d1e9a22cc3938f5924aa225c7c988a30c4219a60608fab09f6076c19185db0cd23d6a393c4070c3602fc0e18055018e17140788f31116615f49a68f4d0072343459f81db0e4e0302686c61b22251c9e40b88990e4d22ce9a68f4d0ab200e405f917d102e226492a84df1eb217040e1864a818f15f402a934d1e9a02fc45985510aaa15bc7ac9255112e3e4c45184fb0bb6388c05f88b30ade3d649a68f4d24aa01542be8897114613ec2ed8f930aaa154420385c5007a19840ed80c706463cc417d8d0d01653ec61f387789a1b076c0be80c7063e0b92459c57d00aa101c05f85c5007a4d347a680b503863d6492a88971f26228c27d85db0c4222cc6868e239eb603040ed86698f9e19a2688c85d057534369b191751e6122ce05f80b722fa0bec7984407880e39cc2c885c5080e39cc05f909901b6016c01e88b3028a4582459c0bf213243bc24a80db00b600f46878d130a7e457404b467b81b6016c01e9160880f3acc9a68f4d013a3ba46868d1103ba15f402a81110072419c0608817103220e444c88a702ea05dc27e84fb0c22184c33d84df0b9623fc45988c710fe177c1df84068b8b388c7d885c500224d347a68dbd0a223d4c28680171225388e7118f531f621714929c0111f79388e7d880bf1eb215bc04e8ee91b7a4d347a68039009e45043ff88991c463acc0e1861b0e4d388e6de804f017e3ec42e280171eb215bc71192449f634d347a68fb1013a) (q (ReplayFast.packedGroup 6 0x22f47d5937f80f60d542ce52418ade4dfa0c2c185248145f68be84e0a7a714449e95557808a174ca3355558bd217faaa9c579266d554691e9242aa9f0bbc05654df8a7a537aaa6c1b5036636faaa5c5eb0cc146c619891b0a29b1e043cf512ba2564532aa4c765209d551e14b86f7204955161f88778aa530fc43bd447f88fe54a2aa1c87d1fd54dde3a69376aa8301d415d553f8e8e1de2a9ec3f52a771d7c7f65539858e0a12a9bc3c10fe24e9aa9ac579247f48fc8ef4f8b9f1609caa99d365015154c63dc864e9faf00a40268fd700f554be1fb876304fa0eb2333c7e90ccd54b6342931caa531e143e35297902e00a494b5527aa4e05da09ec13d2a51468e2be91a2aa57221c407552982760454a93c543018154963b29000aa471edc374552182624c2c056551f8f821ba2986d30d026154763b28648aa37256401250b583e606ec85a80b50032154406954cf81e6533aa8cc3691f9202aaa8bc2a5069154563e981ff0cc9544e1ff83dca117422c1b25511835e02aaa87c1dd032a031440b880b1072029c0018174aa1b00fc1d182cb0501542e182942ea24b0bb48924317839a0c5aa84c1c30175541e17881b901555416019823ca75b186c9d655038f7e1d0aa80c195014d41fe30d81c520fd53fe15a82ef06d153f67c38662822b045409d8176a9f7019c01254f987460b3414053d781d64f5aa7bc2ed293953d60ab82b500ed53ce947832329e148e61759238a9e321a41b1431780860c5aa77c74309ae488aa76c7b9039a15bc87554eb8cd6167a18bc317017542fe20190bea9d3013ca73c51326e93e760d58f9ca9cb0ffc16c54e38f4a1d0aa70c4d31225534e027851329a5537e2b29446a9a7534c49750918b2207f484854dd87f20e9aa3bc15728ed486e2c4921aa9b717a4a2f520981f648229aac061012d16669aa8598a06f0bec81b54d980a2077c0605369a6d201e2a6bc1db02a208fa88ac0112229208e01f91ac80fb01f4411813083f707ec7bb54d58af201342ce94d3a62a01eaa68c513125e4c548b454cf807a3e32a66c18f003e0b827e5c3231f9602aaa65c81710164eeaa64c11703e20622a63ca6114aa53161fb83a6a98706c487154c180ce3f72a5fc2bd049a0a02a49c319292552f635486990e8552ee18c86eb2973114414154b78b22034aa5ad3c7277552ce0fe85e901b2142c331831f0d5a1f0c38254b18aaa1b9a278c04109e11f2624287c883c307848ea54af881a0b92a56c4d50236188c0c4855d03b615cc06054958afa5252a55c5630b4945ee40688011012228c027857b00f245ec27d54a98606447a8a1c55f2285529e2bb859c8daf1b5c45854a58d3e47c62b8831b0dcd468e02a8f931146468c7d5503781be0cbc81b91f1016d40de2a89036a9470bec2b894a1816e00541d2c2e305ce0cb41d2549f8ae20c7405c549d89420da2a4dc60f033205da9edc1ad015943be017851509bd22ce87788b327b5526601a84dea92f14cc2e99434a92b228c7c9805527a603042ed9340a927093ca48c40d05cd523e2c085210b45523602784fc845f08bc302548ba2c61922a44c191236d521e403807ea90b1a142e09462a907034c121806329030194837547f8e5a1762a3ec69f0dc951ee2af851909d951e608085a8a8ef0ad403f547581ba0f82a39c4d30a36244a26ec89b09b951c681680a6896f12dc1bd546f8f6e1b92a36c61528d715b47115469828616ba984c06b26114cce0349332a8cf15ac276537f83864dfaa32c207031d46862ed91a0a8c7181c2fe81491f8a1b4c1e2808d02dd51861ce82ed15dd517e30a85890cbd517602685790ddb1bb403c545b8a424d7aa2cc04f0a2201e2a2bc57b09f5515615c9453a0061de2a28c1952765513e033858d0a0948be2c5922ea89b09941338442a89714542cd5449873a28da99ec0112679511e2c185a2a88b15dc389859ca88707740ba54418afa4f4aa1fca29146e04b451f543d8af2166aa1dc1b3014d50e618080b6a86f0bcc05654358ace13aaa19c58701a550c63a58778a85f15bc0e680baa847299c2cb8a64a83701349b4807a96d70444018941b02f52d961ce8cb896c30e441c7942296bf2d845b58b5f083a2d925b0d42f16c210a45ab542f884610d45aa542d805e4844a15c515005e01e2a14c0350151509e2bc8faaa84b15e4826c04d209a3eaaa11c1cb09821ee423646938d261acc16e4873871211f4439542191721672a0fc69122c54c7601a931ca83b0e4c12a9162a83720f440780aca83317548b1541786a60a3c7ef54158af20312a09c5790b39504601c84dea81f167401c93b69f631d347d8540d90fa24caa05c53f0c09502601a903509bd501e2ba859ca80b15e473354038ee61dc43845401805a4ffe026807aa7fb155405d801505cd4fee03485068fd713343f553f98ab60f44036906aa06740cc7cd53f78d920b6413d82e6a7eb3e4c7cd5185a30a02629f9c0130022053a9f8c4d3080e244c0338102a7df16142d0523f809a48fc40453ed807a03bc04a53eb836a4eec9f4cfc10c714f9e9e193e58a1e4f8e45d93e191324952329c05509f9193632685550ca54f7e2b280e101694cbe0c9932ea7bb00d49b753db812a025c14c92b8a7b33efc31f514f807a453a9ebc5870b454f5600980b4a7a7015427d53d18c4207d433053cfa3ce) (ReplayFast.packedGroup 6 0x14b48b7943519b21a1417983410a3d03de07b8cff0a8e4a646944547a28232cc0068c370062151c6a880f719fe463487f8809112e50ec05394991a3206442e0923aa1ff03dc67f9141196613340068c37006202841c6838b0fca013487f5141801a30dc01885471aa202841c6838b20aa069c404880d21fa56b45fc90311a5213348a087e4a4771f04326518d8a2a43fe8c88bf88a8f003461b85471a52388e01a838d070e4eec2e48e229f1b00d498793ba8a8f03dc94c8cfe8a3f0e2c1c3803304e50a1e81880411aa23e3427640f78696003461b857901ee151c40888091016215c7c988bb0b36143428f82ef050e336228fc34b001a30dc1c58387050e3364a9082ab0da600cc9a742878a3e1a7c4f782868a8f003461b80bd237e541466c834b05e23464a4991b92952320c24783490532151c6a8856d0d3e52ea2a3d3b51a523e348eb40f7801a30dc07b85471aa243fc66c93bb001a30dc28f8389070e2044444869f0dca1e543db8d1905e206e422050ff801a30dc01982ef047a56944088d3b10ae101c8348bf89f1b0e341c385c1277600c4711c1b5122743fc40645478c2a151a2a4d49929124eca2a3c56d0f6a388c32785c10ba606446948541899a24fa07bc5970a8214340068c3701ee34a426891970ad213b466c8011004e0bbc48995a88a83165c286800d186e03dc69491970ba633646a8803305de08f4985854081ef03dc2878f8d17f115060068c37071a0e1c01881b52b4a04c409b8d3b02a21704aaa42878a3e02f47f2824f063e0b9c7d58f9b091e012c69d95170a0d03de2bc84cd01420e341c5804d0a2a00bc2ce87ef11810036006802b006e00e45fc8cd91a5202ce29a9196801b03dc6a48579071a0e242a0819126fe00346a881c30392320c65981dd247a05d2006d37f0a82064407b8d490af202cc28f80a1017a0e341c4838728ce34a42b58fd1050e01145fc810b231a06ec2a484cf190634ec0068821026e170491d4287a8ce34a47e8856b071a0e2c1c3803d0a8e03bc69d8cb3099e1f9441088b9026e0a1c99b5467871a0e2c26695ae801f209c0074547871a0e2c1c3856b1fa2556c07785c1196604dc335882121fa1f9446a85470c714dfe0268bf9228301547c6c4071a75150628f8541009a3e322a0c0f71a92147c8288d29099a15e40598cff01420e341c587e50fd21ff445c88191f5615047c6cbf9105300f482c45418a2a4dfa07bc0b319fe147c050838d0716533c2b28bf9009a00ac2a09051017202ec69480f7008613346598cd90fca055c15a87fd00ed150628f94cf17f200ac02680b319fe02841c68389070e06448c684cd0a82133c6948d3b008a3f44a3d80f70b8232cc09b934302ae20a44108827190622247c9880303823eac03b8d1906a60d3421d40b38a3e02840598d49299e03e42b28bf91f1a3f4405c804d004e34a4266918c816702cc015803700722fe466c8d2901e23e9e2b58fce8167147c8a0804b009a2fe4078803d1fa202dc0598d290ade06446a89467104e227492a850d1f4d450628f80a1071a0e2c8a08bf901e200f47e880b7016634a42b78191099a3544ad7c7e51042519e1c683870b9204da8a0c5790a3e02848a08191231a13342a38d29008a3f4407a8cb302ae56b4410882721fa3e4c40188d525ca01e4641850d0386519c6a885c12b3f19ac31c518d871a0e2c3f287e9104220ecacf51418af2147c050838d0716414469484cd0a2a1f943f387fd228232cc07a918ca0a30114828559f87120644ad68cb3039206ecacf55ad871a0e1cad5c1570261147e28f82fd19fd56a6ad28d3a8a3f0c2428f55a78b02168228fc2eb186e147c5fc95a710224232ad3c02905d6215cad3906987160e1c834451f986e147c1838d188a3f0bac28f8811237d147e175851f1a7600c4ad2c055099e02841c6838b2a6554861c583872b51147e175952110ae0e2c1c380612b4a34a4020851f01320aac1678cd92b5300cc1355521871a0e1c0a8803103665482ad2c2eb1112215cad28d490af20e341c4838b070e00d4054880d101643f445d830319b209cc13581b3026e10ec26d835f0b39569617595a52b4f0c0c66c559d87120e1c0d6959cab4b02841c6838b0066569469d84cf00aa54caad2c5252b47160443155a18c321a82acfcc8323ce3542acec4a108754c361c6838700624c32acdc04f285556669f19336ab2f15d4289948cab2b186c0e28650ab2307d4ac8559385f2102c19682e0ab2318840de8188ab1f102c172558d863a02da46cc8d910264eeaac5c561291d56261918fccab0f076451a5585a05247a2ac1d2b901315606a7590432a21406e02d80e3203555fe0c4855901a54376123831f21b955f618f91c8aaf7158c2d355798a724f5aabbd14b00fd55d62b6864aaae717a4293922ea7bf1fdc499879ea18b1574832c4d5218941760e1861b0aca161c9ef80170ab920ae3358515005e17240ab81ab20ba201c4159064a12f14cc84b557182ae4cb60c9932caadf013c9ba556d805a55ae15a94d2aad3468c3fe514380ce51ca297c52f2285458618f9160a2871a948a155678d0a13aaab2c61b037e42a2ab1c3091fa1558634e9496aabf15a4297869d09dd55762b4851b2625475e2b491d6aab7010428f84eca517159c945534d8af24d3499b5559912e228444d8f93100e))) (q (ReplayFast.packedGroup 6 0x6bc0ca8c808b570e2c1c38dbc89330cbc171801b01ca0e341c58035099a027c24c9083236616ac1be8bf91a9234ec1558515009e45a43f287fc893346741c280e91906126466c8cb31a3235460d694be89330cbc171825300360b942c99403121a3e147c3849904023ddc7ec837a99070cbca57955b1906149467f8d50aab70cbc9c787b7097e1b94361837aaaab15b43e081cb21d536f66de8270a957066c0ba50498b0e14f4a5540e5847a4a7407294671885039611e929d01ca31340d994be9f5300d42879049280d039667f8fa901ca08f494e8c4d047a06e4a5f926d18853ea60728fa91a2a1b9c3428d292a7b1a7c66940e59c4608f463080e51f520cbc37482e508960dfaa5fc035014e20444448389070e0bcc69494bb888252e634287950dc93ea611e8fa8a9134f7482194ea9f5315447d4942d9c4631828bec03b22f9505e1f49416a0cf15f4833522b8a6648aa2a2c1930a894cfe0cc933ea46b00e491a53b18ade4ec29e1c57527854e5e28a942c96d7066c5b546438c864e5aa3dc58f249150ee01595aca0d300b483453d38afa4f4a9fcc03928754f6e3a48778a77b00a49ed534380564d0a9d2c3cf27f113ce2b884f2a71f0ce49c7526b861e49aa8f7c03923dd249e1c38926a7330c1cac7537f8ae256329a7c03f297d42d606e90b48ca715f4329532b8b06218a8d5c2f723554b1e2289398a477164c9d251eb8c3a4caa8f3c1f523d534d60cf91e6862f15bc18b4d0988b25492632c45b2a7915ce0068c64847b15cc1838cff258e34242b983071c4600d426680a1071a0e2c67c8bf32476013469a87e510121ff411e937f19a601ec34f94a9055652e437252c78ae60c1c1a58cff1a1215cc183841b1c4600d426680a107620e341dc838b17e601343f288090ffa225c84692c71a6a4dfc270807b269e0bd29bfc50d0a2a568c6a0534f8d0a0994373807b0ac614546a052c7806a0ec41dc8511202a0bd403d52a1870a31bc5d494bc9a1315cc1838cff1a11404e01a90129a1334247118cf926fe48ee7118035099a02841c6838b00aa15f43f294bb10120c7c11e934ea3f741242ce4d098ae60c1c67f8e231a124dfa688c4bd070534262b983071c4600d426680550afa52ec18f94af2542320407d9329195933263f287fd00f515ce91d856d28f634248fd8e23006a133405280a1017a0e341c592c719924ef4175830301525224408880909a621b442b88891f261f940268bd31782344430d8bc52352415c0df800d0ae61604191810717da031438981db06ca126c12053bda47615b493593bcaa731bac24787bb2a3f0d241e382bf2a3b0eac14153bd999248ec2b6947b1a1200d426680a1071a0e2ca8e80a91022202442b87e5009a547c5e54cc9a58e48ec01a93bd05d60c0c054881110ae101c1758cc90a3e54ce34292929a230ec439083b90e360e241c58387035a151c2208cb704d634443cd551fa42a147aa8ec2f105e632da91dd47b1a12388c01a84cd01420e341c58cf905e202a440487e500aa013491d8d34a093412427054bb81420e341c587e910323eaaa3dc2fd28f5451e2919146a91300d426680a1071a0e2c5f38cc9009a0bcca99547b9a1251eca4494ad8ada4ac2a44ce23099a02845f9804d03661462a3dc2fd2779519e16a869f286b14fc36953bda58e4ef42b68d090dce49ac3428d29080e3322694c03505e634a405453bd9c464dfe2038d34a58f4b1c684534fa372334a963c4cd006a02841c6838b00aa1f94404943a9a134d3c66e92c7009a34245ec52c7806a1334050838d07161f949bf8809258d342602a8d08a6ff388c68a856d006a1334050838d07161f94404823d0dce4d9634f8cbca69f388c68a91fb18ea15b45d88035099a02841c6838507160bf437386e90d0a1d6c34887a90e864d3c5ec804d0fd2146440c819129594d3e01a934f1a13101c684534f899a02841c6838b00aa1f9444b84e10a1a143c04e80ff0b5147ee0cd91faa61b0404abd51fb899a028428c804d23f6388c930923b880e2fca8fdc0a1099a146402680552476388c6848d3517ce15b41c68389276620247c8817b0c1205d40ed881111120e1c489930d0b8205443248795088210f4178849b23f633aa987c56d07120e1c8b286651f0e52a44df83af0f76547291ec1950342324291dc4cd01420e341c4819b0a324ecc02a804d10123e440ba81dd178a101c64e518d834e06cc648516f8c3606fc3274913806a0e341c389132765451e2c094aaa28303fca5550ff89120d22854c7c12b2940b63e086eaa02708f41778d299022215c28f4cff8ada547a61bc40d277a061a2a3c2f12b3914960d193b5205a1492298c331295d14961c6838924fd14661c6838b006a4d949d94341a0261c22143c03f2a7103de44b84e0801b0a1c69484cd001a30dc01a80a1071a0e2c1a093b310121f9402a8d3b01ee35240268bf9101a43f4292838d070e04dc8a38130868306440068c3701ee35240da81b30336354468c8c830ac2186ca98428786822fe407b8d490a62157c0068287186d0d0607b8d49001a30dc050838d07160e1c0268029068235449dd81b5101220343f290fd099e04c409b8d3b02a2170428c86068683003461b8547196618541a045478052069cad68827101e41521a0c00d186e00a407b8d49215206440e58d190ba6) (q (ReplayFast.packedGroup 6 0x16417580350152204444485190a4a0e241c388ef16aa0aec30d851f0f2a110491e81ad18cd147e292805905d600d4054881110ae0c0c3f6851f0e4b1a141d8c56d0dc50aee02c82eb006a02a4408838707161c9438d83b907620eec11e84cd013e0e3440487e50576170444485250ada0e245918795088206443254b5585fa33c2591c05905d600d405484cd013e0e2c1c688090fca08f41dd83b107721c6c392838710c20aea477c2fd19b921862e0856d0c911fb617e8cb6857700d4054880d1136204442b940921de139428787ed10c223bc15d826b0d190806100830308c9080602c82eb006a02a4408885720d22f141008abb17b1151e02c82eb006a02a440888890ac60e241c382fd19ba11043ca8d290dc5149629285470a32388c02c82eb1a2a0c0c01a80a9101a43f44088857071a0e1c66990692a422fcc15581b30262038c0a88d128a8f149428c854695e33294100809c8a8f0d2c65645259b7a0bf402c4519860e016611e80591c4652b46304201806a0802228c0ad2a5610ea072d07717d901ce127926680b3016403980eb0b0e45ac5d6805900e603ac2b1858701ca151c57886850a3211445918525037231d2591cd150342320228cc68520260e341c2838b006a133404f81f301a6006402587e90a3220340c880a90312061c17886230f222ec4a5e8cbc95e3079c02c4547899a027c66e8cf91aa206e40f993890a31114698e850d27ad01ce02c8563070a0e241c3803500e611445788b230d0a404c8c680a710222034444889b08ca139435486990b822d54178854708822eac3ca948a96ab1a148099364964708142284af180e601640728d2903cd114603980590ac6161c0728bbb08a2079c342931d0a1a1682232ccbd0a8e3212228c1b9174e32420f3c5630dcd01ce02c85630b0e039401a81e70d0a11443e080732026119457886a90d322c8c0538809101a3e4444d84e50b822d543e08563070a2ea4a454b558b820e341c4918302f52c8e2b186850f82404c2328af10d321aa41c28b23032a2eac8b194a920ae103c26a94bc96471a6435483851752458ca549057081e13549504af1806a32146378195014e203444d882d8c2a402c27244658d0a404c3e08563006a56542e084e51142204ca499055190901ce3e086850ac65404645838b070e00d4266809f1a7631c40ca8bc1014e146498e81db102243c442b8bd300e609c2228c1e70d0a03946de9013297e51c40f3c05903ce1f0441641e780b2079c6418e2308a1079e0f3930e88a300d45fc80a7101a43f46408bc103b643c4a1d8bf283cf079c02c8389070e0bbca82881110ae41a44168b23178a06bc228845508ca2d52228c389070e2bbc2288af0978b2aec5e24b2397e62aee0739048905b158c37541e780b2158c81680e51b7901660728c590d0a563c5d6909b0422316434280e5047a0eec1d8838d07720edc1c58387006a133404f8d292026346428a850f26ca0bc40548809101a1f9487e87f900b2210c416815f03ce56340d0813083cf08440b881f303ce2c8c55d953d8ec6413a954c62525512eb684d95551759414e0cd80a6975b31643428bad2026426c82994bfab1a1494a9e4bada13631640728385175a52fc0e592b4a97f039484d90531aa1426e62c94bf0d0a039401a8d2920264d9417880a910222224aad4d19a02600d427088a11136204c45e80a9288a0bc468c909b197952fe67f94beab1f33c4809869f1999563634f8c6ea1cf1f042b681c521cd34eeaca85c11a7552fe07294bf1959556e2a3869f190934a63428cdd1a52540634f8cb6a97f316407294bf1aa21a148098e232a7952fe62c94718d0a03946de9013261f524c7118cd2a4cf0b9c93382e2a58f0a2496386eaa36f15b41c68389006a33748db8c710342029c4048f9102ea05ec0ed86090b224c3a8dbc1bf0c3606cc8db8912a3671704a355053837a07cc61b4dbd9c4633e26a8cc710a4a33e26a4c56d205934ee64581a7122533662aa86ea98b30394372879528de08147118c58995b388c5dd4c5987120e1c01a8d1519f20bc40548811111206cc2204bbb806a345467c8cad04030bc42a3952b01510396100823d19b231340728c590ac61b9c3428d290d3e310a072c23d0402336462680e51776145469d868503664c7269dc23d0402388c1028c6099b3080411e8cff285931ee9e380a6979716440fe80d697830e341c48035032a51c40ba4bb58b2203621d1c3a30505214e3b18fec8b57414c429414d8eea05341ee44998ee61b2a100c32f05c6006c100859101a9080624c919d065e039407680e9178208045e58ccd190a32f428a8577035a4dcc98e8cd30d0a0812100c32f05c6006c8ce80ed01d22f0417280e50b5608041bd8bb50d0a34a46488bd90a2a069c98e4bb58dce1b942a8878b01b2081c9ce4ba7835a06bc68a45ab994a354404e420185560cbc8ce80ed01d22f04072803504021a1469485ab0a2a2f62100c4990aee0cbc8ce80ed01d22f04171801b05ca03941c286e70dca15442b6878b01b2124420c82011eee2e9c5d58bb50a2a4dca5e0c0e5295e51bc34284bf06f60aac5e08cd919992f061c58387006a2f041388ca518f6215c0ca8811014d33665e58c8518de14540ca931c97830e2c1c3803504e216ac42b851510222f14a808bc09907319c2928cac97f3) (ReplayFast.packedGroup 6 0x42dc03285910b554e161f894548b574db42d584c3270940a68f4902923dd57c60fa91a4abdf22744138138abdb06cc1ce8aeeabd7006c00a8094abd31a548984823858e208aaf3c5c1032224fa916d22d24a957960d9809ca6d301349b455e38ee21c3a9e2c7ff102e4f12af0c6152929577e2f581f90cc55776846914b263d4bd634292f4abb71dc43f055d98af21c82aebc1f5037a575620690ce9f4315fc0268809101a3e4c40080c11f563e8403c53fba666538219bc58b0d6e1f449fd83371eed574e198837aaba306cc05655cfa6da1812954d2a9031d573602594e0ab97556c7c653b7a76e16729aac52b26a957263f68dd0ab8f132488d55c58b661762ae1d2c51e4d57069628f70ab7f1a8c3af8282ab7b4b1474547d18d6e1b4219bc3370fa21c3aaddc24705d13e8609d8481064a3e82adcc31f05ee0deaadbc80b11321522adac101220d56ce2ab85530b4d405e2ea9016ab6300d4324864f0b82064457844af895e56be3e987e09a732e9c69c55ad85b60342abbc2b52aee541291dc05b01c648eaad4c3970505569629f8f9897b306fc5ec559d8a2245a26decdbd00f1466e2ed919aab2b17aca05558f999e33448ae558d8c36063aac2c5eb27e549ce28692808713181c1c486d29f6f3edca034d29806a02a4a048809101a1704694509b917622f4939909aab070fd41ee557f8256566aaadc6850da5448e2c98207224554ae95c91449f3300fc7cc52358c1e48d2a90d2fd026d538e2ec8602a967538c2ec50b5a96642d2a84c59103fa0362383c7070d9520fea3d883f248540ae921902b1a6954060b590b8a9df076c84254bf91a651eaa59c011002603740f981bb2afd522e34286caa8f7183c2e4819f0c7151c644b9254a8771dd43b88662a85b14fc80d541986862f2a9fed15d02c2026a9ecc3430e154e26260911aa6cb49d4718530f8b1a52ca834c04f20d14b8e356947a9197232c476868ca5831f8495fc5eb20dd41a6017906900f534a64008d28a0d34ee427e959b027e41a236bc6d50dad4a860f99178a49b0534302523ba476459c0b0924ca513038c02d8169249943560cb8157073a435291ec4cd1146217c43a5231919a177a815c1db20554706017815724aa17240d59230a36f49545a38c90a31b0a2c36551838bb64ee28b5c31f0e1d44ee9ec889ca1e3176c864c5c10c0142c615586caa137013c2ba802f117622e445e88991146200487784e1291a4b0403d5099833a4792694c8a31a5141c62ed8600a0d316bc4878914a0930ad4493502d8f2a1932809c5e3248d1ec63d88648a017495444d88bd288905e60ed81789fc31e943d894ee9c47010c1809070988715bc85381c3188536f609187e49aa313ec27c80571a7719d495f86b09a534ee48d0959a9a3322f440093748fef1fdc4904d15891611742654117822e009267cc5fb0c9122ce2c8853f1165337602d912c85970b2c15e83dc99a714fc3674ccd86760cfc65b4cbd828a0f7265bc53f2b051f7624b84890fb92e9e2c68ba6995b0e7421d4c91833200bc0ab81112549322e2c882072276063a63ac60f18e9321618f939a99071f3c4864bad85162eb2640c00b026d31d60cc863898e315bca844c6f84a64702630d2b90c0d316616286b90da12fe61278bf8989b16444594c438c2a15bc2c8804306020c5c05b8c430cca3e1c8904c4785c203240124c4381964302325c56f0c2a0734325428b857e0a2a5fcc40d05fe0b825f9c6b91fc12fb62e48638860b0c1420681c127824ff485880ba97b3186c0c548b380b6036c01e88b28f7f2f4c32587bf22c52f4e32794190c992f1602d803f20d52f0619a80d709160dfa5ddc19b034e06d474c4bb1850640341c14bad80264b8a5d5c06321312ea62aa86e8974f1dcc3ba80670a1512660f9818a83f70c3c34f82c909320a0c1c781fa96ab06d40d98eea96473bb40dc8f0095e302b481484de91df495487c9242866715dc2ba8dce83f703a44f781fb06660cd42d584c305a60e0a0fdc0e901aa035c1be806303f521861898d488ff3366c3f6d58524a91c867db859c8e37495477c45478aee15d477d45258ee6142a28cc31319fd11962b692888777154437443b98af64ee21dbc591067243221c4c151055601fa1c3c32f05c908f631d863f0a86136c2cd4201865e52ba072c3950722063202cc05905d600d410080a91022222411e80e507120e1c1818307188631348098685036611043ca86e30ada50b215dc50f0b3908060728059047a0bf462340e581ca161c292820101d645aa100c05901ca0bac01a80a910220aec183888904010aee1dc8059076e0aea1dcc0590a4a03941838587261a46da1dbc05901ca0c1c47781ad0a8d0aee17e8c8a81cb146402c82eb006a02a4408885705760edc57880e520d20c0c66643b78a4a1ed402c82eb006a02a440588bb099a027c1c5838d10121f947c888111112215c292856d0c4e08f41dd872107720edc38d8389070e11941088b230fda110421d879b127224cc420916f10c20c0c63790692a421fe41af89138a1e501a430c1ef02e91fb6591846500b20bac01a80a910123e44292838d07121fb40df8c7502f6244c3048860964706443f6c5250ada43aa232c05905d600d40548811111214942b6830308ca404c28fc6850dc50aee02c85190a4a0aec17e91b68577))))) (q (q (q (ReplayFast.packedGroup 6 0x11240c74259a4aa227441385c911de04440ed920c824b1384080c6850dc903fe01a810105aa04942b180ff0a7a523c8a08f9704b20bac97a86d284b30df44f786911efa1b42092c10104b2049423480352cda0b5496287ef127e3bf23f7c2d50fde24fe0d3964c8fdf49b42bc92c505d600d476a82f31dd659ac34284e1263a225c0c88bbb1f2630dcb1194ae8ecf146404e44698ada00d4b40966287130c3c5d8425982020b5412c919107125a14b264389a3224b1472882f5834e59c2146c57527410966b2186850a320494b42931c824b4644080411fa7520a8c1ee4101824a0e2414692c502025994342931d0322069caa6819b1b360c4c2348d8a82034b1401a84cd013e0d2c026825b2cf60bac5ee966503661a1434f84e11142201c9ff931f0556047c3f782591e2a040476a428d824a158c01a9663071204942b1828d24de1a1498e85192b6a24fa146c2eb006a133404f834b009a2f740d987670d0a1384450880727fe4c7c0ad811f0fde096414682f48ecf27bc8574389824a0e24b328685263a4b140d395b51ca111a608084bd081a54bc23443898a325994342931d2b6a5a12092c125006a02a4406889b09c21a141c487672c8657223b3cbb3006a0494054880d11361384a0484cd06961d9a5d9c389006a0494054880d1136138434296432c5d0e2601a81250152203444d84e10d0a50242e0834b07125974b3d965f0fda2fd45fb8dcd0a4e17f436986c90bca17b41618f770d6a3f6419687e30fc20bf417287af1fdd0e2609287ed1766586401a80a9101a226c2708685100250242e08d290712149c7414bb3824a597a038c26b000e01c409847678eaa02a440688012cf22022092d57d06964b140928767013a06cc98e8bdd0d0a590c6e84767824a55f428c92c5069637445ee819b1d8a06446a282eb00b200d49e085310dce5704342857f278a1382092d2c52afa0bac052834b289604940828bb10ece2ecc688cdbf05e636a25d9c04d17ba096c5aa47678ada1d9c688893f834e585a092d2c505d600d42668bb3024a55346df893f014e4c7417985c11012202c3428da91f26228c45d86e505920a0cadf9413209e593c30385271b990496264812497bb00d4266967697671d9c2b68d1124de06440d98bdb17ba4ad23b3c56d0af2016401a8d1124de06440d9868509c24f143b38bb32569512eabe82eb014a535c082944b05d6535c28c8579006a13341a5964709c2137c342967524de06449e08bbaa9af0bac25e81252897146496296710322066ca968d8a824b0bac01a84cd013e0134a25819129ae137c0958125263e50943ff831f0fce091c1714bb185921a7c5d8947caafb4b14abe8e870ada1464b41809cad0b069c0d98e48aafb55f496282eb099a5a046bd8e7503660bcc9fc893f263a397c40485c10d0a0b24a3e91b10506228cadf8e8b209e15dc30386010a4e176c9dc8e82ad0706cc688568185d652b2abed2c50a3255f4b38d671263955f6175819103363904a96d3c12a45512e2bc8fd723be0aac404837b1f2655f291ec56d0dca2ea4a96864ea13715d4a2590158aea00d404f88bb117222f440588991002405484d84e109be48f43aa85c30dad59fe9b484e0acfb03fc865567b806a02a4a04880d113613843aa880110121334b3cc09f2bba01349ff83ef1b7a19de12e8676acef4c7449f9675814e203440088090eaa027c0268fd7263e36f41329674a78b013401a84cd013e228444c8807278a4c7c9ff8259023e1fbab3ac15b0ced535e026889711423e4c40394d6a31f463c933560f8b02583aaf0c5832bc159ce27096718d0a5982b37c2fd0dd159b6054880d11361384342966b85aa50d2b34c3130dcd599e29c932a9a5315d469456658ac649bab31c0a9101a226cb2a5661862651bab2fc0350152203444d964509c1462e342918aacbb00d4054880d1136138440488a31f265024b2795d8acb73e4c451964e8cef0a3433b9378a033160480c565984a60ba2b2bc527071154b60c8952cacab1384b29c68524dd594634292109a2354b4937410182023442282c52b0a09593eb0d962ca7330cb49cc564da63a4da63429434842b085410e9368ac9752c43119020ac931e8c3a15647912e22847c988072c75591634296438ada49bab20c2ab27fd535e98f857929ae0302b1fc4bf2c7b1edc3f1563ba7fe45848e45639809a4ffc2bc91611f5558de18f963585560deab19cf93239158c63428822ac5f1fb47434cd38d5a334a8b5c6ad22d558b632994411ee63e6c14b9025121e51a2b15c48d0e1958a66228f9b199516ae262837a86170c2c2d556278b22081c06945ab897e16aab12c7730da1588e0ed831f01895886198837cac3f554c821d04327b9587618f95f8a75b07149d6561b9f361bdc32956198fda35eab0bc1b31b2558560769106ac273ddc1be56119eee1b4aac1c38f2b05583e29185a0ac1b013412d560b8256137ab04c7cf2c09581e054880b117620247c985792bba475410c943cac0b0cc4386516da2da006c7c2560385f257e2b00c8a3101157fe8d08078abfb0cbc8e255fb9fb21f825f9c06517e557e625f837a842715e445d88b9117a202c7c9880123be4754109931eabef15f402a93031f5557d60a2816eabe70e441c982e8a8ab06e40d08ec48b570b241c1433581d22f2c19a81fd2876) (q (ReplayFast.packedGroup 6 0xe542b687b50c9e2dfc2168b5701620424a3281ce961f3234210866b19f6337c1e683c3099616541c8838f084e109421487b513ea2c545af8b65161702c40848bc50219108666f83cd0786132c1c8838f08422df45c68427084a10a45878b692d3a2e72210c391071e10845bd8433086a10c45858b972d3a2d8a581c0b103b110861c7841d0846108420f8b5b16062e2cb4ec0b10f6a0762b4dc5711e255a665ea871317f55a5e34f86d288cb1a6c2324ec1832a3b0241bc83724855a563b18742ad2706ac7155691865e5a4249fc5e5127d5a4610391c4ad17589c6ac541f8d36507ab43c5590ca15a0e4918776acf31db4a464201a06e0802b21d5ef09bd24fe08d893eabf3081c332557f840e0362a81d503101952d628692e0a34317048d053c5861e1ed4a3e51cf8c42081c8e750c5917622f440588991002477cabf90ee9a53046c8f54d11917a24ba3fcc66b2969199e35285330da508068ce929d218a08043338ed31b4e59dc7064667a53a143c3338d5d1bee013c3fc4667a53a199c821850f2cee36a461bc1a711df54cc98e46678a1e4a746c792c51daa097e28787b51a520bac91e4201a18a136412f866704024314287857b253a23bcacc8d69176e2ee43da92930fb21a6c348916328d6173cb414c0d809e143c45d88b9117a2264451880109c2565c03d868516a71ab485848ef809e143c3fcc15726ea4e5c3ff87fd0d0a226445190ef2b2e0ee42e086ad0bb64a74365860105a605bc03181450b225a1a333c201218a199c94e8d5b05d600eca56804f0a1e13647019255112e228445188072b2e0ee403c807b0d5a176c0a882ab0c021b2c2c8869b0bb216d433081db040e23ba333c50f2d16199c2b685191bf60e74b298fb88ccf4a746ad804f0a1e3034605803b09b2380c92a88971142226c4518807117a565c1dc807900f624bc35686f70dea176c0a882ab0c021b2c34d832f070e54b417e85d92bf22d4c1bd801f04a616d40ec8f87098a4aac0c44201a18a0804333929d0ff2410c28781a7263a1a149e296611a211fe6333803b2086143c27a80a9101a226c2708685253a069cb2186ef2cc20764b3c8dbf073a0bf457746678a1e4c42100d0c50cce4a7428787f905d630dc1c38201080614646bf8d9b24aa43e469a47f9a53a143c01d87f92d1f02a4406889b0e4b1ed439284e08ccf00ecb4782f305d6013c28784cf258a199c3da923c8ccf0bac04f8eeb2a5a08041238e991776199ab47c50f1a51199e0888666ab4314cc36643b18ba61ed4a3583b10c2e5682b46c5330ffa228cacb86ad0d3a1b22b45c2472a595a26955968781b20dbc069568589263ddab41c7cd0e8559e61d787632cf1431694c90c4ad031b4c1ba8a36acf7476c31f5679875e0e9c1fb86cb0e5a0f1c35f56758b224592b34c403031d585e2b4869d2cd1556e2e093138ad214cc98950c5a53a43146d18f1b1d9e4ef470450c5aa5e15ec862804f04be144caad8dfd02ae01e43fe88031002228c42688bd07724cdc2ed8e2b0f6a1f8c24d84bf1c3e06a411181db2705556e289952f0af6133c04f93bd2ab63bcc0da93bb12622024451948d07721bc42ed88750b22182430796170cc1556e2b6955b2753146477250c58af64a746e28d9517c2358c5f29055101622ec9d493371b8e15b43da85910c2a51ac2ea87d90f9a43129d4d29d1ac654bc28696752c7e4a746ca8d63034e2f9427a86ef03b236e4179839d2a5a0bf41298aef22aa0fdc9d45675a53a15b43da87e3097e556c6dc53bd8a264c42851d3bd22964dd212fd03704bd1d9e2b890a285eb1154372425f8ece4ac4b3a85112cf20c4c17a8e011dfa027c2e481b50fda097c10081111d2d0bd6b3c851105ea470471a42f58a220bd2b3cc511013a59e47008efd05e61fb2b3cc09d0a2200ecb3b8e3502ae06a41ce85c92bde4952b3bc511262159d601d929d1b32359c0d38dd10b9259d418985c900764a741c3820108063624088860f1a6a2dac41d90fd113604dc13491eeaceb359c6cc81a7013a07641ce95c1101a43f409b810f02223624b38c621040e0622007c00f2b61556e179952d24de091c3428f8a8ecf40dc94e8dc51de238a404f802d009e133c0ab81a70ece3d949b88809101a4c4440090fd0a1a01dc15591990016044475c966d1c520274179955b1f154ac62b682fd256159b618982008ecf1d9c0d38157005a0bcc9de839d101a43f486a81391d721704b31c61b28d5597e356964d85561b42b23cab329ba2bbab22c40d03b158be2069464ac470fc415c56198ebe0ebab0bc2071d25406e020853520355726268804120d50e1e17e8386ab8300cca1b55bf85fa0df2ad8c03703520e74098557d873a09caa97c031006e38227c5c1b3073a3e2c0564bab8b222eaa604cc09180e0f72a96c32f259123be4778de8aa07226c27254d7904e2152a55d52f08d5526ea6e809aa91f37a40d48dec9d6b066c75a544b806a226409253c5834e591498e53a990a654ec37251418c2a15b48a053a19fe611aa821d04327854bd608894aaa41b005496451418f6a56c289ec00b04e51eb63d695029fef508c53547338e663fda7cbd3c70151360e5218597148930de6c982f31b1d2f760d9819b1b052ece0269374976318840c645498ac2578440488970a9124fe2e785be8fdf077489e949a88d3) (ReplayFast.packedGroup 6 0x1c4c1558d3d068604245498a5b0dba2a32045c1c5112a1284236839307220ba41a583cd0786132c594859516f619040658a7f032e022c0e78ad303b1022e1c8838f01162bf20cbc391072a06440d68197030e301a53fcb29038a0d2c2ca83cd0786132c236889509422dec320810d07260e4417480cb09a6019c83580890b1a0d0ca5483950dba1b842ae8b79030e29fc0d68197291d29fe1c8838f16262bf45768b110e26099c66d46418b1a134c1c8838f152629d453f90850dc2109c2ae8ab50c8205fc0ea4b7b89a611b41c9839105d20f341e184cb079e0e3c0848349152629d453f858b0dc2109c2ae8ab516f319040ec4b6985d611b22a1c66b007256642e485432791225644a8b65860e11b2539c3190d3e454244acc93038a2ca4605889514e6325c1a583cd0786132c2ca93130ba6076455a810d080a0422539cb65192607145948c0b05e22254055880d113600d453992c509c254cc6574a738a2a143c5398bc696cb324c0e28b2918162d9444a834b0b2a04241e683c309962ad49bd81d896cb324c0e2834b079a0f0c2658b29181622545b28ab526f62ca40ec4b659652302c6498895038a0d2c2ca87310e820e3c0868041007e325c643839d16ca32bc0ec85d90b922c025b2c01707260e4417480cf22c92d8e2ba93e696bf0c042364a9387220e3c53a8a7f08522a4a5abcbfb056a336a5a6cbe9056a332a594c39307224f3252dca5b04ce29d258acf9527652c3e9d18d1c9617143c07f4a4f814a15e42ca806f0052144c0828213149e166c10a91de9613012c7de4ad78a1a0b543694ad387220e54ac64ab785aa572a556c0372af92a8e01e846095333e4c7c887ee838b2a140e24a918c124692542c39307220bf41734a7388c2327a527c0290af220244068f93100258ea518c51501fd28be0c781870c360762516c4fd2cbe420244ac191036a066c6578acb18d122364198be10a263472419c5151065184e3ca863a8c230e4ca96446187260e54269921c88431884645440580b65722107c1db2155022e58a842916110216042808b20d5071664683cd07860e3c210820f182e101426584610cd633ec30a81a720aa00c440690fd0c2228dc0e28c73022246cc09b4611991a083c60b83cd07861014265842108c219ac67d87b90c2a41544048f91034e106c5d7873f079e0e141c8888d14722a240e2875318e64bd48f281db0c22184c44a91a527be340467686bf0d5e2a12446cc8d041e305c1e683c3080a132c21084610cd633ec3dc81a70836223449c8893149211745568597153214cc91e8ce491271d4c8a6488d834e24947d8846d08ba291a236c39307220b9a230c3cd0786132c20d8c17191a0e441c78a8314f6118455287810ea61e7449c8925071e29ec7d88aa288c31ee42308cfb035e290a202cc8d041e305c2108391071e28b4517846d19f619ac0d78a8314f6290c2398911111a21f4202817103a111b66468421041e305c5168a2f19be0e441c7862708da2a0c53d8a310f021d4c449891094631ee4552446d99be0e441c78221043e1ee430a846d08d607141758c73015600c4088880d21fa46cc0994a2f99be0e441c78a7f14ea2a2c3358cfb0f722a4c3c087530f3e24e44928fb1152128b6646820f182e10841c8838f035a2ad45168a7f14ea2a2c214866b15261ed467d4a2d841e305c64681ad083610841c88a2d0cd6086c67d8615039e4154645880918923e4ca9a8f7317aa101c6764a2d87220e3c541841d14f5083e5188cdf079a0f0c2658421191a0e441c7820f19f619ac5418a7b083a2a2a107c421079a0f0c51884cb19be32340d48ab507260f441c8838f072a070c5168a73150629fc4a78b65043608840218a4f145e0094107805b02dd28b621083cd078628c42658cdf191a0f441c78ab714f629d41108a2d2d3605ba55bc42516ca10741808a62956b0e441c78a39146e107451d4a31884232341e183d1146207342b78acb22fe31cc5ea816f03264c8a518cc8d19f619ac21087310e8228c455a8ce50bb2172454d4ab5991a0e4c1ca84d11fb6011401281c1009631cc088805b189215e499f4a31884232341e183d117aa05bc0ab8a30884332342ca83c307260f441c8839508422ad467d866b15a62b5c0858bd502de06ac415815719ca2adc4b980450162311a56dc31d20b12b5e06d8c490af200f467d866b15ae012c56d8c7315f7044499f4adb8c4207040724ad799f61cc43a095c920d633942ec85c9140d2b4e55a8cfb191a19ac2ca873107261d041c783950212305c086805b2b9233948218ced09a62f140128cb9011217642e48f8d170a099c5a64acb8c36039255ac4210b2a1854a768c17021a40c4203856d0f82339467686490c9e133428795e6884332342ca83c307a20e3c66f84210cd633ec585821f04360884569841d0846107c56b810d02de2ad40588aca95af18541c79031080e3394676850f15b615bc3da8ad719f22e0a56dd141182d2b4e66f859507220e3c56d8b2915a62bec58790d902112c3e1e683c307a2070c0b780db041d2b6e21a83c307260f441c883950f6a279456d816f010e020c0124b0b991a10843358cfb0c2a337c1e683c3099616541c8838f161e2de44ea856d0f6a193c5c88b65086e2c2c5af4b0f991a10843358cfb19be16545878615079a0f0c2658391071e))) (q (ReplayFast.packedGroup 6 0x29fe0d082f10159124e24992ea949f00a42898a4f05d6581a2ddc5130aea4dca0a5c5bb0296047252dc0851a411f469c595968bff019c2c6850682ef20e40bb44e989d217fc52d8a7f079e0f0c1c8834b29522ca4af98cc3183e0c7c5498be105b20ad47e687130fa234aa549d50510123e4c18f834b079e0f345c28c5106923e6c5874a5b8bfe13a452d8b29183d296e5b485ff09d246fc404880b11762a4c6288a5b17c22a1467294451a564e8c68e8ad38b1e468a52dc4e90bfe2a4c62891bf0af2296a549cafd198646fc4068801014a2e145f0804916f234748b482b514ff2a146724a798af247222ffca850bfd20ce3108391072a2a4a2ffc39109d217fc41994a914f200bc28a83c3079e0b640428391071e2b4c2938a7f0e261b4c36886850d6e13845ab8cdb11422d04409839d168a346c61c87b709820c742354a7f8a4e00bc28a8a7f0da52b4e53c802f0a2a0f0c1e782d90e7e2b4c35f8b430d9629fe34284e11142204c5a28a7e96871cfc1e786bf005e14543898cdb1a7a3ebcb2886ca95a729e4398874116b217642c790e50f9e1edc38486ad15a6565c45288ab1132201c87785c919f63ebc66a4ad387860f3c16c838f19962b4c69b8d0b0b920e745a14b59805e1454042856d16c21ed437186e90d0a0bac27088a110262d145ac8b2918212d6601784e11142201c5ac839d19be3ebc6854b59805e138444f885704ea0ad453f4a7987860f3c16c8bd5179a5a643e890e50e621d041c787b50f6e17645fa8bdb258a17240db82ed073a2edc53c8b5901622c023e8c50d0fa222325cbc04b17170c7ca844b4596d202a2419c5ff007213a41c88b45172e20cca548b2908da2e2c17587211f6e15dc69e4b9d838e527a5cbcb29172e2df25ccc515288a4d649474b9787222de4a548048968b17fc01c84e9168a2e5c28a8b290d9a305c1c88c012952535415a8c10972f2ca45db4b8b976e305c613956b18212d161c894a9006a02945b48049015220247c98b450e421434446851529823f748ee8bbd009648825a2c5790aea2d148ee8b79063e31146248bbd17070ad47e64b4587860f3c16c838f17d233b46658ad3168a20cca04812d2aed2de61c9839509a653ea2ffc4e916522de40138017007e2e145c185ff17161cc43a08b7d0b1e45942ec850d010a2e460b48606959706fc5654b8b96d202a440588bb101a226c27086850fda2e2ca22965d252634dc9d18d5297174a4c67d45ff965217fc5c146118ada488a2ffcb290c222df49d1846d16ca57cc175831f0bfd18461e783cd0a1e309c9d18610970b41dc0424b83988a31246009505101a226c5be808502d214fc9d18c550a1e451426f4b79965202145bc942d010a30045b4846118aa2d362878b4c96ff442c31e4b7d879e0f343084b7996ca0e44a548579017a2ca423695f308c20bac18f8b79007617fc2878c271a1602a41ce81b3101220347c990fd1f5600240038f8b16f7136c09b45ff817a17fc5bcccbf182258a47ca93f88bff02142ff8c27169b5024589c5c123fd17fe01d80851f36205c40c8899114e137ca2085c10bb605a429f85fe96234f8440b4a7f9652305a44ac569112913a62748a7e95fb0e44a544aed8a66465a53fc5690d3a29fa569cb4d19d92ad627d80790a66176c546c1510c0929fe29984ee912b1a7428e84ee89d32d9444a84e9008a29fc600804d0af2306c04283cf079a0f0c1e889ed1f56205c7c98839151a076c34e94971866490c0fa8c08951b011c0228c11073a009c1e783cd07860f441c8839510421a7498994970b8230cc0db8137022242ac6044a7f912a13a40238a7f188a32fc2bc81b314b6477a53fc4e9004e02141c88395151a02a440690fd14fe313c1ce81b32626170409b811118761884549c1f5031d01c6004807094ff29fc546c2ef05e62a1466f4a7f912a009c2bc80a914b720247c991c913db0c7caf9489589d2011c0208045004e00445db8bcd17b60bcc05488091f2622545de839307220ba418f88e31f362fa244ac3cf079a2a14308c3492be513a630893130a6613a2434c2b522d113a627483c300820f3c02382d90da520b634e95a08d9b0e4c1c89264810b2d9404246418b263e1484f80d6838b3dfc3684197805e3032045c5690d3a1b8a042c895165207141c9839129520ba418f8085183632fca828033101220344058f93113622ec0458d170cd6065c2cf87131a360d0c6278f9b2392342c9d18bda832f15e42bb8c4f0686346a045c7b50ada1b8c342869d105a3412042c8950352065c2ba81c5112a12841c9839105d20c7c1a583cd0786132c5b48b290b2a0214549810d021203241a195c9011630e460f871321160aea045cb69112a0714055881110da0d943898d2b2086143c8a08d52810b065c04581c5112a12841c9839105d20c7c23694a906960f341e184cb16d21cfc1e787950dba1b8432083430d7e21a4055881110da22241b283610e260aac5ab8cdb289a1b344f68085151921a659481c50696165461c8713151e27c4086808523762e642878c1e8c832ca40e2834b0b2a0e3c0848a75151a19040558c111802099c7cd886906c11906408880910da22247c98361289a58a20cbc08b038a2254250839307220ba418f846d29520d2c1e683c309962da45948595071e309c66581ad01562044436836506c2) (q (ReplayFast.packedGroup 6 0x66c75293418c364bfa988c50f258a23bc79945499c264d0473185492621573628895e0a91f4b149a0c511262357c4797509183fe5942781c0a11f2621d4060860926812976b4d8e1314ba49b47814a5d84ae14fc78180330b520274287965d181a0bac44c84e104ca09a452e8a77291e049233fd3111e5e42449888f2f013a5734799867f2c1a398a33fc4d30b1a23bc0ca867eab9b4c44797961f24ea398a848c5212b9a096a7bac583215d152630a85489a1b50446d68f7521223dd404e85750a2200bc0278ce119be34343ff88a500f24ee40a885db2cb6228440980a701520644175965fa56a0812b2dd0c91a39343640588991a1a347475285c10ada4e02accc6f129193dd604e8575005e3ccc28884d9009e4f843ff88a500f201eca4693b902a20aac35685db0c02181436585c10ec23ff40fe8f750c3a1762a08cdad1db202742ba85112b3259dc79990919c260274288909128221704a3650918c2a15d4288802f009e133c44b88a11136201c45e93751db2424473193ff292a163c54846a9860652a412786e70dd21aa434c918f0f1641943a186230ab919fe33f8ea4a5e700bc979908ca5b701542be92daaca34c24ae75513807a036c05b4b0f8b26016c8b38095012e2c3c0a29512a57f446c3028c59257d592619882e4a8bf09e4a47524d8ada18543da946d0c9e17040c88540a48b15c42c484d3248944f689e8136a4130a641a451938eca0a22887c5930ab909660cf82588c9b1ed432650cda4fa1acc3644ffd899a145401790ef112e228444d8807117a01ec54890ef112e228c7c98ffc952316744518f93219a02847d580c106aa076c79a961b0de63cbc5488874a19b398ca228e769ffb163c3e7870d0e120c7c35686b71f56565c73844b18cd6443c99b42d18c2a17a4a7091a528be01a47fe42c182d2482416882c1096207fc92644b1a41205a407d943b0486464c25880952b0a43320c5c615037e05a40fa8c09299208fc0c580130032121c8ae8098a6a71f4c24a86648e9b1d347d89353124509d637386e90d361a44b24426d805a01da002c275000a09b2b1dc79124cd58a63c287c4ac270f4c1e282d89f4b13447d2855cac1315e46199552ac0f163c8f155f18b02148c431539f8c2a16449cf55e7a26249f2ae4c6212be155f61ce8a76aaf303745ce8d52aaef01142b5858f29811bb602786eca543160c2d051138ada186c88992a0aad7531453b555f8af2027c01c80a70a824c74a9f91768b4f158c2d3553facb62022a81c5d5230d53ee2aa94c0a9e3007c0c754ed8136025c02f92b8a9831344869922a9f0b0d1c7c2540da81a40f2a47c3f72a753fae23e8fea894f12ac1d984a6a89b15643c950ab8ae242aa664c4cf009e144c664542d9faa50b498b5447808a0c249738fd1285b0724085516d81b645fa829c71329a53eb601682b51f59224e21488929a1b00c482945a78b0a169a5bccb791a193456108820097e70afc5f94c6f868645b219ec33d18dd08b61168d14a76300749d842518d320942a00c561288d2f6e2b88bda927f188c49f53df861e51f29e6c3f12a7d329e0428ca6a433067c90c40c38afa030a90bc0a3242d472e01b91caa33300dc8cc407d805601f242fc57b10bd4f264059504a717160c80e537b903621347ce4c398aea30e48ba5323a13a03fa98dcf93114658b26dec07b04ba36f293bc5db0b8249dca2052f580aa1f3c2c792db8e1a1c2418f86ad25b54bae1a1820717094a2e287965ca4f700d42878fb6a4e3036c7ea4c33917630cc45c52658a7e1b4291ec02d056a01ea232c69108c9487e18486eaa43b011444a46bd8d3e1b2a128c2510d7a1a0a7e9c48107de0a3c0a98fd2a2f7210c0f55179856a50028a8c66b0056055c37651418b3a4c5498f511f89921f8a841d1a328e12f06841806306722f04b0950d98a2a4b1219bc527066d432e0178801113649c49ff4fa3805a3e8c9ff4d538b26354a855c309016e157400a818505cd427e8c786ea91c7238c845c01111291bb62ba85130dd93f86123918e916f0114aaf485f899e00bc28884df09c23ebc42f85c30b8e1b5c45b4fdd8b0a40727edc3811f4306eca514f4d8a1a4b126f6c4032951354e8308343003600742ae80d7030a0ba269ec5612af134de127918e8e4f15fc3934d1d8a1e5262298c2f90a61346e020921e9a2f03f4865425980720962685c2ff223d34160dc95c09a030be41c14cf99efa0a9439f83dc99b7006c00a809699ab172451f4ccb891e0b9a65fc495069132be71380551bbd327e01a95030159325e01a927b09c9324ea788faa990f15c46434c8b8d0a3522643c1bb263531563da8ba90c9d313e22981d8988f07648674c458c42134c7a64c3b8c4207d40dd818900264b9a61cc7131f2622e4a754c3390723e4c3f74c2780b6589a606c817114a22ec6064c1b90123e4c9478fa0981b586ca094c0b8a1a555a604c1f522f1301e30a92470f9e178c7f087d8980351cc008928a97eb163cb044be9816e00549334bdb863a548a5e6c1a323bd2f1e38985770b3d2ef62e0917a976f00a40564b8580b62ed25b0c1dd1ee52d6694e80fe90e704ec4394147828e0bc41778f0e828f3cb41798f04828b05140a380d296af38940cf8dec968b3e4c9104b43868647725a0c4d10ace488a587c0d5092a034a549c1a3014d) (ReplayFast.packedGroup 6 0x152452c83f9186e33841e984cb047615245418c3707f233841e984cb042218dc52482e082e722041fc8c3719c20f4c2658a39046208ec49d86370ea210bc3c08b1d127224cc492887d081205cc61b83f919c20f4c26582310476294a204c47d081105ce1709431076640f40b98a4c92770fe461b8ce107a6132c11d8aa51472220461b83f919c20f4c265823b04220eac3a286331e5a2ac2440c3f9186e33841e984cb0476552454e83f9186e33841e984cb2a9208ec54d8a3907f230dc67083d3099608c42a495490c6a28fc5998b9308fa05cc2178781207a220449d83ab0e8a2c7251fca390c6a0fe461b8ce107a6132c11885492a921d1c51f823b0c6a1d1caa2892311fa2a0458ec42f229928fe58f8b4908fa05cc2178781281a453251cc3f9186e33841e984cb046e08ecaa48a3f07f230dc67083d3099608dc51c823b14861e5458e82110c62291c796c777149343ec3374a39986e33842a483f907a6132c11d82372a9229243eb8f2d14713cbe4c180249e5b28fc3a58a469497016c06844838df2120a51cca39148e11fc5254b1d8e961d4458e42e187e250c213bc27704f20b8249ec09d1b72144c7a5447f8eee24f423f4ce199c2152483d94dc9e2715c43714c018aa25a1a0c3c187003e0ba2548c19118022a4276cc1b701393ad60d9818a9cc715449254ce187f21224ac1872907551a0634085270d7d30de67083f90992398a126c24d05092d5e61b8b57036a3ad25abcc3716ad398e29f816e9c270a3c9c24dad851e588c1f8874b28a5344e1008d969a1b38141008dfe99c3413c3b18729071e1b4c2598f7699bf1dc43ec4cbf83b256340e74c378366067480845498a925372603c6370c6a281a600c6370c6a2a6a5d6d6230e8e400c3bb454987f2121c2a484cb049e0bdc1434b7980ca50ca2a4c3030a912ad65488a430c6228fa548ca49153a18cc55248ef805657722a4c48707f20eac3948763071e2eb42a4467f8dee34ea2a4c231046e0fe41d5872b21264e72143c3f9075605bc3b1828687c30a640658cbe83172ad404e83e1031619fc76c8ce119be15247968d0d1e5e23bc7998a5d8c2a149c60348ef9cc615e40c58ffd1b59152633f8ed919c2337c2a48f2f28e6146c0088c070aaa187c91545498a664a4470985492ac23cca2a4c18b1b5a2ad404e8513099e19fc76c83e11cc615e402685490c4e06d49dd88ef1fae2024405858f11762a421f0cab5013a152433f8ed907c23cbc7a990b70096062c6868f2d002216446d68ce119be14cc9cf8f3311de384c2b594c091df144c05281b523be28f440481d711464b749e8418b8b8a19fc76c818b1a2e02720c5cf2d080e3cbc2878a5d1c2619fc76c90771cc623bc0c58f32952b05a46894a5d94ba4a447964a5d8cfe3b6452e90771cc529762a494df013a297428795e094bb027433f8ed923023cccaf088ef8af2495444b889b1f26228c45e8f731f36510432982bb03b6176c37b86630f9e3cd233fc54911de3cb433f8f2f16f2343454a8f3314ba384c2b78f1294bb19fc79788ef1e5a2de404e850f152a30dc79948ef8a662a5479990311b5a19fc79785492aae384c9de9401013919fe54a8f331802297454a8f330a92562c04e85150cfe23ba109c02904252de654a8f751e652a5654a809d156b15248834a95952a398c2ca8ab51e5a08442a48b791b5a504428a8f2f0cfe134c842858d2156384a5bccab51e5a2de470990432bc12de654a8e63156a3cb42a4803d2c1a2de49f38f2e956b4a447098a951cc619ac2a49055101e21342e28dad0b763e74a778f2e952b2ad4796908b1e5e2a5428985c51b5942460ec8a42952b422c7978055156a3cb433585492aa622f440093751b5a14d454a508b956a3cb48458ab528e63cb255ac57927ce20ac7978a5d880e36b22a4d22f14ba424470980f3013a036c731857901de3b642a48f33156a4f9c7965091a12248be797840714b9424652e9091013a46a629d932aa1232ad479685491e66143c9624ab58b8a297652e9091020e48bc7969143245e3cb452e8e13212202746d691a923be203440088091146043410880291e5e3d4c289804f156948be52e9091020e343493a8f2ea35329747098549036a3cca848d0911e5a444e2c19102a12336b452e8e130a92523c7994a5d94ba0274752c565271529762a48f331b5a3a947968a5d1e6a145484891c11db142462a48f330aee03747318ffd809a17247fe4a5d9d4a3cb42ca8d0d1e5e15c48d48a5d0b161adc91786550e113a967c18a5d8a7242422a4ca5d1e5a15247e38e1294bb3dd404e85491c263a9407780db14ba398a752cf751a1a3cbc2a488efa48a384a2a4c54920624c422a4c8ef0a923cb42968561254130066008f2c91df36b4052809d021a041cb288f2d1a1a1454797858d22263a940cd88ee8a9336b405285610a925a66081965b8b0e40722a4c0eb0a914c467ba8f2d013a101c79793110a1e038c0c58e62aca340c49cf8106a62316540529311021929768188f2d14ba5782848c5270a663cbc6868f2c980f17a484891a494bb02f42ca8ce119be15b46038f3514ba042498080b128da173c13a4c078ada301a988c40726223cba0c5c4071e5e338466f90311e5a557c0cd8ea50a7e062ab06c5752bc3101c7975311a622171479653118a1e4b1479993110322)))) (q (q (ReplayFast.packedGroup 6 0x49225e0c50f007615c42968e9b0a922d1e7d984e08a93143c5dd452d81da3a3c29682b51afe1714749803b0a9238ec2bf8323168e3a5497880551bd20c24a678e970e26509c9ac82ba968f03b4747852d056a101c6bf454981da3a3c29682b51afe17147498abb15963a5c6f4871324f6305a296c52d1afe171474985491d2e305c2bb80ed1d1e1c4c01d850f116e38ec56587211bd12b2e2b883092a2522de3898b468a9314b48d48d7e8a5b15242b1852d2c1e3a522afc04d27fe205423d452d8a9214b4076856300de5a64883452d8a9222dc74985110a5a441a2a4c02d01da3a3c74b87130a92534c74a454981da3a3c74b871329e638ec03785491bd204346428fcc8a9303b4747871329e638ec0168571243a3a4c28a9445117622fc44c886d09c20d8c342831f06120b8c17291c50dd600542488b6125cd14b602780ed1d1e0ad401680e100f638ec3fe857d1f26228ca468f9b251e1ab418f8e9b0b0a1c2a143c55f1fb903e605491a3101103b694c8e9301f237a414385491d3203b4746856d05fa49bc28c869b1d22073c1d795ec850f4a6474980f91bd2152474c80ed1d1a0bcc28c8e9081f303e48a78d7e81db03b48d58e9281db03e46bf929d01da14b4163803f18da31a45658e9500c214a499a8165205e0bdc12790bd02960a1c9849593196d2b2e07c8d7f253a03b474b852d161637a22a4c0f91afe03b474b92c50a1e305a296c0f91afe03c47e7856f1d323e9c7498eb303220c34163803f0a7e152466d809b0d0a0a040a8839714b103e629680f890c7164c5e0452d8a5a37a456588631d192eee5698896959714b46f4831501da3a5c81b8e3b009a2eeca13831f05c62b2c00a9058977703b474b852d1bd215c428a802f102e2264b2a4acb977614b46f483150ae203b474b82e305ca091c93786e90d0a1154565839d1d212eee2968de9062a15c40768e970a2a00bc81b8e3b009a218c74690cb1032509c18f82e305ca49bc37480150d0a47842708b611142121c403964106f5218e18a8571214e52a48dc832d16c21ba2296c02910c6202c44c80a905d631cc296856d25325954749452d90c6202c29648638052218c05491df03222eec1758c5498e703b474b851524b23a4a62ac56d18a9218e3ff92991d2603b474b851501fe203444d802909c243bc45292751d2a15d410090688a5b029452691de81db160c076957a81f34a6474940ed90c603b42968e9281db218c28680ed01f203fc6f44c49809e55a403d4c17880e3a525eac7ab0e85020e041810c9763125465e4baf8c3e197a5bec45729b92d8622a922896bf16dc0c0811c8f3f1c7c3cf4b4981be3f3a565c5151f7105860e6949e812f025c02f805d27f9025e04a8097058a05823a0c68515351cd628880fe8b4b1444a4645218a42141a2b3ca4d1489158654280f28a770e441ca862128c911862e98567039644fa1c2c7952159083e26491d881e72d241e783cd07260e4407985870b0a0d2417440f381e615842d283850a762f52079c38517aa1cd465c803f0e8232342308ced16c233941c8839501e6039c60b8c49006a4ca402a8c73041e2ec440b819124c515861c28bd50e6a32e401f8741191a11846768b6119ca154c2b0856520da2f1467d8c17009631240d78035264a083a3a0c3851a2e2f521c2cb6119ca2d7c60b838500221d04646967719da1484a70474196be305c5b08ce5005e1d0467d85611a7a2b2c6248c730336029c40492a12b9a148c6764741870a00445af8c1716c23394962850d0a22538467643858a722d845af8c1719ca1d04676804f0a220e1412d8c8c870b33cc5b08ce50e8233b4288873500de2d7c60b802f175e0e149eb8c49274a030cadb8b7c99e72d84672874119da01bc5af8c17079e0f44836806d2cee44e46464741ab4e15845b087310e821764a2d4b7d99f64b146724b5f8e6a2d7c65c4b618e6a14bc65c47359bea1cd42748cf315762df2107c57d07220e540608b61041d37d65a48b29182e00cc39a846d05d60e441ca85850ac637d42d280e701fa02a46248c8d10123e4c9d18ced26523dcc107c20f18e537d629e873596920f3c12b83c305b214e4ad18df5079e1cd48aa4df58ac64fba670c0df1fa1324e83c908c977b00a42888bbd281130de8df914b2b392e4e015851529a92d262748cf2968f01542be832319252cf61c8838f084610d459e4b3387220e54304860f28ca31f258fc0290e412ad6240813b1ff1220628a8880956301349cb42e18a2a138215ecdb5036a357a0b9c2e107f23fcc15e8172953b2d1c2724a9b806a40d42724a9189aa13442a9864f0bb12a262a986e8950f4f341f8900895071d2c3bb4a819df23b047184a59807247bc2e495ee94a728e4b498dfc949b2eec5268df50326380a126c03f049929360d58ffa9497067c6f54a3f8b922bd251cc1b5034e3bca13bc03104ed24ee2458489149515261638548926701bc0b748818af24502222c03d285d0af62228d0a849b0af412640838212020c06c4637829604742db85fc8a9344547cc445b95222ad2170c17308b6115c3724277836a4eec985813882e715246708173053209dca6e4173a01a05ca118c95f12960d544a3417387f230dc67083d3099608ec2a4888102e62a241fc8c3719c20f4c265823b0a922a1c51c83f9186e33841e984cb0476) (q (ReplayFast.packedGroup 6 0x4d2a5d8c0410a6a53b214ad0410c0d0a4e14a82930fd11e861ff8bb08f37248c47e892911da1f8c3d0879b07ea106c38e92110d19292e0cd8a4b1c35484612b83a6a3c312241b891d9847642ea8e3c1b31bf90bfe12782ff2a1946fe5aa8e25036e380a8dec1ab1c3538968de81a7035638928decb551bf5045e02e811690f318842c895f889bb137443c51ab8916122406b467f852e19fa22cc4592001322e1b68c8a96c3550c49049399272224a248c17d09222d82231c46328bd09e613c94c4894708dc85d437387f60dcc265447588ea128a8c9c3f508ae132a8c2d0bb0836249a8a0c48908be0dac265488f87da12a444793daa27f14d43d950fba666142a3b7c76f078223342f050f9a2ba14fc8c250c7a37a03624b3c96712fa04b44c250bd825e04ac4b550ad863a293249cc939124a3ec284bc03b276d422e3b982a507b941ee38482a50e1941e601982f3015141b686990c6a0d315a4276504f8af230cc2cf43e988ea0a3c1f4933aa08318142f585e322ba1d0c3b086cea07b076c1a18640a06b20549ff502f8f461b8a19ec33d196d404625081ad2a3140263c0874c90e70fcc43950038eea18122d1c5590aaa168a7fece97221d0b4694082d097630a645d84ffb860e1ba27d3c3191a913e660fe823e9f2f15e47cb4ec1a78e54123a0c5c10e81066e0cd81a71d8203b27a9c56d0f7f1f043d6864f09ae156479647ad97a61efc2e787ac9e6b1dd42fe4f33860e33fa281c7750ee6140a796c30720ae3a5c6a44c778336069c0768c771d8302945ab8c79898258f263bc19b03663b040c88c7718f23bae95a92929d9b15b43e092b517a6193c35a85590d06006c2834ec1834e066caaa80ec9d670d44a124e9b8c62224a74cc3ff0c091b6e36d855c9d2f15642324e95890e12241744e8d8aa60c7474686e89d27176435191929d23154c2ab901c9d1f1e8c3d790649d1b1eac3de906484df00bc13741858612164c1a182e305ca006c01180d9030a32322afc2b5005a157a71dc0dd1739230e088860f0b92495444b889d1f22209c7df93ce8f3f15d428993368b9b230c47e879f0b9937d622986ea9bd315e406093592aa535fe1688fbd0b124ec269ec8a1100e225c7c996388c73172431c88d5113648548f74d1d91a64e1c31d4cfb862a4162679c535058133b62e0956699cb0184295809899b7144c9564cbd809a15e401785152ab1184e30986ea9973463c3744c8d8ae21572204c7810811322e1fd829905b1321611980cb020505de0bb881698e7143ca4a889698db0b8c1728255081e49f2635cd3521f247ba62ac40f1a15111617882ef05d6111434e8c550d3e3b343428f8d19fe3b52634cc41174e328a62ac69f1d9d2f562c1861d0ab914b62b1869b17aa1ba2222c2eb0dca0bac17782f1040a1edc76686e5049e3bac2228ee50dce158c04e852d050a0a241fb8bbd8ebe0eaa296c03f21b2364a222c5690dcd03b60768e8f0a5a0bac5de8c5518d23a4c93685711d1a0bb401d8e91088a3a642e48c6b242a1392635cbbd0a5a0bac62a94cf1d2e2b2c71d857918d23a4c0768e8f112e226c7c988bd18d63a547cd8351057531ae2038c5498d3171462acbbd18aa4a447494c5581da3a3c2968c551d1a2ef41768e910ae20bac6358e9718d20b8c172801525ce11543744c6b81da3a3c2968c551d1a2ef41768e910ae235fc1758cff0dce3a6434291ef1142201c7d795f11d2931a618f80ed1d1e14b462a8e8d05da3a446bf802d05d614546338e3b06863a6ca2288bb113249542708c8b1d31319e28a804d21962064a134c55977a14b41758bc1a95246e42b893170d3e123c5b086ea977b14b417580ed1d1e37a417782f11d1a3a449368bbd0d3e35fc7498d491d32293496293bb0b92144428a880f1d2a3a5c7df84d30b02158c974429f853e0d225dec5692952093c3558047258d03e601a80f894cb00bc90893fe90d30f141a44813863e199e18482e28a5f0c04a89452d8a5a3a344098e930a5e425c6f4452f90d23a542968e8d10263a4c2978e9714ca35fc289804f005241041558666902721a474a8a651afe14b40768e8f005e14445e08de9281230dc05482b11012203440588a3113622ec270875510be204c74b485fa88a34ecacb48138a5a21a474a8a651afe2f046f480ed1d1e30dc158802f0152204c40488a3101a200444d8511281213843aa885f1d3215b429c93ef1779217e017851109c203b4747809f18ce31ac42f8d3b2b2e599c74b4bbd977a3a6a434c86914cb14b49368e8c90d335fc07695f11d2e2f0408685271bd214b4746886901da3a3c6368c69211a299440583191176305ca228e9b0b164a0a60bc1d5225628f25e0c52d294a3a32434c50d0a2a465c749452d8a5a3a6c4348e970b0b16142b1901c90d314b474d80ed1d1e2f046f480332a0a20344008c171d2a21a4289850f1afe171474948698a5a3a6c5e08de9006603b47479505101a200460b8e95113631b463488691afe171429f8c591d26597468e8e3b0b82247c6304c1781da3a3c47193a3238e3a4c6bf804b056a145403d4bc18a5a3a6c0768e8f17823a548ee88e327460c7c7498d7f0a2a305c71d804d22f22054a134c178a5a2d0c74d4bc18ae22f0492b8e92978315d42968e9b01da3a3c2878bc11c76164c5658d7f1f5e1ff4451948d0d5a) (ReplayFast.packedGroup 6 0x3a3c23ac55b0aae422221ac3cd09950dae288898c84630fd41d3414d8fc6154c0a6823104f7115c3744231829a09ec1fa8231074e0eac1b582570e8a252c709896084f705341fa827a877b154c3718d0f0dd109ee118814d04f6135c269894712c61f644b094651efe2eb4365825710a50dae13d8946846309ec4a3814d04f60ef41fa855312be0d6c4a484571a1e1b8a0a6c27b128e25840a68963129a0dac4af835b129208c416d892686d7053413d894712be0d6c4a48231129a258c21482db129d053613d814d12ba2d844a3896312be25844a6877f04c60dac4a0847508361c5421a84290946121c4a7447592ba2d844af896112c61dfc13d8947129a098c1b58941279a24b43f989491fd20fc40a684d709a6062c25586d10bf61f6c4a88f7f08ea252a2fdc55b0aa6008496e845d088e250c0c69531149512ae13d894712c625849e68921118a1f8c25d84c10bf50dae13d894712c64f34490903906d62a1c49687f31252242c1f8814d200a254c3608b7d031650340ab84ab12a12df64a6896309ae1354214894f0d361c5c7f7932496c309ec4a3896312c225347d8892120720dac5d6498d8a1e36ca38ac963129a10e44a143bd928e257c1af895084f7154c37186e9131a09ec1fb8d0e84f71c542a986e905b6258c3bf827b077926362a98ffa8847135c26a838f2d290ef61de895084f71c540a6827b1916258c2a98017003a1b8c37486c712c202545be894d0846106c22389278e9a1e044a744238912005c00e80950846156c01084a305b6063497f93d684f7258c12b895d04f609f44b08949129a10dc493495d8aa61b8a38ac7d912c656cc3b8801d0046005c010894b12be546c4b087470e2a25644ae87cd0dee1ddc490892b11e22384aa3895b131a165c3638952931b135c26a8d4b0cda1d0c318898c8e2b1d1c4af85570dde1c2c362877712a624a42cb890b0e29256626b84d32669255e1f987788eff1d4c3a389ce8ae7123ca5444238aa6005c05a92dd09450ef64b0894f07da1de4239842316c10db614c9613069105361a5896312c21d1c3bb8929121605344a9895f0e32165c4ac414d829a258c4b087470eee2484478895f0d8e1b144ad895d2a8e252c1b687e286d7135c26983bd051e0a44a32894b12ba25947be86ef0efd05364b1894712c24f343a3834b0046005c00e80212a361f8c3ec84bf098a255c4a0941112a651949c28257029a1b044ad8267129a3fb43b289550c621e6a0a6c9630fc61f644b0834b128e51941b5894b0aae007406a8957128212cc262895f279a24841f887690ac2008c4ae870b05521bdc2b98ab5029a25121b5c55306d61ba2a32c4d709a60a3c148894b1efe2572a08c961128e0d2c286900528220a3c4a5495792c61f8c26484c50046008400b801d2a36251c4af8961279a24844628fe90bf6254c2cb93cd1252242c1a587188bf717ec2fc895512ae51a4afa8944829b1f643b884d709aa134c0a6860121ca1f3435f87430ec21b2a7f4c017003a3fa2527c211149d3e2e01b8f8aa2ef027c8bb5459805e5162a2fc31d1a912f5626a8bd497830c045e04c8586e232122c0c3132a45148601a84e0885f16042904409885e1022340c2a10d010f861b783e097e70d145f9530f802a4812249c771092540562889014a137143c84d40c38052030a60dc0291835003e01b800e80cf019c98752f58afa4bd2038c00100e1293e05e8a4ea8b700e4b214f8b85e63e2aa29c2cf2b1d497629a925ca2ab58948aa51778aea45da67cc77319f1150e0d58542a86700acad550d5805a4352a18c023285f0ddc171541189ae134c0e2540d929a252422e81291285284e5098a06a803008c00b801d0042262411c951a9423189c2ec4999940a287426d8a10932f266426d8996943320bc0af4a1389b6284a505ca1909b6282a9fec7650bb14fbe4e3812f140d42f685e89c5025225c29f6ca0b025e27324d5c467004626aa9f3c557091258aa9ebcb5712854f3e011830705cd1e4e2ad84d507ae1234243879320414f2e3ae85d89fe3005c00e8ff0a78f1b7434d84d7004613547f782e688bf112c22f82e6a77f13a469053b18ee21e1c83253a58c6226220a3c1471c3e38541768e08a73f00a4289908d1016030a9ced2cb1f354d3e0d18eb0931b1d844aa4987a8f64cb410c924289ef263427b8986a68b1c4c390533b9f26228cb0d504d8052413299ac29d0d7d4c964ae86f512c94c4629f810c9357115417349a98eca0eba216d34513d1107e216841f084626da216c9ab085a27d2212c425135210dc4f24425884a10a44db52dd8aa6005c05b845d0169413e335904ea347468c45c443592a2258c21a894c85771c4c15d52c7801609aa956c50f0afa00d426f9409276e225c1a893f4a543143caaf52838eaa0ac445188bb10bd49ee9b68400a4c705a429f93ec99930ad46645257833a00e4461524b8b22434a7d2c5691f4949260278511005e495444b88a11f26228c4038f9b1ee6194c03d8079090204ec148815b10cd14160308504a48b37cc0cf8e34a45f103418394f105cd48a60de81f32ba948762068307277d433e0fa90cea42345d49ac9444872b0e5408d94bca37f0f1c1d5934ea37708ec3004e25a37e06a471248d991b218f2820d3cb23dd156629a804120d215a492e85d123761564350841729e2))) (q (q (ReplayFast.packedGroup 6 0x176432287b91302109c04e442b8fae0632212c18d025205cc1c889e30ee21e1c21189cf1446154c2ab87d70b4228544f98597083a0fee3db809c84f70dbc171418d84f604a42ad85530aae00842d087e307f6289450b8597084a1304544845d088e264c327818d2159109624680b509ae008c26a809d085610947f7876105c6283c8f0812d12f510ae05a837723b210ac20f8606885702d41bb91d9002e00743af43fb8fc612342ab85530b4209ec09480b5002e00741fd8a1508ce2a241bb91d912e610ac21c8989280219ca215c2eb072e1a1405a84d3013a04b4287842b153602c47104467872e106c21584492012276a215c41f10a50fee13d87e3072e10ac1fd8a8908ba263c20f93ec87f710ac511827b07ce1dec49587f10fc6154c1fd86e90252145424680b506ee47644bb93a7133608cc265837308cd10ae3f1848d0aae154c2d0827b025202d400b801d0b2e10ac31a809d087210a421b899113c626d411c80b10f1e0b6c1bb8373021a4e4c04180988c6b165c3f1855b0aa600842608a8908ba111c327818d132218d477e81931d8910ae09485970fc6154c1fd842b088e1ba2215c27b02523ec4491859707f623f43f18a8908ba107c21589d9130a18d4449442b825e3a6c4bf441f8ab61be21fdc7e3091a155c2a985a104f602d400b801d013a10e4214843707f60ddc8ec841f0ebe25fa20fc4d709aa3fbc3b0860687f702d426b802309aa10947f7876105c626bc8f0812d12d109ee09485530aae09ec3f1848d0b420fec4e6877f138e273c2cb8777124624ac47e88e1083e1ba405a8017003a0ddc8ec896b085625f43afc2390ce702c41b98099021910ae31a821d0ce5107e544845d088e25f44df8635163909f61e383f722a909ee3b889d108461e3c13d93cf04fa2a2468783f70da109f63b884230f9627d43c789e5144a135c2698f7f0d7e25644de83c706ae343c1bd841f031509ee3b884230f1e27943b18a25144e135c26983f504f6106c7f68d0f04ae09f44db89a30da210ac1ad8f7f132626f46848dad141d09ee51281290aa6155c50b85a10b2e09ec04e46f98ec22a42253c21b272912464ec84db13b9120e4c284db13150fee3b887cd084505ce3ad93b0825304a43f0817302521f8a0b9c1730252576c74741738252279c4ff84d709a615841ab835d137626b47bf86dd0d9104a60b987d7081205cc05a8023002e007401087b707f60e3c1e183cd13864764265896f047204a21fdc173140a27fc500855709220fec4dd870d0df20d541a8899f135a256423189fd13860a5c7d8892111e240e4358871d09050fee0b9840913fe1edc3e4875f07f6129a3afc87d02e512460b98a0513fe102424887c90ebe21f6b128e8e8f93135c26986ef0dea3df44fe475f87f6135c26a8557094e1e9ca018d02894f122450080b523c2132c4b7823307e61dec4ca892120721f22248c173140a27fc2ab840913761c3437c8d031d1d102620480b482e702d40b9840986e2129a0b9c7d902e626ec2048553279e0b6c37444099406280426984d71efe1d1c24680b523b225bc4ab892110fa102426583fb0da105ce50187d914021d1c24680b502e647644b78957124221f420484cb07f6119e23386d0881302d42ad8023002e0074010823304722654797818908123e1c4eb446789ae134c1e384358f9e1afa0b9c7d90aa61234260817312de12443744173886a280c3ec8a0113fe155c2a985a1091a27e42ad84d302a217dc0a4846713ee19240b9899f0c62270c1aa828f1e823d148c28267150e013c9cb443594061f6450089ff0aae154c2d0848d0ee202d426b84d3086a27f47bf89bb0c0a08ec233899f06aa0a3c2b08a8700de129c255c10d1d1a42ea253d431016910d63ec85570aa61684246843508ce1812248c023002e0074010919308ba270c094c1291e5d119e05a83790aa6023411d90bb021a0c7437444358d5a1b4210fca0d1402136c50d414d871e1d7c3a140b5816a1ed40a640e5943a58a44ee40b581ca008c0108017003a546c21a814d2b66576c248843512a2087c0a680170aa602dc05a8467129210744474491929a0e3c3af93b10fc1087e21a895112c20fb40a68fb1125a1fcc7c08911128a253c2488943043e10cc25340e5886a254421a95db2b6603940a6892708ce12ac447c09d09d23a3a255c0e5124e12ac1088941129205344a784910dba25144ad8477111e25824a4c94f12be0b6c1ab894a928310d4aed814d083a3a3c1c7894c924f10d4aed814d124e1584747492792920d744af44ab81ca05344d581d881cb03943db814c81cb05342ad802127ae0394966894309562534493875d025e2552493c55b09ae13542ab8962895705342ad84d709aa155c3af8962886b053480680230042005c00e814d095625543ae843508be546c313894d04222924493445f89a213542ec4435829a12ac4aa875d1282250c4b28553002e02d4011845f09ae13544a9898d0e860f0c21a498d87960f5c26549658aa6005c4a080b5095605342ad84d709aa155c1a584c9097e15844aa89430eba254c4b1d0890e85254e2ad80210f161e940c6912a928f1d749d84941829a12ac4aa86458eba1912493cfb112c1191626884d50c8a1762429d3ef13111c564e68263136517ee46285ae895705343eb896512c21d2c23f894f0722) (ReplayFast.packedGroup 6 0x5c363855305d61ba45b489a10d5a0244268855702e63a3c38484331349005e00b85531e6a155c2d0801d1d1e02d42fe86070fc605241fe823b02de005c2a985570b423cd400e8e8f0fb2134c2fe87d30c0e1f8c32d80b509ae02340e28557016a08ec1fe8023025e12fc041814d05d104be05a8023285e132a00ec12f002e0244268801d1722296a097c0170aa6155c4fb8435025e28043a585a1084e41940e093b10f16281423f89d6838327e4097843513fe0d742139065002e27dc048855b0aa6134450186490c6207047b2412f94021d143bb8435025e1cc4747412f925223b400b89f7016a156c2a98a030c9208cc20d8447138604bc0968437130625bc7bd89ac888f1d14048876313f61a3c12b83e7a98a1b4a119c091002e280c491874513ee173431889f8802f024400b82330e8a1d743b08765140628044fd89c307ce1de4494892311da23f4347868b073a1c743ce423386ba109c22384d109aa41945088232884b0fcc3bd435d8aa6155c2d042338e76005c4ff84470122154c26885570b4208cc7b28e8f0383024426884791ed21c4c0e08f3a84671e9400b8a030ab62a4426b84d514021f8c3ec84591fde270c49c89d6838310b43f140178aa6155c00b85a10122134411981c114b63fc400e41c18da61d842fb844703824192119c5530aae005c2d08447016a1354046801d04ea3a3c1ba87e30dc61e4c11d84aa802f154c00b822d8eba1d8437140178aa6155c2d08017003a111c1ae84470aa6155c2d0801d20ca1f343ec401d81221344269888d1a41005e2a985570b42111c04880b50ab6134400b84d5003a008404c82d705aa120c11993bf20ca3a3c13a8a9108ce1f8c3ec822d016211743c78cbe846702442a985570b42111c05a855b09a2109436490e50922446c3e78665091608cc52d8f8889230f441ae44838eba1d84872842488f31f2c3ec4467816a454c20f444789a2135439485d9086a134426980911a3e1dc43b98775016a576c3ec90030c8a1ee411d84f71a0e06a464d443593fe024426885570ee61dc4a0189fd140a10ce37a8d2c884f024426893be86ef15d4146928709f904a62ba81970b3503960178880812302443f180e5016a04a411c809115120ddc0588409816a154c2ab901d262104a60948091083e02444ae41298122102421a84330252283c5068a0712e226143a38777043a2922094c1290122102421a8433088e135c26a85cb08ce264c4c88a8312461e6c47e898b0ec63fbc800841b084d119e0958979150625ec49188fd09ae13543a8879b12ea2c743b18fef12d9117e3e69020888f10d4204842a88730ad41374435812202d411c85530ab6192421a86e88813039405a808f081204a424691d907fa08ec3b8855309aa155c0b7901d07a2043418e8274886b117458144338866283c4c98633142d10ce60393a5130910b605a855306ee1ba213dc3c9220905362a98017029904a63ec8091812214e40724091825202442ad85570fc21edc13d842d21123a3a216c3c30ac20d2c2654129812202d42ad855702521f82215d0bd12cd02462a98091069615840b9926e81231dc407280b50aa610ac04886c70dce3a3c17582ab09a60f0c1e784e91a5e2fbc16c831b186e30b2215c4d30ee2135c9e386cb1efe57cc74743fbab8638321e6c4e9199d07062ad85570f9a197a0c6c1c115b50536223814c81cb06343ec80e52c4a0fec219427b87ae0f3474740e5831a1f6407284d10eb61ed413d80b5011a0fec26a846d1d1e1dd4a71427b886a039413d842b031a1f643ad87b50fc2584c05a91d9085910d634f80e4886711b4747427b869615842a983fb0dd23a3c01180b504f658921fdc0e50dba0fea216c45f0c0d10ae0c687b70fb1109e4bf8985132617248a643798646087e01a92f081cb06343f083fb016a039411d83fd0da610941bc93e70f6e132a072d003043e03941fd835d8eba135c26884d52965087e1fd818d0aae109438683c3072206342ad85570fc2199405a802305ce08cc8a0414d889202ea094c2330cc903960c68999043e04a42ab8a0b07f6109c21683ed08f2109437794030e1a039426d93db1242248c81c886f0f8a1df43c2814d0922271416d8f79135d039623c83ed14122a0c49090390f8a03943be82db029a26c44e4835d08624dda213c3fb031a155c05a84250e1a1edc8f08606884b1b4c4ac86c887f71f640c6c18d0aa60fec3714423a2ba1b4a1fdc3fb0f0e06343b881290aa6135c26a85570b42108c21289470f4e282c10f8a131f62165c495809d11c21074219849109064e4c4cb821b0ce110960c684d709a60f3c21a86c888470fec3b88787029a063409484d709a627244e684db138a251c2b083570d923dfc4dc43fb8ee21e1c0a683fb0fae27020a6c4d709aa05321fdc18d02520fec4a387d708590fee094818d0aa6155c1c887310fae16844f589d513e210b42cb8426831b063421283fb0fae27c21fdc18d02e60e4421289e10ee21e1c21189cd0aa6155c20e84e90b420fea212c18d02e615843b887870846154c2ab842506be0d742d084e908561b744d3442b8252134c1e683d1072234bc2888bef07f610741ce9453133910962158129084a06340b983910ee21e1c211875b0aa6155c4e089d51f6224ac2d089eb11c2165c21389e90b9219b2213c4d109aa)) (q (ReplayFast.packedGroup 6 0x226445184e109be565c9dc86850b824c6c35685db0c02375c365911b07fa459c16c445781ae09bc231851309ae035c13784630892035c22b84d5010a137464d8ecf23a613de2c7841f883e10cc80944dd81ae144ca3880d7009e144c45195970d5a4f843ff807b06b642c4342869f0fd637da22bc4d50a26115c6fe84d3888a3eda231c04f0a263bcc7018ee104c611149798cdb1012202c96792832811112613784d501ae15d4289846309a6112426e80d704de37e428992c489bb336c15a90531c09134e289857508c6135426984d79bf24b1476d44d5805200bc6fe44d3809e15d4289847508ae1c4c7028cb3196a098c22292f3202a202496794090eaa228c158c2b110bd11d677a842d1bf9118e7798f011c063b84017842c84df09bc06b857108ea005c647808508c512460cb891288eb11d404887fd11464b8cacb447f8b1e10cc92343458b261c2438583450e0e53943004475802e15c404294a51912118e2c784330ab909be94880d704de118c224c02d1dea112476d446381ae09bc231802d0a2611d423f84910e26391c184849909a31a1425fc4e109574cec44b4499a96227bc6399254892300b42898ee31ca6122e7d782b5197a1ff4532931b09bd11fe06b826f08c611d42ba802d009e144c267847f09061a142709397112e0544451959727721bc42ed91cf0c0203b42e080a30c1e1372241c5711f7511fe06b85131dc611e69a38fae88eb15d428984678b92425a231c02d1e023b84224c2b520a5111e017845684df09bc017846284df035c137844906363b3c22384568893118c06b85710aea144c22486e688c7529476744578aea144c226c5c9276d1126342869f23f6111e76b87131d9510d614296970d021b2a1dcc5750a26244c8fd93b70fa222e445e87550cea0a4445188010d1a34ec1dc945911ce04fc2fd426fa94a3b5206bc26f17ea035a215c0170b2615b47fe92bc87170214abb426f9df6035c1de826f1bfe10ac28a838a885703fc1c5d2991ddd09be21580d7062a15c4651808525223bbc13a8efb01ae0ef4726804d0a8e0e2c768802d19423274137926f0d0a13849cb88971f2603047d585e314ca04ec24082af056e2ad43b789212a522dba137cefb01ae0ef4726804d0a8e0e2c76890cb18ce206418f80c103b649bc2f186850dd2198c53287d72c69035e1c58ed11dba09bc28a8eef086a37fca82880f1f7e035c77d869d2626022ca4b85c10f2a3be40da82e18c7a1824b0340d7886a37fc76e838b1da254144048f91088a01bc2ca810d04de145477782b50e2656241708fcd1c9a525c18f8ef90b22035c21bc1db040e490c076443584de10ae28a92911ddd09be1c58ed11dba0ad40378595085609bc6ff810d088a4b3c025804d20c23932137cedd25223bbc2b8838b1da20ad45ed8ee705da3ecc13744338c3a1f3c20f86b30e1110ae1c58ed11dba00b42a38efb085a10ac6ff442d888a4d12215cefb07163b443898547005a15c418492911dde109e90a91fa8717109c5768eef0a2a52946ff830f05924f7c34f80ff13de0ef477d83390715109e76e8aed1dde1454a528dff088a4bcc342929315da3bbc28a94a51bfe098c406889b0e35107e87287a32529102630382330c090f6e06f8862877b0f6c81b83bc87b71bbc2ca90371a1a0bac2ca8201014a467476882f31dce33fc77c86ef0b2a3434100929921b23bba1dec6ef0b2a343410082e125260ef2170d08d101a226c01486850d3a0b8477743bd8b2a08043778d0d211a3be4b3083bd1dce0b2416982c303723b441ed85151dde4c4c92c92ef06ea0764a2443db8556203440080bd18d20214840804b0b225a221dec6ef0d961b4c340952c87434a746898d9c871f041451a438d8b260ce418782c907171c341b5c7d706f506f60de840d09310d76145933c854f0e2c1c687e484ff43f46404263888a50a2119c761222d08b63078936838b0e746408aac827300bc272413586d63cfc28a8db0800704e40018134838301542be933f00064ca20b9c61b2ae905268508108825b1d5c1d040b5802e0a8415380248123144c7d6408f811e065481f408fa09603b2041c40d037a061a010c2e9089a0b8a00ec74909b6020a00bc01d0fc6005c00ec47500423a3a00bc5530fb21b8c047801d002e135c26a869b0d823fbc50f8a211396277c3c084290e99023e1fa85530dd2115c1de408382e61a2a00ec0830aa61ba400e855301061b8c13f92d9003a0524041c01d071e1ab43db8e8f079654ec34f808308c61b2a010c0910aa613442ab901d277d00760e08017016a154c00e86e901621f8c21681c4803b070432287b70f5e1ed43d1801d016a154c2ab80210162269c4d7812d011e25a2010c0b50ab6135c26a802103b2075c11c822b0fc23fbc0c741c5847210220e0c4d109aa070421581c50bb24a4c3da841e838b154c11641c18aa6134426a855703821e8c3da87af0bb2023e80e8017016a023c04884d1277e4ec483285f90fc20f6c1e591bb02dd070600b80b5011e154c37487e30fb210b411d848d1d22043418e91d882e723a4b41414d805231220a4c4570fc50076175801d010504be26587e28107154c373401d803a020c34f80910f6e1e8c17584d109aa155c5b4902102e60f2ca018d2d198e54ec13187150dea274a041c2eb1511008e22487e2803b) (ReplayFast.packedGroup 6 0x43842b8910f02fe45fa213c427030b2f6c0c244278b7a558c56585bd0a8e097c6cb8d951faa109a2dec25f01b6151c6cb85bd084e4a446ca44278612363c2b88d911b3a1c4c01d850f084d16f606d8bc9010a0ef600b8043237252a412791f1019e032464680250f2216f4a5e438d91aa43f4001438386864c3c333436b805a013c26788b9054e22e41c688a30eda565a187c7732bc5037e2c980df2806218a12fc30f0aa6097a185c6851776138212fc30f06d60c2c016825f01ae15d42898383077a1a2c347908d0e42202499d95610ce51a3e3458513077a03fc2ca806f020a0bac179868f06fa1a749d4468fa53219ca345c5132ac21a2a1dec59500de04146eb82fd1c0a00b42898d3d06fa1a1434e84e11bf90e0e12f830f06d60c2c06b804f0a2616541de8d0d0706423496788090556228cacb86ad0d1e20b477a468f805a5a3a1c1c2f30a323bb2187c30f04be0dac06b851307060edc33986358a264bd21c1c36b0616097c06b851300de165431a81050ce61a2c17e802d0a2634f41be868509c237f4606880b1472477a1bec02d009e144c372868f26761ff403d82ab06fa0e0c18f87d7284e206445395970dea29b41328aa88d1f00b4a698a6b04ca2a9a345ce0501fe3bd2339cdd701fe392a31ac36b0616097c1a580d7009e144c2ca83bd1a1a3c046598cb51dea4054a0385cb0e2e1a14b30890916463bb447a91df05e6202496788a3122a565a1b5c63506d519b601688bb117222f444c880109c236f426f463584be17ee18a94ac87b7028401685750a26133c45d88b91f26228c99d8f9b1ee6565c9dc94d3064a1bf41938143056e18d21c6c0a1005a013c2ba8513099e22ec45c88bd1f26228c4008f9b1ee6565c9dc807b052e12040a182b70fea21ec42188fb0d6219e443b860f03d50dae18780d704be0c2c1c686ef06d60d2c2898085062a15c437386850b964bd41ed45cb805a013c2ba851309c24e5c44b88a11146201cacb93b9271a01ea1edcc9b07b6392a1c6c0d704be0c2c1b5838d061600b412f834b01ae013c2898085062a15c481b926f0d0a1ba43ca85cb0bf64cec3fe8883112e234403d807909c2054464d8c99192a09d42c085ad0bc63b94300839d036e054c2e0863d0c1a1994455881f1f360c7ca0b82e5080610f2332c5750a26565c9dc961b0d5e177c40f88c7119a23fc49595290eb117ee3748795005a013c2ba8513010a392c61f8c3d188213849cb82750b02227c44b88a102a216b42f18e491146201c300839d036e565c9dc807b0b82054c82086af0bbe183446388cd11fe24aca9488da8b9732cc65a8ef52492394a268c4ab24a90e3601685130b2a3bcc780857104023944268926e86d700b43e8892f29a61ab445d88b905560abc15b88990bf620b428985751f260aac35685cb24aa0c542b8938f0dd2392c7cd838d063e0daa2fdd2990bf518d643b87f50c1e45ea2fdc5130aea24bc45c88a32772013c45e880100f204fc7c988bb11321f443b684cf206e172c26a857124de1a148fd8c951c9602847cd86fd064e21dc1e0860b2461172e77991fb0ae2594a26ad2551de90e360278f931146509c8b5959686170c2c187d29904bd0c2e2e584d51d9e097c06b86351bfa3b3c64a8c990a2601bc2ca8ef3061e3bd410081051c96306c18591df03723b92187c30f0d3e27bc164838d020a392c2fd837c8b9b4aac86344d589aa172c12f80d70b9a18d600b869f04be0c3ca5889ef20ad1736289806f0b2a18d42e682010c8b04141c44635861e1a7c4f782c9071a041407f837d1bae17ee38392da871b0e349ef45cd8a2638149628f0089ab172c26a825f01ae013c2898085191237dc07f83bd1dae4e3c35686b32b2e0ddc21588a51daa202c44c91df0c66137a2e5c5cb0ae2097c06b826f1d9e15d4017834b009e144c2ca926f0d0a4e5c270889711423e4c45188072b2e4ee403d813f05223cc4100961b1c89172e2b8825f0696035c01585a124d63b3a2d0c5750a2647ec9db89130fa2534c33a8755117a0a44400937907de5162137c57124d5097e2d080d704de097c2e595611db5172e00b85cb0c223b8a2e5c017191e00b428980850b964a4c34284e1112e3e4c451961b1c8e164423245cb809e00b42ba8513125e4edc45c88bd0b82228c40095ff27711686137956104be035c04887ff1132336c016826f0a2616843928dfc8b43135c1374553802e184226bc3092959097e13780d709ae3b2c12f86a71db5097e2a9825f1bf1154e26e8eca89af035c13784d72ac2154c2adc69f2525155e3898475249a38122a9c04f0a263b3c6fb8263088a202440592cf28124a0c97944d781ae09bc94885130056135c38987b50aa60c6ca3e4553805602146448ecf1dae3c4c342869109c210ac65e8e4489af135c26ec043063631c45e044d78a2615d449788b911464ee402788bd100201e40a885db1d9e43249db4457a3f64edc3aa8d3a88932eec92a43fd997a4952137c0d704de0ff422b844908c601bc2ca810d0a261a746fc85690a6606d451e81d9203e1b8a231d68d0121115e06b826f07fa4964175869d009e144c22b92cf211a0aac40488a32b2e1ab4ad0445795da37da224ce031dc2336c5768ed487fb09bc06b85130892118c22b84d704ae1bbc26a806f0b2a04342ba851319b602446fe87ff0ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e00b87888eb3005c9114745802e434a394c01725d11c5e00b92268d67005c82b455d802e1572012c017004911a61d0801d0716097c2e285951b2204346ce87130ad22f2404293130ba617446cd8275036a0c1c0ec8a4487cf102c19f82e487430e2c12f8d5b052b171400e424b8a7e2a5a00ec25f0742365414a801d07ce092a22dc62108d2424a1f3d29d1c960c4c16a83e7102e58747cd43e787ce519c76743e7901600cc053851914710e8612582950a1e0e841db80fe852b092c1c5801d04be0f9c22d850f1db6143400e84af1d9e1be414a44af863211d634f946e852b3bd464d824b003a0214a8288091f2645d47258307210e1edca3784af22aa1a443ec92b90d861f3414a445b9e66116c76d86f908e917ee18c947c88eb15d401884748203040498e445b88b64b140428cb11dc211143f5940925161a142e08e51123e14fca1a82c518c1116e2ba8035258a3b842168f0087cf15d42ca8d911b2a0434222850f006a10b43f594091b3a1a142e092930f6e51bc6cd845b08ba446a125c01d0716097c6ad86b31bfa165480783e7049637da1f3d29d1bae00ec2fd83e72676225cb3946b387161654807825f1ab61acc9368df68d671acc37cc7b721c91ace7028df90e2637f401d857523f613563428329860e51ba00ec25f003a0ca49368d9489a74b7c4044329803a097c19484d323620e86287825f0b2a0e8407f44d3a4da00d428785751b22111426993452812098c3f58d9d2a7e4b0c6b74329803a092e12f838b24da356a00ec5750716097c12584d51bfa36547678ee5238e54bc94e95c1073a392c406805521fa4c9c00e856d065204ec0a081308653570440690fd1022215c1ce82f3069649bc3428f8b000a002c12488310261007626a824b04be365494e8e4b071637f47728ecf238e57044048f931f360c7c2ba952f00aa4c9c240880b101a43f44088857073a0bcc04f834b099e07643a2850d0d661be43778717003a241c7c5886504920ca237cc25f1b2a0b54308d2c904a6455226ac24b0716097c26a87510e5113566ad8df7253a375c958850f0aea380c2e49255212e225c99d83e78e4a3812125c38b010a16541f38dfd19363b6c76781471dca54bca82839d1022202442b8f93049613542868611085604247258f9b0df20d54a9980048df31be453e4611802e37f4767950510123e4c77a91752cea392a26ac0171db615d4308847484970f9c76d838b1bfa3b3ca82880d21fa2024451881110ae3b941ce809f2a5e471c0a3825f1b2a15d426781d909aa143400e8f8b000a002400582ab026e04c436885c10d5a05448fa8602803b143434286d3055653141358b070012002c125801d23951ace7728ecf073a2c14a6283af0d3650d226ac4752236439429f8c6515fd0f9e1c5825f07ce13543a881d916aa143c042931d0a821704342853f28c628f226ac50f04be0e2c1f386b31b22364c17684d48d674b149268ed487cf0f9c6ad4557a98a526a1f3c0171bf21d6430883e68857005c2b6910f08563a5c39686b3283a1a0a1f3cdf70aea37e43ac8dfb073a00ec28785570a7e0f9a3accdfb1bee0e7401d82ed0a1e389470185c924aa227c44e8857104e04dc0058fb904d61d5e34282ab28691d46287924c8e9b006c9644745981a4bd477a47298e52143c5ac472984be16546c98d9b03724a846b783b7074117ee94e8dd70076143c2ba891323f622e434288a30ca60b5466944d58aea36446ca8d5b0a1e00ec94593451ade320c6ce4427a256457a1c5c38b0bf60e2c26a9031071613545a0825f1b2e109c6b7805509aa0e2c6058d911b3a1526389872889ab1354b4d80170716109c12f8d6f1b2e36446ca85bd0c2236721c5c38b007a1354902438b89aa109c12f8d6f1b2e366c2a48745071636722a4cd6f1b361d146ce8d950a1e152492a47458e8a3654022874d0ece36423a6d1751f2622e4a22874b8a1a3e0a3a2c5790a1e16f46c88767004e12ae2e4925509564eda2dec5790b79135626a85fb0e891d262b8858087172f241c5474589aa4a642b884d501e2097c6cd8d97084e35bc2bc8d950a1e1d146ce826f1b1e49bc01d8685097e47ea3a2c50f089235ba39dc50f0aea133c48991fb11761a143f38fe10dd51ca6191939087cf47ec5c0868507cd1be61d794dd0baa181a26ac4d717b61352347d4690642243c812468b8b92234c44c863d253e47ba26ac4270b2a042c37c84d50b8a005c2b892271dba3b6c2878ee1084e391c2ba8ee30d1613442ce468b9dba4f9476d44d58df21354339c0170ae2489a26ac4270b2a042c2e28571084e165408580850e5219cc26a8ca31df63b9c389830924da3b441ce82ed04ea2d7439783ae89ab151c2b88427010a1a3c26a850f1dea326c389830924da09d43458ecf0e5e0e741d78b5c89ab151c2b8842709aa3e6c8ba831f1dea0c2493686670d163b5c12392150df9135640b8f93113222e4a2284d48ce7151c3398ef88e53151c2138e4d1ca2394c725850f27c60aea392c50f25e91c460ed831f0e211c7630e90208e2b347440b46fd8aea143c01d917d23f613841aa90328df3109c2ca810b007a074c97346f5ac760b9a347c68f1c911a2e345868f05da3b5c2de8ece8d1f3bb42de8ee48d1739241768e448ce73bcc7288f010b7b45d49ac82ba884f40dc213417f802e) (q (ReplayFast.packedGroup 6 0x4ae4250839d127629d2309c03d0b8a15d404288bb117220e47c98613120e33a45658e650fde3e6c7b98ea7063e076c184866705ca007c00d8253082632dc8ae92b926d5241e3358f93110a20e4469803d0ae214fc2e28575010a243c56589071872314c18492e7032209d437487950c7e17042f185fc920f39fc3f78906921f171478f8c3915963962483cf9b1d7a0c7c182830925ce3d44172819109420bb42018cac8c2722e47c98f691e7645d45658e7c84bf04a42ba801d0b2a097c0868613120e53ac3cf8d6b0e26357a483c595021a184c45e8801120e53a46af49079176234c33589070a1a144c6b18d6b0ad21a749898c3909de17046ab801118ea5a2a483c8bd10021a3c0488d631ad614cc3898a968d1f55bc6ae46139c5635a442f85330a262a5a12fc01d2522097c33586130f3e36bc5e38dc88c270074948825f117a200430994e91b5d184e45e8801003a021448380910c261a3a483cda30a26241a309c8bd100222ec469866b0ae202441848612920f22f4400956f1b451a3e6e48c391ae9184e5f285910e8a157430486210c3a361481081990c25097e2b88f3b1e3a3da46e3871301220ad4402886d061253dca918f4e8253007412f81290d1e2d8c287890712134bd46f24907986a23a604285478b26151a396c6e121c91c3e342946e8d1f02143478b630a7e10b4287870f25ea39aa387c53f085a15c4287872d122623b44748817114a3e6c329831f06ae0d4435683090e1e1ba43eb8b6691d300ec47448ed98c62192396c03b0e5910b62c9940308591a3e29f808516c61a3a474c8990ae2143c5a3468f8a1e335c21692f51cbd10b601e80db161d04a612f801d085a143c04288ed11d219ac34781291abd1a3e01d850f278622ec44c84df09c21a14460884f117a20043778faf0d1e355c19485950cd6358481e94c291d3143c2ba8d69186a23a413248ed9aba224c707442d803a0214476842d16c600ec377850f0aea36d4027956f02ae1ffc3fe939711323e4c451868509be58b4acb93b90b8239ac356847f8bb60d12216cb63085a244c23f88fb8ae22fdc432c58f0866157223fc03b0a1e15d47d787ff0ffa22647c988a309c2137cb27959727721a142e086ad0bb60d14631847e885b00ec2b8850f117622f444288991002138434286e71e260bac18e879510ca10b2476c08516c6143c2ba8da919ae1044474c7fd11464ee42ed847e91cf042c902486fa80610ca396c5710a1e22ec44c8b4684bf00e400e8b6304bd1a3e9e188b911463e4c28780551bd23e6c329868f2881097e12f850f0aea1cb4437885f0a7e23a2437c50f0aea02144378cfd0a7e120c34291fb09c2225c99d8c4d1cd521be28785750e2621bc8fd472d803a097c473850f09b215d40428e391aaa3d2429f88e90e5a1a1427088971f2631347458f9b063e0d4437e82470ccd1cb629f85711aaa50d436482d7058a1afc39e872d04ea17641d6831d28c655f47ae48e9810a4edc8fd9485152d239e29f8b630aea383c7958f0b0f7215c42de82bb1cbe22fca8990e910da0bac18e82ab293a3c5212fc039003a2d8c12f4893832e4f0a447c0a31eb1220e36b887684bf097c42f88630a1e55bc440c7ff10fb226443dc4e110df1a142414865894206a486148639baa1c4c6da485f9c361c4c71c47b99e561c4c785425f8a1e15d448991fb117a1a14400826504be0c74a37425f84be244c45e880104ca22fc43688bb110a143c208842d2ade36d4250912503520e7418f843b08060c24172442d83163ebc6df425f8a1e15d48fd868505d651bc12f44119b520e2e0ab945884cb386c7078faf1ad1097e48988bd1002143c2ba91fb04be55bc6d4425f84ca534c6df82ed1b69007600e825f1b2e1ee400e8411071637fc12f8d9710be328c04294671da210b417985191dcd217e00e8ef904be365c208838b1bfe4a742e28eef01fe143400e825f1b2e10441c58ab71bfd10461c5801d1bfe3b74208825f1b2e40c477784451946021421647f58b1e1d12208c411003a097c6cb87b98b8a3bba38dc31f1239104600e87f5071637fc76e8263101e3efc406889b0822007477c838b1bfe1c6c0da85c90b2e1ee2208c7f5071600746ff8edd08221654084844519460214535858f21ca10cc429c6e10ab91fd612f801d1b2e0e2c6ff853f1dba098c408886d082239342ca8109088a3bec389832306c60aac932915514e20f4ca8b44118822164c00e825f1b2e328c0428547923e11a629f8c592572439421995950db6108a208c38b003a37fc76e825f1b2e17147778445194602142088ef9085b4a4c342941f23662a6a208c01d04be365c2e28eef1dba3bec1c58dff006a151c216850d0e26098c408886d088a328cae581498b22016c042859505560b5c162836325560c7c0a480d287431044a2642e1833a03b214ac40f05cd007614a929900390a56170825f052a3642170c01d2ac20e842228469003a097c01880a9101e3efc2e285690d3a4c4c6cd86e30b8206d43ca82e08caf195c3f047f18e1a032c73147c98d864f623e2d59522b91ee6885863e822f532c8ba4017802e045a3cdc01724951e4e00b8f2c8db7005c36d4791802e41b208fc017023d1e3e00b8c8c8f13005c8874787802e42aa3c2c0172ce9119600b84648f03005c5e2477f802e45923bcc01720d5) (ReplayFast.packedGroup 6 0x25249cc3071a91249e2e28e2c896312c46d149158f6a337c48a4923a526507ca354915a5261f64348941f0f96405ca3547598ade1d621dcc02f0772534a488cf1f0b8a36aa487c085105924264369124897f00ec28784bf120f15d4287803b23f523ee2e28e7e91db24ec1b948e98f76540a432c7c1063a542c01381248c2700bc30948499e3e080472c482d8f6a51b466f87d90b9e117c94947c985f21034a66468f80b64a74347472f8c6e44d40128b8504a64aaa347c0850292081c6668b8489671034a5782e7019653c2258ce59253a3c12231c58f0e8a118a07bc03705da03da22dc4b32b5d10f60058aac87c30dbc8aa42a180aa45420e2c3051b7103de0d481c481bf163ca014095812a037c07b929d229e00742e28b63195e09c45b1866b0aea02142e2929d229e377c16a83e110922bec6f7871705421b7ca1a42a18b8a453c5298c230662163c29f82d5229e1c34385837b0faa1ae424d92b9044e02fc0ed82a08823163c29f82d5229e3dcc7cd81db063e1c34385837b0faa1ae415083e9a57202fa1f0c58f0a7e171494e914f1bbe308c16a8f931f221fbc7b98f9b1bde076c18f86210e1a1c2c3ea86b9257202fc849818f05420764229837a817f004c05f42a1a126116c0ec427185aa14fc0efd26522aa0a8415292c881ef025406f80f7003a077c138437d89623582138c27106fa35746b196170a661a7498992591ac207640d585d7073a0ebcb40437d8a26013c3cf88b9117a228c40095970d1e1ab4016938f00f60aac4168ad31bbd09c62ca82711aba358c6b59617262608046b081d90356175c082839d075e28da138c5950a26013c3cf88b9117a3e4c45188012b2e1a3c356802d00f60aac4168e2d040204146ef8f9b063e56fa0efc01d16c6037a07bc0f70ae20c5437386e90eb60214348874881ef15c418a801d0cd615d40428595252240dc5b1859f17ca368c6ba805503be143407b94eb04ea1cbc39e81ab15f6361408d8271102e02042f191eb2c7e18142e0893d02a20612138cda31b923e6c18f86f7060a4b2449e83af04a60e7435f8b8681ef35d45ef8be30ae20c541a588bb117230cc42888851f2636147cd94d9063e0c1493792c905ca06ac01b86e901ee24f20efcd7500aa2f7c5f18571062a0d2c2ba93372c1237a445d88b91b0a077c42888851f263e6c18f81ab006e0c1493792c905ca1ba46dc80f78d0a091c2018795073a09c41f4843c81bf025406f914f1c1e1714715850f00760df471c850f253a379402a82d50aea165429f83e1122603dc44b967e87c322ec45c8899114613848c584fc81ef080499d8de481bf025400e80df1c1e35a428980f706fb0edc48440f79ad2165471c8201020a379407b92991c5503de71c8513005a1f24489933b112e138434282fd06f9037e1a5801d010a0c542b884110dce1a1406f80f7010a4a441f047498b1e1d7c23140f7810a143c2b8857511da1be448988fb11d200bc07b46f995a622e206fc31501bd104618a801d010a165420886f90ae20c549488d271e3a371c73e8513009e09d43a48f4f03524dd49978157073a1ffc75d80810236000c2e091ea8df308046708f688823007481b850f0ae20c541a5857510ca1be44898411007623a444b887a91d33e4c451933b1f3653643299441052e3cc2208c8e90ffa104237cc50f117622e444c86f911d3143c7958da9267600bc2d048659af6013c0ab9215272d1f26027850f1a311be601d887a896306c42588795011506161ce800282533cac78585bd1cbd0256094818501291bb61ce885721fa44f20c2c6f9030910b62c987c8830b00740c285c5085a38ac33585951c3e06c4376810921211bb62e28c2311d110b62e2842d010a33a412f442d97b610b2231c58f28063ed42ae442d810a171429f842d08c61bb4335857110ca0bb41ce83090dce1a6c1d78b5a90cb15d4737805515f61c5c75846ed8ae2331c4324463810a17141f0cd2704bf15c443241858aea02140c283e104be38546af93130116144c8de85c10f2a12c212fc66b08c614cc2b4869d262613bc01386ed04be2ee43d3d02f21991bb63098d5c88c7358c12f8e0887c338ac6b48e0f08c6386a0c2d29107c219ac0c28f051b5e00b4309c1570dd9061694885710aea184c12f81851aea015438b8afb1b09184e6d1859f8a26013c68c879e87c3371c79d8f1d0122201443683e117b63d3a1f0c2b509420bb438d836084bf1e7c98a809082eb1c4cab64095825215d400e808504be171429f80951c2a308c7158e2d0cd630e4389859f1bbe22ec45f805b107222144368a5302ea0c1c1f390872572184c17282e7063e007c00a82552bd6026415583e122ba0d9c0a7849b0bce1e9ca55946e8c27100c2068d351bdd05d670a8e2d0e26382470f814709420e74a7b912508760aac18f84032cb2455204ac53f0b8a15d4267801d010a15c430980950cd605d47828ce91596399402a81ab006e0c2490c86e904ea3a9c3ca87b70236062c1ce91eb0bc61704302863f02a20e320bac66b0ae217145e38f1f06121b9c374869b0f6e0ebc7a882ed073a2d6a04ac03d0b8a3da479d8f1d0e26025473e91750646205c40e883910da44947a7830925ce0c140c88ebb006e0774088906721a205d204ac5c51a4e00f42b8853f01b6016c874951326fe025416282791e9e))) (q (ReplayFast.packedGroup 6 0x4a609481c90ade0c24973801504bf33fc65c4129a522029427a82a124be097c0948dc70ae20c2c1c143a5973a1d9c00a831507490e0e094825f1d76028c088838317823c721c1cf3b0056332415a8091048e20143fe866710da3e4c18f8f9b1cfa037471d83831e9e250c176836284bf252418a8571014a13d412f82a092932f044384945a6da520a47ac66b003922de0e38ada91270c2490c4871a52221c236ccf9311463e6c32983210cf21ac447a86d890e3029427a82a124be1e7a3dcc3090cce0b9400a92e7038e53f239dc35527fd04a605284f502520a82255c4551be90a5e01e80db0ae24dfc88641439ee63e6c329944109020a5c0a181eb10e2210a094c129262e071c25544fd912e228cacb802f009e2284403807b052250ac2ba93b9027e32f499d8f30895715c418d8345849e32e2094c1290ae20c2e18a825f81ea2e74a50412989560c2c017804f00de15d40948ead1d463ebc15a87ff0ffa534c44c8f9311461c4c87784e109fa13ec76485c10d0a593c35685db068a3902094c30b095604a408880a3009e00bc12f8e5f01ba38ec2b8838306121ee439d425f8ae2224c73580dd1c76097a449c02f110322047d74129817a224c97a81289127028c02784cf0cda244c4498897197a4cec5dd8f48912700bc43d44ab861600bc02784ab01ea4954450880700f60aac17d935a8b8f205c45288bb2c9e244a255c30b00de13643cf430b8956224c8c8803909d236a42b88315066a35ec18585c71ba90c2e18586e6912712ac07a84e90aea00e492a85c9276e204c19a914f112e35b499d8bbb1b19204e26482588b8f594c25f44ab8aea12ac2e380ef20ee204c33f8e3d007249542e48897276e4cec5dd8eae902703bc7858b9d1026062a33fd25704b213040c545c79b6a2f6c33f44ab889215d42e3925f0955204e1ce853f2ad62a52255c4ab1af5171e2e3925f09b21e7c6c545c7a4be16f42e392f51ba9171e02a80a1099e00e40889255112e3e4c2e387e48fa303bc90247b389ea029404a479f814a13d4150844901bd1bf6184930f213d19fe0c592571b01112606e90b51c7615c412fc309261e32e206fc44901be097a2e5c1bb21ad097e2748d751cca314c72c8037056a534c389825f1cfd037e27485710aea12ac02780df09a2312c92a8309112e2284451880704ea4ee4a1586e90bb605443db86010c3a062c2db92570cfe38f2268c713088d037e2b880df1caa0c2424886e70d0a172a06fc02f09d221ec45088071f5e037c73044ab89d22efc6b88d73006e17249db871304be35f2224c2110612112426884ab0dfa484478246fd80aa13a42b88211005a157c6738ce919c60f6ca53933b0dd21ff441082750f6e01e430e85e30316054430081b7073a17042db813702223a9c33fc1bb25ad12ae255867f17b63c3a33fc0a10aea0dac2ce867f17b6062a33fc4830d0a024415a87fd1f263e6c18f83510cce091c7d144ab861213a42b8867f09563c7a33fc4830d0a19fc97a8f3c8cff024415a82ed0ffa3e8c7c985c7848e204c7cd44d19b5e13449088dc889a313a42b884ab8dce1ba4348869b0e91112618484d1095611242de8d9f03161c3c25f44498892495444b889b1f26228c45e8f731f36194ca20891302860c7c14b866709063cc4123868506a21bf2268c5c709a2111a2e3c02f09d2171c48984830d0a138465e85cb1976097c78644ab8aea19fc2de8d9f007612aa33fc67f089311246d5467fa4aa225c44d8f93114622f47b98f9b0ca651044898143063e0a5c33384831e62091c34282ed0df9122e017848a8b8f00bc05088bb11720dac44c8f931146111c87784e11f36194c2e3867e81bf037c3cf47119ee61c447cd479f8b1e1f3c88d907b2bbe41ba37cc50f0a26371a2cfc2ab116d13c601787d129a60ad44a4414b8b2255fa08ec4f10ade2d24021830d18e20b2418b824f235a4294351953d07560f241e3806d004a052c08e85b70c0113c6021856f0b2a310c0859438883f143c2898d7486fb1a9429b84f1059e00fc02d87b285430a849368094854302542cf94a5128a007420f86f90aea0a8492c919723ae0c6428685c106f91be62ca86f91ac63f9cb048d5911261c5a37cc5130df21e7a4a2c01d083e0254a528575128a1e7c9e193371ac614348cb4945917a200404a94a5003a2514a748d56928b0254961859e883f0254a528945012a167ca52841f1bca0074289805515a61ff4a734947863e190220fc0950b3e5294042859323a630d420f4371a2360dc448e48938aa2143c8d193c28c2714fca76459f812a2bb404a859f128e00744a7889324da19ac2ca810512a230e41c48d5f0c2638524a8ce2d0c2635aa449cddf112649b46ab494f9c72379471585bd1c3649b42ca8644928f16549368fd504df09bc08542ff807e093c17f8bf9002e44d23d9c9470f65249e4938d6a929b0c64a3741c5838a36124a4c02f0a2615d4a69829108ad251e839954921e9167e04a94a5128e25242cf801d0cd616442ba85c5232e475c28685c1266e22ec4698c751ab2252e31091e28b3f007404a94a50b3e251a4a4c01d012a52944a3859f129249b46b14949812a52944a38b630039251e2ca8e390402217c4a38aed1c55251e12b83b9128b49b46b449439ed21c4c79d442b8b26500c21549418ada49bc6af4095921e) (q (ReplayFast.packedGroup 6 0x17140188da90c2f19ac0d78c7a8b3f1c4c0d38930822f045c27487130a66406c018859f1b522f4498985690d3a174427793bb00222044436950904ea0c7c91c86d28b3f1c4c2ba851312624d1417881b518ee48a478a41178e26167c2e28da9022e35c22cfc129126206d472f44158a662444ab0869d0a26013c79593bb101a20049d786d2823b047420a805d183e20b220ad561023905d630b8648823b1a8c27a809501e2047402e8e2d0e2655b46b1907700ba1c4cab68d630a7e05a46118c1f0aea13d46ef8caf22ea206445386052b2a178c2ed85010d5a4994364915d20421f4c3d1861f0829047608e86a309ea0254078805d0aea13a40ba8c350a66406c98985690d3a35a42778513012200543fe88a3291a1ab4341902f24f905d602e857502ea1c4cab6871309d20844299901b17724c4c2b4869d0b8213bc00880150b2254248f1831f0c12187c310927d1ab21a0c19d833f0d5a4db42cf89010e0a1f0c96086048b3f04440cf803711a6020441c863d026604dc9218d3507ca04ec0af839d20463faa0bac05d0aea249c28980910d3a14cc3fe88a323da523208ec6a301e2017408e8e391bca45d42e288191ad22004048411d8d4613d404a821101e2171402e811d1bce05d46ab411d8a6613a402e8055023a15242898bb9262615a434e85d104ea0bac2cf86d2823b017408e89268d470174704853301e2384438984f5012a1a8c6ec901b1aba144c027892f117222f4451880128ae176c0158a8d00f11a8e02e80550a92144c2e28d5c885715d4048925b277103c614d86a301e21e9c47c80f30856399247cc8f9123202142154919a5ee246466d8be108552466661842a91f3314448a488f83b6081c1168ea68f4f03c4351829b0f4e223c2c99077280602143a4488f98a631443a447a78aea13d43d380f31e7636bc732851326e62236438801c8f4f320c3d348718b26500c21989188f4f35d466d8e588eb31b4c17582ab259d1a8e27a809501e201742ba829b1bbe382460f8e1518461b643518d628db3038c84a82d715290a6e29984e905351a8e28980910ffa228c971948c81e303c41c1c4e9122903c636c86a301e2171479d83831e391b6636c86a301e217142c78ce901e601542ba853f277620247c988a31f560c7c386870b0faa1ab435c92b924011d2eb22818e8e93163c21984688db31a8c1c180f10d46171427484f5198e1b6400e81c11d3a1884234c58f123a4d4c23446d9998e14fc27486d88e2316cc2ed85010d5a48dc36446d982d24afa351c0f109ea02542748693a23605a42c787cf098e12d448e959521161c22078c4e90c6a03c46d7852f8a660a6a06fc0df10110eae2b4869d0f4e4c4a078c63501e24bd428684e90536368c1c1d3c90e210a6e2b4869d011613ac277875d002a47443a440f18c6a13a402e8d630d3a15a45dc80f082870d5494d41298052144c2ba94d1125e1c8445c834d27e9047628980550aea133c8bc802d056a1ffc3fe941b1f26228c0a18fab291a4ee40f1888f064219e436c86b10e3e48c447c40f1811640bc3d786930e86174498940df9f261c6c7d540afa776202c061405d89ea01742b780af01be010c07840df814a13d406f805d014a13d40e4809481bf0254057919500b902be02e84f5014a02bc8c08095062e037c2b7852f049e0c0401e82cf050a429435183ab237e0f141a482e2815f017427a80af07060472057c0af0a2604a428784f5111a2f9402e80a5012a07247754129815e1434aab805c815f017409481c30ade429c09480a509ea0254057805c81bf1d6402e40af83860c2482d8c0880bf093c8dc94a90302104c012805f0691017605284f50542017498b809783762f0202ec0af2522037c28784f50a1a029415085131b8e03bc6928d2724c601740b48a95053600f404b40af814a13d415080af038b03d45ce80bb81ea3f6a057c0a509ea0a8492f80af0e96029427a80df0542143c28985951b4636bc20f85711c76037485a893d05da0e7418480bb14c1025e4388096815f1d2c05284f501be0a8492f80550a1e144c2ba80af08360c7445b801505c60714173831f033e04442018fab1f1e49fa057c5710a26143c6d7859509ea368c02a8575099e24f417681b7073a0c240578a3514c206ec05dc3af0e562fa2057c5711b4600dc18480bb015e2bbc3b1c3af0ec61b9a05dc3090ae202ec44981bb1b0921c60ff90b88e2301542ba8817114a1c423a5c74b01bf04a405284f5054206ec1c08129014a13d415090b510e2037c4a88c871af5254606f8129014a13d415090b510e239ac4a8803701221ffc44c895310f639f24a8c87101be04a405284f51cbe42d4150487190e2029427a89510541254e05284f512aa0a8206fc0a509ea0a8406f8951825225260dd80f526c5037e09481bb2632037a3cfc7fd02873e4c451814281bf252406f81290376254c79d802f129d037e4a4806f01be16f42af879f1e39037e4a4806f12a204a40dd80bd25ce0054333831f1f362064400917901be3caa4a4c12903764c640948957190e25224abc95100aa02f40948c870a92037c6ea495583764c624a9c06f0f3d25462b887170251253e9738483002a1a1433384e1063e40ca4a4c79f1b6903c67e7908f01e11ece2748eea81e303c408e438383924c5a094c12917821eca185c4032241) (ReplayFast.packedGroup 6 0x50a440588bb101a200440488a30a1e50243f5875505625672190c02105de4a2c0b68cdb01e20214274805d0b2a13d4190801d021a410c6ea8d7b0b2621bc87291230f121edc37084268643008428782ef251605b40788085258a143ca8282ef2812170440488a319b613a46ea8d7b123e164c5fb850f0aea4f6414ec6ad0d7213e49b690708467164c1a1890d224e0b947c3801b256d05b604280210a1e13d4078829d02da0bac178811d046600748218f2b1cbe3c541a194af1d46065498e86850579047617882eb0a1e00d495692a1023a0d447cd88171f26226445c8521051a1a1431982bc8467008404280f1053a13a428781690a7e0c84119828d117622648a29498846714fc0b4914502d214fc80184e9006a027c2878575099e150426f862d112e21d445191ff2816176c27d84f900ae1ab433c86b10d9223cc34882330efa22ba190cf2b19ae1b6472f42bda8de3c520b6c021010a03c42ba850f09d2411ca04942925161fac2e088110d0a21b40b6429d8aea143c177928b2a0a411ca0485c10fd61a14408886d09d205b65a684f5003a19ac29f8f350e923a2c3979434823b143c2ba891311723e4c4518f9b0ca60c8422b40f18ea20082042c5750042143c01a809f0e260aec9a291771f524edc17582ef05e203c402c811d02da1d542878575099e111c2e186330c5e2f3c042416da18a36a208ecfa90d0a35248628da081e315d4010850f006a1c4c9db917709ea2c4c043c1a70039021636b85988043017427a80f1010a021c08e80951c0e00846af802d009e144c2ba85330d3a1b2436986ad0556523492d807a8043017460c80f302d2406c29b8020823b021c04280f102da04747a485c5057a36da0b6c087010a04740b6829d1e16367c15ec5330dd90a76042811d02da021c078803309ea0a7400e856926261a7438885c1035e19ac9b7880f1f7e59ea14ec533006603cc2ba84f50ad24c4c34e85d1057a196436986c9053a1ab43b9936d04ea181417585db0152580427c42bd8e224c4c2e0869d0ad214cc02e85750a260af40538811101e24147df86d30d921b8c14e86ad0f2a0b6431f863d098e165c2a586ff0fc11c4629985690d3a36d4289804f0eb21b9a376c04f0a2615d49dd8809101a228c4008a2c82db1714043411daac2021e02e80851c2a3c14019809f01e23cf42ba84cf09ea04746d78513010e3cec9b9801d02da051caeb8ea703462a4c30789311012117643a88a32b3105b6289805d1c2a027c2ba84cf211a1c84404933b11463994a4693b90b2207f437891f6810f017470a80871e09047602e80851c2a3c1401980f119d203cc27a81171e76047400e936f035e19ac407884d02da0bac0a387b728de1f8c3ec83bb17521a4434d849b0f9a089c3a181db200d05b602e8e15006613d408e801d1e7606bc2ba866b18f614fc2ca816d02121056a118a43060e07620b6c16d111e2e120b6c53f19d203cc19d833f22aa4ae43e2411d8a7e03cc388411781e620b2043c03319d203cc2b687b52526248c34292b50b82173c3f1819104ea029c175845d10222034376818a810b05b408e8117010e1054042814989d220b2042d50505de15d401993450a1a20247c9917510221c4c436805d09ea13a43d3801d2b02349c73e81490da6021434d940b2b8a181a3d3c4e90e2305a4303940b2b2a16cc2ec81692006107e3d7869b0fc61f64246842282db047408b8087082a336c0788be1105a541466d8be117ca0bbc2ba8033268a20247c99175083e143438984f51b8e560400e81fd0b2219640b6868f82d6058c8ab465987a6584c8aa416d8c0e18142d985eb0bb21ebc34d87e329021962043c41501e21c44347408582ca05b42c8805b0a7e44d4042808701a91c46695882c8d1f03c420a811d022e54147b482ef1012204466d8dc91a5a34ac451886d09ea14fc34787111cfe41dc00e872f24ca45541528b8503b6081c1168ebc8e5f016c15582d7058a4aac5c294b7063e02341b09595093656bc8ae471199b6372429f85752a0a3da46968d2b101e213440488a31f2601742ca84f5017a01547d5831f06ae1a8c00e8109035e19ac11481512b2a57ac04d8a8b22ba121c17446a38a7e05a4303871128151a3e29f8d2d1a5615d427a9581003a05a483b9595281623ec2ed85e300aa140435686d10d920b148ae902120de1f4c2cfc7a30fb5105608e8117082a55842e2859e8043181caca85d7004212d4ad74021808205a487c915d078e131c200913f06920ebc00d80208b3f0bbc2ba8033268a14343898cdb09ea167c00e95810d3a1b4c04582ab0f6e40446df46598da60aac5c58fcc8b3f0bbc01993450a1a1c4c2749505102221b4177869d0da61b2415596130ee60a741b4936d093618143f086590caa478a20ac11d022e03c4ab085c50829021602d80850d1e1cba20ad505101e3efc66d84f51baa105400e81af0cd64c4c2b4869d0b8259ea20accdb2a0a14cc5fe8bfb101e3efc0da93130ad21a742e0902f01161b24369927d0f2a0a7416c863d1d32131c30490f30cb21f8208bc11d01e2045c78f84151e3a330c41644158b3e368c389857509ea4eec3fc8809003a3e4c8ba84148b3f1c4c6638cc300ba15d4289802912624d140c88147036a3d4c78e4415a0ee396208bc11d01e21054ab087130aea13d408b801d0b3e)))) (q (q (ReplayFast.packedGroup 6 0x226ca46959d2b365264290829107de19d43aa9378810b02140579677015e00842ca80850a1e03fc68a904316b24ac41db8dd48383158441640af89ea0074042850f26460082042c021010a02bc94c82110b2a07045278849076e39620e0c211069612c410e8f1d035e070474e86211e3a015402e857500624eec993880903b63e4c7cd831f245e09c631081d90312007c964421d8422243a057c16d015d030e0e587ac815f0214010834b1982331410e80c31e3a09c46d18513015d09c627a829d0039030e042802109ea007410e827105d633146608cc7069615848c88da30a2600a4061880b014e0644b2f429da3220082138c085198a3304010834b273e46446d1421d9cb20d2c2b084f5066a0072107c6210f9105062fe87cd24f902160b6808481a3575c63b408581a2038c0198021069615d427a81410a26293c00e808505d60bcc107821d0b3a166c2648271053a0a9c15595d2854f3f5c8b481a30f3d0a7663c8f5084e3144c04f8575099e303440580a70c5a21dc37986f11f36409ca46421d8a260154019809f0aea133c45c836b11460a9cb3c83da841f0bcc27a8a4f003a31e47a74141804203440718033041e050417982eb0696158402a857509ea08746dc8c79003a06bc99493271b0a089e0ed8621245d087627a82d5232214fcb12801d26de20247c98f9b063e4b24172837b00360054129821c828300cc05488091f263e6c18f891d006602a44048f931ee63e6c40588bb00aa02f402e85750b2a133c27a8141003a560499b850d063e0d2c2b082fd25920b9400d801504a6095435f82271b92041437b8a68844f0b54b12837b043b121c65b4141863e00cc054809f10120a9c4088889069608448c88be31b920c9417e92c918f2447c17282471b721e5420187e5037210fc220814107323f7a107c03300ba371c8c8820f14a6029a107c03309ea464400e93291d7614fc16a8d270696158402e88091f263e6c7b9831f03b61884308858f0e161c3435c87d5257202fc849818f189e10420b6d299004103562c882c305a61732068c0212532038c01980210aea1654068821101aa144c02785bb1cfa08047b4938f0d5a523445288ab114e202c40388bd014e01e410e859a81ab0d2c2b0803301aa05b494e8dc71b9206bc9b7866b1012203c7c8884d271e1ae419c929d17ca0bf41c38c6f0806076c8f982271b0a126c52082d306f505b606a834b0ac2314c6ba8e7f05aa0bf419892c92c920dec00d8015090e0cf206ac2110b2a13d4377820104e235d2068c02109ea00740b682f305d6083c07483872a5a0cbc00d837f01aa034425e83bb03e64be2107cc791cdd05b627a801d053a15d4289803301522024451948d0d5a083c27a801d053a144c02792cf055605b42898575006602a440488a32772013c406880100f204fca46876d0d5a027c26782a7259e0adc15590450e4208cc35785b10bbe231c46688c91256237c3bd866f0c1a18ac31488ff073e522c45a429da3220d2c2b083351ae9083e2c78fc282db39fc074820e822f119410240f1817e59a2071c90f26fa0082048c39d0366000a042c0550066027c2ba84cf01521c8447792cf10124cec15b82af1f26228c1538f9b1ee6194c240813b0eda219a010c05d09ea00840428091012a381c0718ddb022e386c02e803b01e205b46af850f049713f492a40e380420214048805d09ea02540718e1b00ba143c2ba90771abe047663c818b0b220472119c4cf08b9047692a9257112e37ac451918327a103c62ba850f08cd038e02e8e0700763064079850f1dd606440df81cb1bd6062c1ce81112526248c34285c1069e1382048c085012200842878751258a3c2a048c0e30122021401084f5003a410c3a893bd1b69038e010808501221d4407182f318f2062a071c50f0aea038c9628db481c750a4406889b0a421a1440488a3186e2d4ca464091810a0084048853f0ea2143c02e80e305d60bcc0c5946f0f6e1a14374931d03224f0404740e38a1e15d4a0494290b82202440685fd1146226c2ed852109f21a148f64091810a00842878c7923fe062c2e082f328110216010850f00ba13d404280950122038c70880f125ea3762078cc1110e1038e02e80e31aba00bc28785750e2613448fd95331c1d038e02e84f5012a038c70880f10e4a3762078c05d182a304436c40e380ba1c4c2de8dd901c6143c125409180420214078811d0a1e13d404a805d012208cc132d2f51ad508ce287848a812308cc048850f05764954287803b0576138434284df0b8213a402e857504ca30d46f28d690ffa247c21588a3053a11fa15dc4e900ba22844038faf10e2355a048c50f00ba35ac71c9347012108ce28784e900ba24546f38d6b233610aa08ec0f1004213d40428095007604740b6c50f02d247fc93b940a823b13a402e869320ee379a078c05d004202142878575057622f4400803b0e264edc08e80f10b92099208ec021010a13d404a8713007615d42878b13276d03c63899533120d0216010808501e20c840b6811d251505b6010808502da03c4190842705e20bac27a82bd208600742168c790466395a216cc791e2d0af6010808502da03c4190850f084e0bc41758e5f1b523cac15e859309e20d0c216835106b61c2c3608b3a884f13a427a9429101622ec1588dab1b5235c49e1888c8563) (q (ReplayFast.packedGroup 6 0x50c7eb402780ba02f4126811d004e371c37c80ff023a4a8401a824d004236d48dc831f25e20bc41bb8dbe804f093402e8087015636bc01094b5049a021c0558daf004204740da80af1b92303440582c90d3e029c01391ac815f09340438021015646c46d740ab823a06d4043824d023a00848dc8303063e3e6c40b880b01560bc423a8db8810f047495080871f263e6c18f91b90041021e287811d112e22e4a4c863305190176010805d010e02bc8ce8e7c815f0474057805d069606d4119c11d0052013c289809f0042095c2ba91df1262202440688a310024ee4a46908100f20a441f7813f0572216447888c50bbe1c8c30582330d6102be043805d069615841268d75066a09340108595040246c46e4408780ba0d2c08e802104ae09941588b0b010e03a4057942905920bac9ad42b1823a008412b80af27650996161805d049a00848ce8d7a80bb093408e80210aea0ce4158805d1e7639f47a78dc70df20bc4014934525863da202ec11d036a047402e85130aea477c027880d1002420415588091146523435686bd004101761588339049a04746ba8daf1b8e36e417880ab1022203c405886d109a22ec1268575023a36bc1788be1004201742ca84f5057a1434b4b82ab059a0afc19085970e263724132888c86430bc45f28be106c60da418f849b0fc216443e985cc857b2f84a229337111a3722158c321057a0ce408e8059069e124475a811d0042095c158871305e23d749618e74869f143c08e857503720d3c223836b03160d6c319959d235e5262190c2bd06720474126954c857b04749d983390042095c1cc82bd06410e6616184e9023a4ecc40488a322ee143c98e85410eaa1704126802104ae01742ba84f51b6a35ec5fb8dbf10c61c4c1788bf3123e0e649b686010bb635421ccc595003a04340ec84a1146a28ec8c990bb287d0dde010811d06eb524c63b436b809e047428783770eda426a1a7d4090c66411a19ecc7900390ce6257802086430ac405742c38a1e4b1408e42bd823a4ecc406880122ee143c0108257009e42041ad80ae857702d435f408789ea021a15bc4d3014d0a861788a3484cb0844a6184a103b6251c1b0424b8f4a19220fdc69f004105de2b690a8823b087408e821109ea0a8208ec1fb02ee18d408e417783f60474010805d0b2a13d4936817725e907ee08e802123a6017427481fb180a13da0fdc11d2586008208ec05d0496047410e8e38823b092c08e805d1bce00840fd926d053a35aa0fdc24b023a01746f38e1d03f638b4287824d07fa35aa126d26d0041092e010869f049615b4937811d049615b4010869f060646e4a5489392a71092e08e824d0496099414ec0210592144c34f857523720c7c7cd86cb10321ab4453948c84cb092c01082c9023a093428981fb0d3e01742ba8ddf1bca1b2c35682652919092e08e824d009e144c02e81fb053a152470d8e150496111a14ec05d1bbe37942688dda849b01740fd80210b2a13d49368d631ad2355c0bb802123720c7c5888f9a832f0c0c8dc94a9049a059a08ec21d00ba047471c802109ea007434f81970a2615d45768e2d0b2207f418194b10cc2176c9dc8265a7c2229208ec4f5003a04740cb41fb95da008208ec02103f6144c12b805d0aea09941dc8713023a217a132c02115da07ec28984e900ba15d46118e150b2207f4a2288b911464ee42ed86610aaa18741818274832f13d400e8197043b156c010419780424a2402e8d6b1ad2017401081fb1abe13d42ca8177288a22ec44c8aed24aa358a0bbc50d232e3f9a0b6c3071f0d038e18394ae812b15a486d40858ad21c5a03dc1771ee5008627a8085012a008402e807b01c6571c70840e380ba021403d8575004213d404a821d01c642746ec80a1005e303c60985130696133c2d0933b112e22e487784e1051a17043aa85c728da383c31485c31105038e042805d00f605b4704407b843a13d4042809500420994071807b053a144c02e92f5032e38e41258912854f04440ce813680f70adc25f802d0d0a144c02782a700f60aac37785750da61b2c3568681291a22ac40f939c856f4ac4289834b0ac201742ba833517fe300c6f28c79223e37743ca802d009e49542e4839d036e227c44b889d1142516c4518fbf100e056c0a9948d277218f403d86ad0d5e16c42ef860d0556231c46686cb11fe24ac342877b11b50a761a5856100ba0a72132c21d09ea021404a802104ca0adc15d85690d3a14cc27781f90696158426495db0fc21f4cb0841f982c607e4ac242bb8a26017497a8e2c856f099410e802109ea021404a80e325320284016804f0a26084402e8575099e308460e8e2b07b60a9c2cd859d00f201ec15584c918f2447c70f879505fa0dec18f8f9b102e2064453948d27721ab4378813f0d9621dc342860d0c1618a41ce8664854f144c3fe88012676344214ec3352b8e379a132c21d0a26008427a8085012a01741a58561066a377c299931324b2585c34e85d71bba0ebc1ce8a7706ea1b4a10ec4f5010a0254010805d043a46446ae421d843a143c27a8085012a008402e829d213a355c132805d213a355c25f868506960a9c6b4850f05fa1262153c05d054e154c6b542a780ba12fc3428940853b13d4042829d01290876010808509ea025402e91912532358a057c50f0aea202440688a31002) (ReplayFast.packedGroup 6 0x9e61ce81b304f10ac617982ef03150a7602085350ba241a213fc39d20f23e2c13f880c84cb09947324295860e0a52148c5c9073a09e6963813684cb38f47359257031508d6312964a83f7172401d9029015a202440690fd239505b6a5c863e829b0cc417e92c9061e006c129912d14820b4c2d5402797ea009a094c24f0606463c372411f834a37ca057c58f0aba187405740f98b1e500c3a440af8b1e500c2b88b2906121fd481086e6815715b41d787650f76194202ec56d0dc61d043244057859e5a5a013c5530042009c02b8f4500ba3d9492c85c5011637443ca80ab1d0e02bc1818f26815f0bac0188021056a0c1c04e81b3073a02b4408880910ae22247c9826b088243747cd40ab8042015c02e8f6501161e542e28dd124b20bac01380311e8a2bb479382b506860c1c04e81b3073a02b44088857111209ac909844080bb008402b8f45004e02940578e87015637440838511255e0fec34f8303295251f44f780f9029a0bc402e8359013a112c54740ab8042015c0138f45015e3a1c018809f24da3c9c177950525e2203418f811f01c602740d980570042009c7a280af1d0e49b4793803105de4bc418f809f014a54144068809023e038c45180550afa1364055411f80aa00842678ec502221fa4123858f05c60ba40b6870c815f009c052802100ae3d140578dd10a224abc96183fa815f008402b8d471a86151a055c6a30155015e02b8027277620247c9871b1f3502ae084809d03b20e745228a3506aa07ea02bc027004206d49dd880f1f7e015c7348593015605fc79c40ab8042015c7348cf701e6009c9dd880f1f7e203487e88091f2200c427a92c50b9204d436c8edf130e4bac7554057804e4eec4078fbf036a00840578057015639ec71f808b0c1e1e5409440ab804e4eec4078fbf10123e440da80210b2605fc0554057815e015c010811f010a39ea08fd1e70b26009c9dd880f1f7e203440080310042047c11a8dc51de2013ca7a4235836a05fe04591e30f2a1824094d55b0c79047e01380a5021a00842c994030a761c5c10384212c4e23ac5d585690c820064008801b03b2114c78d834729f2047a057c057004e4eec4078fbf101a43f44048f91006206d401092c50b9214446bc80af1b12183c0888d35130e18f409b8d99085231e404e40af804e3e3434280a523ce0434475842103b2114c17a4057804e4eec4048f910042171402b8e7b25d602ae8158eb880af01bc01393bb101e3efc40690fd1012008402c8f8d24da02ac1778129015e41dc2e48f91006206d404f84cf18ba38fc3078111126a51ec69a91cb026e04cc09d847d00ae0e6ca9b40af825217249dd880f1f7e203487e88091f2200c401080af02fe329c4c38c7c815f1724057417f8b26500c7c68685258a14344868cdd0faa082c2114129804204a43668c5a8253163c310940308d102ae2e493bb101e3efc40690fd10123e440188e5d079a334436c8ed3130e4bac75040278042009c71a80210ae2350c24186910d36118a013c02702fe08d405585710042163c3fa94030aba4a4430e829c81571bbc01080ab19ea33c49248db2815715c4a5280210ce604a41328d890c1e067c0554129852200840948279038e0272148c0550afa008419082651b122bec6cc428d802a4b9a13cc0390042369c288894e846b00846168d670b1e0af4288908282ff009c13c803d0fa2008401e8673046a171402a857d02fe3ae457d8ef0846b064456d8ed882ff15c42c7855d0c1202ae18485c90dd21b9c3ca86852081009e01080271e8a38d474394a51e4e4a4401b8f65015637442888880815705fc92f8296804f0084013823505720b0c05582b10ae20084267828d006e4a446e28eb91e72013c0518111056a0a443ff807702ae55e47784291806e1f9c1238309224d02ae01080ab1cd239741328d78815715c4abc80aa8253369c0948ea08157136401083210522099428880aa8523164ca0185710f122fbc3cd82908643008476991cd1b4d0b0e15c8027004238646168e0d1ace099415ec52f1c510ae611a802104f200f43e88571052e316c62f858f0fea1574148c61d052109e60108c2d18621d2211ac027046a19cc13c42b1a52239ea14ecd2105234084241428d80424a4478d42798042378c70c8e0d1ace164c31091e31c5209962888478846b008497586731bc505fe06d817e804f0084a528de3004e359c1328df3248a09e4307802b0b9214444619255013a22742fd8fbf0469099601094a504ca09e65768e2884cb013c01094a5185a30c434f85112382495470088970c42228c0f9859327a2245caa585db09fe1ab48c64027804252946168c310d3e1714167923b1c52009c1328df304f206ac01c88c3129a0272132c021294a00fc1678bf304c909e6286969684cb016c6168c31040e3e1465b424d95264dbc0764233838e0e0210ec8b702164dfa0fdc10903b228cc13c8a3682874d442ae41298a22495a08ed2fd248502be72789871c7d02ae79c91c11dbd021e2b89512804f49c4700402180422bb4013405d86b60d448b488151f35009e10e805d004e0a7402e8027010e02ac289811d1e7604a497a89428157144c05e811d01fe047424881fb2542008405581b3129a062a055c11d254200a428992ad251604ac7594087823a017401381b50a2604748ef89310466))) (q (q (ReplayFast.packedGroup 6 0x6e49a741f183e24b5227bc0ad1f920d82278cf3922ea39ea269c0211c2d13463b9850889975184a628ae8897f2e9c68f44b787ae400c8ec95da896300846f043d187a20f3c036877889574a3c9ac8bc689473e4c2889470891b1f8c24687d889330084713449385e24232248c1d10acd122e1e38348890f041c54b447f873a3c9a128c58d289e17fc2fb867d04a2102223cc93b09450e361c6863e88e3027413fc1b304fd11be3bd8fb115060fcc001442b855610aa233c5b71d25058e29381630bda1812128c75f0fb209442ae44599e4a38cc7608f4288af3c941ce8f56853b0a743508094886b00bc28a91fa800b0bcc00243e3835e4f747e0816c819b070c30d856d105202e482d810b167e03343c7439f974e34fa0e6c161039a0c74414810a87374aa400f934a8733008479b413d85e204f2124c87d117504f689b9428800b0e740d99079101a43f44048f911f26204442b803b022204c409b813d09b600147c5824910610af601982bc839713a40e5845686b34c2c048411785fa045a11ac23524390d0e30395c5238508ee34f8434846f149c1a1839883e346e40bfc5732411053e579835915cd04662f1905e810b04649b6814e804f0214013823b02fe446c1dc91d30d3e0e7c1cd824f295204a423383031d2a1e2ca0194b10fae1ebc384874307c60b347c484cb03e2532422c82370512179c9f943e386064004141434586060d1212fc56d04bd04b61f1812c811f029404743bd96520ef221bc1fd086d11a62bb93448823149c20843fb81460fea0fbc77103ed119e2a8919e84971864125416582ca5652231c56d11d111761c8849288af149c76644538d2214b2225ccdf21bd111e01c8986886715b48a4442dabe631b2215c2f12021109e255912888234a046bf44018ed221ca1fdc4cd24590f6e5b2879287770fbcaa0434198ee0d021dcc4e91a5d0ede00e8ef687573d549628f4a829f179c0a743419c62067c6f842518ee21e343a185b90b6a180a11dc085073e2bf42c586b706821c24a01869f23ba09443eb870704760b3414585f121f50e7e042830328f90e6e22594a887334ccc7ad83dc870b447404e438386061b921c0c03515e10d0e3ba85248663167c94a87da84771f8c3e592948473093c1818288823f047c04e41f78eba3fd208fd455023e38d20bfd1b1010905e6238846f07ea3fca057ccbd10f502160428571015d05367e890510376042a07cc3af0801021607c8085004e55cc79040f98aa6021407c80272ae6372c717814d1e7e05e4740817f004e0bbc84682b5101a2004026826d02ae31e477b417f810a03e401395731b96053479f82b51c5e0bbc846880d100200b40bc8e8127fe14346998d2f02fe0eac7af417f804e55cc04280f91b9638bc7b5814d1e7e0ad404e81b905de4234406802d21fa204442b829082f3021407c80272ae6372c717814d1e7e3dac177908d10123e440bf8343060e038c89382e51d7e006c20181a30c1e05e4896417f8b26021407c80272ae6372c717814d1e7e3dac177908d101e3efc04e81b903ee05fc7af41f79c5e06e46e58f3f05de423440690fd1022215c15a81f6829b009c04295731c5e3dac07c8dcb005a0534740804d04720c4c92c8f5f099a0cc40718ebf0346183c08892168473009c6e58e2f1ed6027417981b920f22044406885721fa0bf419892991ebe03fc0fb82ab00ea58841bd8105047208ec55941f7805a0a420a6d573010a009c7b58d331a5e38bc07c8dcb03ee3bdc0d7937110123e4417e964918de100c0ed91f3029a3afa14dd14b0159050e2b486e3070a13aa042c38301f202140a180272ae636920a1c085004e0a6c7918e0f00520e0472f81431e164774471831f1e3a29e428a881710323e4c4058801117242349ff835b2825050e0138f231462050c78e4381810a0a6c0138b431e450a6e042829b004e55cc705429baae6021401390d905363c62042d57301090dde183856918da0b8c17ac01509d9050e2b4858b09d216042b494032c0a0bf4b24926f02863e1a06bc50d251a5422054c313096d021664184e901f2009c04280a92a0a203440080d71b9a3a0c8bc85150a5e3d8206bc0f9004e035c86c802701f2035c27483b70732541206bd50510123e4c2748beb1aee163c48e8433063e0bd448d40a989d237846148d650af20ad4016829b1c4e1454a0d81db0b1e10cc48d408581f2009c06b80851b9a3d0494c8a311ec1021607c802701ae0214054838101fe14546c38d77276a15e44048f931f221fbc1bb40a981f2009c06b8085004e13a4054839b073e0ede2978e78873f2f341ccc8091f2615e41cc439b8a5e3ada054c4e90a5e370a042c027010a02a47a08381826a4b12054c02701fe1454054871723ce0414286872d1fed02a617985311b75021601380a9010a3cda054c02700664a6473c8dc3070215e405488091f260e6638d91c887030bcc2988f4a81af378470b8e311aca4a64713851501ae37c4b048377ab8e007206bc5150c42479c06b925126990dae2e28f3686c70e7452c40f9a74603e215ec2ef1f2d03e615e84e901f10d6610b8ab2869f19ac0ee883e868f0bb47104339878e132a0b6c5c902da3e32190d1ef11ae2fb2187c5c920810bd60ed941485a70ac472b82f11ca90b0e1588f0705e23c4215ec0271a6634bc3a442b98556) (ReplayFast.packedGroup 6 0x165414f8edb021619ac1a281db26f647521a2c66b119e3a9c0ee8a50853f16ac0428e65009a15e4ae48ea7053e076caa8429f810a0d14ae491a50c3e17a43318595053e0876929821c853f0c243dc87d3053e499a1a2c5ab010a399470a83451db606bca9a81dd03b6233c75343459c2a00a40268ce90ac257242f48ea703460d140ed86630a4e3ef430287d302d64cca2ffc1db068917f62eb85d1205e48922a3c5790a8d17ee0108dce8be3012ca3945ed836e06ac6c945e798ee31ea2efc1dd045917362c4894a8b7f095417145bd8ee6486a2dac51d0b1251cc2f4850300d616d40ff95ce810b4a6404245b58b1251cc8d2801129f516ae9298894871b009c742437b804e394a042c08506f60e340e290371b2a19ac2bb8d7505f616ac30781990ae21ba43ca863b153223422d5cd8500420e3c6e1438d810a071404290370ac202141bd838d0b5658fc18a85711972006c7de801c8b571584042837b071a15dcb1f85ab009a2bec0108eb7062a15c49428cb88b57189c0e98cfb002200847de8e78871b40dc1c683e1871e00721c6c5ab0b6a0c1437783e1032215c418a866b0042055c1c78d1f1e960e7413a86e9023647ac3ca85c107190f8618a9059002a15c405c802d0cd6055ca2e850d071e4b2419583e08b7718843c745b58cd616ac18280210c4e314c73c8e6f062a15c40d8839d02ae09d408d86230bca16fc2e0800321fa212c22d8f9c8b570084a52838f1e31116e0ed85c686f70dec6e4802122e6370a1bdc085038a021481b802106f63bd473f8f630cd615e42b883151cfe3bd47de801119f606441c78ebd0c1e1c54972438f8ae231121bdc595004d02162b080850042389c61186270a4e16247de85c700d601a40b1c45b1fb2584432b86db0fc502162d586270b2a1584b1f80851b72368c0dc82f302c60bf41bd81d9071d0dee0108dc317ca0cde2938fbd0bd216f20b1c03317ea3724197857717ca00846e191b51b2a493c28685ff289e1aec8e2820b0cb657ea042d63f0b5616542b083370b6a0214082816306f60bcc0dc85770052189c2dd804d264e076c2e388f505fa299a2e3d43b08b6149c2f491a527f617f430e84c527961f8a2ddc6271c9619ac848437b80423d2c7728e6f035e54d40ed81dd119e3ac20b1c0211e3239647878ecf037254d40ed81dd119e3a72042c577004200a42dd8163037241e44048f930b8e347c73c804d14f24c9c264911f0fc20c7c0ed87af08b60bf496482e506f6006c12982551fde02147bb45c78b12149c2e1cfbd0bd2140c2dec06b0c0a116c9b644fb85fa0b920b1c2fd0c4e058c27d91de82c7132473780211e96341c4048f9314f20c7c0b187e105ca5a141bd45bb80423c6472c8f0f037216ec8ef45b5866e15dc37780210ac212fc84e9275003a4dcc286845b2a5a0cbc12980d522a90cde010963f0b5616542b085b5066e009c73f8f631ea241e42ddc8091f2629e42dcc31f0e9a3ef219bc0211e32331c19b8f1e8b6b2fd401092751ec516c60ed88ce8b5716ac01085a11c4d16ae2ca919d0b56084432245ab804216ac2d08dc28b5706d401091df10123e4c2d0801d1cf229e426482c92b71168629392e0896f2c24a1344b3860e548a206cc270813188425943d796ca0c1c071840d05ce007c1298255069243fc1eb83c5092a48bc95485550f7a4e843754321822200e43078199064247bc91a82191fc504be29f943522aa1b741e383d3025d02d629f84070ae200f459492050612120c25b82750d221ce42f184090bfa02342db9265016a455223cc5710612120c37486850f2a44ec272409380b623b423c8092872b081c62382db17090b2e01a90290eae0a4200bc24f295200fc20b8017072a0b2c96a405fa62e00fc02f81d28b3700847a04599804238c22c5c5890e891606018827e8aeb15d4a0245678c1e068c9f493b48aa7101c78345478aee39b229dc39d036604c20b9c56d037e05cc49f916f256a1754982453780423d82298cf950e4d14be17884688a5b1eac37442b7806a0ada292c30711ed12e608884b88a3f0084705449f8042399a0b4cf371e8219fc75440f381e613a424f85350ad20104277869720d205a4801927d0f9a1e8c3ec44ffa37213c62b995168983012c23d449f81e613a424f44b98c1e34d42e484ad8c7a10a609b842908e1127e416849e88e3183c08892431a6a18f409981371fd60f9443f882f274d107e25c84ad07b90d162bc932681e7497c0794343807a2a8c8ae935481e7107c07995550ada51b43da85c122de3864018809d0ada0d1427f40f39c320d0c0208cf701e60a7405980950a6a1f343d18f0900621a1483487df0b821304238434382d233dc0798342883f13c420f8c2d1059107e27885c502d230c461683438a7e059420f834289e313c40c8930109e203441c244f18a5a40c483b95550ada1ed4a3685c122de498404e82f1004e14940188a7f004e20247c984f10a3e327a296cc79013a009c83b8407093e010405980950a6a1a1483485c10a5a00c417880ad10123e4c297917504fe3972297c03104fe3c82296c03104fe3ca224fc1690a7e059480183430e62107a159c49f05660d82278cf6709e23d7a292cec71d7e38fc1bc8eb88a2700ccaa744ffa5263c24342827e89fb17248ad44fb836a06cc7a744f989f23d3c0d08eba89f3)) (q (ReplayFast.packedGroup 6 0x842088db0842b023c072815303922f5c2b08eea82d316442dd4153811e16540108db101ca054c28694e12502004447380e50b2a023c0428153004236c4286928129c235cc02580271b6e15dc6da84cd2b92360401c889282a7023c6da808502a6150c6c84153811e00846d8858901ca15c404295c902d23602072c08f01ca36d401092611b61039604780211b620394ab98db681cb023c0428d5f006a03946c881af26de15dc927850d101e3efc40480211b6213342c492751f7a17a49af8d7300961704781854b2b3d0396072808f1abe15840108db102a6062e28685bc82a7493404240e5811e16546da8d5f004236c4ae48d81034631e493a852703ae041c6c18a3c815300549c0918e811f1654010808f0152021428a8153042a039408581611faa062c2088463003a399c78383af265e06a41ce8ea9038628da10ac61503924bfa0a9c08f004202a4042851524c2493470b40e58f0a023e0548595004e023c7a4857700423d040a98ee1010a00bc28a84cd0b12055c2f4856b1cd601345d980e5284a1ff43798f02811f054c04780850a2a162c2c485bb011e054c2ca80a9010a171c08585710a2a162c2c48745004e17a4109c5710612481498782e317d20b9c008840b2a2e142a0a9c153015200841098f4083d71e1c84241538042023c05480850a2a1654013857102a63d0c2c495c91d5e05a692a85c924ae067c44e818b1f7e0c74394415381521654013808509b2145404781690a8e0084108802f0426399c6778ceb009a49542e4889711424edc7c9880723aa509c98f8327064a1bcc0ad8153078221141fd81ea842717a42c485611f7a149c03580690a06181483795af26d905a601080dd216a51d40b4408f81520924042808f1c3637e405480850a2a008470b86191bb658249a685b11bd5023e2ca90d9004e00847a08ee1005e14547a485770ad639ac0268213011e50f446782150bfd092612480210152186430884be8c33008493a8e168c23436404245fda6da1802124c0a904920212132c6852cad09260108515049231e428a84d92b920994ae485e9031616242ca80270a8e145402685fd258a572428a92571bd517f62668e1b1e923ab40d093b31012202c7c98f031176509c379941284933d049628e168477149c51e40a9838202a206ac6150b12422452e40a9815240dc5fa80d5015202142b0823b049214542fe85431ca517f607a88130992390c0dd9360849307140178577004214542fe8249266d17f663485cd003908ee04280a901aa08ec2b085150a8616ae26c85aa8b9b162414f45ab82c600722bacfbd1d8508ee07a802f0a2a0bec69e925481ab021405481c50ac20354164830d008608ea06ac02109b203540b18e82853f15c43a284830e3a1e3a06ac02109b203540b18f2281ab008406a84d9053e058c7b7429f853e15d400e84830d0a055c5584575809a02840178515099a1624241868509c2225c7c994270de621d4304878e853f01340508515099a19b42ce423384663e8206ac5790aee3a2a054cbf5053e02142b0857521b242740548591004234e428a832f2a5a0bf4843801b04aa036435f8207041a2a0406a948b263902a684e80211a72145419795fd070e0bf48438207041a4aac06a80a922564be40804575853e02142ba85ab0b8f145493a858a8b57427414f457580424d9214fc0850a2a15d407f80211bc2166428a829f0b17150c00e429f805e145426482fd27c20a7a2bac0850ac2116e26c81639f7a01a42f485272612162428181630b8d0a7e02687ff102e4ffcb1b942684ff17a4546408584fe021414f43bd877a3f52042c57504fe021422d8f3b073215846748a5d082115d62ba827f08b649d41cc457588b609fc1cc80851e76399470a852719d2158452e91a70aea3b6c0ed9535035a062a22dd56108b609fc042856b804212fe93a8f4088b7116c7e3827f010a116c0108f410ad6162c67e80450ad61584915445baac209fc0428e6b08b600842e68f4088b7386c0108f410ac216d4047cead011e3b840ee953484ff4a6413f80852562371a13fc27f010a158422d9291105a14da22dc27f0ae2311418a8fbd003658fc65c427f810a158494c845b0b5617f401084bf005249d494993c512461a1478c85c12c7e09fc7a545fd804249d47b0445ba53202142b085fd2c7e116a2bacfbd0aea0b4222dc45b256239f222dc5ab08b64ac47a7445ba56200847798f61035a116ca9a45fd8ac2021494c937d0bf916f62de8a5c8bfb00847b08d27066d16ae9588e2a86b342340ab83588aeb00649d644d183ea2f621a2c77509a1037e34e955d0a3615a481786c90ee61ad493e407d822206741ce807c810b021406f829f9b5e15a40108db117ae158434e85fd2ab9037e14f80850732021414f80df2522008470b80290c2216444a540df853e02141cc9291010a0a7c2ba85950732041c0108e671c2e013401483450b563aa406f8a928b5718848f3801d035e4944a9a43458042385c0148e670aea16ac1a286119d52183c0d18a93101e180e7df85330d3a050a2d5c5750042385c0148627003a23d40d7924f0a1a15a434e8a4309de1b4c0ec80150a490d16014804d00424eec4088809101a215c7c990fd1f560c7caeb8533031646e4989869d1e0e0b0c2e082b985721b4a14fd2752ae616ac0428e650af2) (ReplayFast.packedGroup 6 0x23c0338bfd09d229720f9cc790b2a009c033808f1baa35ac01a820b1b82541c0dc8809101a203c7c890fd1f7e1654013808f1baa152c6c684b928f5019e930806680bb1ed494994ad0d361a441758cdf22c601720b3d49307ad049618394e100d7006c03582e702ce0b8a033cc790b2a082c1a5812500ce07cc0838713049357245ab80a883e7023c27a810080cf1654105834b00ce041c047954d0e265724054c1d71489019e04780a91022241410587130aee019a092c08f0aee082c38994451176202ca0780a90b9235a2054d54d2765025e01a852e811f16540138515011e00840f98097024a02a400e824905a60bec18b88651e4a22840ab82b5290d0bee1698249012e023c0f98125015200841a58595004e3d5c3c2810b1faa3c941768595004e008428a92930d0a1a7c21c8f2485a7092404781250aee1c4c21a86850ada1ed490f4249812e023c0f98249024902a61248595004e072401080a91a7e1eca054c02f0a2a15dc3899445086a4edc45d86850b822264a2f80a88493165401380211c6615dc38995330869049604b808f024a092401085150b2a009c169858b1edd0b4e2bb8713086a1a148f88515288a22f4400801d00420b4ca3b8f2285a720ac00e426591ea18ea124c125012e023c1248265012e023c01085150b2a009c74283fd1edd09960478097024a0924010802f0a2a15dc3898b99276e17247414249804214542ca80271c7642d406e82491ede3d5c92b8ec2849315dc38984350d0a15c437e4125812e07cc0478021005e14542ca80271c6638c42bb8713089902a60e4856d06124b9c0548124812f498404b423f8b82248a057c4e908ca02ba10ad4a923721acc24792d2815f16345d3856d06121bac8988432812f07cc04780af05d649d404b821517b600bc28a8595004e379c65e870f09c1025e93a80af03e6023c2ca80270492025c74582651c71025e2ca8027011e0b4c0f9834b047e0bec7ea9317012e042a169c2b505da0b4c73b835117250bee28a83fd1cc10b4e63382ed1ced092617581f3011e0d2c01785150b2a009c2bb8713173210d49db86850b9239d46f282ed1cbe093c47b8e22815f49d40f9808f005e14542ca8027042a092474580af1c71099628a802f015d09260478249090600bc28a8595004e1a1434f84e1197a10e4730424983e6023c11fc5150b2a009c1fe8de6842b49d40f9808f0aee1c4c5cc84350d0a08542418de4842b023c28a8713005e15dc22641eb8b1a03740f541f3811e008428a8595004e08540f98249047e3a1465e95330a41092601085150b2a009c1328249258a3a0a132c021005e145423482d283e7099410a808f004214542ca802703e60b4e9628f6e82f74b445cb817a83e70294010802f0a2a1364a22846911760bc4177880b23be06441d583412baa524c0f981a71da1085610a82658a2a493211fc34b005e14542ca80270aee1c4ca228b9908d210d445d82eb0d0a512c3dd87c105a63f942b9951e842b023c28a8595004e49d410a823f2b7a092601785150af20924a098b9311720d34b19424986a20d6c81a91c8847f1454846880d100250242e0826525e508f6aec873b14f108560178515288a2e6423488bb05e20bbc40591df042a08f49b88c7904c508f61ba8e5e842b14549628e74841b083436b88770e061c043c18675116108363b5876d0e0905ee17891df10123e444088857056a4b4427b8009000e09ac20e817a841700140fad63f01c9058e103908481770c146c3400581ca4ac404780bb02c60014010838f1b990016042808f000a02ec0b183e10bda19ac0c5c0390b9211e20b1c0e5011e02142b0818b09b200840b18dcc83170014072808f010a15842d5866b05fa008422d83e31ac9054e197952d0036052a080c50d2502359205dc0e5017600142b882fb197200540e98cfa81770014072808f010a165405d912b03aa04040828d8282030bf42c8832f070e54b48438f8700360364106820b08321ccc262859e817744ac05d83c101fe35a46ab96091ab502ee17e8591065e0e1ca96801b01b24be401081011f7a3592002c0bb01ca15840a9800509a2104c604801f03ea50ec0df861529924b24195936d07ba130c11f4153817603948c480bb01ca023c04285611ac20cd40108dbb031603fa002c0bb01ca462405d80e50ada49ac04780bb24c21e140a98085000a35746b892a11b49054e5ee819d1ab10016042808f01ca02ec93087850422054c047808509b216542878fe71aee00146c340bb81ca02ec19b80850b2a023c0728249042a143c26c8547047a57247f343378ac2039412482fd03ae13249ad935d2bb60dfc3d08240842b085483e840a842b0cdc10a8d58866f41f407f4249810a023c0728249097e00842a38337047b008411e95c91b99152e01095c91b9d151e04795c91b7508f6aa693b3101622ec4078fbf0a1a0084ae492e1223e3e346d287950f5e0bcc1ce82fd047a0ebc2cb8b5c897f03a4205c02101fe0cdeae48d6484930084072808f0ac209246c38bc3066d0926042808f01ca0924286802101d208442058d651aee36ec97080051b49102e2b08085011e0394124850d0b12170a1fdd3b3101e3efc64b94b90c79054e0108152849303a412483c181fe3562124c0e901fe08566b492571ac1054e07f8d6481cb023c10a815301ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5424a7f8c790b22006c24d87e305d20b8c3f086e11f0e0496310855c815f0c0c2b689390dd61eeca8e408fa4ea02bc93a808f0b1216540138001010a0d2c06fc303295246e4035848f05a5023e274808f0b2a49d401380df000202146ba8d631b92368c191950510123e4c25b40e5949a074451440cda9ae09aa054ccd90c91023e04780a9015d02ee24592ba815f0004042834b0b2a009c09f40a9815e023a04bd44508d222ec178880b014e025caeb819a812f06d47a7408f800202141a58595011e02f408384e901be02a42ca8027069602f404b40a98b2a009c93080a91c5638b438984ab0cd609246fe40a98b2a49842c480270af202f41a580a901760c0ca5491b900d6123c18f95172392141c7c9850d284102ee0548029009a0d2c0a3908d2bb22024406850d1f2620049478f1f056a09fc13640a9805201341a5871312863d44a8382f1101220347c9880114f208f41aa850d04fe01da047d573011e0004042834b24ea025e19b8fbc811f55cc93084e9012e162404791e30a3a1a74aae861f0a06579a047c5770002023a04bc589012e143428180a923c61a74aae861f2bcd02a60008085011e1c4c05d802924ea39f405486171c9502a600080bb2b9202a205dd2751bbd02a60008085011e1c4c2ca834b09f249d408380a8812f0004042834b0b2a025c08680e5019a02ec0b18e7d1bbe4dcc72540e58b12478c28e8621182d03362ca8001010a0d2c0868147019a03942ce88bb101642340b18dde81cb0d2c38989431c5a4dcc77a40cd8b2a0004042834b021a0754895823a81771a7c0944097800202141a58595012e49d42938486812f1c4c2da808fa4ea39fa033c01900964cc48494005a8a2077429840018b2a009c04780010bf60524010808f0002001404b80bb011e008400080671aee3734002834f0679025e0478021000200146e68595004e0ccc6b2803518f2007430b871303e9019e00280010042023c6e680670ae20c7471d801d11ea02ec0d5860f0c71019e00280010042023c6e68595004e0ccc6b2803500ce361c04b87130c2e48a400e4097811e008400080671b0e0014b3680e480cf023c00080211aca00146e693b50346203c7df830718f223d40b64005800200840478dcd0b2a009c19980051b760d2c38980cd1aee0c8c04b8067003a042ca758fd5117e24246d24067812e00140478021000203346bb832300ce1c4c6dd8dcd03764c5c6d282ed036e433c57b82db15f1025e002808f004200040668d7706461c4c1a58dbb1b9a16546b28107012e0bc40dc813d1f96143424d82ab0249033603380010042023c6dd8dcd019a42d400e88f50362062a066c067000a0004010808f1b7637345f584e91aca00d4a83809705e206e4408880d0a1a215c87e91cf10f217ac2f187d30f9a408436982ab05160a446d24067800a1c4c0008021011e36ec6e68beb17ce13a46c3860f034a03346bb832300ce15c4184868b102e21ac5e082750e4e11ec6d285e303c6079402982ed05661dbc5b641258fc61b4c36e8a6a819b0084000808f1b9a361c00287130b2a009c19980670892007447a94eb297e22ea033c0210002023c6dd8dcd1b0e069400287130b2a009c1998d65006a541c2f38809101a203c7c890fd1f7e12e2000c00102e60c14033808f0b2a009c0008173019a363409281610396146408541cb80ce1654013808f02e62ff40e5412580ce023c2ca8027000205cc0668d7d1baa0d3c0928d9c82e7165401380050696033409f8000819b0004057c4e903e5019e0338f3300ce00040b98595000a0d2c057810b06124c3c066825e815f16345d38067015e00020b9c1eb0002019c0e48005069615c42748595004e0c24973801505ce199c247834925a60f640b9918f0c9d07ae0f5800084171e5490f406784160d2c000859500ce49d410e41f3974e1732092d253116d019e105806724ea049209fc1011f7904962f480010b1216ec00085950696042c2b885890e8a009c109406784160d2c0008595004e51d4033850d29c20406184806a80cf57242f4800128ea15c42c487450416023c2ca8027201635ec2a4804b29c2142c184868124cd00060a48595004e023c0008d6b00ce3674105834b021a37549ee81af0cd6203c4268fbf0202438c1128dc10f6e13d42f48aa5153e04fc2f088c711fa3e345f6874f0c1a1e72080c20b069616540338027011e00046b58d9d1baa4f744048f911f2604340ed90851afa15e43f788cf1b190006930820b0e2615dc033808f024a35a46ad94eb11723e4c080800108f649d46ab4101811e019c0928d5b04161c4c2bb8d6929d622e47c984f503e6143408094e10982355a0f9c20b0e2615dc8fd8685065207ca092c20b00ce0d2c2ca81f305f61434013928102490cde183806a85f700d43898577011e511423488bb05de1114405861727660dd46d441f384161c4c2bb834b0b2a019c086808f004e07cc6b48d5b1ac253ac0d8866b117e22e4460886d1f26213c87181db210a355c1918c3308f644946ac804b0b12357462391b908260b4ea8b90ec83e7082c389834b0b2a019c086808f09d207cc286921b0d6a17a427a8aab15424d7c302954914fa3ec44909039118a17742f085ad0e3e0efc3e38aaf03ee1f4c85d87e283e700d4389857708d2025c22286171b7d019e0f98595004e) (q (ReplayFast.packedGroup 6 0x13340a4859911ea2f1c45f890510da22ec44c88d3184a1c4c2bb81ab0b9251ec8f78bed0c7e37c42a686090c161d3c103814b063e0834892922f1c410216042800102fe4a74269419b8ec209420c5c59500024a740798027159638120bfc4b1027b0004936813c80bf52a48dc805f049e05b6227817f050104fe34295a8827b02f42ca800101f60844010813f027a077c0b680a50212082c313866b035e062cb0f850d0336101c05280210b2a009c79282ef0829066e2ca8027033600020bdc0210b2a009c0bd416d83be04f40108595004e0004203816d1c65062e2ca8027027a062a0bdc14302f60002105c13d004213a42ca80270002101c4168f6e823715c4000803d0a520184274830925ce120c25982750d361a442f293090a121b0c65b81d30826046c1728495255104f609f871303be052407d8021042215e405e8595004e000410580a50212101c7a0813d0cd606bc9ee8a4310123e4c7c887ef1d52059c0ec420b827e1c4c0eac1df004200042038e1702db15c42ca8027000212cc05a413f829204fc0ef80fb004215e42ca8027000205b4052840708b219ac7b7416d829204fc0ef80fb004216540138001080e38cc7b7803d209e05b4761413f8002101c09f814903be03ec0108579028607541098f1929123c8a0eac0210af2050c79b94890b35058e8f785c90d0a082c31f413f8002101c09f8bdb0002101c09f81df0b2a051e01380b4827f058c0a481df01f600842bc80bd0b2a009c2cc94eb028e22fc0b3886d027d05b60c680b482c7058c000823d080e05b41918001007a052407d80210af23c8c335904f29d63a7c45f88b9118206344368f93109e3c4423d84a10362012c1b382290556054404c850d0a8505b60ef825e82c705240ef80fb000208ec0b182490646101c000803d004215e40a18f6129d6075445f818d10da44940b6425f8042154c000423d847a0002124c02102863cec70a8f37209e15c46228ea6847703ec01081431c123c6478e8571209e311474e4213857a54141778811101221b47c9821283eb000416a806103ea08ea0efc001080e000429f82d50b2a009c0ef423d880e147a11dc00105aa14ac03084e90b12141428385f30bde1ad47ec86d308be0cc20fac25303e908e60d9821a816300048a78571007a0184295834509d2542c3da92931246173c3f192b5091a09d413d80b1068508962b892e7188a074a10ec1dd264d086e1ce8035000604c426d800b1f15069607981a484270c8c393821b06c907e600080db093d05ce2b7817283eb1aec19582a883e7101c0a1839883d7172419041d58286413c0108eb68397050c29b40fb81f600040d2c4070039058e000840702c5066e2038f42831700040a1802102f7101c7b14173838643aa0b6c14300423d2a0b1c143093103ee000859501e603ec000859522e203ca0a3d04f004237c20a1c5c5000104fe70b8e210646449209ec0010e260daa094c29d24ba1eac1d0408f8cba48ba045c295081e10b412990ff08d50216203800080ff00ac884807e80030084045808f0002370c948808b011e00046e1808515da369204bc23924664b52042c08b011e00046e18d65006616540138dcf010a0bbc234850d0ad21a7427585c12a0a204440690fd10ae12cc15c8dba8117025c26b808a812f022c2ca80270002008404780972ac23d8a04bc08b2ac20004042808b0042023c71380970ab63c6204bc71300420ad4ac487851cf1022e0008021011e1654013809701164a447b14097812e5294045409780020214045808f09d24a4404b40d781ba42da04bc71300423d8478c82b5012e164473c84ab29e623d41768c791e95025e0108d1f053d022e04b8aed012e16540138001010a008404780d71ede38cc2ca802700423c94a8288091f26204444482ef09d204f404587950f6e3d5c0dc8129071a29e41ab8457088504a62ca8027004216448f186090c4204a4761413daa0a203487e881110ae0bbc15a802d0b2a009c0108d3f17060c7c989853306ee170413c8f568253068c34e9505101e3efc0168595004e008404581430f2a1edc286826502f63d5a06bc0970ad20004042808f01ae04a49478f9311721c4c2bb80211c62382ca7582b5003a53cc63c834682534a3c40b880b00420d2c84684b30585035e04b869d0002021438985770ad2008404784e901ae315c6f08e5b00520ad45c1950505de0c7c408880d163e215c87e850d09d60ddc2e082791ce1035e04b8001010a1c4c1a585950b22478c31080d7021a124206bc0970d3a15a40008085011e14cc277801500224c4c2eb859123c6188401083410c121d1427481fd03f25424a1d913506760cfc0b580d71c160ad40948307083e0b9c2138f988253382c1a08e2103ae0ebc1ce8f9919162baa06bc69d0ad200848ef80d7101e180c79140d78e2615dc5c182ef063e035c58f409780020214010808f1c4e3d8404b802102523c642ca80271ec615dc38980290c2e00741a58e79009a0c0c127854911ee143434f828318f251f413e8bbc812f023c000808509d200847138f6102523c642ca802700423d8c2bb8f610e2600a430b801d1a3e0c0ca5491b9210e123c04b850d26da1a7c30286c90da617ac1668cf8812f00a404b41298b2a009c0108f630aee1c4c0148617003a0ad45c195052b120c7c4088e7910da) (ReplayFast.packedGroup 6 0x55346dd84fd1b99125628a80bd05e20bbc6d08da502ce12522a5d1910a39125663b83e5962a45d20afc15f07ca464468b84e887cb057c28a80bd064212546db415f8a2a0d2cb3380f3064101460038051026604dc1f2815e8a934a74190820104a1151e1cf8201076d039608680e4810f0c7404345438a760d0a146c30903a60a3437a452d821a14b229dc1f506820ad4027826c8a6f1a9487a447188e231d2298c36104d60c7cadd452f81e62a14679452d813a07642508a3b225e28a2295c5f104a114860ed923e8a3f4f74131451d9a2e03ca28bcfdd0aaa441c68b891d2236321448d45158b0a009a287c2032a95142e8838fdd0aca040a284cf93100e141212cd25704b212f404e45059ee63e6c98f8fd327fd13e602a857d055204440c981dd2692419c40b824710724c1c17344f78222064ca2142e183520b8214dc2ef053609b2275c16718ed07c605e81f089d303cc0fc44e3888a0b4a269d0fd265905b6a5491b9049e05b405d44d19996545a262d26104510ce6531833914bd130e40b847a833306640d7837a887345d421c87268983160c09241f1808e1aac0f844bf8646111464944b9862614b225bc09d084650da258d493013912ae0798342891f00fc05dc303295246e412788f7091e02ea24fc309261e499a24cc69f233d114e2b18583060611b43548bd508a5125607f850d28f111c60cf8470846b0c1c11a44898b261fc2148c1b705210f2e1e5848889230bf465c427985e609e223fca8508fd11ae542846a822f2a1408b42ff8f020bfa039c30300e5122e12992fa8233187408c41fb8b4e009a04fc09f03f50a4601c829089130f0c93d4279806209e2243d5f30ab1114e22981e6888f1724223447f8ac6160cb32874517aa4082235c2fd05c64bec8fc4185870a061404e445b85e641e4408880d10ae43f40488ced087b10f422d4469821e04446048274843706cc07f90792616086a22fd079013902ae0558aee88b700cc29d445989420bb41b0445782ae113219cd0ff09120ce2226c02d009a0ad4976443983ba09d221ac5c109c510cea548413002d0006000847e823f000408f438580020e12215c0012489109e0008b3288470004af2441f8002353220cc00117dd10560008bf08817000463f43fd8002351a04ec00101390f8e0008c2c87c3000461543dd800238da1ebc001185d0f060008d44875700046a043a1800234c21cfc0011dfd0e660008d4a871f0004652438d800232a21c3c0011acd0dfe0008e0086f700046f943778002353a1bac00119550dae0008c5e86cf000438c4365800219c21adc0010a2d0d560008f3886a300047a3434f80023d121a6c00119ed0d1e0008e34868b00046a14343800237121a0c0011ebd0cfe0008f64867b00047784337800239ea199c0011a450cc60008f66864300046e942fb80023dc2169c0011dbd0b2e0008efc8587000475c42bd800238fa15cc0011d8d0ace0008ea085530004762427b8002362213ac0011d7d09960008eaa84bf00047b642518002372a124c0011e4108f60008e2e847700047b5422980023cfa109c0011a6508360008dd0841700046cc41f9800236ca0fac0011e3507ce0008f0883bf00046d341d580023b4a0e5c0011e4d062e0008e0c82ff0004794417b800233420b1c0011c51052e0008e1882930004618414380023a2209ec0011c9d03ee0008e5c8163000474340938002316a046c0011d0102260008d78810b00046f14061800239a2010c403063e13ea00ec00101e63b7a000c06101f6022404693dd101e3efc33581af003a1654013808500420e7c000853f00b613a42e48f8d28f618fc34285750f2a052c0b287dd084502360a4801d0b2a009c000808500b600847de8f6e811300740bd408580c2052400e813d0b2a009c0a180011cfe3a2c07d9043080e0e32030c001080e02140ea80210002018494e853f042200742ca80271c6600f42b8927101b6544c8b6937f0126155c22b8f57094229d2030c149003a04f42ca80271bce0084030838c810b007409e8595004e00040c58de706f6453c079401d8002101c00e817f006a02c42bb871302c6185c01080010a7e0524042805b0b2a009c9368f2305de5414760881110da072c535908722aa02240469063159d072e00e817f006a02c42bb871302c6185c0a4802100021654042929d01e6009c183812f08563d520d2c1b9059505fe0008163080e00740588713029215dc3fc81ca8163000420380b082374aac89a8b84816300740b1811b00420004042929d02923d049ee880f1f7e19ac2ca80f3014a51ec1f180b11d51058e0008595010a4a740d2411b8002021494e81f281630c1c1ca4085810a000400e8577027a03ec01080b1006a046c3898617080e3a0a08dc021027a00040ef84071ccd02c600e80fb00420214000926d0aee04f40a18c531cfa396473c81af0cd600cc63d871303ea3992042c021010a0074274805c810b04f40a192611cf10076042801d01620186000853f00c20d142ca914f01e6046a058c001003a02142ca914f01e602c200ec001010a05240bf8acb004204f474185770b2a00048a780f3003a1c4ca7588bb1132234c47a8143027a008473c85710356058a0bfc001010a453c01e813d03f24812042c001080e000409e80850b2a0d2c079801d0042378402d81431c4e))) (q (ReplayFast.packedGroup 6 0x200403b82ab10123e4c7c8854521fa069c05e80ff099a0d2c02880a500de041428a80a1055e4664094812705d604ac2bf82b921ce3e3417d412b9f3e4722094c4db025a000a093c00b101a226c4088857024e04e2047c249119e0aca041caed011e020c2e280550a55023e047857f01060144018812903aa077c0bd81a702be40c415981cb26de4c9c40481db1f263eac18f84868253020c02881290b8a082a094c08f0afe020c0af81292062174cb31827a8253023c0958533025104ae047857f02be020c02880a502b604aa0afc1a7006208720adc307011e15fc04194af063e3eac40b880b27761714106412b860e2d940e8827b0816025414e87ab081e05e2094c1a70afe15a40288031014a02740ec84b705e60e7422d8811101222247c98f910a8a11ec0608fab03b6085c18f843b080613ec0c38264811f020c28a8051073e0e641bb8321012a02cc29a804120621a140bf906905f617042ef85810572027492e9351011e04a2041c51500a200c402692990256056c0d38157010605fc1a882b50535020e028929902b6055c095804d0ad2145405e815f03e655841a785df04b6099428681670105057e028929902b6055c095804d08f6113440b880b277655840e5415b8a2a0e7c169857f097d04ae94c851503e1048e0ab856904b614348cb817f08b60356b0b809c81a30be424582d5257233948aa408388b60272028d6670106048c04e96172cce048c04e808301aa0144026812b01a211ec40b880b27762bb41ec412b80a2035412b96670246027404185330a2a013405e931309d604ac23d82ef252d04ae1a6808a8247048c06a8051009a11ec7ca84928247020cb33812320f22044406885721fa14cc989869d0b821b4c155827882474a64068caed03e5020e06a857f2cce014406881b5277648fc408880903b622247c98f91251e472418f812306aa49a496482fd09f607d412384031a6a0b0c041809d05e60e74a5d8f8a824703440288f8d0d0a4eec406889b24aa144428680d50afe20247c991c9063e4a3c0da923f03b6599c28a812304520bf427d92c924de122c4f794b104aa398c35f954b08b9048e068805101aa15fc0da923f03b63e3434285c9234a155430491db027d034606a966700a20344091850d03ca04ac0ad83fd2b923ef42f48c77003601a49d988091f261814947816b08d60d3a0adc0d50afe0144ae491a718ee1482095c4cd01aa15fcb338051009a00c4050823b08d2555404e93f910123e4c3f2928f2392091c965822882470344b338123277e0ccc19f8a5d0681048e06a857f2cce014405e80ff02be0c8c262834e81a303542bf966700a2048c406881923920344b33833f24d2555422f81f481a34fe49d980d10139048e26780d500a2013401880a11002226c0f294590a225674a4c815b024604ac0f187e883cb599c19f93bf1059078e1f2931d0a821d5433b40d5acce1454028804d00620284006841f07320e6c404880d1f263e44451880121fa226c2168c7705720444a9381e303ca09cc19884cd04fe0bec06a825f0afa3e6ca2c85112b3a1694149815b0ff64c7213fd2550b921434288813304fe097a139c0512cce145421682b9073620247c9880d009a00c4050956107a20bec26782731f3510b6b3385150736203487e881110ae014405e842f085a0cc2217c37726262bb494c85330b82022c0bf8351013a0ad413c442dacce145401880510736203444d842d05f6495428895c904bd10b61bb83990ada55940df92b522de4e0419887a90b82405c26f91310a22097a139c31f1f2209ca1ecc46103950f4612f83990b690eb628a83308737599c01393bb05f6555404e93f920f20cc4353817e86b753c417442f58e561cdc20b839a84e7044469a84032b761fa20f3d0170f621d0a0afc0312392413440b880b1132582c9d94051acce014209fc1b511b1022e5b283070ba2057c045927d0d420b7412a84d081170c1c2eb87ab052a022c129886907590146057813f00a20d0c0d9c30724b1057e183856905c610b417a413f815e01441a18aed013a06cc02880af068615a401383210062077c1ce82f3027e13a483c88111012203442b8f9321fa45d423d82510012001c28d827319da04da09fc0af00a24a641a140afa32203ca028c0af017a03fc057854b2b6a01449be820c80a306d42e480af0a1a057c2bf821100624ecc404880d1f2643f409f84f506b622b441a80510b723eaa09fc1b5276620247c98f8d0d0a02bcada854b0a2a09447cd831f2592095412986bf0d9102be057966709d102be05783d10a2a02f48dc830309e201ac217813f18ee06cc258413f87a246e428a80bd015e13c4181806b085e093c47b815f0646152c2bf93b310123e4c7d58007027e4984106413fa766203487e80310b923e3409f8136815f0f440af854b015e0de4128830307b237347c6868503cd0f667ba8250815f0bc417583d10a96057c28a80bd049e46e423688f70ae60d241ec83c7092a36ec1f281912a9a4acc0574495a952100c2a5815f292631dc1f293b31b0e20247c88d352aaa37321e8c15f0646152c2bf8031014a0f440ef84192a0a20244068f9321fa3eac0038c7900ba02741c284fd04190f462a584d9014a01240af83230afe00c405e95f107a212541bc94291b4a20244068f9321fa3eac0038c7900ba) (q (ReplayFast.packedGroup 6 0x5c1a58109003e15fc00282ef00a6019c0d380ad101220347c990fd22ea1c9c010834104a204e429f80ab0139019e19e8379076d014e00b800505de019c00f8051014a02f41a58109011e020c28a803100a6082c19e80c10a522044404880d10ae3e4c87e847b004200240038167084602742ab8aad073a2dec53b4053811e020c0958017003e00141778031034e02b44048f93004215fc1a58515017a059c029400580ce007c2bf80170696020c28a8051017a07d40ea8005034e0acc1f2816700a60922033c051002e020c03388171016027c060c2630679027e9818067849e005c00f808f08f645d4025802100ce0ee41288213007e10cc0124067803e005c39381db08f6012c047808300cd008600f80170e4e076c23d804b22ea023c04180510042019e20391a7018a0d0a010c439076d007e00b834b0a2a014405e839f20aa20247c8801f05e20bbc04e817f02ce52a401082b8803f1454028839f01060cc482a88091f2613340d3808f0642029405e80170696042400f82fb0bbe0ae4203825f0afa015410f8f73063e076c033817f013e043c849813903b1019e5fc95a503b2019a00fc51500a20e7c041833120aa203487e808f06420ddc1cc80a5017a005c1a581090a7e007c0ed81dd0572186c83f809d015605fc01f95a5059e184c00c90b28157095c1ce855714ee29ec10c8238803f1454028839f20aa20247c9808f01560c8200bc08f0a2a014400b839f064241544048f93003e02ae7b9840704bd007e28a801706a202f40418331011e0c8429f82d501560274028839f20aa007c17d88111112069c0ed81dd0572186ca33817f05e60e74078821a8157145400b808f0642020c1988351003e146417d401f9f1a4b143428ad6802f1584028801705a6007c0288055076e023c203820a803f007c17c808f00a2082c29f82d501060cf41ba857f006202ac06081b5295e0b2c196832b07d24eb2060d3b3264e20240ed8f932442083a055c08f00a2082c16a8083067a15fc63b93b310123e4c7d5831f2c05007e0558051011e082c20383b700aa027421183750afe00c405282d50a7e4b840ea95c110123e4c9938f9b05fa076c18f801f05c6122c06040ab80a203b408880a5039e023c1058407076e015404e842301060cf426680d103aa0bcc1ce809f05960bf430a80aa81a30144047820b080e0edc2118083056e0cf200bc57f025a005c0688053a0aa20247c9808f00a2029420385890efe0764062820d00ce014a068c017025a023c203858903f21dfc18980c5041a006ca488053811e177c02940c5880e53847a6820c80a7101c13d4021880613da00bc12d20aa20247c9856100620084029801704524ca40938f9a802f41544048f930afe023c00b813901a20922029c0210ac2023c28a80bd00a641544048f930afe023c0288031014a0bf4245801703be05ec12493291f363dcc159831f03b60b5400f92c90183104c00d8015196d005e8dc94a9049e0c7c19684031f563e6ca87804b04a2084c13a803f002e0092029c1f9091e07ca010c12d20aa203487e88091f26069c2bf808f00a200c405280bd04ae008408481f904524ca47cd8f7304ca0c7c0ed853f027218842ab809d05620d6c1ce840314ee114410b8238804304b412b9055102222240d3856100a2029405e8021013a0bcc1ce814f0436014c17e815a80a702f409690550ac2008404e821b02b20e74179857f10123e4ca6c881110ae016404780311ee6030406283a10012014c1938ff9267209aa0adc1db042e440400fc2e7003e28ba0a7c1a700a2029405e81cf05fa2bbc1d394dd20760fd40a74021a0aa20247c88f930afe056c068827503ba13dc01080c481a34e6482a88091f26023c28a8031017a4ca47cd80ff04f6102c18f850d241a03420add05510123e4c2bf813981c60c7c11380c4825b15fc041803106aa04e40fa812d06824ca4161815b277612dc873833e82b70bf4041803126520b0c02a81a700a20294408880910ae22247c98f9b01820c7c0ed92c909f6038c310801f048e100c04e818905e60e740ec8aad088215b494f4139811e020c1a18139080e0d0209cd2692bed04b6041808f0257101c1a14127824e0992078c151042e03c421d4127863e2fe40f9408f811e1454028812710123e4c0958157073e4a3c169412b8106023c09388091f2604a440688011f220134037851500a200c403c812b05a60d4409a85450afe09942d891d4825701340188127101a200403c8083011e20247c9812928b2143403b82ab00de145402880a508f60ad41cf839904be05fc0d3869f105a53842968319222904a61d6928f06a9049e0478051211a4154271408f811e020c1d6812703ea014419e81570afe029405e806f020a00c417e8129277612dc799833e82530134404880d1f2620048e4916100ed049e02880a5017a01bc322408f80a2029405e806f020a1454047839f0afe0e240ea82fd024e3ccc16581b50b9248fc1fd81db0c12183c91780ec824f03fc04e821b05e60e7403a94c6811f02f407f851100a202940378105009a14540ab9055101220347c98f9121fa1514093809d0472023a093c04d20aa20247c98f910a8a02f407f851100a2029403781050a2a049c047c1290afe47248ea831f03b646e40474129871205fa093c41b02ae01340189055101a) (ReplayFast.packedGroup 6 0x3400580f10c4e02f40e983090ae2416441480b9002a01b204fc00d013e02d4105409f8016017c0788515013e031a05ac0f10169031e078809d03be0e740058571188a09440d886210f1e031c9488342818f00dc18485c913de11e434291ef14b2225c10c80c681e32f6c00540c5855604ba02fc00b0a2a02f402f80bf86363f5498b8043218252a40b6844f06de4292036c4910215017e005800d0a2a189c05e931703a60c6c7ea8043218252a4127805502da0894195836f03024aec01283c900d900ee28a800d073e00ec190800b0ae24a4419891cd0b92097c9a18c45057100ee0058515001a189c05e805500764a441d64055861220a401e914f00bd00ee28a840704be01542be84cf001600f4184817f007602d40c69219057102d628a800b013f453c05a408f8586172429f8a73059e1a7c1cb91152642000a00bc1d5239a0922005c005002e002c2e28162802f001400581632ab6001428a83dd017a00341c3837f011e08f402681570056041400581630356189c00b81db1ee6205c40c881b01022004426800300ee088c1cb82ab0936027c05f818b089a34040a540bf808e14da04fc00306fe02740ec81850862128451a818b05ee052a00bc0050a2a0f74006838706fe15fc0268afb06f6055c015800b02c606ac3138017026620847c9929900f5023e002800b02c6146c90d85e90b1214541ee857f001a0dfc1c3804d15f60dec310814907c61ad40a0865e8017145400283dd0afe00341bf85c9011e1ffc40b800b070e01349ba851126864754062823c80170034047881700f60014005818b0072172420380bf104e227404f40bf8a7e0014163803f007217241bf81ab0a2a208c34a92650576043c88c80be813f58c4272408f800a002c0c580390b9200341bf81ab11a6020441c8899088e137c272837b0a1a1a140478387059e1b4a047c50d02920f8c2888157047a000c46794e1072e0824101835c801700e42e4800d000a0dfc0d5809f102e206404088991002137c272850d01e200142e48039013e205c44c84e50d0a137c2868081001a0dfc4698839088e0dec42881ab0c4e028411e80550a220e1c0478151020204dc0058121240e09aa090c515000a02f4b35814b02120bb404d95eb0a4a0272080c039099a048413087e6811f145405e818502ce0c1c04740f1880e53841c3804b02ae09b41338002813f172428a800507ba15fc006837f013e08f4203838726864754062c5b106f5027e006807b000a14541ee80550afe00141bf862715f63dcc7cd837b03b60c7c107827080f7145400283dd02964a3c8ba807a80f31444017804d0afe1ffc40b88a500f253647cd81e127a605741928e7280f70e1c203823c801b14540029667001a0f7403d809f06f6572411e8055018a14740a58387094611ea062c00d2cce001403d809f06f6572411e803907c20f5c1089191070e144492a80c1912e1424450409f800a599c006809f018246441c340c1813e183c28a80052cce00341ee857f00f61334026802f01820bf4088819f24aa485c5a28896818300140a4850d0a2208f42f48fbd003601a483a846a813f14540029667001a01ec28e8387013e1444060823c813f00140a5809f07b903062f4800d000a599c28a83dd00f6052c28e8387251e205c44c8081005e1724088819f24aa02ae099850d15190036b33807b099a0034055857f018214740fc804d005e30ec06240c18182252407a800d0ac2599ca518949081603d40e384bd0622090412281ff09164db2060c4c900f6172401c819f0222183c07a80c104860544099882721fa227446a91ef0c7a1a143ca8f12818301ecb3385c90072030404e819f0222183c055857f099a084405081db107e490c91a883b107a3e4487e854f11a204dc36a863d0ea60e741b288df11161a32060c19f022203d40e384bd048209140ed8151106d02ae03d800d0ac2599c28a835101ea02ac12f80c11292096415c40c18a1a144416083208157599c28a800d06a203d47de80110ecd003628a800d1f7a0d2c05e8100801b0d2c28e966700f61454006832104a2015426180ab187609ea055c8390102234c01c85c90c1e04440cf947b095a34d2006c02f009a0844055800d083e097c2be851124aa225c4508f931f22201c7d58505247a0c7c69a817f060242fa055d28f102e226492a85110ae20c2406082750c1e067c345409f96224a3a03dc09f2226027c0558515000a01ec94883dc80f74a4429780bd00f64a64083407b8ad214cc34e84ef00260014576818b2626175c1f185b5047a14bc28a807b2b2202741d7839d25320346002818b017a052c19182b514ae0db4537407b800a2bb40c593130a66052428a8627017a0dec215860f02224a640a5844d00f605440ed808b2265031644982648157027c297800525220e1a04fc0ab013e00142b881628157158c04fd667000a058c04f8355095604a4015881710720c2406082c3022202ac69a40c18376416c2e540ab880602aca5481f4815701341d6800502c602842af850d06120b9c123801b0fce53842678340813f00140b180f5074a06ec9ea85ca811f122c16a9154810746e41278573004a0a8c1a4406785e606845db40538496079a028c031036a4a92010c5630931007e80b8d28802f043c84986210e950016b3380510062029405e8083011e)))) (q (q (ReplayFast.packedGroup 6 0x3cc09e8083013a02cc04281ad00c20bc405d86272b0e001418180fb000a030407980b301060274030808505e204f4a88880d21fa204442b85c5034a0cda059c0c1028e020e0028083016602c42b687c1230d02ce00283290d0a02cc19b8027018203cc062813c8107001418380b3066e009c06080f3027a0dac049808328de0014183802706d6024c34280c720421eac14a840f04a60b941a490ff078a4e82063c005004e173c05880c582ce07ac15e4083832e00fc62a80830b6e52f2059c005004e03041b580410ad214d405980c6818300141b58093229e021406080410ad2025429a80b30d0a13b407d85c10b02027414e85690971030616a9369000a453c042833701820dac04981a7018a327c81485c1124602c2062c005018a03ec19b914f010a0bcc04e85191f1a02c2077c1ad2b8103160028337000a0b1c8a780850d3e444407f40c1800a464409e40bf80020bea050d29d0c4e006481b8211233a0bf40ab81ab017e0284b36809d03b2030411e8249073a0bccb2340c1ad22028681b80bf2a5a006c0508fbd047a08b413a40bf804e4a7431380190422013c10091cd0662048c1ee40a1aa5a006c19781db176900660028089083200642c880a10686105410680bf04f6188485a88790a1e0e1c7c692c50d0a14342ae811903fa16443e991571f8a190c26387e2817f001400c80890b2205c405f857101ba38ec3a2849e817f02841a1820d070e02f6088860f033e00e42e493bb0ace04fc404880d101e3e4487e8fbf0852479200cc0050112164410680a10686082c00c827b017a07ac342878f1e261edc14640bd8222082c0d580390b920e1c9dd8567045a203410c88248033001404480bd0b22081c31080bf0032063c849878f2c8902fe00280890c421644b13878f021902f6013952d250a1522050c005083202240509143017a4a441c38031041a06d40fc859115da478c0ef86090c420bbc289827b10122034407811116d63e4487e8fbf2626170431e842926cd02f619a854881430014641808880f700ac0804079800a172419b401f8356064c15440018002007c03c80051cd62aec1a74079800a007c94e967d0161007e002820d000236d4b0a8d7a8003007c2e2807906962aec1a283fd01e60cfc29f82cb000215442aa8571068e01eca1a81a70d0a1b6c36f8c97091a421ca95407b95760ff41a2805785ae0b140b2811a80032b2c55d86ef0a7e015c0e583472a0a20444448abb068e0d2c07982cb034e14fc1fe834524da12cc0e582b1013a128400084430f2a1f8c24686e30dd20dcc85d812f0336181a03cc005235202c202ac3070811013616683a2803f001410685632cb635ea005c76316710016b33801f0016001402683470ada015403d8817113201e43e08939230e1a142e085d3006e13940b14079801600141a3851507ba01540a5807900f6498440e886d017a0dfc19180bb013a0bb425080d108b20ce4062838680f30014005834708c602f402a80bb0a2a0f7412b851d2aaa0e1c04e83af01810156002800b25620d1a026c01f0016135c026823b07fa0d142e6404d809a2064400800b09ae015416580bf229e0834948838b067d013600584d700aa0b2c05f914f041a00b402683150a2a0bec2bf83fd07560f041a280a125ca47548e482a903b60c7c310878f060a0bd496481570b120274123823b099e003c089929113de0cfc342902100f214446948899086902fe00584d70a2a0bec1a780bf041a03bc8ba812881df135c005834f017e083401e8055059615c440b888506124b9c0c880ef013a063401b84f9025103be12b82ed09421ba43ca8001088502fe28a800b09ae0bec02a8457059501560e283090a2a002c26b82fb04ae02f41a7851d0646083415a80bf038e027402a800105da2d441b68b38817f145400582fb069e08342af850d017a4b9c8288015067e0b8c2888ccb04760d242f4930881530c249738015165215c43df8121231e2f4a02ad2d92c323c4a00fc105024e002c0028055068e0f8c0a4856d060602a405f801f0d3e1baa05fc3030d32081200fc3030f761ea469b801f0e8502a612783030ada05241f187c1052a047405440bb8212147408340558a2a02f402a80bf0139015626e8fd50086145405e841b00aa03d405d40558a2a3f5405e826f1faa03bc02a4129880e08ea093c021020902a680b8175202e52f405441218e6e499a08ec6991f4d0416b33800b079a20b40e5410182ae04ca068c2b508b1031e04584ec80d30f241ea8069046d002eb33800a81830e74068409f823a0a9a00bc24f002d01b698b857106121d8ca30405f856a0a4201dc2ed0995005e1648281050a0e5c3428a58801b16fc3a1400b801600342b8803b00be0c2404f806d0c4231143c7801701821a444f74017809a01bc184857f017a042c0a6930f0cce0c7c7d588191002031c0788017239a115c11440f180de0d540ab8542818f07541db82d31f5e0cf2060c00b0ae201b46228171001a120c3429291005603c41c7838d076e0cf40638511018103c600592910ae203c40368c452cde120c3ad86850a2a0c2424586bf013a2ca408081b104920d040ab8362820300ac3d181b100164a440268157239a0ccc0fa8743073a34a42e08003104e200c5d980770a1a5932063c1d5076e0cf401680b58a22138204fc09f00db) (q (ReplayFast.packedGroup 6 0x203c46a93710c7a1e5406592811e260212065cf130479031e2e4804c818314448db407f88ce0092026c03d03ea01340b18333077a046a026c0c705d60cf403f834302ae029401e81f5023603041a582f1021a0274a49869f127201345d5816f01c9031e19e81a700fe0d0c01480a501a2170408d8bb7101a43f403d9571021e0b0c063833f02721884b1740c780fe0d0c014833d034e2edc406880102ae03442e090fd00f6001c03b82ab00060e5cab882c3021e029401e81f506664efc08d93ad2952105c06380c10696043480b869505064cf4ad640c18182046a063c11b02fa031a060d19d06a901fe060803d807a04bc19e403d8196095c06885c1067a046c1aa811702c60c14161803d068600b415a819302ae0444996807f104e1434401928101e1045e08b833d019603442e0806f06aa0bbc0d38033015a203c7df880d21fa20247c8841b1e660cfc04784710585045e1aa833d05de032c052825702360d0c08682b5060e04b2065c11b01960d5494e8343013a03442e0833d022e058c1798358822f046c08b80cb813a0bb419e84a101a2170408d803703520e74004834300b604a40a8812b02c602b4408880d10ae222487e843b04f20a9c09b840305560b0c087853f0136026400a8139067e186c0c780cb05d104e608d862703b259c2095c11b0b82002433d8342825302740048343073a06a401b8003104e43f4407884b0236016c17684a1015a088c0b181db01b652da004c39d035200dc17682b502ae04a4001826b104e002440180768253055c42a8857104e2014ad8800704d9016602c8162822f40dc1aa40d180b2058c08d859106664efc14f4059823602f4052811706aa016419e810d01a206440ca88eb0585016608b8355017a0d0c0148129013a016417895d080b3046c3c28809114604e4161880d1002045c1aa80bd0686046c19f860f24ea016420194a903ea0ad40954139804e0cc408d91cf0bb61644310951503fa02f41a18333277e572434783410c0e013c28694568257045c1aa80bd06860d0429d915922d1016602c80bd068600a405388091f224792094c12918f20cf202cc333277e06440d181a1067e016404e4129822e0d54068819502520b0a08bc33302360eb4095833d04020d042c680a1022e0cfa097c11b01421e1419f412ba13a046a094c1af035a0cfc0bb809c81a3034417582ef05e207d423a809c81a3084405280bd069604341a1811b176e2044404880d10da228c4008027066204ac09481f5025a0c1c04e80d109420c7c1b4939b0dee1bec1a0853b009e45a40a885010a1a4a8a096c34b210e295416c83ff02ae28aa094d26902520d82095c0bd06860ad40fa81290d3e2edc4088889095e0e0c04e87951bda10fa094c69f0942253404e4005800a0daa093c00503d9048e00281e8824300140f7411d800a39aa08dc005066d044e00282bc821300147414107800a35ea082c0051ae104060028e8a81f700140a140f7800a04f2079c00501f503be0028e5e81c7001473e40b1800a02c2067c00518c5024e0028092811b00140464089800a0222042c005010901860028060817b009c01ac0bb006a02f402e929d01e6076402e80bd01764a7407980352cc6073a05ec0bd018b1e1402e408f811e017205ec0350176017494e80f303a2023e183840c80b31f0449c8c0108c900d602c805d0176171401a8163253a03cc1bf806f01070c1c0a483e328de52b411a8685017e07ac1bd4059817600d402e929d01e60dfc2e28163017a01bc04e81a90942193405f85c9161a49b40c5839d04622c0201ac0c504ae02f4041809d05e2023c01a8423015a203444d90fd1022215c02c806f0c9a02fc1ce82910b9247bc09b8b010d121a1c089961916362c643cb87690fee4f32063d1b9060608540678a34818b02f4041809d05e2023c01a805d253a03cc21180ad101e3efc40690fd10123e4405d806f24da07543c280bf0b92111c57a83950565023e2e2808f018349b40fa408f80ba4a740798083084602f404e82f10b8a0cf401880ad101e213440690fd1022222442b886d094201bc12b839d088610ec201808f017e1e6429882ab055a50d434292d9087a03dc58386310802438a047c083013a02f42e2805d253a03cc19e84a105e2108c01880ad102222248168442810702f42e2805d253a03cc041808f067a0ccc16182ff034e07d4177830701c657540658a34811f030403780bf036a020c05e805d060e023c07195d501963352047c05d253a03cc28f880d21fa17142e48af505de0acc01f808e8183020c3e081771802102c1ed4083817a02ec02e929d01e601bc0b880830182031405f856d0f8219446008609018e51444048f910f8247942018d0b060e05e449c40c780ba4a74079837507b503160628445060e28fa062c51f101220344078f9121fa3efc22340c180ba171419993bf060e421c1f392b923f902f602e929d017a01bc3c280bf018249b40f940c18b8a017494e83550b9202ec079878503b2052c00e809d035a0ac40778af51012203440783951f2243f47df844704c902f602e929d0176052c2e28355060e01bc3c2840d017e02f413240bb9596017201ec05d0666016c01e8779116502ce178818a8107020c63b837e810731dc0c9837a80bb001405980850126020c058903100ba0cda041c0050182) (ReplayFast.packedGroup 6 0x406203ed1070aca46a428b850b0f9e122203dc3c9078e540203bc1bd070901b6288804f113a22a490590f128ad002e2c885830b12163c02e80fb011a0224005804f007201b4030807101ee06bc9b88809101a228c40090fd006e046c288854128b24684a2b403780ba0224576931301e6170401b407181f6002c01c805d011201840148c790086027408d81b915da4c4c05380f30b82204440682b510ae43f413c406d8b22163c2c180fb0b120234005803900ba022439a9299023501ae1338076808b023408d804380ba022428880fb00164b1401c4015802a2f0402182110012106c01685710b221dfc146855c808700b42248009083600b481b8309002a0b4c07681d5033a01b4a5681d2802b05a40164009a52200242b8879b0059002600480151e66027200ac02d001203840b0905d093d0026752809d005a38ec18e8571060a51bc2c8855d270e1a14304861d00120d141fe9020801301340048014807715c401685870aba0384184930f05ce127c0c180b8805b0034b33802701f5005603580ec801b599c005c07100160c2402e810b0ae23f44001400b80e21bbc00580f300864c5c18d816c80170c24038806100ba022415a8257001a002c08981bb060a02740db803a801701c402e806101120ad4016800d0dde002c04e88b7038e0054022811b00f2067c088852505ce2ba42018c6b1a6a09a4a90400b80e201740308089056a00b412b800d0ae21bbc20d82ed073a4a44005807911ee0a9c12380cc80e315c418a807101ea08cc42d4071862a15c492c8002801b15c4058800d231213cc001400d816215c402e808901260014377806100e203cc15a807b21ce49040b9809d0b9e17543d482ed073a0c24006836d001501ee03d8005015101ee2b8805d0392511c001407180ba50b2001c00301ed00de01b82b502ae3ffc03d406b833e0c3a02bc73d28fd014e27f830300d6141a01cd667010900d60279278801f003c04e801700ba021c00b800f013a023c013800f013a00d479980be806b009c007809d0422189c01a8039009a074404140398b8a005a01ac199042200d40268017017a170464b8685001e0ca404e4035802e01742c88199080a00c4053880d101e43f47df8035081600e201ac017017a17049969367043208b200bc0190f0a0222007c00f002e077c2ad8018802f003c00b926d006900f65d38212806b017494e81f3017a170410880bb031606b417885d3009a54cc64f401780ba003c00b803f00b602f401a824f060601fa01ac37d00b9005e02e821102f60f3400b80db0b2200d401ccfa5012900d602e818b03960f340bd804d01a23e3200bc05d253a07cc25081cb03560f340bd841b0422005c0ec818b14760a8402e929d127642ec17583731762026c026801f8a1a1fb200bc05d083608449ab8034801f005c0448785001d005e062800f801e009c05f400f80320174108800f01b6005c2e2803c802f005c02e929d000e341440690fd1022215c0d24017883608440ec805d253a001c0d880bd029612841ce85c50012005c577952515e5005e0a483e300ba1b7c02b400f8032084400f800f002d007e02e8211184e007a01ac57122fd007e14b805c802f02f42e0805d00b6309ca5b839d006e0dec0ed809e801f006402e805b001e418405f400f817a1704682880d21fa017494e8007001e095c20d81d9002e01341c0850d0aae512200bc0bd0b82017402d8d1b02a20242007c1ad03620d1a003c41b05620bb40a540038012013402e80b10112055c0018007010a069cb3b93b3011a2044406885721fa149c16890e7013a0bcc1ce823900e2428a003c0090162001c0e19340800f013400480b10226000c003809d001e00e402e80890c96170454e9570801f1a1443081cc800f0444051805d0112055c01c84cd21aa209c44e8411011a144402784e1001e097403e400381e6017404481570072133400185c1002e0c5c0218007013a044c17080a30222461c2088795011a144402794590ffe020444288990fce50cc1238397006a0c2c01c843f05d6007a01ac397008600e42508061061a007e9018288802f021402e80892cee02342e0852705a224fc30d8005012657a4029400381e6017404481570072000c00381132ae2209c401841128b20232003c04300ba31c4334830d0215000e079805d0112055c01c8085034e59dc9d98c970a82023440686850a1a200487e807b0006001c1cb807705564cf4a704009809a189c00f803500ba01e400c803902ae002404293712cee09dc7c6880d011a0e5c34288011f7a012c03b82ab04ce4cf407940098c4e017400c815703560c1404e800901e6010c18080b7002e042a004c62700ba00640ab81ab073a002452c965300c100d600f85910249007e313804d003e00d406080cb00ba03ecab980c681970304313801f019600640639273236d032e2e480c10c4e007c013829701960f72063c5c90c1e189c00c8c91236e43f428888d516fe097a060c027057100d6313804d0182044c01a8019239a49d413a40358182013408986ef0c4e00d414b837b1f1a1a142c880c681a31a1402bc0572869032e01c860f276624dc9f5880d0432134a060c04d03d61a1431380c10032017437780350b22189c063c55d0c3a4f2c37140c18c1e189c00f804d0182031c0f58c91236e1a1441390fd0a1a))) (q (q (ReplayFast.packedGroup 6 0x5407085870012106c3c7803b0c4a002a00dcea5000d002e004841b0f1e0c2498786f4800f01740444005acce001c01a802d0072002c04e8005015e022401495d70226068c053880d1136006c04685e921fa046c03c9255022202aa00dc11b015e0224014807924150016003800b013a585c0248533000a1bbc576808b2625002e0059299000e024c00585b5011a009c03880348017001c0168039006a06e405780890236002c07995c105e62044406885721fa006c02f80608037001c0168039015e0224049800505fa122c39a80ff011a14342c485e91f7a01a483a801b08d5002e003811b004e106c0168039006a52a4005802500e63e1c02285890bd22eba005c007004e00d4021808d0016037a016c007005901269c480fa804b001c05780892b92009201ac035000e012402bc0931059012601a861525fe51b42c1932b220e08ac87b4035800e02c42c18034808f04ec0904035a61a04740238101000200b401c80cf0b0657c48818034808f001c01680390b064c3408e80cf03f603f408382872be200d622980e302124abc07740258e6a0232003c00700fa011c01282eb000e00d483b856108320f3415a841916520f8c93a9313077230dc02c4047a272170401282eb000e0f0c1e7803520ee15841a582d9106610641e682b50f0a2d9459489ed068a047c04e83e3084e41e4408880f10da3efc1b08b3d0c7900962368007804a08442c881fd20ee50ec01a804700ae17ac84e806d0bee17d402480630ef624ac4708365166a2b0459889291216520c06e811918f21e141b3809d0032001c03a8b251642584c8ab83c7098e112c3f0875d0dc219543c840638b2207f483b8085287600d402380570bd642742f4806d0bee17d4012804904222cdc1b288e50fe601dc8378f99165e455416c83f716561f843f1865500c602742188853164d018e20d8455094a11cc596404984220f7c024836511be24940318ac500ee0fbc1f5906f05b22d2a031c3f11f624eac3bb83f307da2b0c3a38ab9157a2afc1d48ac680932b041f98b36804b07f4a1d859100ae01b42fb85eb042200941ef83b3076a048442388e506ca012425a9156809301245cd83f315b901261f583ed15c5009603281fd2876164402b85e900da17dca4180dd0bd617d484e8047006a021483b821100921dec490892b125a210447087f306ca018c0128ad115ba11dc9ca84a9000e2b3416d913515b209f420e8ad4800f001c05940258bd617d42c8813b0242048c242847d08ee05c45b98b9f171a18dc06486550049012603281fd2876164402b806d0bee17ac01a821100922ddc03d8063173501ee571813b08ee04844228891272a106c4d48b89083a10c45ca82db16e101260fe943b0b22015c2f5807720de012203bc3c707a6455a024c05700da17dc7cc821106ca2374420806503fa50ec2c8948301ba17ac01a907700ee0484242847d08ee2dd45d08b8f019219545af802585be00942ae84e7009101de02b806d0bee3e64108836511ca1fcc46e884103fa50ec2c8948301ba0efc09d812715be05c4253841b0f0a075a032c1fd2876015c03685f70bd617d484e803520ee084418f84812a1201948378077076a04ec03d877b15c62b7c1b288e50fe612a41ab8ae480f71204495892d11c21fcc1b28add09520d5c5704077890201dc4218847108a249442e88e511220d94043807b2a520a3c5718b9b17460d4c1dd4087924a0b641ef877b173612a41ab8ba480f72d3c2128ac880ef1204090406d80ae17ac0fe943b0b2201b403b865500c61f8203bcc7900ae17e42f58119006a07f4a1d85911dd254543e6915720420f1c263844b0f5e1d0c16e86c501f101b602b806d0caa181c0fe943b0b221a3c25a87e080db181c0b5811903fa50ec2c88ee92a2a1f349b690c705320a9481086ce80af49d402b81fd270601b4a1d86630fa616448638605098e542403285fd00360044330861d0c3e1554a60902100ee4ff41e540778d8a1a0c0fb87e280af01b40fe86630b22198430e803520ee015c64586010c0a1b1436387e305ba07da02bc06d03fa1644330861d010a4e0c30086050a66015c91b8f7d0d9501b60fe86630fa61644a1d868e808f07f4a1d859101d62f2ca41804726a6125c0368662808f03ac0fe943b16f216444a2403583fa50ec2c8808f006a03ac03e948300da5454023406d8bf2168a023c0eb03fa2de49b6403580da00d404780470b661e142ec4063896a018a036c1fd287600d404787310eba1d842f585f50fc61b4c15f906e80c7131c8ab4047806a023c2fa9196806b475c01a81fd28762bf403191b9226a032403d4035a0ee51b400c8035008e0d1201ac1fd010e398c3e6803518f201ca01ac1fd287642dc07480d700b20214a3680870b221554a8a808f0bd617a483b80192a12176ca49833b0d1e44d4a54830300ee027483784030c0e143414583cb28fa0e5c3ca806d006a0bc4962834e806b00bc1a3823d0b92240c01a406d805e1104444888710222edc1ee806d0479021e2c8879b024a021a023c0d70ef23ef41f1804707724a9c9df408f83fa1644330861f27a2021e2578072810b009c0759418810731dc21540818aca130203fd667041501f69c58a850a7246a41e783c307260e4403e93f70da101f688385390aca155439f83cf00fa1afc9f885e9045e) (ReplayFast.packedGroup 6 0x203487e800b00020044076811100050046006800b00020014003800f059606d401880a5004602b440690fd06ea329c00e810f00070144001804c801700340028007001e0b2c0da8031014a008c056802710123e44039806703b201540e84001800200340a880a5000a001c0078023004e0b2c0da8031015a20247c88073102221b400b802100be0c7c1b082ab002203b400e8013006e002a008c001001a02940028007001e008c01382cb036a00c405688091f2201cc408886d002e008402f831f06c20fbc3078b6b241e045423e80471432210a004c00903a20092003c00d014a001400d8007010607440128a43148e055c0084025800228ec0328005007a28a425d89328023003405280050036001c041802905960d9412688df101a249487e846e8003599c000800f0422004400a801a8023599c00a8021002100660ab800e802300340009667001e005c250821109360194004808303a20064499804107f228cc51b9049148d0026006800680030014b338001001206cc0264009801a0b2c20d8009003e008c26a90288003000400b80110089000600680012cce00ac02182cb036e127400a801f0046006c0ec91e9000e290c404880d01da0d947c890fd0c1e0444921909911ba10744208047026100060068001005e00941658023003e00b401a850d00761fb4026402d801a000401782cb004a008c00f91e9101a43f4408885703b20e140218033005a01340ea80390b920a441af8b16806b0034000802f05960094011801f23d2203487e881110ae07641c28043006a01342e490290d0a012457a830303aa481c1484049801a0b2c00f90290d0a025c01cc00d0596007c8f4880d21fa204442b804303aa26a4148839d06be2c1201ac01f0ad2465c83484ef03aa170434285808003000401a966700420034165844523d220247c8802700e600e201ac5a9003d00060008035003f00541bf4001801a007c16580010ac601ac780401f803e00d401d804c803f111400f4045805e441a021d6670139000e019803b20d215a427785d100061a82020c06907fe24ca01fc01b001e0dfa01ec005004228a40368a3a803701bc030400b8036002a01dc535001500de29f800a806b14f400540338082002a017c043001500b601f800a804b00940054027807a002a011c077002d006e01e80988023005caf88023002207040244011802e01c40138023002e006c00890af00ad004600b80110046006cb3b90af00a5009e7528016804700b400885c90c4e00bc00b801b004e01140ab81ab006602043108037006a4dc440690fd0266043c00e818f203a07643238022806700b40138045002e0044752805d006a324498593b4804f005c00892a7239a3a94013402d802e00ec88380178022005401980170382016401680752589005e037800f002d004602d911300220014027401180b6444cab08059001e00ac0378211002a15a4019806126e2203487e853326261a742e084ef2ae20044031804a80b7599c02d40718076441a036c07100d901de222837e80071e6c001405580aa000a00ed6710005005e00b801c80eb005c09a4073886e000a038d1ab000501b600b90ba80d7354c0014069828a000a033d4b7000501965d5800280c7589c0014061802e043202fc0d90005017600b8ea880b7005c1aa4059802e0d3a02bc0171c35014e00b8ee0809f005c169404b802e0992024c0171e81011600b8edc8087039c001403d80b6000a01dc0eb000500e60698002806f081c0014035802e385a019c0170295009e00b8df8804b036c00140218b22000a00dc5870005005e0028003002e006c5fa92750a8d006e00b8021004a006c5fa82b88043006c00b834b0ac2009c01a8aed02fe0354001929d001600cc033880d21fa435200dc0030042450c00d40218696158401a401b8696158401a80170dde00dc010801b069615841d840378006005c0504019948600645144035800649d40018033002e01345fa929d0016151cb3b8003002e2fd42a38003105a028411d4033802e000c84e8003002a0dfc95880a1068d006e00d8002805b49d4001402582a6000a010c00305f6080411d401b807a08041bb4019844228ea00bd615000500363c28002800f000c00284212c8a23aa001c003000e14f49958002800f000c00b8005220e0dc42854003800e0034058800501ee006c00c811b000615bc01c967729b6023200dc05d0f9e005a00cc05d002e00345a080b0801b0174013800c802f0034b3380570161003600c800b001a00e40148627002e0014b3380f726de06bc406880121fa006c08d8aed262600dc07985c100c2055cb0b8184803700a49b7880d1136200440488a3035e15ec02787350a225674a2c85410b4a02d4030945702aa1d542d786af056a232a00cc0192cce023200cc00b001a162400c8527003603cc2d08052803700e400280f71f7a004444a804b023600a49b7880d100201e47c6815700d609da00cc589000a451c29181030a0611fa006c00d002f599c07d400b801601fcb33800e8017005c89c800b00420412005d6670032105400784190ada01fc00589390d22030a005d6670832105400c8eeb2cce02740058387004a006c177800f00fe00cc00c8419082a06440df80ad04f620341ce90fd047e0a9a012d667001e01fc84e80068037599c0fc400b8036)) (q (ReplayFast.packedGroup 1 0xe2b18001801a00140008003001e001c00a8347007e06ac00440078032000e002801f0003003400280a5000e003c1658ca706ea008c0da8031015a) (ReplayFast.packedGroup 0 0x1938b0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44826 : (runProg 6 (evenMask 217) (s44826,get4 s44826 0) p44826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h74 h85 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s44826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,(R Z4580 u124 124),Z761,Z761⟩,⟨(R Z1446 u124 124),Z6030,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6938,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩⟩,⟨⟨(R Z167 u8 8),Z3596,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z930,(R Z4840 u8 8),Z930,Z930⟩,⟨(R u27 Z1570 27),Z6269,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),Z7137,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z399,Z3820,Z399,Z399⟩,⟨(R u85 Z1127 85),Z5118,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1791,Z6486,Z1791,Z1791⟩,⟨Z2829,Z7477,Z2829,Z2829⟩⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,⟨(R Z1252 u120 120),(R Z5613 u120 120),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z1985 101),Z6767,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,Z4704,Z796,Z796⟩,⟨Z1503,Z6063,Z1503,Z1503⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6983,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z977 91),(R (R Z4879 u8 8) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,Z6315,Z1620,Z1620⟩,⟨(R u116 Z2581 116),Z7312,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u10 Z462 10),Z3858,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1154,(R Z5201 u112 112),Z1154,Z1154⟩,⟨(R u108 Z1849 108),Z6538,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2925 57),Z7531,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z679,(R Z4300 u120 120),Z679,Z679⟩,⟨Z1329,(R Z5751 u124 124),Z1329,Z1329⟩,⟨(R (R Z2058 u112 112) u120 120),Z6795,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z827 u112 112),(R Z4760 u8 8),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1525,Z6112,Z1525,Z1525⟩,⟨Z2365,Z7062,Z2365,Z2365⟩⟩,⟨⟨(R Z322 u8 8),Z3696,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1021,(R Z4930 u112 112),Z1021,Z1021⟩,⟨(R u128 Z1648 128),Z6361,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2676 116),Z7364,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u27 Z524 27),(R Z3976 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1189 85),Z5342,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1878 37),Z6605,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2944 121),Z7654,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,Z4428,Z705,Z705⟩,⟨(R u27 Z1377 27),Z5965,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2117,Z6837,Z2117,Z2117⟩,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3514,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z892,(R Z4800 u8 8),Z892,Z892⟩,⟨Z1542,Z6145,Z1542,Z1542⟩,⟨(R (R u111 Z2430 111) u112 112),Z7093,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨Z383,Z3762,Z383,Z383⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5038 u112 112) u120 120),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1735 u38 38),Z6452,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u118 Z2799 118),Z7428,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨Z596,(R (R Z4040 u8 8) u124 124),Z596,Z596⟩,⟨(R Z1222 u8 8),Z5443,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1933 101),Z6720,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2980 121),Z7735,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z732,(R Z4500 u120 120),Z732,Z732⟩,⟨(R u27 Z1395 27),Z5990,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6892,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u111 Z766 111),Z4600,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1470,Z6040,Z1470,Z1470⟩,⟨Z2276,Z6949,Z2276,Z2276⟩⟩,⟨⟨Z179,Z3603,Z179,Z179⟩,⟨Z934,(R Z4847 u8 8),Z934,Z934⟩,⟨(R u91 Z1584 91),Z6296,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2561,Z7150,Z2561,Z2561⟩⟩,⟨⟨Z403,Z3828,Z403,Z403⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5127,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1815,Z6497,Z1815,Z1815⟩,⟨(R (R Z2853 u117 117) u120 120),Z7504,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4164 u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5635 u112 112) u124 124),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6771,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z803 u8 8),(R Z4733 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1507,Z6068,Z1507,Z1507⟩,⟨Z2330,Z6993,Z2330,Z2330⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3647,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z985,(R Z4893 u8 8),Z985,Z985⟩,⟨(R Z1631 u64 64),Z6319,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u118 Z2585 118),Z7334,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R u10 Z471 10),Z3862,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1170 u21 21),Z5235,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 Z1853 108),Z6561,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2930 121),Z7544,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z683 10),Z4324,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1355,Z5890,Z1355,Z1355⟩,⟨(R (R Z2062 u112 112) u120 120),Z6800,(R (R Z2062 u112 112) u120 120),(R (R Z2062 u112 112) u120 120)⟩,(R u118 Z3192 118)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3469,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u1 Z833 1),(R Z4766 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1529,Z6122,Z1529,Z1529⟩,⟨(R Z2376 u112 112),Z7071,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨Z332,Z3719,Z332,Z332⟩,⟨(R u116 Z1028 116),(R Z4945 u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1652 128),Z6365,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7386,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3992 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1199,Z5354,Z1199,Z1199⟩,⟨(R u37 Z1883 37),Z6621,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2948 57),Z7676,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z712,Z4448,Z712,Z712⟩,⟨(R u91 Z1381 91),Z5972,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u10 Z2135 10),Z6846,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z901,(R Z4808 u8 8),Z901,Z901⟩,⟨Z1547,Z6234,Z1547,Z1547⟩,⟨(R u111 Z2434 111),Z7110,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z387,Z3776,Z387,Z387⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5073,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1758,Z6456,Z1758,Z1758⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7436,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u108 Z609 108),Z4064,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1227 u8 8),(R Z5457 u112 112),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6725,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7757,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z746 u47 47),Z4520,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u27 Z1399 27),Z5994,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z6917,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,Z4620,Z777,Z777⟩,⟨Z1483,Z6046,Z1483,Z1483⟩,⟨(R u37 Z2294 37),Z6957,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨Z186,Z3618,Z186,Z186⟩,⟨(R u27 Z945 27),(R (R Z4856 u8 8) u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),Z6305,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7296,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3835,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1135,Z5142,Z1135,Z1135⟩,⟨Z1822,Z6503,Z1822,Z1822⟩,⟨(R Z2858 u117 117),Z7513,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z671,(R Z4180 u124 124),Z671,Z671⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5661,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u111 (R u101 Z1999 101) 111),Z6781,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3436,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z809,(R (R Z4744 u8 8) u112 112),Z809,Z809⟩,⟨Z1511,Z6072,Z1511,Z1511⟩,⟨Z2341,Z7003,Z2341,Z2341⟩⟩,⟨⟨Z287,Z3663,Z287,Z287⟩,⟨Z995,(R (R Z4901 u8 8) u124 124),Z995,Z995⟩,⟨Z1640,Z6328,Z1640,Z1640⟩,⟨(R Z2616 u52 52),Z7343,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u10 Z480 10),Z3868,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1178 85),(R Z5270 u112 112),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1857,Z6571,Z1857,Z1857⟩,⟨(R u121 Z2934 121),Z7635,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z687,Z4348,Z687,Z687⟩,⟨(R u27 Z1362 27),Z5910,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u57 Z2076 57),Z6820,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u65 Z866 65),(R (R Z4777 u8 8) u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1533,Z6130,Z1533,Z1533⟩,⟨Z2380,Z7076,Z2380,Z2380⟩⟩,⟨⟨(R Z347 u69 69),Z3742,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1032,(R Z4972 u112 112),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6372,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7402,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨Z565,(R Z4008 u8 8),Z565,Z565⟩,⟨Z1205,Z5418,Z1205,Z1205⟩,⟨(R u101 Z1889 101),Z6665,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2952 57),Z7695,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4464,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1385 91),Z5976,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2145 108),Z6857,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z149,Z3568,Z149,Z149⟩,⟨Z907,(R (R Z4822 u8 8) u120 120),Z907,Z907⟩,⟨Z1551,Z6245,Z1551,Z1551⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z7119,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z391,Z3784,Z391,Z391⟩,⟨Z1109,Z5090,Z1109,Z1109⟩,⟨Z1762,Z6461,Z1762,Z1762⟩,⟨Z2807,Z7445,Z2807,Z2807⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨Z1235,(R (R Z5491 u112 112) u124 124),Z1235,Z1235⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6734,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7806,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z751,(R Z4540 u120 120),Z751,Z751⟩,⟨(R u27 Z1403 27),Z6000,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2211,Z6923,Z2211,Z2211⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,(R Z4680 u120 120),Z784,Z784⟩,⟨Z1496,Z6056,Z1496,Z1496⟩,⟨(R u101 Z2310 101),Z6974,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z191,Z3633,Z191,Z191⟩,⟨(R u91 Z967 91),(R Z4866 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),Z6311,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u118 Z2574 118),Z7301,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3845,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u118 Z1139 118),(R Z5162 u124 124),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1845,Z6525,Z1845,Z1845⟩,⟨(R (R (R Z2885 u52 52) u54 54) u64 64),Z7522,(R (R (R Z2885 u52 52) u54 54) u64 64),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z675,Z4232,Z675,Z675⟩,⟨Z1318,(R Z5713 u120 120),Z1318,Z1318⟩,⟨(R Z2032 u38 38),Z6785,(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3177⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3443,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z817,(R Z4756 u8 8),Z817,Z817⟩,⟨Z1519,Z6094,Z1519,Z1519⟩,⟨(R Z2351 u38 38),Z7025,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R Z297 u69 69),Z3689,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1011 u52 52),Z4921,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1644,Z6354,Z1644,Z1644⟩,⟨(R u116 Z2627 116),Z7354,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u10 Z485 10),Z3876,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1184,Z5314,Z1184,Z1184⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6580,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2940 121),Z7644,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z691,Z4372,Z691,Z691⟩,⟨(R u27 Z1368 27),Z5956,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u121 Z2102 121),Z6829,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z113,Z3508,Z113,Z113⟩,⟨Z884,(R Z4787 u8 8),Z884,Z884⟩,⟨Z1538,Z6137,Z1538,Z1538⟩,⟨(R u111 Z2425 111),Z7085,(R u111 Z2425 111),(R u111 Z2425 111)⟩⟩,⟨⟨(R Z352 u69 69),Z3749,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1036,(R Z4995 u112 112),Z1036,Z1036⟩,⟨Z1712,Z6393,Z1712,Z1712⟩,⟨(R (R Z2722 u21 21) u54 54),Z7423,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R u10 Z577 10),(R (R Z4024 u8 8) u112 112),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1212,Z5434,Z1212,Z1212⟩,⟨(R u101 Z1895 101),Z6715,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2972,Z7706,Z2972,Z2972⟩⟩,⟨⟨(R Z723 u74 74),Z4480,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1391 91),Z5985,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2168 u74 74),Z6887,(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3578,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z920,(R Z4829 u8 8),Z920,Z920⟩,⟨(R u27 Z1560 27),Z6252,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2499 57),Z7128,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z395,Z3791,Z395,Z395⟩,⟨(R u85 Z1123 85),(R Z5111 u120 120),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1786,Z6469,Z1786,Z1786⟩,⟨Z2815,Z7455,Z2815,Z2815⟩⟩,⟨⟨Z642,(R Z4112 u124 124),Z642,Z642⟩,⟨Z1244,Z5587,Z1244,Z1244⟩,⟨(R u37 Z1962 37),Z6740,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u111 Z757 111),(R Z4564 u112 112),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨(R u91 Z1423 91),Z6021,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2258 108),Z6934,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u111 Z763 111),Z4584,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1447,Z6031,Z1447,Z1447⟩,⟨(R (R u108 Z2273 108) u124 124),Z6940,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩⟩,⟨⟨Z172,Z3598,Z172,Z172⟩,⟨Z931,(R (R Z4842 u8 8) u112 112),Z931,Z931⟩,⟨(R u27 Z1571 27),Z6285,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2537 u117 117),Z7139,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z400,Z3823,Z400,Z400⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z5120 u112 112),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1812,Z6488,Z1812,Z1812⟩,⟨Z2830,Z7501,Z2830,Z2830⟩⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,⟨(R Z1253 u120 120),Z5615,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6768,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z798 u8 8),(R (R Z4712 u120 120) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1504,Z6064,Z1504,Z1504⟩,⟨(R u101 Z2320 101),Z6984,(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z979 91),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1628 u64 64),Z6316,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2582 116),Z7314,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u10 Z463 10),Z3859,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1158,Z5209,Z1158,Z1158⟩,⟨(R u116 Z1850 116),Z6540,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2926 57),Z7533,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z680,Z4308,Z680,Z680⟩,⟨Z1344,(R (R Z5771 u112 112) u124 124),Z1344,Z1344⟩,⟨(R Z2059 u112 112),Z6796,(R Z2059 u112 112),(R Z2059 u112 112)⟩,(R u128 (R u118 Z3186 118) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z828 u112 112),(R (R Z4761 u8 8) u112 112),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1526,Z6113,Z1526,Z1526⟩,⟨Z2372,Z7066,Z2372,Z2372⟩⟩,⟨⟨(R Z323 u8 8),Z3708,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u116 Z1022 116),Z4931,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1649,Z6362,Z1649,Z1649⟩,⟨(R u116 Z2677 116),Z7368,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3980 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1190 85),Z5343,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1879 37),Z6606,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2945 121),Z7658,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,Z4432,Z706,Z706⟩,⟨(R u91 Z1378 91),Z5968,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2122,Z6839,Z2122,Z2122⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z894,(R Z4802 u8 8),Z894,Z894⟩,⟨Z1544,Z6148,Z1544,Z1544⟩,⟨(R (R u111 Z2431 111) u112 112),Z7107,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨Z384,Z3763,Z384,Z384⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R Z5039 u112 112) u124 124),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1736,Z6453,Z1736,Z1736⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7432,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4044 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1224 u8 8),(R Z5447 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6721,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,⟨(R u121 Z2981 121),Z7739,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z735,(R Z4504 u124 124),Z735,Z735⟩,⟨(R u27 Z1396 27),Z5991,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6893,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z768 111),(R Z4608 u120 120),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u85 Z1475 85),Z6042,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2281 37),Z6950,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z180,Z3613,Z180,Z180⟩,⟨Z935,(R (R Z4852 u8 8) u112 112),Z935,Z935⟩,⟨(R u91 Z1585 91),Z6301,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2562 u52 52) u54 54),Z7161,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨Z404,Z3829,Z404,Z404⟩,⟨Z1132,(R Z5131 u112 112),Z1132,Z1132⟩,⟨Z1817,Z6498,Z1817,Z1817⟩,⟨(R (R Z2855 u117 117) u120 120),Z7506,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R Z668 u69 69),Z4168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5636 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1996 101),Z6773,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3420,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z805,(R Z4736 u8 8),Z805,Z805⟩,⟨Z1508,Z6069,Z1508,Z1508⟩,⟨Z2332,Z6995,Z2332,Z2332⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3651,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z989,(R (R (R Z4898 u8 8) u120 120) u124 124),Z989,Z989⟩,⟨(R Z1632 u64 64),Z6320,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u118 Z2586 118),Z7335,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨(R u10 Z472 10),Z3863,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u85 Z1175 85),(R Z5244 u124 124),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u116 Z1854 116),Z6562,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2931 121),Z7555,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4328,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1356 u74 74),Z5894,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2063 u112 112) u120 120),Z6804,(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩,(R u118 Z3193 118)⟩⟩,⟨⟨⟨Z88,Z3471,Z88,Z88⟩,⟨(R u1 Z840 1),(R Z4767 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1530,Z6124,Z1530,Z1530⟩,⟨(R Z2377 u112 112),Z7072,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z334,Z3721,Z334,Z334⟩,⟨Z1029,Z4953,Z1029,Z1029⟩,⟨Z1653,Z6366,Z1653,Z1653⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7399,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3996 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,(R Z5370 u124 124),Z1201,Z1201⟩,⟨(R u37 Z1885 37),Z6622,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2949 57),Z7688,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z713,Z4452,Z713,Z713⟩,⟨(R u91 Z1382 91),Z5973,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u10 Z2137 10),Z6848,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z904,(R (R Z4809 u8 8) u120 120),Z904,Z904⟩,⟨Z1548,Z6235,Z1548,Z1548⟩,⟨Z2450,Z7112,Z2450,Z2450⟩⟩,⟨⟨Z388,Z3778,Z388,Z388⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨Z1759,Z6457,Z1759,Z1759⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7438,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R u108 Z610 108),Z4072,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1229,Z5462,Z1229,Z1229⟩,⟨(R u101 Z1938 101),Z6729,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7770,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4528 u112 112),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1400 27),Z5996,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6920,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z778,(R Z4652 u112 112),Z778,Z778⟩,⟨(R u85 Z1487 85),Z6047,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u37 Z2296 37),Z6971,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨Z188,Z3619,Z188,Z188⟩,⟨(R u27 Z947 27),(R Z4857 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1592 91),Z6306,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2570 116),Z7297,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3837,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u118 Z1136 118),(R Z5144 u120 120),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1825,Z6504,Z1825,Z1825⟩,⟨Z2869,Z7514,Z2869,Z2869⟩⟩,⟨⟨(R u10 Z672 10),Z4184,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5677 u124 124),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2000 101),Z6782,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3155 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R Z4752 u8 8),Z811,Z811⟩,⟨Z1512,Z6078,Z1512,Z1512⟩,⟨Z2342,Z7007,Z2342,Z2342⟩⟩,⟨⟨(R Z294 u69 69),Z3665,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1000,Z4906,Z1000,Z1000⟩,⟨(R u128 Z1641 128),Z6341,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2621 116),Z7345,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u10 Z481 10),Z3873,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1180,(R Z5282 u124 124),Z1180,Z1180⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6572,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2935 121),Z7637,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4356 u120 120),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1363 27),Z5911,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2093 121),Z6821,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3491,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4781 u8 8) u124 124),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1534,Z6132,Z1534,Z1534⟩,⟨(R Z2381 u112 112),Z7080,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3743,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u116 Z1033 116),Z4979,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6377,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7403,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4012 u8 8),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1206,Z5430,Z1206,Z1206⟩,⟨(R u101 Z1890 101),Z6666,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2953 57),Z7697,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4468,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1387 91),Z5981,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2154 108),Z6861,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨⟨Z151,Z3572,Z151,Z151⟩,⟨Z908,(R Z4826 u8 8),Z908,Z908⟩,⟨(R u27 Z1554 27),Z6246,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2461 u44 44) u64 64),Z7120,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z392,Z3786,Z392,Z392⟩,⟨Z1112,Z5091,Z1112,Z1112⟩,⟨Z1763,Z6462,Z1763,Z1763⟩,⟨Z2810,Z7447,Z2810,Z2810⟩⟩,⟨⟨Z621,(R Z4096 u112 112),Z621,Z621⟩,⟨Z1238,(R Z5535 u112 112),Z1238,Z1238⟩,⟨Z1958,Z6736,Z1958,Z1958⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z752,(R Z4544 u124 124),Z752,Z752⟩,⟨(R u27 Z1404 27),Z6005,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u111 Z2214 111),Z6924,(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R Z4684 u124 124),Z787,Z787⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨(R u101 Z2311 101),Z6976,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z192,Z3635,Z192,Z192⟩,⟨(R u91 Z970 91),(R (R Z4869 u8 8) u112 112),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1606,Z6312,Z1606,Z1606⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7305,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u118 Z1140 118),Z5163,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u108 Z1846 108),Z6526,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2918 57),Z7523,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4240 u120 120),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u10 Z1321 10),(R (R Z5735 u112 112) u124 124),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6787,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3445,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z820,(R Z4757 u8 8),Z820,Z820⟩,⟨Z1521,Z6106,Z1521,Z1521⟩,⟨(R Z2353 u38 38),Z7053,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R Z298 u69 69),Z3690,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1014 u52 52),Z4922,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1645 128),Z6356,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2630 116),Z7356,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3879,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1186 85),Z5330,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z1862 108),Z6593,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2941 121),Z7646,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z699,Z4384,Z699,Z699⟩,⟨(R u27 Z1369 27),Z5957,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u121 Z2106 121),Z6830,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u118 Z3201 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z885,(R Z4788 u8 8),Z885,Z885⟩,⟨Z1539,Z6138,Z1539,Z1539⟩,⟨(R u111 Z2427 111),Z7086,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨Z380,Z3756,Z380,Z380⟩,⟨(R u85 Z1070 85),Z5000,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1726,Z6394,Z1726,Z1726⟩,⟨(R u118 Z2796 118),Z7424,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4028 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1214,(R Z5436 u112 112),Z1214,Z1214⟩,⟨(R u101 Z1898 101),Z6716,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2977 121),Z7710,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,(R Z4488 u112 112),Z724,Z724⟩,⟨(R u91 Z1392 91),Z5986,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2170,Z6889,Z2170,Z2170⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3579,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z922,(R (R Z4831 u8 8) u112 112),Z922,Z922⟩,⟨(R u27 Z1564 27),Z6261,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2503 57),Z7129,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨Z396,Z3792,Z396,Z396⟩,⟨(R u85 Z1124 85),Z5115,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1787,Z6470,Z1787,Z1787⟩,⟨Z2816,Z7459,Z2816,Z2816⟩⟩,⟨⟨Z643,Z4116,Z643,Z643⟩,⟨(R Z1249 u120 120),(R Z5591 u112 112),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z1970 37),Z6742,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z758,Z4568,Z758,Z758⟩,⟨(R u91 Z1425 91),Z6022,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),Z6935,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z764,Z4588,Z764,Z764⟩,⟨(R Z1468 u21 21),Z6032,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6944,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩⟩,⟨⟨Z174,Z3599,Z174,Z174⟩,⟨Z932,(R Z4844 u8 8),Z932,Z932⟩,⟨(R u27 Z1572 27),Z6293,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2541,Z7143,Z2541,Z2541⟩⟩,⟨⟨Z401,Z3824,Z401,Z401⟩,⟨(R u85 Z1129 85),(R Z5123 u120 120),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1813,Z6494,Z1813,Z1813⟩,⟨Z2831,Z7502,Z2831,Z2831⟩⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,⟨Z1254,(R Z5618 u112 112),Z1254,Z1254⟩,⟨(R u101 Z1987 101),Z6769,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z799 u8 8),(R Z4716 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1505,Z6065,Z1505,Z1505⟩,⟨(R u101 Z2322 101),Z6986,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R u91 Z980 91),(R (R Z4887 u8 8) u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1629 u64 64),Z6317,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2583 116),Z7332,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u10 Z466 10),Z3860,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1167,(R Z5215 u112 112),Z1167,Z1167⟩,⟨Z1851,Z6546,Z1851,Z1851⟩,⟨(R u57 Z2927 57),Z7537,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z681,Z4312,Z681,Z681⟩,⟨Z1348,(R (R (R Z5847 u112 112) u120 120) u124 124),Z1348,Z1348⟩,⟨(R Z2060 u120 120),Z6797,(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z829 u112 112),(R (R Z4764 u8 8) u120 120),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1527,Z6114,Z1527,Z1527⟩,⟨Z2374,Z7068,Z2374,Z2374⟩⟩,⟨⟨(R Z324 u8 8),Z3716,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1025 116),(R Z4934 u124 124),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1650 128),Z6363,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2683 116),Z7371,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3984 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1193,(R Z5348 u120 120),Z1193,Z1193⟩,⟨(R u37 Z1881 37),Z6607,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2946,Z7661,Z2946,Z2946⟩⟩,⟨⟨Z707,Z4436,Z707,Z707⟩,⟨(R u91 Z1379 91),Z5969,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u10 Z2126 10),Z6840,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z896,(R Z4803 u8 8),Z896,Z896⟩,⟨Z1545,Z6161,Z1545,Z1545⟩,⟨(R (R u111 Z2432 111) u112 112),Z7108,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z385,Z3764,Z385,Z385⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R Z5051 u120 120) u124 124),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z1737 u38 38),Z6454,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7434,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4048 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1225 u8 8),Z5452,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1935 101),Z6722,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2982 121),Z7742,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z738,Z4508,Z738,Z738⟩,⟨(R u27 Z1397 27),Z5992,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2198 108),Z6895,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u111 Z770 111),(R Z4612 u124 124),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u85 Z1481 85),Z6044,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2284 37),Z6951,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨Z184,Z3614,Z184,Z184⟩,⟨(R u27 Z938 27),(R Z4853 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1586 91),Z6302,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2563 u52 52) u54 54),Z7293,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨Z405,Z3830,Z405,Z405⟩,⟨Z1133,Z5139,Z1133,Z1133⟩,⟨Z1818,Z6501,Z1818,Z1818⟩,⟨(R (R Z2856 u117 117) u120 120),Z7510,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5656 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1997 101),Z6777,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z806,(R Z4738 u8 8),Z806,Z806⟩,⟨Z1509,Z6070,Z1509,Z1509⟩,⟨Z2333,Z6999,Z2333,Z2333⟩⟩,⟨⟨(R Z272 u38 38),Z3660,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z990,(R (R Z4899 u8 8) u120 120),Z990,Z990⟩,⟨Z1635,Z6325,Z1635,Z1635⟩,⟨Z2594,Z7337,Z2594,Z2594⟩⟩,⟨⟨(R u10 Z475 10),Z3864,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1176 85),(R Z5255 u124 124),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z1855 108),Z6564,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2932 121),Z7633,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z685,Z4332,Z685,Z685⟩,⟨(R Z1357 u74 74),Z5906,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2064,Z6818,Z2064,Z2064⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u65 Z859 65),(R Z4768 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1531,Z6125,Z1531,Z1531⟩,⟨(R Z2378 u112 112),Z7073,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨Z335,Z3722,Z335,Z335⟩,⟨(R u116 Z1030 116),(R Z4959 u112 112),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6369,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R u116 Z2696 116) u120 120),Z7400,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4000 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1202,(R Z5383 u112 112),Z1202,Z1202⟩,⟨(R u37 Z1886 37),Z6623,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u57 Z2950 57),Z7689,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,(R Z4456 u120 120),Z717,Z717⟩,⟨(R u91 Z1383 91),Z5974,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2138 u44 44),Z6850,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 (R u111 Z3240 111) 128)⟩⟩,⟨⟨⟨Z139,Z3550,Z139,Z139⟩,⟨Z905,(R Z4812 u8 8),Z905,Z905⟩,⟨Z1549,Z6236,Z1549,Z1549⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7116,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z389,Z3780,Z389,Z389⟩,⟨Z1106,Z5077,Z1106,Z1106⟩,⟨Z1760,Z6458,Z1760,Z1760⟩,⟨(R (R u118 Z2805 118) u120 120),Z7442,(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z4076,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1232,(R Z5484 u120 120),Z1232,Z1232⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6732,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7774,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z748 u47 47),Z4532,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u27 Z1401 27),Z5997,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2205 108),Z6921,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z781,(R (R Z4664 u112 112) u124 124),Z781,Z781⟩,⟨(R u85 Z1488 85),Z6048,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6972,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩⟩,⟨⟨Z189,Z3620,Z189,Z189⟩,⟨(R u27 Z953 27),(R (R Z4861 u8 8) u112 112),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u91 Z1596 91),Z6309,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2571 116),Z7298,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3839,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u118 Z1137 118),Z5146,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1831,Z6509,Z1831,Z1831⟩,⟨(R (R (R Z2880 u52 52) u54 54) u64 64),Z7516,(R (R (R Z2880 u52 52) u54 54) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z673,Z4216,Z673,Z673⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5690 u112 112) u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2011,Z6783,Z2011,Z2011⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z814,(R Z4753 u8 8),Z814,Z814⟩,⟨Z1513,Z6080,Z1513,Z1513⟩,⟨Z2345,Z7010,Z2345,Z2345⟩⟩,⟨⟨(R Z295 u69 69),Z3666,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1001,Z4908,Z1001,Z1001⟩,⟨(R u128 Z1642 128),Z6343,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2623 116),Z7347,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u10 Z482 10),Z3874,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1182,(R (R Z5294 u112 112) u120 120),Z1182,Z1182⟩,⟨(R u108 Z1859 108),Z6577,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2938 121),Z7641,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4360 u124 124),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1365 27),Z5930,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u121 Z2096 121),Z6823,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 (R u118 Z3198 118) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3493,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4784 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1536,Z6134,Z1536,Z1536⟩,⟨(R u111 Z2420 111),Z7083,(R u111 Z2420 111),(R u111 Z2420 111)⟩⟩,⟨⟨(R Z349 u69 69),Z3745,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u116 Z1034 116),(R Z4984 u112 112),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6378,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),Z7405,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z570,(R Z4016 u8 8),Z570,Z570⟩,⟨Z1208,Z5431,Z1208,Z1208⟩,⟨(R u101 Z1891 101),Z6668,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2954 57),Z7699,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z721,Z4472,Z721,Z721⟩,⟨(R u91 Z1388 91),Z5982,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2155 108),Z6872,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u111 Z3257 111)⟩⟩,⟨⟨⟨Z161,Z3575,Z161,Z161⟩,⟨Z909,(R Z4827 u8 8),Z909,Z909⟩,⟨(R u27 Z1558 27),Z6249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z7122,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z393,Z3787,Z393,Z393⟩,⟨(R (R Z1117 u21 21) u54 54),Z5093,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1765,Z6463,Z1765,Z1765⟩,⟨Z2811,Z7451,Z2811,Z2811⟩⟩,⟨⟨Z639,Z4100,Z639,Z639⟩,⟨Z1239,(R Z5539 u124 124),Z1239,Z1239⟩,⟨(R u37 Z1959 37),Z6738,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u111 Z754 111),Z4548,(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1421 91),Z6006,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2251 108),Z6926,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z790,Z4692,Z790,Z790⟩,⟨Z1501,Z6061,Z1501,Z1501⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6980,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩⟩,⟨⟨Z193,Z3637,Z193,Z193⟩,⟨(R u91 Z971 91),(R Z4874 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1608,Z6313,Z1608,Z1608⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7310,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨(R Z455 u74 74),Z3849,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u118 Z1141 118),(R Z5190 u124 124),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u116 Z1847 116),Z6534,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2923 57),Z7525,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4268,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u10 Z1324 10),(R Z5736 u112 112),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R Z2034 u8 8) u38 38),Z6791,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3446,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z825 u112 112),(R Z4758 u8 8),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1523,Z6109,Z1523,Z1523⟩,⟨(R Z2354 u38 38),Z7056,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z300,Z3691,Z300,Z300⟩,⟨Z1018,Z4924,Z1018,Z1018⟩,⟨Z1646,Z6357,Z1646,Z1646⟩,⟨Z2632,Z7360,Z2632,Z2632⟩⟩,⟨⟨(R u27 Z520 27),Z3880,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u85 Z1187 85),Z5340,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u116 Z1863 116),Z6594,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2942 121),Z7650,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z700,Z4416,Z700,Z700⟩,⟨(R u27 Z1371 27),Z5958,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u121 Z2109 121),Z6831,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z887,(R Z4789 u8 8),Z887,Z887⟩,⟨Z1540,Z6139,Z1540,Z1540⟩,⟨(R u111 Z2428 111),Z7087,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z381,Z3758,Z381,Z381⟩,⟨(R u85 Z1073 85),(R Z5005 u112 112),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1733 u38 38),Z6449,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u118 Z2797 118),Z7425,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z582,(R Z4032 u8 8),Z582,Z582⟩,⟨Z1216,(R Z5439 u120 120),Z1216,Z1216⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6717,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨(R u121 Z2978 121),Z7721,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,Z4492,Z726,Z726⟩,⟨(R u91 Z1393 91),Z5988,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2191 u44 44) u47 47),Z6890,(R (R Z2191 u44 44) u47 47),(R (R Z2191 u44 44) u47 47)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨Z165,Z3589,Z165,Z165⟩,⟨Z924,(R (R Z4834 u8 8) u120 120),Z924,Z924⟩,⟨(R u27 Z1565 27),Z6262,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z7131,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z397,Z3803,Z397,Z397⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5116,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1788,Z6472,Z1788,Z1788⟩,⟨Z2819,Z7462,Z2819,Z2819⟩⟩,⟨⟨Z647,Z4140,Z647,Z647⟩,⟨(R Z1250 u120 120),(R Z5601 u112 112),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z1971 37),Z6746,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3105⟩,⟨⟨(R u111 Z759 111),Z4572,(R u111 Z759 111),(R u111 Z759 111)⟩,⟨(R u91 Z1426 91),Z6024,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6936,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z765 111),(R Z4596 u112 112),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R Z1469 u21 21),Z6038,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6947,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩⟩,⟨⟨Z178,Z3602,Z178,Z178⟩,⟨Z933,(R (R Z4846 u8 8) u124 124),Z933,Z933⟩,⟨(R u91 Z1580 91),Z6294,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2551,Z7146,Z2551,Z2551⟩⟩,⟨⟨Z402,Z3826,Z402,Z402⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z5124 u124 124),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1814,Z6496,Z1814,Z1814⟩,⟨Z2850,Z7503,Z2850,Z2850⟩⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5633 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1988 101),Z6770,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R Z801 u8 8),(R Z4724 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1506,Z6066,Z1506,Z1506⟩,⟨Z2329,Z6992,Z2329,Z2329⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z982 91),(R (R Z4890 u8 8) u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1630 u64 64),Z6318,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u118 Z2584 118),Z7333,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨(R u10 Z469 10),Z3861,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1168,(R Z5219 u124 124),Z1168,Z1168⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6548,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2929 57),Z7540,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4320,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1354 u74 74),Z5874,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2061 u112 112) u120 120),Z6798,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,(R u128 Z3188 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z830,(R (R Z4765 u8 8) u124 124),Z830,Z830⟩,⟨Z1528,Z6121,Z1528,Z1528⟩,⟨Z2375,Z7070,Z2375,Z2375⟩⟩,⟨⟨Z326,Z3718,Z326,Z326⟩,⟨Z1027,Z4935,Z1027,Z1027⟩,⟨(R u128 Z1651 128),Z6364,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2689 116),Z7375,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3988 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1194,Z5352,Z1194,Z1194⟩,⟨(R u37 Z1882 37),Z6608,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2947 57),Z7665,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,(R Z4444 u112 112),Z711,Z711⟩,⟨(R u91 Z1380 91),Z5970,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2134,Z6842,Z2134,Z2134⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3539,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z898,(R (R Z4806 u8 8) u112 112),Z898,Z898⟩,⟨Z1546,Z6233,Z1546,Z1546⟩,⟨(R (R u111 Z2433 111) u112 112),Z7109,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨Z386,Z3775,Z386,Z386⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5058,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1756,Z6455,Z1756,Z1756⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),Z7435,(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨Z608,Z4052,Z608,Z608⟩,⟨(R Z1226 u8 8),Z5454,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1936 101),Z6723,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2999,Z7746,Z2999,Z2999⟩⟩,⟨⟨Z745,Z4516,Z745,Z745⟩,⟨(R u27 Z1398 27),Z5993,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2200 108),Z6899,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,Z4616,Z771,Z771⟩,⟨(R u85 Z1482 85),Z6045,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u37 Z2285 37),Z6953,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨Z185,Z3616,Z185,Z185⟩,⟨(R u27 Z941 27),(R (R Z4855 u8 8) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),Z6304,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2567 u52 52) u54 54),Z7295,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,⟨(R u118 Z1134 118),(R Z5141 u112 112),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1819,Z6502,Z1819,Z1819⟩,⟨(R Z2857 u120 120),Z7512,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4176 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5660 u124 124),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6779,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R Z4739 u8 8),Z808,Z808⟩,⟨Z1510,Z6071,Z1510,Z1510⟩,⟨Z2336,Z7001,Z2336,Z2336⟩⟩,⟨⟨Z284,Z3661,Z284,Z284⟩,⟨Z992,(R (R Z4900 u8 8) u120 120),Z992,Z992⟩,⟨(R u128 Z1636 128),Z6326,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2606,Z7341,Z2606,Z2606⟩⟩,⟨⟨(R u10 Z478 10),Z3866,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1177 85),(R Z5265 u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 Z1856 116),Z6570,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2933 121),Z7634,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z686,Z4336,Z686,Z686⟩,⟨(R Z1358 u74 74),Z5907,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u57 Z2067 57),Z6819,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 (R u118 Z3195 118) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3475,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4772 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1532,Z6126,Z1532,Z1532⟩,⟨(R Z2379 u112 112),Z7074,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨Z336,Z3724,Z336,Z336⟩,⟨(R u116 Z1031 116),(R Z4962 u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6370,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7401,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z560,(R Z4004 u8 8),Z560,Z560⟩,⟨Z1203,(R (R Z5400 u112 112) u124 124),Z1203,Z1203⟩,⟨(R (R u37 Z1888 37) u38 38),Z6624,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2951 57),Z7691,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4460 u124 124),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1384 91),Z5975,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2144 108),Z6854,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z906,(R Z4813 u8 8),Z906,Z906⟩,⟨Z1550,Z6237,Z1550,Z1550⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7118,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z390,Z3782,Z390,Z390⟩,⟨Z1107,Z5089,Z1107,Z1107⟩,⟨Z1761,Z6459,Z1761,Z1761⟩,⟨Z2806,Z7444,Z2806,Z2806⟩⟩,⟨⟨(R Z612 u74 74),Z4084,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1233,(R Z5485 u124 124),Z1233,Z1233⟩,⟨(R u101 Z1940 101),Z6733,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7785,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z749 u47 47),(R Z4539 u120 120),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1402 27),Z5998,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u111 Z2207 111),Z6922,(R u111 Z2207 111),(R u111 Z2207 111)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,(R Z4668 u112 112),Z783,Z783⟩,⟨(R u85 Z1493 85),Z6054,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2307 101),Z6973,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z190,Z3632,Z190,Z190⟩,⟨(R u27 Z954 27),(R (R Z4864 u8 8) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),Z6310,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u118 Z2573 118),Z7299,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨(R u65 Z443 65),Z3840,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1138,(R Z5161 u120 120),Z1138,Z1138⟩,⟨(R (R Z1843 u44 44) u52 52),Z6510,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),Z7520,(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z674,Z4220,Z674,Z674⟩,⟨Z1307,(R Z5691 u112 112),Z1307,Z1307⟩,⟨Z2028,Z6784,Z2028,Z2028⟩,Z3168⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3441,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z815,(R Z4755 u8 8),Z815,Z815⟩,⟨Z1518,Z6093,Z1518,Z1518⟩,⟨Z2348,Z7014,Z2348,Z2348⟩⟩,⟨⟨(R Z296 u69 69),Z3670,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1003,(R Z4914 u112 112),Z1003,Z1003⟩,⟨Z1643,Z6353,Z1643,Z1643⟩,⟨(R u116 Z2626 116),Z7353,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u10 Z484 10),Z3875,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1183,(R (R Z5295 u112 112) u124 124),Z1183,Z1183⟩,⟨(R u116 Z1860 116),Z6578,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2939 121),Z7643,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4364,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1367 27),Z5954,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2100 121),Z6827,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 (R u118 Z3199 118) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,(R Z4786 u8 8),Z883,Z883⟩,⟨Z1537,Z6136,Z1537,Z1537⟩,⟨(R u111 Z2424 111),Z7084,(R u111 Z2424 111),(R u111 Z2424 111)⟩⟩,⟨⟨(R Z350 u69 69),Z3746,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u116 Z1035 116),Z4989,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6380,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),Z7409,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4020 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1210,Z5432,Z1210,Z1210⟩,⟨(R u101 Z1894 101),Z6713,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2955 57),Z7703,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4476,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1389 91),Z5984,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2157 108),Z6886,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3577,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z911,(R Z4828 u8 8),Z911,Z911⟩,⟨(R u27 Z1559 27),Z6250,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),Z7126,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z394,Z3789,Z394,Z394⟩,⟨(R u85 Z1122 85),(R Z5098 u120 120),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1773,Z6464,Z1773,Z1773⟩,⟨Z2813,Z7453,Z2813,Z2813⟩⟩,⟨⟨Z640,(R Z4108 u120 120),Z640,Z640⟩,⟨Z1241,(R (R Z5569 u112 112) u124 124),Z1241,Z1241⟩,⟨(R u37 Z1961 37),Z6739,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z755,Z4556,Z755,Z755⟩,⟨(R u91 Z1422 91),Z6008,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),Z6932,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z793,(R Z4700 u124 124),Z793,Z793⟩,⟨Z1502,Z6062,Z1502,Z1502⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6982,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3639,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z973 91),(R (R Z4876 u8 8) u112 112),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1617,Z6314,Z1617,Z1617⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7311,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨(R u10 Z460 10),Z3854,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1148,Z5199,Z1148,Z1148⟩,⟨Z1848,Z6536,Z1848,Z1848⟩,⟨(R u57 Z2924 57),Z7529,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4276,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u10 Z1327 10),(R Z5737 u112 112),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6794,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3449,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z826 u112 112),(R Z4759 u8 8),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1524,Z6111,Z1524,Z1524⟩,⟨(R Z2355 u38 38),Z7060,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R Z321 u8 8),Z3694,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u116 Z1019 116),Z4926,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1647 128),Z6358,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2646,Z7362,Z2646,Z2646⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1188 85),Z5341,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6596,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2943 121),Z7652,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z701,Z4424,Z701,Z701⟩,⟨(R u27 Z1372 27),Z5960,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2112,Z6833,Z2112,Z2112⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z888,(R Z4799 u8 8),Z888,Z888⟩,⟨Z1541,Z6140,Z1541,Z1541⟩,⟨(R (R u111 Z2429 111) u112 112),Z7089,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨Z382,Z3760,Z382,Z382⟩,⟨(R u85 Z1079 85),(R Z5009 u124 124),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1734 u38 38),Z6450,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u118 Z2798 118),Z7426,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4036 u8 8) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1219,Z5441,Z1219,Z1219⟩,⟨(R u101 Z1932 101),Z6719,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2979 121),Z7733,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z729,Z4496,Z729,Z729⟩,⟨Z1394,Z5989,Z1394,Z1394⟩,⟨(R (R Z2193 u44 44) u47 47),Z6891,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3593,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z927,(R Z4838 u8 8),Z927,Z927⟩,⟨(R u27 Z1566 27),Z6264,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),Z7135,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z398,Z3805,Z398,Z398⟩,⟨(R u85 Z1126 85),Z5117,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1789,Z6485,Z1789,Z1789⟩,⟨Z2827,Z7466,Z2827,Z2827⟩⟩,⟨⟨Z648,Z4144,Z648,Z648⟩,⟨(R Z1251 u120 120),Z5606,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u37 Z1974 37),Z6764,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u111 Z760 111),(R Z4576 u120 120),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R u91 Z1428 91),Z6029,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6937,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44826 ok44826)
