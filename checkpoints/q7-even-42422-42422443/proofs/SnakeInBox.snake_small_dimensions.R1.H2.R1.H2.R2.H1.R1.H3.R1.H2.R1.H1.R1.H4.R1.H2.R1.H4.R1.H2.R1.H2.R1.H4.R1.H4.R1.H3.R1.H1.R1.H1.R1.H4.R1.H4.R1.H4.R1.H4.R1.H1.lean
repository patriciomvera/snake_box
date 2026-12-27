import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def s30905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 1008898685172187176) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 936847139521822752) (lf 8523341855) (lf 8523341855)) (lf 15101206689)) (node (node (lf 122891) (lf 3359103) (lf 122891) (lf 122891)) (node (lf 12416589993) (lf 7379409283991684235292) (lf 12416589993) (lf 12416589993)) (node (lf 5436416009) (lf 8117206978352254140424) (lf 5436416009) (lf 5436416009)) (lf 1007699)) (node (node (lf 10537345157) (lf 878297596123529256) (lf 10537345157) (lf 10537345157)) (node (lf 132503030800529) (lf 8264925065921484406828) (lf 132503030800529) (lf 132503030800529)) (node (lf 6107603027) (lf 122055186694156) (lf 6107603027) (lf 6107603027)) (lf 16980353213)) (node (node (lf 33537319477275) (lf 1035937878545055816) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 936847137911209992) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 108862389141536) (lf 68725718605909) (lf 68725718605909)) (lf 3490079))) (node (node (node (lf 873787397950718084) (lf 3162463) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357631633) (lf 1008905282241953844) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738221944865) (lf 16577593424) (lf 35738221944865) (lf 35738221944865)) (lf 15503777959)) (node (node (lf 9961593105863866925062) (lf 107215269789760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4094009357) (lf 6862963500321660567580) (lf 4094009357) (lf 4094009357)) (node (lf 1679555) (lf 8191075019440519381000) (lf 1679555) (lf 1679555)) (lf 8389599349)) (node (node (lf 2080563207) (lf 1008913530458210348) (lf 2080563207) (lf 2080563207)) (node (lf 1466515) (lf 1035922480349102124) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 7674539167076483022862) (lf 1761367) (lf 1761367)) (lf 17114603713)) (node (node (lf 14832345243) (lf 1144031966183538774) (lf 14832345243) (lf 14832345243)) (node (lf 33539064504349) (lf 9396215820) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298154428528259072156) (lf 103365904662576) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3326257))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 8265006124671624773784) (lf 1080987065535823968) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 936857582130823238) (lf 106115557105825) (lf 106115557105825)) (lf 1925347)) (node (node (lf 97316511015049) (lf 878296495538143256) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524477583) (lf 9298059818845317169180) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 8191246156226359771144) (lf 6376005711) (lf 6376005711)) (lf 1135041811574325428)) (node (node (lf 1261038684137005064) (lf 954870335466537012) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1515687) (lf 8855337980866691924032) (lf 1515687) (lf 1515687)) (node (lf 14295834777) (lf 8117360104038119899150) (lf 14295834777) (lf 14295834777)) (lf 3547567)) (node (node (lf 18144022454287) (lf 139651063988344) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714816837451367415836) (lf 9530433550) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194702) (lf 7674737344151785357360) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3522875))) (node (node (node (lf 9740205152082650513412) (lf 3539315) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745419427) (lf 6346436649659320827928) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 5682227753418909384712) (lf 1630279) (lf 1630279)) (lf 1648386740367179822)) (node (node (lf 7674566190327676371080) (lf 1026927927893983260) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11216124835161333678124) (lf 8264898036627138740254) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53331750412361) (lf 7305604284502109274124) (lf 53331750412361) (lf 53331750412361)) (lf 8523833403)) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 693629112828510216) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 114359544709146) (lf 6107586587) (lf 6107586587)) (lf 3260687)) (node (node (lf 105014166282383) (lf 85771571626012) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 846775146571595802) (lf 139100905971885) (lf 139100905971885)) (lf 123710025212113) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 35736342749209) (lf 900814493138354220) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 1112511164489383968) (lf 17114341567) (lf 17114341567)) (lf 15504023779)) (node (node (lf 1206988890263601156) (lf 3506559) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12550791341) (lf 8412426952121298173980) (lf 12550791341) (lf 12550791341)) (node (lf 114912455614601) (lf 6493947543058389352456) (lf 114912455614601) (lf 114912455614601)) (lf 2007267)) (node (node (lf 14295670937) (lf 954870334661230632) (lf 14295670937) (lf 14295670937)) (node (lf 8855234388183685070992) (lf 8855247897879028072492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 8191147079233580695564) (lf 14430150867) (lf 14430150867)) (lf 8523833439)) (node (node (lf 51131384569883) (lf 1135017070347386952) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107355) (lf 990890333439754248) (lf 12685107355) (lf 12685107355)) (node (lf 68725987057693) (lf 7305703374689027883040) (lf 68725987057693) (lf 68725987057693)) (lf 3326241))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 106113677910161) (lf 1080969473349779520) (lf 106113677910161) (lf 106113677910161)) (node (lf 11806208975238779502624) (lf 16577691740) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16175128745)) (node (node (lf 96217938927759) (lf 117660831580246) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 9297933718055750565916) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 114358336749576) (lf 1794255) (lf 1794255)) (lf 8389566565)) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460663054386) (lf 8855337970971087274030) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14430134471) (lf 6936696425724523053070) (lf 14430134471) (lf 14430134471)) (lf 16175079617)) (node (node (lf 10805813389) (lf 1135030264486920288) (lf 10805813389) (lf 10805813389)) (node (lf 35738221977645) (lf 1112497969007476748) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690034719) (lf 122057602613296) (lf 53332690034719) (lf 53332690034719)) (lf 3473717))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (node (lf 1306097771362959395) (lf 125353990226020) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 12953526449) (lf 990900777659367494) (lf 12953526449) (lf 12953526449)) (lf 8389533741)) (node (node (lf 114910844559503) (lf 1008913529116033048) (lf 114910844559503) (lf 114910844559503)) (node (lf 855780697969049742) (lf 9371900838335818137628) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647239) (lf 5682236762817187397644) (lf 647239) (lf 647239)) (lf 974935)) (node (node (lf 88520954929289) (lf 107214464286772) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 9371972920119112007752) (lf 1466535) (lf 1466535)) (node (lf 123159665344664) (lf 7674737325460087685134) (lf 123159665344664) (lf 123159665344664)) (lf 3227913)) (node (node (lf 52229017165839) (lf 864774701003046936) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187741) (lf 891811142040076302) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918370892693662) (lf 8191291214212866113584) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (node (lf 15503515783) (lf 8855211858086892765208) (lf 15503515783) (lf 15503515783)) (node (lf 12027736550504451858438) (lf 6936606350433440595976) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1648386739695894574)) (node (node (lf 7674638256168252833928) (lf 878294296917508126) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524526737) (lf 8855446048566051340318) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271052884099144) (lf 87970325725196) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17114816699)) (node (node (lf 50029725442067) (lf 1008911876090232843) (lf 50029725442067) (lf 50029725442067)) (node (lf 3825541145) (lf 720650715156185096) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 7674638252865355120666) (lf 14832853203) (lf 14832853203)) (lf 3375385)) (node (node (lf 122606218076311) (lf 774706006990356510) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697964) (lf 10737836064) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1843423) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 1080958478233501740) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (lf 827491)) (node (node (lf 774704907479523460) (lf 107212853870620) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128654538801314) (lf 6420223628153316507676) (lf 128654538801314) (lf 128654538801314)) (node (lf 1712329) (lf 8117261021547782684680) (lf 1712329) (lf 1712329)) (lf 2023651)) (node (node (lf 954862087519273106) (lf 107213658980392) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1466419) (lf 7896107278036934131756) (lf 1466419) (lf 1466419)) (node (lf 7852499029) (lf 8117459182130410602508) (lf 7852499029) (lf 7852499029)) (lf 17114816703)) (node (node (lf 51131384569869) (lf 116561319755860) (lf 51131384569869) (lf 51131384569869)) (node (lf 16845856923) (lf 1112511162878771208) (lf 16845856923) (lf 16845856923)) (node (lf 12839492372788973043740) (lf 7305757417884556427296) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3408169))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 106113677893777) (lf 109960827437128) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 936845487502917680) (lf 106115691421857) (lf 106115691421857)) (lf 15369576617)) (node (node (lf 927837190414786694) (lf 126456924602470) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228259887) (lf 8855220867485170778140) (lf 4228259887) (lf 4228259887)) (node (lf 1925339) (lf 7674638242969750470664) (lf 1925339) (lf 1925339)) (lf 7852564533)) (node (node (lf 14429642887) (lf 954870335063883822) (lf 14429642887) (lf 14429642887)) (node (lf 516153) (lf 1080959576134516782) (lf 516153) (lf 516153)) (node (lf 9076798001593970114710) (lf 96766553096206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139654084690112)) (node (node (lf 121506840682637) (lf 125357412778084) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 1112510063635562508) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364451415) (lf 122058407919676) (lf 69825364451415) (lf 69825364451415)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (node (lf 2751782947) (lf 6198808653873847435288) (lf 2751782947) (lf 2751782947)) (node (lf 1630403) (lf 1112511167039520838) (lf 1630403) (lf 1630403)) (lf 200119438671916)) (node (node (lf 97317584773261) (lf 1135014318682636312) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622121) (lf 8412724189696705167388) (lf 35737416622121) (lf 35737416622121)) (node (lf 647183) (lf 7305550241306580729868) (lf 647183) (lf 647183)) (lf 206716307161204)) (node (node (lf 12416458905) (lf 900827140340645946) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 1080987063925211232) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 8191345238716696985614) (lf 1794139) (lf 1794139)) (lf 3195149)) (node (node (lf 86441664369572614550798350) (lf 756690508969213980) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399599773) (lf 1112510063769780238) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 8191246184813662093372) (lf 53332690051105) (lf 53332690051105)) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061833) (lf 8264952076524132401176) (lf 31339370061833) (lf 31339370061833)) (node (lf 7896134315035445444742) (lf 8190984947447971807240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7583965233)) (node (node (lf 10109185075051814371347) (lf 954870333990141982) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106114751783057) (lf 8855211866882985787432) (lf 106114751783057) (lf 106114751783057)) (node (lf 132505178546321) (lf 7674566187574735667212) (lf 132505178546321) (lf 132505178546321)) (lf 8389566557)) (node (node (lf 102815008792731) (lf 107215269593152) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622761) (lf 16577003528) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 8117414153830718210074) (lf 16846151899) (lf 16846151899)) (lf 3162395)) (node (node (lf 122606218043535) (lf 963857191340261406) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 792721498770374688) (lf 4362592315) (lf 4362592315)) (lf 15101321377) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652056) (lf 837765197866680366) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738356260913) (lf 16577511494) (lf 35738356260913) (lf 35738356260913)) (lf 6913024071)) (node (node (lf 918828892453707908) (lf 95667175669771) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417261) (lf 8855193845887406506012) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 6936696422425988169736) (lf 745551) (lf 745551)) (lf 1859795)) (node (node (lf 1237015) (lf 878304193461829676) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 8265096202707324796972) (lf 417811) (lf 417811)) (node (lf 14832804051) (lf 8191345237617185357836) (lf 14832804051) (lf 14832804051)) (lf 17114833121)) (node (node (lf 103914654638235) (lf 1026938375871692886) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 806232303625043980) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344076) (lf 8191246169420499304480) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3424615) (lf 4764803079) (lf 4764803079)) (node (lf 123708011454617) (lf 1026937272937513044) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 990895284127760444) (lf 12953575585) (lf 12953575585)) (lf 1080990369708572840)) (node (node (lf 88520417992845) (lf 13087408248) (lf 88520417992845) (lf 88520417992845)) (node (lf 11142112670088899641358) (lf 8855301932278463594524) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14832738445) (lf 8117414143935113560072) (lf 14832738445) (lf 14832738445)) (lf 16980549813)) (node (node (lf 31338296188937) (lf 1135014320159031342) (lf 31338296188937) (lf 31338296188937)) (node (lf 516119) (lf 9371846808334429126708) (lf 516119) (lf 516119)) (node (lf 15101255833) (lf 120955809267726) (lf 15101255833) (lf 15101255833)) (lf 3227907)) (node (node (lf 14832607389) (lf 1135033563021803622) (lf 14832607389) (lf 14832607389)) (node (lf 68723570810909) (lf 1112473779885522958) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 120960238452816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522871))) (node (node (node (lf 40134925950983) (lf 3391859) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766243) (lf 6198817661073102192664) (lf 11342766243) (lf 11342766243)) (node (lf 178126521434116) (lf 1112511167710609488) (lf 178126521434116) (lf 178126521434116)) (lf 7584145455)) (node (node (lf 114909770817673) (lf 878307490923020316) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695672361) (lf 9371972895929856196636) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 5903651734897633214476) (lf 14966972615) (lf 14966972615)) (lf 8523849851)) (node (node (lf 1515673) (lf 1026927929907249210) (lf 1515673) (lf 1515673)) (node (lf 9076653869361316282518) (lf 1112466082901360648) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 8117288053041151606810) (lf 6241869851) (lf 6241869851)) (lf 3326221)) (node (node (lf 105014166282395) (lf 954848892573876252) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472885) (lf 16577151002) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600452128) (lf 8191345275000580702288) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260741))) (node (node (node (lf 7379454317793297612932) (lf 3391869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920724719606218145800) (lf 8855446045267516456984) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646665) (lf 6493893499862860808200) (lf 1646665) (lf 1646665)) (lf 16174948529)) (node (node (lf 10403111059) (lf 1080971123556745246) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 9371846801737359360040) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 103363488743436) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980598973)) (node (node (lf 981886983818403986) (lf 963880284506996808) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416524441) (lf 891811141637423112) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 8117504225823265783834) (lf 1810525) (lf 1810525)) (lf 3326235)) (node (node (lf 8191210140627843104918) (lf 1144001176435408926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 1112492472791433248) (lf 4228341791) (lf 4228341791)) (lf 15101305041) (lf 3260753))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 18144022470681) (lf 1080956279210246184) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575611) (lf 936836691409895456) (lf 12953575611) (lf 12953575611)) (lf 1843361)) (node (node (lf 221195) (lf 3383707) (lf 221195) (lf 221195)) (node (lf 11879653513) (lf 7822131141761518780444) (lf 11879653513) (lf 11879653513)) (node (lf 1477224663142154248) (lf 8190993954647226564616) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 111830139851395718072385586)) (node (node (lf 12147990681) (lf 878300894658461736) (lf 12147990681) (lf 12147990681)) (node (lf 132504104607889) (lf 8855220876281263800364) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704933395) (lf 7305703363693911605260) (lf 5704933395) (lf 5704933395)) (lf 139104664395965)) (node (node (lf 51129505521691) (lf 1080973869248479243) (lf 51129505521691) (lf 51129505521691)) (node (lf 11585104751532957909018) (lf 936823497270362120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398294557) (lf 114359947362336) (lf 51133398294557) (lf 51133398294557)) (lf 3178785))) (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (node (lf 106113677910173) (lf 1135006071808557108) (lf 106113677910173) (lf 106113677910173)) (node (lf 35737953509409) (lf 14764703795) (lf 35737953509409) (lf 35737953509409)) (lf 127008828350631)) (node (node (lf 9961593105864873598986) (lf 109960827043851) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12685025453) (lf 7822194192156302082076) (lf 12685025453) (lf 12685025453)) (node (lf 1794253) (lf 96766150443016) (lf 1794253) (lf 1794253)) (lf 8121131109)) (node (node (lf 5838725143) (lf 1026927928967725100) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 1080958476622889004) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8117261024846317568014) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980517089)) (node (node (lf 103914386186381) (lf 1026943873429831776) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 16577036300) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 108863462883376) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 8265006124671624773776) (lf 123154966970464) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953559217) (lf 1112503470458011718) (lf 12953559217) (lf 12953559217)) (lf 2056427)) (node (node (lf 114908697059465) (lf 878300893584719896) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015240155279) (lf 9371846795140289593372) (lf 105015240155279) (lf 105015240155279)) (node (lf 663631) (lf 8117504215927661133832) (lf 663631) (lf 663631)) (lf 991351)) (node (node (lf 10805780631) (lf 1008913530995081268) (lf 10805780631) (lf 10805780631)) (node (lf 1515671) (lf 9371846814931498893376) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 8191147080333092323342) (lf 15101141145) (lf 15101141145)) (lf 3383707)) (node (node (lf 52229017165851) (lf 756688309945958424) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899516968988) (lf 16577052686) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265145767599913156766) (lf 8117459201921619902512) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277117))) (node (node (node (lf 9740205152083657170950) (lf 3252619) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503515811) (lf 8264898033328603856920) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 5903588682303826657288) (lf 56630687899719) (lf 56630687899719)) (lf 1648379043114500142)) (node (node (lf 7674638247921714299016) (lf 1080971123422527516) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11216124835161333678120) (lf 8855211861385427648542) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 62128917192777) (lf 7674539165976971395084) (lf 62128917192777) (lf 62128917192777)) (lf 17114833147)) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 806229004821676040) (lf 4362543145) (lf 4362543145)) (node (lf 8255135771) (lf 120956614574106) (lf 8255135771) (lf 8255135771)) (lf 3293455)) (node (node (lf 122606352326799) (lf 1134992877669023772) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 891811142845382682) (lf 139100905971869) (lf 139100905971869)) (lf 15101321437) (lf 3342663)))) (node (node (node (node (lf 9518673074317735018500) (lf 3408215) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 53328528793625) (lf 954857688666898476) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 12013928496) (lf 12819325103) (lf 12819325103)) (lf 15504007331)) (node (node (lf 1206988891270258698) (lf 107214463729675) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12550774947) (lf 8855148809891132719132) (lf 12550774947) (lf 12550774947)) (node (lf 1646791) (lf 6936669400828223897608) (lf 1646791) (lf 1646791)) (lf 2007251)) (node (node (lf 14295670941) (lf 1008913530189774888) (lf 14295670941) (lf 14295670941)) (node (lf 8855301943827497320592) (lf 9297969755648862617644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8043744303020015894674) (lf 7305757406889440149516) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8523604031)) (node (node (lf 33537319477261) (lf 1144024269602144328) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 990866692798906376) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 7674638256163890004000) (lf 68725718556701) (lf 68725718556701)) (lf 3391779))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954577) (lf 1135012668878323776) (lf 123705863954577) (lf 123705863954577)) (node (lf 11806208975238511067168) (lf 14899634270) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 15503794345)) (node (node (lf 96217938911367) (lf 123154966773771) (lf 96217938911367) (lf 96217938911367)) (node (lf 103365905588364) (lf 6641611578635998052380) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925327) (lf 120955406614536) (lf 1925327) (lf 1925327)) (lf 8389566549)) (node (node (lf 14429642899) (lf 878300895061114926) (lf 14429642899) (lf 14429642899)) (node (lf 12685090997) (lf 9371846805035894243374) (lf 12685090997) (lf 12685090997)) (node (lf 14967038151) (lf 7305631307199385174030) (lf 14967038151) (lf 14967038151)) (lf 139654890127584)) (node (node (lf 12684894365) (lf 1144037463741677664) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977629) (lf 936847138179645452) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701911) (lf 108864268189756) (lf 69825498701911) (lf 69825498701911)) (lf 3506485))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 1135032460087623780) (lf 1368227) (lf 1368227)) (node (lf 12953526433) (lf 999907975236206643) (lf 12953526433) (lf 12953526433)) (lf 8389435437)) (node (node (lf 88520417976457) (lf 1026927927625547800) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 5903597691702104670220) (lf 5302181903) (lf 5302181903)) (lf 2089207)) (node (node (lf 10805780631) (lf 1135014320561684532) (lf 10805780631) (lf 10805780631)) (node (lf 1466519) (lf 9298239987019668127816) (lf 1466519) (lf 1466519)) (node (lf 117661972889752) (lf 8117459183229922230286) (lf 117661972889752) (lf 117661972889752)) (lf 3260681)) (node (node (lf 52228882915343) (lf 1080947483117223960) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 936847138313863182) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 8191345257408394657840) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3440961))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 6641611576436974796824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511622) (lf 7305541231908302716936) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1974385)) (node (node (lf 1204243) (lf 878296495940796446) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 1008893186003435550) (lf 106114751783081) (lf 106114751783081)) (node (lf 1513271053890756686) (lf 6493974566855176880140) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9372081034554964132026)) (node (node (lf 50031738724379) (lf 1008913531800387648) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639529) (lf 9127223304) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 8117360110635189665818) (lf 16846135515) (lf 16846135515)) (lf 3424537)) (node (node (lf 105014032031887) (lf 810734804009386014) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697948) (lf 12013797408) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101321377) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 53330676293661) (lf 94567664648236) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (lf 958565)) (node (node (lf 918820095555379332) (lf 107212988088350) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128655344124076) (lf 7084306414808068325404) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027399305) (lf 8191047997842755108872) (lf 14027399305) (lf 14027399305)) (lf 2056419)) (node (node (lf 954862087250788484) (lf 1135014319756378152) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 434227) (lf 8265042159511796252716) (lf 434227) (lf 434227)) (node (lf 1531287651155091538) (lf 8191246158425383026700) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114587327)) (node (node (lf 10478164998020239958042) (lf 1135023667417153620) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9224227824150620029082) (lf 806222408020246540) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441811996) (lf 8117414157129253093408) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 123705863938193) (lf 1135017066924834888) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575613) (lf 1112503468981616688) (lf 12953575613) (lf 12953575613)) (lf 16174882985)) (node (node (lf 927837191354318991) (lf 131951059927051) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288719375) (lf 783712105122873372) (lf 3288719375) (lf 3288719375)) (node (lf 1053962173398220994) (lf 8117360100739585015816) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 7852433461)) (node (node (lf 7895918115861830975622) (lf 1026927929101942830) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 466983) (lf 8412580087702768582708) (lf 466983) (lf 466983)) (node (lf 15101255893) (lf 103363622961166) (lf 15101255893) (lf 15101255893)) (lf 138554573062336)) (node (node (lf 121508719763613) (lf 1135032463510175844) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 999876089398845452) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451359) (lf 114362497499206) (lf 69825364451359) (lf 69825364451359)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3154452519) (lf 6346382606463792283672) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 990906279244038224) (lf 1728707) (lf 1728707)) (lf 200119438573612)) (node (node (lf 114909770817677) (lf 878296495806578716) (lf 114909770817677) (lf 114909770817677)) (node (lf 62125695688745) (lf 8855446047466539712540) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448519) (lf 7674485122781442850828) (lf 14027448519) (lf 14027448519)) (lf 1693419988264583224)) (node (node (lf 1319065) (lf 954870335869190202) (lf 1319065) (lf 1319065)) (node (lf 1368215) (lf 630578718045208584) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 87971265249306) (lf 6376104027) (lf 6376104027)) (lf 3244301)) (node (node (lf 86441664369572064459407374) (lf 774704907478728732) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021021) (lf 10335182874) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332689952801) (lf 8117504250012521594950) (lf 53332689952801) (lf 53332689952801)) (lf 3178821))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333096279248805926) (lf 8855247886883911794712) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8486430125394151096454) (lf 5682236760618164142088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7583965233)) (node (node (lf 1237139) (lf 963877533244899358) (lf 1237139) (lf 1237139)) (node (lf 132503030849681) (lf 8264925063722461151272) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966728) (lf 8117288045344570212364) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8389369917)) (node (node (lf 837756402579759250) (lf 1135014321366990912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622745) (lf 846775145363636232) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 7674737332057157451802) (lf 14967070875) (lf 14967070875)) (lf 3195163)) (node (node (lf 122608365592719) (lf 1008893187614048286) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 792721503333777440) (lf 4362592303) (lf 4362592303)) (lf 15101305041) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516225564) (lf 864786795630952494) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356162593) (lf 13959299123) (lf 35738356162593) (lf 35738356162593)) (lf 6912794663)) (node (node (lf 1171471) (lf 107214061830190) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 9297915703657241051164) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 7305631303900850290696) (lf 647179) (lf 647179)) (lf 1859763)) (node (node (lf 2080579607) (lf 878307491996762156) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 9298113870836938735660) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 84671925010446) (lf 16443482325) (lf 16443482325)) (lf 17114833089)) (node (node (lf 121506840682651) (lf 1080981571400237142) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 1112477078286237708) (lf 35738222026781) (lf 35738222026781)) (node (lf 8265136760400524181660) (lf 8117504229121800667168) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3457383) (lf 1543626759) (lf 1543626759)) (node (lf 123708011454609) (lf 1135023663994601556) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 1112510066856788028) (lf 106115557171377) (lf 106115557171377)) (lf 126459139653800)) (node (node (lf 97316511015053) (lf 138551552508028) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702695) (lf 9298023790048298139676) (lf 11879702695) (lf 11879702695)) (node (lf 120960239378572) (lf 8191201120230085984264) (lf 120960239378572) (lf 120960239378572)) (lf 16443547861)) (node (node (lf 1261025489527685128) (lf 878304193998700596) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 93696104730989123072213014) (lf 8855446060660679245876) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 122055320911886) (lf 14430052505) (lf 14430052505)) (lf 3252619)) (node (node (lf 121508719730829) (lf 131954482544752) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 806232303759261710) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658223678075989245982) (lf 122059750096976) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3424627) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745435815) (lf 6641539518842936737816) (lf 11745435815) (lf 11745435815)) (node (lf 178127595175940) (lf 999920075568562268) (lf 178127595175940) (lf 178127595175940)) (lf 8523751471)) (node (node (lf 114910844559497) (lf 900827138327379996) (lf 114910844559497) (lf 114910844559497)) (node (lf 62126769446957) (lf 1080949680529866780) (lf 62126769446957) (lf 62126769446957)) (node (lf 13893165199) (lf 84671790792716) (lf 13893165199) (lf 13893165199)) (lf 8389615707)) (node (node (lf 101715631349897) (lf 1080971125435793466) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 639585917299965960) (lf 4362543157) (lf 4362543157)) (node (lf 6376087635) (lf 96767358402586) (lf 6376087635) (lf 6376087635)) (lf 3162383)) (node (node (lf 122606352326811) (lf 1008892088102420508) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557073053) (lf 792718200235491354) (lf 106115557073053) (lf 106115557073053)) (lf 1585320401457250336) (lf 3342661))) (node (node (node (lf 7379454317793767399558) (lf 3416479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1333096279248805896) (lf 1008889887468552216) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 5436416071) (lf 6936615357632695353352) (lf 5436416071) (lf 5436416071)) (lf 16174948529)) (node (node (lf 14161240211) (lf 107212987891742) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 8855446054063609479208) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906933904) (lf 108861046964236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 139105067049149)) (node (node (lf 981886983952621714) (lf 1008916274136809483) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864792845361676440) (lf 891787500996575240) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332555817045) (lf 8191291202118238208026) (lf 53332555817045) (lf 53332555817045)) (lf 3490077)) (node (node (lf 8191210140627843104910) (lf 783718703803252776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341883) (lf 891800691847618592) (lf 8523341883) (lf 8523341883)) (lf 123709890896033) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 837764098355052588) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 1112503467907874848) (lf 12953575599) (lf 12953575599)) (lf 15101206689)) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 12416524425) (lf 7895918118056491204636) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 5903651732698609958920) (lf 14027399367) (lf 14027399367)) (lf 2023669)) (node (node (lf 14295474329) (lf 878307491728326696) (lf 14295474329) (lf 14295474329)) (node (lf 7084346957107568115856) (lf 783720901215895596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6107619411) (lf 7674638245168773726220) (lf 6107619411) (lf 6107619411)) (lf 1139548161054572732)) (node (node (lf 33537051025421) (lf 1080973874818842696) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819341499) (lf 1112503466297262088) (lf 12819341499) (lf 12819341499)) (node (lf 68725987057749) (lf 120957017227296) (lf 68725987057749) (lf 68725987057749)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 88521357598865) (lf 1026922979286351930) (lf 88521357598865) (lf 88521357598865)) (node (lf 11806208975238779568176) (lf 14765416540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1108012517094375590)) (node (node (lf 81605370723245044522893318) (lf 109964250185800) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879686285) (lf 8264916049926136627228) (lf 11879686285) (lf 11879686285)) (node (lf 1925325) (lf 103363220307976) (lf 1925325) (lf 1925325)) (lf 8121131093)) (node (node (lf 10671562903) (lf 1080971124496269356) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950966136882) (lf 8264952088618760306734) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104422856248573974) (lf 87970459942926) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980517057)) (node (node (lf 121506572230797) (lf 1080987068958376032) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 846775145632071692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 114361021104176) (lf 1826911) (lf 1826911)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 8265006124671624741008) (lf 1135030261064368224) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559201) (lf 990900775847247923) (lf 12953559201) (lf 12953559201)) (lf 8389533797)) (node (node (lf 97317584773263) (lf 900827138058944536) (lf 97317584773263) (lf 97317584773263)) (node (lf 11745419407) (lf 8265096193911231774748) (lf 11745419407) (lf 11745419407)) (node (lf 5436465167) (lf 8191291192222633558024) (lf 5436465167) (lf 5436465167)) (lf 1040503)) (node (node (lf 10268893321) (lf 1026927929504596020) (lf 10268893321) (lf 10268893321)) (node (lf 2023609) (lf 8855446071655795523656) (lf 2023609) (lf 2023609)) (node (lf 123159665344712) (lf 7305757407988951777294) (lf 123159665344712) (lf 123159665344712)) (lf 3178761)) (node (node (lf 18144022421519) (lf 774702708455473176) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 1112485874513608718) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 8191246178216592326704) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309885))) (node (node (node (lf 9740205152083657170948) (lf 3375481) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745419399) (lf 6420241640352802766872) (lf 11745419399) (lf 11745419399)) (node (lf 12027664488512367419398) (lf 76974940848136) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1648386740366983214)) (node (node (lf 7674638256168252850316) (lf 107212853674012) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124835161333661736) (lf 8264952079822667284510) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12396716473473078771784) (lf 8117261023746805940236) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980599019)) (node (node (lf 32437673631771) (lf 954870336271843392) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 720650710592782344) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961242) (lf 122056126218266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326223)) (node (node (lf 122608365609119) (lf 1144000076923781148) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905906333) (lf 936847139119169562) (lf 139100905906333) (lf 139100905906333)) (lf 123710025212065) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 53330676293663) (lf 1008900884195442732) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325087) (lf 16577331248) (lf 12819325087) (lf 12819325087)) (lf 8634112179769926238370)) (node (node (lf 9887652997285959254020) (lf 109964249595915) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15772115117) (lf 9297870667660967264284) (lf 15772115117) (lf 15772115117)) (node (lf 13490512009) (lf 7305604282303086018568) (lf 13490512009) (lf 13490512009)) (lf 2007219)) (node (node (lf 810733705035399300) (lf 1026927928699289640) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8855301943827497287824) (lf 9297996777246626889772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1744981) (lf 8117414146134136815628) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014)) (node (node (lf 51129505521677) (lf 1008922877850550356) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325083) (lf 999873890375589896) (lf 12819325083) (lf 12819325083)) (node (lf 12839366271999406669852) (lf 8117360113933724549152) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3457315))) (node (node (node (lf 1122437) (lf 3440993) (lf 1122437) (lf 1122437)) (node (lf 88521223381137) (lf 1008916277358231624) (lf 88521223381137) (lf 88521223381137)) (node (lf 11806208974138999439392) (lf 16577708126) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 16175112393)) (node (node (lf 783713206245908614) (lf 123158389719136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 122054918258696) (lf 1794243) (lf 1794243)) (lf 8389566517)) (node (node (lf 10671546503) (lf 878307492130979886) (lf 10671546503) (lf 10671546503)) (node (lf 16443220149) (lf 8855446057362144362542) (lf 16443220149) (lf 16443220149)) (node (lf 14967038103) (lf 7674566188674247294990) (lf 14967038103) (lf 14967038103)) (lf 139654890127552)) (node (node (lf 14832378013) (lf 1035953271707844708) (lf 14832378013) (lf 14832378013)) (node (lf 68723839311925) (lf 1112503466565697548) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 114361826410556) (lf 53332690001951) (lf 53332690001951)) (lf 3522869))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (node (lf 1859747) (lf 138548129792120) (lf 1859747) (lf 1859747)) (node (lf 12953460897) (lf 999907980940656710) (lf 12953460897) (lf 12953460897)) (lf 200119438671972)) (node (node (lf 97316510998665) (lf 1080971123154092056) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365801) (lf 9298122869240100470812) (lf 26941189365801) (lf 26941189365801)) (node (lf 778319) (lf 78074720927756) (lf 778319) (lf 778319)) (lf 2023655)) (node (node (lf 10268893321) (lf 1144021519816441908) (lf 10268893321) (lf 10268893321)) (node (lf 1564839) (lf 1144024264971583560) (lf 1564839) (lf 1564839)) (node (lf 123159665246360) (lf 8191246159524894654478) (lf 123159665246360) (lf 123159665246360)) (lf 3326217)) (node (node (lf 86440483642843358226989070) (lf 83572548370456) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 103916399665309) (lf 1112503466699915278) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 7674737350748855124028) (lf 1843297) (lf 1843297)) (lf 3506497))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 1384489) (lf 8855220865286147522584) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 7674476113383164837896) (lf 127008023060679) (lf 127008023060679)) (lf 925777)) (node (node (lf 5570224147) (lf 878300893987373086) (lf 5570224147) (lf 5570224147)) (node (lf 97318524493969) (lf 6420241649148895789096) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271053890756680) (lf 6936696424625011425292) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2072701)) (node (node (lf 85232590831888008332066826) (lf 1026927930309902400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639513) (lf 12013600776) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 8191147086930162090010) (lf 14832853147) (lf 14832853147)) (lf 3490073)) (node (node (lf 122606218076303) (lf 837756401773658142) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 10738393120) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101321425) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 1135001673762045996) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (lf 16376439010)) (node (node (lf 918828891648401540) (lf 107213659177000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128655344107682) (lf 7379454319987958022172) (lf 128655344107682) (lf 128655344107682)) (node (lf 14027399305) (lf 87970057289736) (lf 14027399305) (lf 14027399305)) (lf 2056403)) (node (node (lf 954862087519223940) (lf 1144021519011135528) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 483379) (lf 9298059827641410191404) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 8117504218126684389388) (lf 14832804051) (lf 14832804051)) (lf 1148555360443547838)) (node (node (lf 10805813403) (lf 1144030866671910996) (lf 10805813403) (lf 10805813403)) (node (lf 1548349) (lf 1112467182681440268) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 7674737335355692335136) (lf 139103322218653) (lf 139103322218653)) (lf 3506473))) (node (node (node (lf 1543577607) (lf 3359079) (lf 1543577607) (lf 1543577607)) (node (lf 123708011454621) (lf 1144024266179592264) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 999897535378866224) (lf 106115691323553) (lf 106115691323553)) (lf 131956832239816)) (node (node (lf 927837191354310790) (lf 131954482741360) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3154436111) (lf 8855247889082935050268) (lf 3154436111) (lf 3154436111)) (node (lf 14832771277) (lf 8191147077034557440008) (lf 14832771277) (lf 14832771277)) (lf 16980549861)) (node (node (lf 1253401) (lf 1080971124630487086) (lf 1253401) (lf 1253401)) (node (lf 466967) (lf 8855337974269622157364) (lf 466967) (lf 466967)) (node (lf 14430150857) (lf 108861181181966) (lf 14430150857) (lf 14430150857)) (lf 3162371)) (node (node (lf 12684861581) (lf 1144039662764933220) (lf 12684861581) (lf 12684861581)) (node (lf 33538661785629) (lf 999897532962947084) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 120959567364166) (lf 69825364418591) (lf 69825364418591)) (lf 3473719))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 8855139800492854706200) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 1112510068198965328) (lf 1859779) (lf 1859779)) (lf 1639378441600794668)) (node (node (lf 114910844559501) (lf 878300893853155356) (lf 114910844559501) (lf 114910844559501)) (node (lf 62126769446959) (lf 9371954881531346681884) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966989007) (lf 8117206980551277395980) (lf 14966989007) (lf 14966989007)) (lf 206716307161144)) (node (node (lf 12416393353) (lf 963877535123947578) (lf 12416393353) (lf 12416393353)) (node (lf 2023591) (lf 806221308240166920) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 6936696432321592819738) (lf 6241869907) (lf 6241869907)) (lf 3260685)) (node (node (lf 88521357615255) (lf 864776900026302492) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557138605) (lf 12013748250) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555735073) (lf 8191291226307494019142) (lf 53332555735073) (lf 53332555735073)) (lf 3195205))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333091880732508168) (lf 8265006119719660945432) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8486466154191170060422) (lf 5903597689503081414664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974481)) (node (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 106114751766697) (lf 8855220874082240544808) (lf 106114751766697) (lf 106114751766697)) (node (lf 8265082710607389065360) (lf 8191075021639542636556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 14020088513050675216444)) (node (node (lf 981871590655615122) (lf 1144021520621748288) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 1112492471180820488) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 8117459189826991996954) (lf 14698569883) (lf 14698569883)) (lf 3277083)) (node (node (lf 7010483411371519295630) (lf 1080950781652107294) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 1112485875721568288) (lf 4362592287) (lf 4362592287)) (lf 1843421) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3293533) (lf 1597587) (lf 1597587)) (node (lf 10625756967207516225560) (lf 1080959577745129518) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738222010417) (lf 13960110160) (lf 35738222010417) (lf 35738222010417)) (lf 13208400238163494748198)) (node (node (lf 25840603750407) (lf 107214464483380) (lf 25840603750407) (lf 25840603750407)) (node (lf 4094042157) (lf 6420241642551826022428) (lf 4094042157) (lf 4094042157)) (node (lf 181425459019786) (lf 7674566185375712411656) (lf 181425459019786) (lf 181425459019786)) (lf 9224480056518695862450)) (node (node (lf 5838675991) (lf 900827139401121836) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 8855446056262632734764) (lf 1532083) (lf 1532083)) (node (lf 1810645) (lf 6493947546356924235790) (lf 1810645) (lf 1810645)) (lf 17114734817)) (node (node (lf 10537361549) (lf 117660831383638) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311931) (lf 9395658764) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344028) (lf 8191291205416773091360) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3260721))) (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (node (lf 7084274890716363292816) (lf 1008923973939626070) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557171361) (lf 936857579513495603) (lf 106115557171361) (lf 106115557171361)) (lf 131956832010408)) (node (node (lf 114908697059469) (lf 139651064135806) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819243183) (lf 8265042150715703230492) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 7674737322161552801800) (lf 1695823) (lf 1695823)) (lf 16443547829)) (node (node (lf 1261038684137005078) (lf 878307492533633076) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515699) (lf 9298059835337991585850) (lf 1515699) (lf 1515699)) (node (lf 15101239497) (lf 7305703364793423233038) (lf 15101239497) (lf 15101239497)) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 1135039060579942512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 95509714830349899919687724) (lf 9529876494) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 140202833862815) (lf 122060555403356) (lf 140202833862815) (lf 140202833862815)) (lf 3391803))) (node (node (node (lf 9740061028098481635332) (lf 3473779) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766215) (lf 8855148807692109463576) (lf 11342766215) (lf 11342766215)) (node (lf 1459221260487163908) (lf 1112511168515915868) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 8523669551)) (node (node (lf 114910844690577) (lf 954870333855924252) (lf 114910844690577) (lf 114910844690577)) (node (lf 62126769446953) (lf 1134992876326813724) (lf 62126769446953) (lf 62126769446953)) (node (lf 14966972559) (lf 6493947545257412608012) (lf 14966972559) (lf 14966972559)) (lf 8389615675)) (node (node (lf 10805780617) (lf 107214866939962) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 806222407751811080) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 103364428267546) (lf 8255168603) (lf 8255168603)) (lf 3211535)) (node (node (lf 88521357582479) (lf 1026906486611935260) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472877) (lf 792718204798894106) (lf 139101174472877) (lf 139101174472877)) (lf 1585320401323032608) (lf 3162439))) (node (node (node (lf 7379454317793767399556) (lf 3441021) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879653543) (lf 1080947481506611224) (lf 11879653543) (lf 11879653543)) (node (lf 4899528713) (lf 7305550239107557474312) (lf 4899528713) (lf 4899528713)) (lf 958547)) (node (node (lf 10537345171) (lf 1135014319085289502) (lf 10537345171) (lf 10537345171)) (node (lf 132503030833297) (lf 6641611587432091074604) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 114358605185036) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16980549853)) (node (node (lf 1286173) (lf 1008916280780783688) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1112497968739041288) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 96767761055776) (lf 68725987057755) (lf 68725987057755)) (lf 3359007)) (node (node (lf 8191210140627843072142) (lf 864783497096069160) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 891811143248035872) (lf 4228243487) (lf 4228243487)) (lf 15101304993) (lf 3342673))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 53328528793629) (lf 864785696119324716) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 990890335050367008) (lf 12953575583) (lf 12953575583)) (lf 6913040483)) (node (node (lf 1206980094170578948) (lf 3441023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 828759099802173576) (lf 8264852999531353325596) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399367) (lf 84671522357256) (lf 14027399367) (lf 14027399367)) (lf 2056437)) (node (node (lf 12147957893) (lf 900827139132686376) (lf 12147957893) (lf 12147957893)) (node (lf 8855301943827497320616) (lf 6862999537914772619308) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12470404365078758055954) (lf 8117360102938608271372) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2089087)) (node (node (lf 51129237069837) (lf 109964249989192) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 990866690986631176) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555767837) (lf 122056528871456) (lf 53332555767837) (lf 53332555767837)) (lf 3277089))) (node (node (node (lf 73733) (lf 3293535) (lf 73733) (lf 73733)) (node (lf 106113677910169) (lf 1135009370343440442) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806208975238779568160) (lf 14764925020) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175128777)) (node (node (lf 96216999387271) (lf 116561319952468) (lf 96216999387271) (lf 96216999387271)) (node (lf 12684992653) (lf 8855211860285916020764) (lf 12684992653) (lf 12684992653)) (node (lf 1695939) (lf 108860778528776) (lf 1695939) (lf 1695939)) (lf 8121131061)) (node (node (lf 14429659287) (lf 107213927415852) (lf 14429659287) (lf 14429659287)) (node (lf 11363716799950966136882) (lf 8855247898978539700270) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967038163) (lf 6493974567954688507918) (lf 14967038163) (lf 14967038163)) (lf 16980385985)) (node (node (lf 121508719730843) (lf 123158389522528) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 891811141905858572) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 120958090969136) (lf 69825498701915) (lf 69825498701915)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 1144037460319125600) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 990900781685899334) (lf 106115288670369) (lf 106115288670369)) (lf 7584129069)) (node (node (lf 114909770817679) (lf 954870333587488792) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819226767) (lf 9298113862040845713436) (lf 12819226767) (lf 12819226767)) (node (lf 6375989319) (lf 8191345235418162102280) (lf 6375989319) (lf 6375989319)) (lf 974951)) (node (node (lf 1253527) (lf 1080971125033140276) (lf 1253527) (lf 1253527)) (node (lf 1564851) (lf 9371954905720602493000) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 8117414147233648443406) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3211529)) (node (node (lf 34636831121423) (lf 810731505474502680) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 846775145766289422) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161129118) (lf 8117504237917893689392) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (node (lf 15503581351) (lf 7084324427007554584600) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347334) (lf 6493884492663606050824) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 13503584177087937364014)) (node (node (lf 7674638256168252850312) (lf 1135014318951071772) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 97318524526761) (lf 9371846796239801221150) (lf 97318524526761) (lf 97318524526761)) (node (lf 1513262256791076936) (lf 8191048000041778364428) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980598971)) (node (node (lf 50029859676187) (lf 963877535526600768) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120705081) (lf 806232303356608520) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 7305703371390492999706) (lf 14967087323) (lf 14967087323)) (lf 3358995)) (node (node (lf 87421577519247) (lf 756691608480841758) (lf 87421577519247) (lf 87421577519247)) (node (lf 7084401006900703232156) (lf 990890334647713818) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101321425) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 35736342732825) (lf 1026915282704957484) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (lf 1876069)) (node (node (lf 95118293082253) (lf 107212585435160) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266259734690) (lf 9371657643955939688476) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512009) (lf 7674539163777948139528) (lf 13490512009) (lf 13490512009)) (lf 2056439)) (node (node (lf 954848893111255172) (lf 1080971124227833896) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 8855301943827363070096) (lf 8855301941074556616748) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241820755) (lf 7674737324360576057356) (lf 6241820755) (lf 6241820755)) (lf 17114816735)) (node (node (lf 51131384602653) (lf 1080980471888609364) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845889723) (lf 999897532694511624) (lf 16845889723) (lf 16845889723)) (node (lf 12839492374438441861148) (lf 8191147090228696973344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3490145) (lf 1155205) (lf 1155205)) (node (lf 123705863938201) (lf 1080973871396290632) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 936845484885434416) (lf 106115691421873) (lf 106115691421873)) (lf 16175112361)) (node (node (lf 927828394321764486) (lf 125357412974692) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288719399) (lf 8264925057125391384604) (lf 3288719399) (lf 3288719399)) (node (lf 1925315) (lf 7305703361494888349704) (lf 1925315) (lf 1925315)) (lf 7852564565)) (node (node (lf 14429708439) (lf 900827139535339566) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675520925874) (lf 1008901982096457774) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430036119) (lf 8117288046444081840142) (lf 14430036119) (lf 14430036119)) (lf 139654889996480)) (node (node (lf 103914654638221) (lf 1080989267981631588) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 990890333708189708) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701855) (lf 120958896275516) (lf 69825498701855) (lf 69825498701855)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 1144052853481914492) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 999907976914124870) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 200118633267244)) (node (node (lf 114908697043081) (lf 107212585238552) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416622125) (lf 9371909845535072895004) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 6493893502061884063756) (lf 6375989263) (lf 6375989263)) (lf 2023639)) (node (node (lf 10805780617) (lf 878307492936286266) (lf 10805780617) (lf 10805780617)) (node (lf 1564823) (lf 9372081006510169096264) (lf 1564823) (lf 1564823)) (node (lf 123159531028632) (lf 8117504219226196017166) (lf 123159531028632) (lf 123159531028632)) (lf 3178765)) (node (node (lf 86441664369572614550798358) (lf 711654512695427100) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 990890333842407438) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 8117459208518689669180) (lf 53332690051153) (lf 53332690051153)) (lf 3522881))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 783709906099617816) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489772093634) (lf 8117197971152999383048) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 925745)) (node (node (lf 5570256915) (lf 900827138461597726) (lf 5570256915) (lf 5570256915)) (node (lf 132503030849705) (lf 7084324435803647606824) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085524113) (lf 7305631306099873546252) (lf 123709085524113) (lf 123709085524113)) (lf 8389615709)) (node (node (lf 85232590957988797898440714) (lf 1080971125838446656) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 9127780360) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 7305757414586021543962) (lf 14967070931) (lf 14967070931)) (lf 3522841)) (node (node (lf 122608365592731) (lf 864777999537930270) (lf 122608365592731) (lf 122608365592731)) (node (lf 1564735) (lf 16577200160) (lf 1564735) (lf 1564735)) (lf 123710025113761) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796184) (lf 810743600102408238) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1581121) (lf 13289021510) (lf 1581121) (lf 1581121)) (lf 1892455)) (node (node (lf 918828892453732493) (lf 107213927612460) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128655344124066) (lf 8264898035527627112476) (lf 128655344124066) (lf 128655344124066)) (node (lf 1646729) (lf 6493974564656153624584) (lf 1646729) (lf 1646729)) (lf 2056371)) (node (node (lf 954862087519273092) (lf 878300894926897196) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 417827) (lf 9371846803936382615596) (lf 417827) (lf 417827)) (node (lf 1745107) (lf 8191291194421656813580) (lf 1745107) (lf 1745107)) (lf 17114833137)) (node (node (lf 88521223397517) (lf 1008923977362178134) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026805) (lf 806229005090111500) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 8117459193125526880288) (lf 139103053717661) (lf 139103053717661)) (lf 3408175))) (node (node (node (lf 2617319431) (lf 3408231) (lf 2617319431) (lf 2617319431)) (node (lf 106113677861009) (lf 1008922874427998292) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575601) (lf 1112511165563125808) (lf 12953575601) (lf 12953575601)) (lf 131956832239784)) (node (node (lf 79724190736521) (lf 9664659467) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228243471) (lf 9297996768450533867548) (lf 4228243471) (lf 4228243471)) (node (lf 14027432077) (lf 7305757404690416893960) (lf 14027432077) (lf 14027432077)) (lf 16980549845)) (node (node (lf 18143619768329) (lf 107214061633582) (lf 18143619768329) (lf 18143619768329)) (node (lf 516135) (lf 9298059832039456702516) (lf 516135) (lf 516135)) (node (lf 14430150809) (lf 114358739402766) (lf 14430150809) (lf 14430150809)) (lf 3195139)) (node (node (lf 14832345229) (lf 126456924405862) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810925) (lf 806229005224329230) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 122059079008326) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506487))) (node (node (node (lf 22541666164743) (lf 3359091) (lf 22541666164743) (lf 22541666164743)) (node (lf 6912598055) (lf 9297861658262689251352) (lf 6912598055) (lf 6912598055)) (node (lf 6778691657) (lf 999913478498795600) (lf 6778691657) (lf 6778691657)) (lf 8523751527)) (node (node (lf 97317584773257) (lf 878304192388087836) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416605737) (lf 9298185919634883772444) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448463) (lf 8190993956846249820172) (lf 14027448463) (lf 14027448463)) (lf 2056315)) (node (node (lf 1253513) (lf 1008913531397734458) (lf 1253513) (lf 1253513)) (node (lf 2023575) (lf 630578722608611336) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 7305631313796454940698) (lf 8255152219) (lf 8255152219)) (lf 3293453)) (node (node (lf 88521357615247) (lf 900805697045331996) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138589) (lf 10335739930) (lf 106115557138589) (lf 106115557138589)) (node (lf 1585320401457348640) (lf 8191345269503022563398) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227973))) (node (node (node (lf 7379454313395251101828) (lf 3375485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333096278779019272) (lf 9371846792941266337816) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8486466157489704943750) (lf 78074452492296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1974449)) (node (node (lf 1728659) (lf 1026927928028200990) (lf 1728659) (lf 1728659)) (node (lf 97318390276241) (lf 7379535391378320605224) (lf 97318390276241) (lf 97318390276241)) (node (lf 8855378520966094717072) (lf 96766418878476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980599005)) (node (node (lf 981886983952629915) (lf 954873085252239432) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 891787497708085256) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 8191246166121964421146) (lf 16846119067) (lf 16846119067)) (lf 3293467)) (node (node (lf 8191075032088930599054) (lf 1134993977180651550) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 846775146974248992) (lf 8523358271) (lf 8523358271)) (lf 15101304993) (lf 3244369)))) (node (node (node (node (lf 1597603) (lf 3342685) (lf 1597603) (lf 1597603)) (node (lf 10625756967207516209176) (lf 95667176276014) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738222010401) (lf 13959618640) (lf 35738222010401) (lf 35738222010401)) (lf 15504007367)) (node (node (lf 9961593097067773902854) (lf 107214867136570) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288702989) (lf 6641602571436743295004) (lf 3288702989) (lf 3288702989)) (node (lf 1695949) (lf 8117288043145546956808) (lf 1695949) (lf 1695949)) (lf 2007157)) (node (node (lf 2080563219) (lf 954870334929666092) (lf 2080563219) (lf 2080563219)) (node (lf 1466531) (lf 9298167914032467279916) (lf 1466531) (lf 1466531)) (node (lf 2007253) (lf 7305604285601620901902) (lf 2007253) (lf 2007253)) (lf 17114734785)) (node (node (lf 12684861595) (lf 1135024766928781398) (lf 12684861595) (lf 12684861595)) (node (lf 33539064504365) (lf 12013633548) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811278492) (lf 8191345248612301635616) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3309873))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 8264866511433774596240) (lf 1144031962760986710) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953559225) (lf 936857586157355078) (lf 12953559225) (lf 12953559225)) (lf 131956697792680)) (node (node (lf 88520417992841) (lf 878287699444989976) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879702671) (lf 8855337961075482624028) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 8117459179931387346952) (lf 5436465223) (lf 5436465223)) (lf 16443416757)) (node (node (lf 10330428900450345598984) (lf 900827139937992756) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564857) (lf 9371846811632964010042) (lf 1564857) (lf 1564857)) (node (lf 15101239449) (lf 7674638246268285353998) (lf 15101239449) (lf 15101239449)) (lf 3514795)) (node (node (lf 1302559) (lf 138551552344184) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 12013649934) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699579551) (lf 8191201142220318539824) (lf 140202699579551) (lf 140202699579551)) (lf 3506491))) (node (node (node (lf 9740205143286557491204) (lf 3506547) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503532199) (lf 711652312061558808) (lf 15503532199) (lf 15503532199)) (node (lf 178127595274244) (lf 5239505895649074839560) (lf 178127595274244) (lf 178127595274244)) (lf 1648386740367179854)) (node (node (lf 6493974569610265067656) (lf 1008913529384468508) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11216124826914795126824) (lf 9372080982320913285148) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1712209) (lf 6936669403027247153164) (lf 1712209) (lf 1712209)) (lf 8523833435)) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 639585921863368712) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 108861986488346) (lf 6376087579) (lf 6376087579)) (lf 3244303)) (node (node (lf 122606352326807) (lf 1080949682140479516) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472861) (lf 1112485875318915098) (lf 139101174472861) (lf 139101174472861)) (lf 15101321437) (lf 3211591))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 11342766217) (lf 6198817663272125448220) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453641) (lf 7674485120582419595272) (lf 44535120453641) (lf 44535120453641)) (lf 1007715)) (node (node (lf 12147957907) (lf 1144021518340046878) (lf 12147957907) (lf 12147957907)) (node (lf 106114751733905) (lf 7084333445201925619756) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 120955675049996) (lf 5839167571) (lf 5839167571)) (lf 16980549821)) (node (node (lf 18143888236557) (lf 1026930679290298440) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104751533025091634) (lf 936823494652878856) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555816989) (lf 103364830920736) (lf 53332555816989) (lf 53332555816989)) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 900812294115098664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 936836688792412192) (lf 8523341871) (lf 8523341871)) (lf 1843409) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p30905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc07a856d108a05e4427837d0f860ef419181fa908313346cc4771898633bc14e8d571da6108478281bf10821dc477e8eee9de7003c0bc4eef896e02f43cd82e1055a13f40068093099a06746bb477199de130c6ab8ed31e0a06fc14e87711de52106210829d1baa1944420877110ea35cc3c2821b0b9a17446e984b9034a15b47774f059da610842618ef919dd3bf643a88411de53be614e8efc9da7130c7698cef9aae33bc6e8c4cd1ba133be14e8ef919de062c67d4cef99de3bee0148eb89d6b126c75a8d0e9de713347684d578986355c779817d1df63c0c6e64efb9de605f46ab84c31df607b47808f03817a12dc7164f019b2a06046b94ef39e02355c2618dcd096e02f425e8ef29e03355c26184bd053a3bec0df81ed1e0610847828d730ca202f425b884110ea1e14780821a9e0b130c14e86510ee3108424d8499107e2104422887310ea213c3b887850f361f0c40d816d042e0b841e180eb026a0ab419184bd1b6602f4058800d093238a4089850d0b2236d2781c4c31aae3b4e25e84991b2a3b4c05e84b7108a213c40d8e291b2e163c780c5cd1d393bee6ab829d1df610842618efc9dff15cc0bd4efd897a194442088750f360b8415680b3017a36ca77dcd57098612f46ca80bd096e3bce33a85ed09f1355e77d817d1aae3644685817f031a35bc6e781ed1dbd355e77e81ed1de6355c0c28cee9dfb05f477e8cef1db23bca77ec17d031606440c28d971dbe355a77dc49b1df2342c14f8eb49df333ec14e849b1d693bde02080c309f91d663e387589deb159c25c81b70bc63bba3c3c84f0f0d3bce0c5818119c13bc643a88189ddf14742cd4839907221ac4434eed8352090a775c0b91daa00340574ee9908a386c2c74ee7816602d402080e89dcb21043284ee3808202dc0574ee1831e163a76fc0f51c6d3b7602080bf015d3b6e0128eb89db303d476bc57302e93b467688dd09dab12e405c81b101253b4e6c88ed1853a1942767c02501113b362ef85c69d97128c24f8ec98d9e1b2c2e04ec7894a0b1412582909d8b021c3a7875110e621d43b8874702da00240304ec3804a0182760c38902ed3afe08783d702251dd642787749d7b14ac2e04ebb8df21bfc34e4e7b82be1532423c83f108e21cc41487710eae39ea75ccea901113ade37982a103223ad63288df901153ace3288eb18b922072757c43908960d62756c4a11d570c8418f80209d5337e43284ea78dda19423cfc8290f3d3a960f185c29ceb00a473a4ea39d4209fc1ac4ea1850a055403c41dd83ba07841ac4e9f8baa13b22e4c829108d17162e484a90b891d6e3ad88730e893a7633a84f89d37054c1234e9999d6061c6c64e9786860cfc0ff47f18fe2127274ac7d50fe93a4e014808909ce3a463ac87c70ff93a3e044875300c21d2643187489cc30dd403c48819cc22202746c75d1d1721d44204e899c9a0c9a743c48119653a160c68d6a87030c540b283809d070c541c04e8186860cfc0fa4e7f9106220273ec55f039605b2739ce73011139ee043800502d939e63ae87d590ea1f5273bcdfb0e9d39d604384591ce71d643e387da9ce3055c03a47a790d61e9a3ddc8830f7532160c38c849ca7394c1934e6f892213ca736c15d00e939ae29585c29cd305741204e678a2a1a72192c6c306c20c92732c1530219398e0ab81129cb704242cd48098d861a946f986d31cc22022701c2730676380c3c747ad84a6396a3a0c7410f590c9e1898326900721ec4014e619106219272dc36b0d86396a13cce5904f11e4e42a87929cbf1f2c434c86b10d1397639f886e9cb709e43698e598f2621544364e5786d6395636183130d4e0c9636983251ca71e944334e51882a07d20fdc51d022907de0fb834f03f5393e43a87848f9f1d043e748578be6166a3b5c86b0ed520ee42a883a8ed31da409e47438e86215c3414e4d8f921e9643d87a48f5f1d0c3d7833a906b220c41a4e4b827a0cec70187689c931b8c34e4e4782ba01e23b6c47b16f11cfe39f876c9c8b11ec6544e43863a1b2c374869c865f0c6c1974e4182ae01e271fc6dd06ff0c541bf4e3d9106202271dcc6d08f631aa71cc5f702a606b41234e378ada05d271ac6b70e0938ce0ed8e3181ea05d2717c1a91c5b00bc0494449889210dc1ac4e2b8a5611c2421c8430faf218c3eb45258d921492714c4b9005e06dc049447388a211ca713c4b10b81389604482df0ea221d43cd4e23815e02c403b8075025e1044710c3791bdd387e044873b8ea61cec3eb845a9c3b1d5470dc84f103538660a7810c9c2f0e1c0ec81729c2b0acc7074e1389ae13da708c6f30ca5022603f80889c1b03547064e0f81020282706c2a51bed382e15f80b09c1316043294e078a461a0c405887b10b11f7643987dc9c0b19bc32747a386761e8c701c8830f5d380601f80a09bff1d3c6fec8730eb505260a483589bf721cc3b84df9908e20a43ab4df7896e025227ec4d7016113ee27d849f09f90ce619a8339084d37d62c286ab0de920be418882e9be713fc2914df181fa04040104def8d9a097c1ac4ded881e1ba41c94deb87ea08342154de98d96379e133862496670d841b38b329bcb14c4093854e9bc70bdc6f0c08f0555377e1ad831307520c926eec28104fa0d626edc35b072e1092598c2db059e2cc2368c6c30da12c8636186c71641) (ReplayFast.packedGroup 6 0x21a79ccddd06193cc6019809e9d470a7c7674151853e388a0a1c14302a20d62750c0331c1d39f625582909ceb01fc3d84e6f89b6013405a4e2b8566028a711c0290111387e2a887e89be702240008e0e9bcb0acc7004829839620a46edc009013d220e159866490f7122c239487989b60134057487580661d3c6fe8e0e90e709243db486b804a3cfa431c02d1d4521860208e2290bf01fc73a485d8052387a42dc6cf1bc9216625f8f3890ab12fc79843258d4e0c92425c5ff1cdd20c60168ea09053020c73e482189b238aa30ec6c70c390e0e18a83828a471b2429147e78d9237ca36ac6c30da91b4e36186d28e1b1b14386416f810605ba0b6c08302d9028e04080a286530c4c19440a58102029204fc081013d1f461f88dda810f01fc043408b80fe022a046c07f01191f063e887c08edf1f443b747c790d61f9a3c5c86b0f151cf63e3873c8ef31f1c3bc47658f8e1d92005c875001520464188810900f20c4403477b90621dea124c85504911f9642a87e4902b21ec42c456590f6159239bc87b0e6d1ffe43d88788f7b21ec3de40f1910603c23bec8830ef91f1641487c48e73218c39c47e190c61f823d8c8730f611cd643987348fdf21cc42547ed90e62082341c8610d051fae42f86828fcf216c34147b790ba1a0a2b2c8150ac9141e3ff8506893b1fb424e47b58fd612723d9c7ef09391ec63f3849c86771edc19d478d8f6a0cea3c5c7b306751d9e3d8833a84931e3412447378f160922078c76701e1002e39b800a8e7b1cf400547398e72002a39ac7350015380626580811c0111de228847688df114423747158d961c52285c4530a15379e3668de68c4b1b343124ddf8d62377a23ac45108e911c622884708c1b115430645318d9e14c27b1c50d0b353d86062884f809a136c7054825909e2092145c01b051605e27afc48d00e93d763ea87469eb7187c34e4f598cee1cc22b4c56b0ad13d5e0e5855f013e3d563ae87e990ea1fa424e4f53850601ca7a8c4d91cd53d3e24f84a90b353d3606281d71c6e090c00a80f9086a111c05682c185820d62428c82910a13a9626e85670bca3a927a1c2ad0cc5035e06884b91e8501f606b849700f9028601f80810e8e1d743ef805f00c2027c0508465023a0ff41298f3e9e971b9c14a4f4981021d1c3ae805f013e04d40df823e9e83010c7a04f4784da185c31c4f4581a212e40d88f43854a025a79cc07f1e713cf60658f3c9e8301141ac4f3f9d86017c1b48e029e7b12e40d88f3b8056024a79bc50d1e6d3cce23d80291e6613a279cc0251e711d363e3874c9e733ccc7984f378a4204d42a34f35833638da799c7f50ea2021a798c47f09d101f60ae828300f701ec006807c9e5f1bcc2c74f2d80723b0a795c4910a993ca635a87049e4f079c1ac4f258de637622b4c5690d39211626488449e47125c03a4f21850a0d623dcc33b0fa21ee278fc1350a9d1dce43a87729c9f0dd42274d578c82355a710c21f1033393c40c4d718a9e18fc71086349aab18fc31e86090c49343633783bc99bf35546768cdf030634326aacd5502fe06346b84d559b26061c6aa4f1d8e8e1d4643a87509e3717e42794c3b987230ec1ac4f198bce13ca6f6c31d1bd9206e11487308fb3206c42787d89e2f159c2cd4f158de61942787c6051d693b160128ec49dd30b1c1ac4d59880e3c3c0fe4393863a10341c94cd999b2062c0c0818f19c933666ac8191031233626acccf3030a356224cc4990de63ba2789c6ed077d3c4618e83929e1f0d0c2274f0d88420b82785c6430d390ef626483bc9dcb06a477247a18f8e1e82774cee90ca1216642c86829e1300bc0ce80f502291e064188780877b0ef46d54f078b1a3b6677887f480cb07b476c406380ca00040314f058922153a781c13504893ad624884fa877b0ef475a86f31b693ad675a85f31d6a12d425e8e6f8cea39ba780c7550f0e087a77ec86910592036435880c9df7115432084b29df3190c320869c9ddf19d42794eed808202dc05847898f8e1e22775c42104353b960a9823e9db70dbc2274ed38a3a1662768c017052d211626188449d6b130c6d94e9d896a17ec27a4dd1896e034c7174dcd826a043a6ccc57302ed355e12682968d131a24349870499df125427d484788aa1a721dec3bd09a234d23e1c08f02191dc60cb87c301250dde1bb844e89373abc12243bd8ee20ef424d80b9098633bc6e64771877a126c05c84c3097a1dc44238cef896e38ba423c0b9108e075c6b981891c52374a423c17d01723bac0578dd3002a00340c480931ae61f0e25181748ee30ef424d80b909861dc40f187c3108b13346ea47718986126c1de80b90ee21f0e25b8605097a3a723b8c4bd1dd60a7405c84991df2374c3288417108a213c40d858f0b9a3bb224dc49b1a160a7c77d449b877a130c24d817d0ee21f0c0eb84cd1a2606146bb47c3877a130c14e849b02fa1f0c3b8c29d097a078c7728edd10ea1e6c3b880c70bde02cc12182ad1083105c17047719a1e3b6c65e449b877a1dc442081bf03ae133424d48418ee20ef414e87c28937126c24c8ed11a26211c6bb47c3897a3b742668d131db633023b8c3bd09860a7475a80c7097a078c2f78ee5016621d4156879b05c2105c0a98244877b355c6e88cef1aae130c14e877102fa21042108f03031e05f47808dd30ca2)) (q (ReplayFast.packedGroup 6 0x44ee28e859ca2730a846d051378ad21bf428d859ca26b146c2b4482b9cfe20aa899c4c509d144c614f829d19f140d63539034a25f125c2a6512d805239cc22c512b897e13a2894c03f006632ba893c03300c1449625884a30132004414a5123830a022a890c04f08e5447e01990aea23b00e4857506f85c20ef43cf906ea2373d0403c51198a6211b6236854ea22f114481c8821009a037a88ac4c30f61444e33984ea8eeb00cc3ba874ea2230a7c3378650a21f06fc2e1510d809a2082885c1ab088a0902884c02b019601d2883ce1d0b1944162a984c10fd1440e2e6859c8b4700fc233459d8b3a128c2d15101896e13da87fc4a5052d43f63738392a1f700a484850f980ea01dc12d8fea9d533aa404650f7807e119287ac603088a091a879ce9109d543c601280331d42027c761805f07fa046c166825310d543be23d907882ab0554876c32b021943ae000809ea1d31294251838902f2006c14a50e780721192872ce9508b1438e0c390e18052021a146c00d002a15b40d284b302f20a3404c50df81ea43761c48178a1b71a8c36848338ede20ca86cc0211d5609841ac50d78236082c09f50d5844a02a40fe50d3855a00c405a50d188f6139a867c4b90362166a866c6a70da53c462018f10a1971aac2c586f4a193013426d80b0a18f1aac1b290c5875a0c9a861c04708e214e403a50c18d4a04f472ece5d0da542fe1fb8426a17b0fd421350bb8d4a42721c9c171072542e61fa90b786ce1b4c85ace5f084d42ce3018548a16319cc42a50af898a13a48408e0e9eaf02047ab50ad8b9e1392855d07510a942a620a8714a14f166c2d185510dda42963d8883f0ca1410e01c855320851ea63c987a8a05740ac71850a3818a078c1224f4d83363d32850c56d0b35427e258859aa13b1b4c72f8424a13700bc0db8098a13315cc84bc19d1c6142568498e9120f1424e0129091831a021a847d07709cd42362b68178a1171dd43a24e33832a38ca844c7390ea5421e26e81e3015d42163ba87f2a10717540e084c520fa139a840c7650ff941fe3d887f2a0fb1fcc6fe8f30a0f7070404f50798baa139a83bc74d0ff941d63f087f6a0e73a44043507189ba170a837c7fb09d141b67488088a0d73f3c34e50699bfa1e62833c62106b141966fe904aa0c7005403c50618ae607f282fc7d508b1417601384cb08fa3cc473cce7908b5416e35e832ea0b3056408750579ed21eca82acfbf0b6d3c8e0ab8f22a0a71b9c788502781760a9481350518e9a0182827c5e90a9141360f880aea04f0afc04a80b1094a005c14845718ae2409a825c03f0996027a824c52f08e1373601384591b9a017a821c5570aaa009c23e846500be0474821504789a23cc26e6c50d1b9941160fe8343024a3f12821c45908b6119423385110c0e381a820c49700f540fe2ac87e89dc73b8c2088eeca07b16dc2908470a07712ac14a4861891a21823ecc7d908b1218626d804708e621842385039808e11442468820a03700ac80d4e1589a2385281bc4b9034a024a3ecc7d902b540d61b086d2a06706942b69031896617d4372c59f0b361adc372869ca05f0134816c45109162082815c40d02f140a62958544a04f190c2595025837e028a811c663204321443b1501f83823cc280ec2a50131406e0669019854a0252806c0412019405e13f8f209fd705847f55015899a1ec2160c0af058202c2809c45712d93ba61628ee8a02307c40f9835885831044160415b8ba2056a807c1bf0b9540360608e0aa0170684804c0f502f1401e3a387511e7d40160758dcca0071c1c39847c18f821a0a800c1c30abe05b27ffc5f50b313ff631286369ff7012402583589e4f07ac7934ff98ac2158c3f5c513100e1faa7fbc4ff0a46144c401880a9feb14ac26c85730bd2170a3b0c55903821d840b64ff382b2051c1ac4ff182721ee44094fef837e027a7f6c2831c8300b47204feb828a0d627f4c05106b13f9e26781c9013d3f9607a802d1fc714740ab810e8a4f149c2854fe1807e132c0e0817f1fbf027c6ff80869fbb14642854fdb8066017a39dc73b010d3f66148829504b6102c1644fd78c4211d2306c24d0c193f567e48e009fa70aec1484fd1899e072c0514fcf821a1afc0874fcd8dce0e4a76ec1e309ba3b727e5c51d02213f263ae8fc78ea202227e2c10d021e3f0e35f832e9f83105c1724fbf8fd2208a7dec577072205e27ddcddd0c793ee63a781179bfa3df2088c117001e04427dbc15f048d3ed62ba869c9f67061c2ac80871f631ec43a74faf83ae3dda7b9c1d71ee63dda7d6c50d0a42151a7d5c6030e653ea63018fa78e661cc47d2c6e30e293e8e20786e90e293e8641d878c9f3f02bc02483589efb13447be416f8ab205ba0adc5530b1905260ad81489f3b1d640434f9b8e9e021a7ccc40b1e213e5e3a880869f2b00bc08a4f9382a63e46301854e9f1f02e4714412d825204b401047759bfa027a3b0c7750ec2027a7c6c6bb0c293e2e1918f089f13011c0104f878a5611ba781c4171e053d767ae845a9f0b11f422c4f839e8201ca7c0c2a501213dfe0d480909efb00cc70a4f7b8c0615327bcc815106d3dde0ca8e309eeb14842354f7389520afc0594f718aa61fc27b7c4db009a0ab405a4f6d80220a427b5c44d04853da642886629ecf185c383865e9ecb15643d84f3f804a) (ReplayFast.packedGroup 6 0x20c41978e1710c614bc0ea813290c7011c41888631bde1b3c23a527981ea385c220819521be0e2415184b1246e0a541f3829303aa005c008832b21b108fe300815301ba08fa791c02d1e4543b60ac90ec83b306540ec923708060902410c4511041422618c831700524224870443583b210d4121527788e200b422880f50ada38dc0bc8021025e1034131883106b149d607a91f2a4e717942cd5271891a39027b1d1951ec6438239ec4c501020c6418b80330902009c274873d0ff93b7e0d08ede87830c5418981910de60f02937c039229549b625f847f231d385e0cc8e16a4d70a8c1c282bd051d49a61c282929cdb00b47365267805a030c0208f22a4cb3fac03c4fe382ae3f8a931c29f23ca3a449025261808202fc736525f89a611c292ec01f052145fe067917ea4b705d425480ae8fb71f4c3ed8dfd0e9a43c27a4c0331e91496607f802089cf13042e784e6a4af143489652558a563a92922c4c12489494e0198fe6908f114c4235251897206dc01780f50ada3c2408785a1249f1ae41b9832ea49b067407a8dcca49706740324f8789b214ac7c38f670b89492626192478cda13a2263c553098e1ec2719c5731c6540f6267903ca0fb131483e9078a14312e485052458ba6139a921c6791e3543de23e90f6a48303d40bd523f8cf2037a91ec4c520f148ee267809ea0a341443ed52398c0213ea80ac5532029477e26a91dea333173c88a8817233148de07a8172a46b14b42e152338dba1bd266fc6b1064d336666c8cdea46316b40a0522f8d4648b61b586d2a4570db4586520f87f6483a914c11d027938fe3dd8e3ea13b1a9c84e52278d421b4a912c6ad064d488e3538326a4430dbc90fc6b9065d487636c870ca43713143bac7751e7d486641785daa42f1b4c37a92158ffe219a8ebc4d123ad46b68408fd0a16f1a8485b4e778ab246b473b808aa4271c042cf52118dc21c32803c0250066401c030520f8dc216bc386520d807600f43c5520b9cfe1e3a904c8ad00411dc60eb81970ee2024c00a849f015d37de0678df6a40f00b473850638e2607942e34fe3805a418c7f15069814641a41705205831a022a901c5cd0b8d480616f836305c147fe1538b0aa3fb0a6c0c8808aa3f700ac02080b71e4501ce03a863300e543762b690dca3f314742a751f78e061a72760c56d034e3b0202dc05b042d47d61ac8ee9070a0a3a8f9c38902e5437e0cf90dea3e300d402e51ef833a38b28f6cf7d056647aa08bc1170fe5454e2679152a3d741a416f51e9854e025a8f3c1bb097200bc1538098a3cb175427551e386f20a1a8dcc03908fe46e28f0c4db009a21e423881bf0a4216da8efc5ef09e946e68dc8854a3bb0a1403d51db8ff6214432f51d989b23e1a8ebd1c71c1d47562959178a3a7011c03b51d1894a0a5276cced90b1d473e2578020a39b41fc2724e7d854a39f2886c4512219472e01d81c5013d47260ab807aa117422c02f51c78ec6214433251c58992463a8e1c4d11c1d47062698489237f011c239519189a646428dec28f003605e28ddc4c5006613a48dcd07700c146de23f885520ee3cb26fbc02b1bed46d60d582469e7712e40d28f3a81f303e40ea8174a3670a9c0d78090a363063c77551af833e01928d6c18702d9387670e808a845702d411580b0a357078c29580b508ee171415686170e0e199a8d4c5cf234f130427551a58de63aa28d1c2550c0f181c30e51a1898619b4275519f87120a4a8c9c4cb2325409e26184e89edb221c3864e7d81760afc7b68095001a004473e80b09edb0afc24f84a51eda409a8c2c42105c9430e249802b019e134c8619184a33b15640c1816ca337063c2e891998aa63cba8cbc02b054e37da87cc02709021162771ceed1dc643e28cac02908b140f62a987ed1bfa17447f381c9006240f28c9c7dd1bfa00fc87b809f0a42443a78dc4b51e35464624284f4a31f00e4233518d853e02227b1c17d1ec5462e25a884a848b02bc122804900963aba8c4c5ff09f5461e2ff854ea30b12dc24480cf09e93e762c78f9d103d460e06e84faa053179c814450b81f6142a8c0c0b903c621e2883c18d06bf441c045433586be04f20a0c1230fcd04ee0a08335027545fe25b8f3aa2fb00948b94fd780a23f5a7f4c04f1fd142860d290a0a2f720a43a751438cd6450a8bcc56709b217028bbc481006613143a787531bfa1d24707809f00c2452c08d83fd04a60da47255175830a20a28b9c033098a423e847805ea2e3124c0ab854ea0531214814516f90b615128b6c03908fa017a8b5c27322d3396436950cd8cf213ca194c3290f4a43328b3c4ff0a25433643390cca2cb0bc4148475b80661314798875b2295403e383900ea2c705fc8705161809a136c238515f8902139a8aec48b0c7d456e261867109d145662fb90cea2af132c87b5155898a139a8a9c1cb1e6145464eb89d908ae27728a7c4d7015d2c3635286d2961712e40dd8098960f28342718a08954300cc845806083f70c6c19081fa953f0c6c5508b0716160e9c54f4b0795420e8c1d08aa895430c7418d8b0d160e0ee4550514d8dfa1cca8a5c481004e017a8a4cbbf00662db27cac31b06423e528a3c1b3228b1c042ce48299bf637f42678828a2871d443fa84e8a2830d7c08d90c0a27f1b3c2a4513d806600fc635473b80521cea095c12b0041))) (q (q (ReplayFast.packedGroup 6 0x30b41538f3b0ba630548d88c289dc72e8c0b0c1611b4a058498e9321092e3b8a990cd83005602dc24f84dd012a0a641538dad0cde38a498fcdb91d6636ea771cc1d1dc53efe041855f1f7e449298ec16119f94c6e2ac9114a333154c8cc5303875a0c92976cda91ab64bb4981531986420c6c08953178baa372a98ac005233905868fd8160a627060c10c5275836a02428eec77323393fae016814501e6043a0b0c16119ed3b363088f7882c333a40b084bf0ce64ab43fd87f30f3e214498982ad1e1a33e43328707058e0b145cf84971fd647747668cff25ea336c0cf92749d9b3b0466d808324824454680855109ba3b328eec0a923ba4c42989c64302c212fc33992ad0fea3bc43f9849726263b9c25484dd1a02174c9208cdb262a33fc8cd90df19f14c5676082ab226217d45895313892e12fc95687f300823904418827f26232e7c9888f270106336a988cb9f1e4e336c95c90111a014c3e0cf8178a61b04941ac530b80824c220b0c16119f53c3614e8f0ca4cb125c9325309892e3902983c14501e604ca982c1c3175121860dc859a82c301042288161016e00ac7558860a5d73c9c76f416199ee123c9758160a0cf123c418906708e54c0e26085d309c93d0e7a18e6ea5a316fc3974f6f837e3dba738c1ed1d812ea60c08eea970b104c202872e8c87190c5d48bad16fb2df45c2847d18852df6240847b16f92eb626d92d09753190c23c8041175239c45d64ba98d9e1b3423c804108ea11ec5d480b71e453c5614e8f14a5f3115c2c84c3f8cda469a321c64325f22eac9818b8108fa30fc228804d005e3aaa981c479008239c605b802b1ce14be6240847b16da305c975c04108a23aac0158b9e8c87190c97592f91c894c0623e8db29a1b36b468692ff853a4bf637990a58cde429297dc0f301ee14c2722cdb308fa391295bd2b70bea1bdc37e8e672141494628e9250a5f347ec9758cfca5ef069c2fa9144a5eb020c2ac91e525e744543f952038fea21348d092030cc94bc62578296a4071c1c90152eb88f6120432192eb194d16860d2856d0b414bae8fd92eaa5df010479152eda4821fca975c47b0c8633ea874c0832571190e026864319fa40b487447038a3a1c0a874d0e91b494b6696c859aa1d343a46dd52e981064ba2892c1c30abe16da874c4db08f20134239861f08e214842288529099a43a46c191251b72358404181c320a9449689291358532426a892c4cd0cde12e46b080830386157c92087e9107e208c32885b70dda173489a50e9a0663bcc6d68d83053a19bc6dc8eb3a3361bcc7594ef3854e0e240d190e9224a3bcc04c5135836e44d2974c55f20ad4b9e07a819d021d40ce25c9032a0ab154c2e89054a56f12e40d292958bea44d2920c083256d40c62b992408c87136c23c804d08e6185c2408643252a40c465152e58bea4282818c48108f20134816804d09b611c4239861f0c2e14842948cad192a130c33984db08a2174c8d387fb0fe621443f68663055a39bc0df85b70aa2157c2a98c87206232aa971c40d03f14a5602680e918ce318c864866f098640b4156929518e140c625c81a52061190e26d84791dc633dc0b0c04d205a136c7718d010ce6130c26d8ee3009a11cc310861f0c2e11c42908ce90ba614a48d387fb0fe6476c42887ed0e0e198c1568ee7037e16dc2a8855f0aa6336c67f8f270bea05842a7851b0d3a190c1c886f70dd54b864188ee8a5bf3ba477352dd880e113a771c041016e00ac77152db833a48da40cc18f0ba2466c40c8eeaa52b198c94a91a68e0744d42cd87030ad14b6689a86fd0ad144d62cf91350b39402e2b6900aa5af0b0c059840706154b560c581911b354b4e92081bca09b0124826458f8ab2061c2c742c180960b02968c6cd0d9e013423b52cf818a0b0c0f080aca59b15642a98c92a59712fc2608cc0a59300a4963d06d09d14b16240847b19354b0e2de85bf0a914b0602481f10a5a03cc0a38132a57f1b3423b52bd998e443465f52bb8992439a95cc4c1256f157c3d852b5826a09b403152b386420c740bc52b19b0a4abe0c38d52a55b11ec27452ab88f644aa74ac6711d294aa62f385c6a54f15b486f52a58aee3ed2951c0411cdb02fc7364f99852a3e6414852a183da3b7a8d3c5d3234d3a5626184ea89db116474a84eca53f006c0b9529d8fea46a294dd0f3010d3e7e26e81e3016507760ee8f9ea5331b3c0978358a52f1b3431b52958fde1fca944c02908f64a24895529388b63a542735291a1f63a448f251a5854246927abc4cf1ead42ee1b390ba8ec3060c3b04f6581063d926f9c4c51be539de0c38e76851b12e414650ef897e43ba860c36d218142e635090b8910719bc4414eb780fe3ada1e0c2a1078143de26590f6a0c717c4831528f8d461b4a891c2a12245488e14f913882ab00b40aa50d588224352078c31901e1092618b82488e6f0c5c39b432586260c92910c36124451dc605c8770a4230fdc90e45a38996168a8cbc3fb2421451e06791968adf17f48a345278ade149a84dc4b9213519061ec92208c1b1904306528d833e48da945c4e925133a5422d5287892e18fa942c1a11fc94a0e206812503f949c60239270a50315b40cd859ea4ff1014164527d8cde198a93dc5530b6d385e323866290c7196c2dc41d5808e12347208157005a03d40ca8fcf021a) (ReplayFast.packedGroup 6 0x3594752c6731dc620fc78a8db092f71bb4286859c8fcf00ac24b9260843b01943f3821c9027405c0a4807a8fcf120423c87e718ca013473647e788f24a8c71d47d99c66337210ec21d19ed1dbe0d6810e843b130c3b7804d19f601943f3821c8edf130c10e80650fb219cc27487fb0fe621443b787e72482204c2e7901519f6122c301897a90273444672887b03ae185c7a147e78ce613a43fa87d521f214343fb87490fe61f74873926f0a4204d4859476f8ce613a43fd88510ede1f9c68084db0bd646aa3f3c7f31a22344c7718e3319c11dbe27487f50faa43e43fb87490fe61f7401382012372439c93787e704e20474409876f02791f6610e80651d4a12fc3ec925519f53a9633985f709d21fd43f98e8b0faa1f7487c850d1d4a34049208cdb03ae066c760859d22623a9a752cea5205e14848738cfa9d3f14842a4487b89b621ea3f3d0e724de04743f34e218ada03e210ec21d18c9381e2748dcd9dc61fca6dbc4c1215934360eb8f3487db0fb414483ea8fb31304680479d8e021cca321c27f092e4a642a6421d80ca03ae05f92ee816f487c08840658c8602dc032821d01d636923bbcef31ad103ae0758d828e971bb42ce43c383863432079c1bf1dbd03ae654879d004e36ec0798dad053a10840758db92336063c3798819103a1f640e187c50a1a35847c583c281d736b4210802f0a3a06dc9288d6101d61d1c3a587730f0e1dda079cdbb1842307401391e71b7217446db87470e961f543c384590a1a3bcc0798d61026a070c9894db78ba2308460e80271de635840e181831b9a1f6409a850d01e51dde0e181811b6e40020b6c5d12336063c71040eb8842070c2af81811c0e04d4088810f064603ac0b687771bf61f143c183c31dd61bb48814e078386017c10b80090f0a1dcc8004dcd8306017c10c800923ba1e126dbd005042d34360c082168f3b1e749258d60982b1f7482187b08f3b32a40418ef51b72156460a87d317b21e7260ac5590106009c22c850d205e36cc60a8ba90e8d30566d9803918423074013805f026a03cc6864bd989921ec25d4c4c90fd11e768178db28e1714442878e068a4f1e1c3ce421d80ca33f20b0c48b23c103de28b80f680cb02dc321816109860194651821d1afa491c3fa8ef10faa36a433692ed0a4e369c8cd8ef31b41149e87c850d25c908766be8ef51b4e19b497a924b1ab501965d4821d0a4e36148ad87f50fe61fdc3ea8ee30e92354c0ce80f5005e01946e690091b0d149e5d4821d0986456c3f985271b02013426d8beb17de40b42458d8708e6490430f92b71aa5149e8ad87f50faa43e43f9850d0fee1d243ee92bb24de0c4629081350bea152207bc0f70a4d08765d4821d0d9e2eb43398c19216212fc3fa87f71d161f543a490f924de143409a85490bea30a478a8c151de64bd45ec421d97520c446db915b0ce61fd43fd87f31d1621443f6821d0baa3c5426192f509b60134816848b08e211cc29086170cc60ab473781bf24f61c266b286839de636c210ec0270fea1f5422d861121f21abc2618c23184e1ff43c487f30fda1fec428879f09b60134339902d091636f423884730ba6490429086171ac6476c3318ef30e161c2415682af1b5e39bc79d821d037e09c409b85b70f7214043414db797520c443398db721623a7c6da4db797520c4476387f50faa1fdc3a487fb0f3e3a2c77887f309863e546db8db5233649047764f958986009c22d90f90d5e14343ee8673007246e493790e704e209bc09a813720663c5497a802f1f2a49346ae4f95836a3e5407950338d9204d42868c23184a459c07988011b5e1ebc1588f0c9d8f1fd4745867309863b1c6da8f1525ea3bb66d58ef31abd3b1e3fa87f70e921f5487c84c30a1a1fcc3ee926f21ce04d4290904e81e700bc15381b5013204440878ec70656006c07991f486230c448ad421d88423c347b7821c8e870a6475343118fe61fd43ea87fb10a246145d4802708b6184487c86af0fda40bc26d804d08a219cc2bc848b08e211cc29085290c2e187c261865f0cc61b141568e6f037e3bb42e991250e1216dc280851310021d0c188903317a53bb625c8c2b036e3bb28c2cba90fea1f5487c850d0ffa1e2477a91851b6e426c97285d3054e357c9828daaa30b009c3fa87d508b6183c87c850d0fe61f7425f918f0c2e12e40db8f950c1a3bb2804c00720293cee339829d23093bb628e85f525b12ea65d48c949dc7020c98d4c0d8b9e32825d4c67322b61fd47458ba919563c5465284c325ea3bcc6434ba9a2b61ff43c4909b1dea147465692e50ba6321c0e18ba9054e3292506c19d201105865d1816119ed0b163eb87f7249105866748673016e03a432184c322b61fcc0b084a909ba34042e9924119b6437c155913119f2283475985f519fd058632180b718ca456c3fa87f70e921f5487c850d0fe62e7c0748161002a003401880490096452c09a8113058a4c4496f42c586560dbc155913119f210845034161a2b61fec3cf88510fee1d2426187f30ce602c405782ad058a4c443318f0d0c2e33e40b0887b19f5058601391b924de09b409a832b087e0dea05bc161184205843218ee3181a2fbc2618673005613a43fd87fd0f3e1e2405b82ad1e1a305477982a717b22c2c97a8c28816f00ac05b835106ae010477680ad093e13740df809503f2)) (q (ReplayFast.packedGroup 6 0x3ae07581f100f6131c0324e6d9e4e39ba263c48d09b60104239862108e214bc81c8bad183a131c014918d1b761d3c98582851e4e1dc610e8d60898f4b8473741f183e21dc4032807b0b4a2114014918d0e9e01fc6d984c7248236e476f8d60905714c42a5477182ae07c40328029231a1d3c03d807f0b4a36cc2638497105636e20f8c06500f607c402a80851b76137477382ad0ee236ca70bc5e90a5a44ba0f8c04100f636ec0f881f31c2e4c22415c5f51055385e60e8c21202d1dc6014918d0eae21443cf85c9053e19bc264866522224804170866305be484430d920b04ed15762ae87b0845715b40bd407b8456120403d8771194530d6336807f01121d5c3a7875110a244543fa865f0b4e13aa3b8c22b08f201047368065045611e403d8f030ee230d43a887f50eae21443a784c109b60104239861700fe19b47b44c359afa00a4044808709b601042398621175a43ec0bf8c0b2446369c70b8d5a8ee3136c23c804108e214a4297847320722eb46c7866d098630d43a887f509d647942e687711b9530d661a8473005243ec0438dcb02fa05fc93b8d6c9e0701ec1158ea588f6368a03dc67100f5343635a8614905744bc2a7812f0fcf1424298407b80ca08ac23c802900fe3a94100807b009a136c2398617053e46343ab874f0ea2172442887f5098613ac3f384db009a11cc30b8f028fcf44547bf86510cbe1b6c158857d097b1c3441585d680f70194115847908f63a9403d8481005246343a887f50eae21442e4874f053e2dec5bb807f098613ac88a8e050b9a194436d86130c2215f465f84bd1982169c2ad86650cbe205415788370c0d12f62a88b7b16ee13740f192030b8e0ab415787070fce197c00a86071a1a20dc6468561102901ee01480bf02ba01ec13684bd21920ab414f8e24897b09b40ae80bf008200a414f918d0eae1d443cf87f505be0ab405880ad097a078427585cd050a305c3214ea580ca08ac23c8029010a46343ab88511d4a03a47a1804d09b611cc8648617055a3dfe26186629e873a94115847b0902329a752c065005246343a887f50eae21443a7822b08f201fc0208ea509b640e423986171e86361c2608f699e0613aa7a1c4c3005246343a887f5234e136c23c804108e214a42978473207213ac8f285cd0ee236f2781d1150b4e197a752c065005246343a887f5045611ec23c8d81098646848f285cd1b6a3a7e0ab91f89c2f15b402081a707123b040bc8f2703d6003c14292648ee3055c28e9118845719b411544ed8a9e4ad431f422b898601943b88ea509da3c0c74f802909d21fd43fd87d510a2465422d850d09b6013443d848b0c2e385c1568e6f219208ac79dc2250a9d3a7e014807f1d3d13b6276877119453c0e26192c89d8f41b48954ea58cda130c03284ed0ee202140748ea509d21fec42890c9055a013443d86170cc53a96014807f19463a7e26184e90fea1fcc3fb87510faa1f743a48087232a116c30987e90a02160c6d18dbfa36e49b4937836904aa09cc28988070f2936de0a1824099770dbc1ac48aba4ae153a276c0eb0cda01944558771005240e403f8da91afa130c2e9924525da3a4c27687f52446143488292f71b4d22ae03287711b4619b445584bf00fe44ac79987f30f6215449118d7d02fe437c6ad48ab805202243a887f50cda44aa3b8c065005219cc8c687510fea409a10ec4cd2481019610e80650ee202e43018ee4843b019410e88ab03ae3582455c771005e01943b8821d1daa36e46d285590106078c05c81a901220a648d98dad0de636ec26690a4904f06a408647e789ba078c05a4771843a33f20bbc199096205da163c50d1d3d0876032821d058e11e4240847b0fce02e43b8800d00563d0c8438caf191232d443d90c9010613042af88268ee302e43b892611daa32246578cb30106013426d9181219211cc96684c3104f0ab430b866d20ad1f9e017847b090211e405c877124c23b5426186730fce329c02684db10f243242388473037e0ab42908617236632ec45592cd0b9e16dc7b4882691574ba464847e78ce63b549308771017216948c092bd191a46cc7718cb7107e3c52163c065043a1f9c01782c689cb143487c42c791561dc476a82c71b4e19b46db87f31dc6356a163c771115602e48d98f030cda130c76384e50b9a0b1c6b68dbf1dc61bcc41f865105323dfa163c0b909ba078c843904d1f3e3cd402582c718163a92781ced51b4d3b1e05c87f31dc635b40f185eb1dc922ae017867301723b1c26084e90fe63c0c2e78553222a180c4554f039daa1dc49208d629d8f456c79d80b923661dc43398f031d8d3cee2618ed50ce613a46de8f038fee1d243fd879f0172078c2f590871f3e3cec01882ad0532452c78182e09f1714840df927a9e87003400780b903ae065c92d4ea58286126a11ec0af002a04341b7823c8937180c24d47e780ca08747528ca300ca1f9c10e4ea59f163a942618f429d4b19cc05c8edd00563cf43b89261091a46cc7528db51b6e1fcc7718d5e9d4b375c7528d769f1712fc3f38f43805e02e43b88ed523663e2c7bf4cbb9976324c663829d1e853e562ac90a49e7702e404a849f23661dc40f185eb210e005c79d4f8b853232ac6438ca51e87020c2ac92fc9e77025425184a50b8e0a543748f989e6b1b3c36585c49dd70a7437986549d8f) (ReplayFast.packedGroup 6 0xc3c0058ca89413122c504400b861e34dc00582cb23610c3e014830f22063da423480290542325465284c500fe19b489985a98fea1d443f480870aa205fc8e9430f859600a403f9103098a00cc73c830f23563b3c8968e931d1e0da43a7875904a609cc6fe87f10f2a027c2bd882f0b52082c2eb430fa2060c3c042846901c20a8414c84c508d200a433b8f5d0612110c1368d7f200e2a84101820722a9080e26287f50fe61fdc3a88dfd0e923cfc79882031fb5440e187808508d203840148f690532491c185c67708860c2a7cbc67706110c3e8ae830f19520ab416580291a6e4b848d58ecf0e9e37f47009102861f021423480e1061e3e5c63b430fa2ba021423480e100523da433b82ad1cf20a649238d35088645ac187515da36e32a48db8677005234dc01992e91d9e21743a9860f0e920184136915ca5d346dc970c00b1a6d3e5e01484690cee32547b482ad05423294221866d145244cc8ee87f5040a3e5a8dbc08508d2038433b9087891619b4517400b8596002a73cc029098a39e443a808888d311a484386770c06113439887330dc603147cf8fa71f4642a496780b3002e12ac14b516b8cda46da843c2bf08d1111e0628f9f058617ac0f18f35210e012c26e8446a1470dac8b544478286077422390a2a5bf3dfc42887fb249146de13691b6a5b3160c22c52bd818a0afc7cf52b7869a189295ac1db1ea14a9631f846d0d7a0dea951c6150c7549e600b801100e949de03e8ca4a4c3187c306525b90d6021a92bc6011d3549562fd84b50b3d422e019908aa497437c2569278a48f0a84699520b80fe480e9799248a3eb050c2a6400b854236b460f8c1b005201fc268886b010e43c43ea87e908b6116428086130c22002a878c7470eba43c2005c033183e306c3f4855121be35840b381690ac62a8400591e18f6e094412451dd898a44cc84080a2816f054c0d6851d016e39128edc48b145d474e86f8c86a36300a47678c1b183e21aa8d5cecf1e3a3f6a8d2c7f51d1646028cac6cb0e61461626292c69b33076c0cc83891b3121ae26880330e9e1d4c6fe8749013e383c435805e8487090c123512b9fd22082121c12504852dc63ac8e2288d301f42348b71225544ee20a8730a25719dc8958ca901ba48e2895c49119513e1e653848719512dc62348677089a01fc89d847908f644ac262918505422dc46538ca50c061144399870119563e1c8719279190d3e1e33687570e9e214480a8ee3195a321c0ed8f86a30b00a404487570b92180c39986ed230319b4328514d8cda193a8a2d0b10e6544ee234802900fe44ac262866d1ed213a415087f5194a1d443ea87e9010e116428685830ade32aa895c46918ed4496952817a9ef31b7c7bc51198cda1434872d0e509d1432624791d28fb700a47b4460983224692234c07f0c0a11a4304848108fa1f6c01990c9054236cc6dc8c211b5a180c22891190e9e438c93c8d60a23313446fe90150f62027c6dd8551037e3d42864c03308fa120423c8677089a00a476787530e92180c39887330dc642c4136805d026a153c7bd8e351b6606ac29590a9048142c623686b50c7d417e2c087b08fb7182424086051a6d18263028677089a00a4304905f05423d746d68c1b183e06ac26890b10fb61162858c50d0c06054c120873121621cca82fc03300523b3c896874f0ea61f743a4805f026a3da428686030a9e42cc245852122ae36ca304c4690c0a01fc69c8d3724921fcc80a8ee31a7638cc68d44698c0a19dc22685fd08d20a84304848120bd182623482a10bfa181433b844d0c12417c7aec033053200a473c82ad060e09b48dd80610c8e3d7282fc79d1b5939e60198029098a42bc75086471cf1182623482a10c0a00a469b8d33249215bc3fa85bf8a1a417a234c60508d2120469b803308f200a404487530e9217f433b844d229a1cc439986e308da09b402e81350a9e3dec2cb82410b7e42a2236c63f0c7a182430a44698052022442e912d0c1e43243a98749005200cc02f80610a1a17f43028677059609b409a80330e9e1f7485986370a42185c234846d0ea21fd4924910380661d4c3a4874f1bfa30f462084d1013e3a84435c11b07fa0ad443550c9805202243a887f50c0a492469b50b1a5861b8c85446058cee181406e8eb4a15b129c25084f8a0db056428f854e9ccf146c733504f809a11c2826c6752311410e36286c70cbd40ce2b681a70b3d402633a863ea00b10cc800c7130e613fe633a85ff09d93b4e25a85f31da53bbe25a85f91ddd3c2e14b8d571e153da63368f4389864b1a330d1a324221982402c1a10b3913fe0dc914480f715647fc406580f601946d240eb900a04e43c9827280cb13fc0268065005203ac14f918d0eae17243cf88510cde4444376887b0c2e3da415682e10cc2105c7a14f6989fe40bc0328029231a1d3c075807b1cde075c3b88dba9e871c1c301872e9e5b180c39840eb89fe0134075807b00ca00a404280e921920ab48c6875710a219bc43d902f0c2e198c2668dba9e0714742fa91189c8b17dc89d4873862e21ca27fc065005246343a987d70e921d3c3ee87570b920a7c075807b00fe32a4722885d225a184c3088db31836307c95d84c917b2444427f8c150db61faa773c1530bee06b42ce82410c8204423b7c1530a3a1dba263c6530c1e18d20f8c47d1e59)))) (q (q (q (ReplayFast.packedGroup 6 0x4948354b4b83824672238c48f08e12bde2b990de90bb00c49844207840e084484547918a5642ca2c1c5830fd10dee6428c9e8183125c8e440ad815a21743078af7001502b60058283053202b406082bf1f2d02b623480ad0542002c141837b1b5a036c33c84950f210dee1508d7f248e0dec0be817f031a35747f28dae9683030497740ad801602b442e860f15ef0a0c33b9286870b067c718416b850649c2056c00b02d60104060829908d2403415f84ab09ba02b48cf8291052600441c281f9024a3d4a54ac67b23111fae366863c82d7002c0b580db0cf212541418791a1621e423cec0db092a0a0c8e44791945e1924519443b88861e721bdc029010e1cec3a886470fea44ca0b5c02908d2002c0b5837b00fe10ec043873b0e9e1d4432387f5204e34dc6dc84d10f6215442ac90df1ac110ee14c817d02fe06343f580f11ac620041c482ad246e06fc33691dc86f70a0c5f78beb2612055c00b8045008649ac1ac8251865610ec1bd416b80160a0c1658579037205ac1288029010e1d443fa874f1bfa1cec30886130c8e015403f90271a6e307c60d80f109a23f840e087b11b66028c2b08563091e0ad440a8a950f2209d2128c57902fe1fac078817f254e002c14182990cda44cc3f98dfd15ee357c70082ad04a12bde0dc8283091e3f8a0b5c1b908d200a46c18d25254e354c0b5866d15ee01fc33691330fe6303c10e803f1b0e13646c0416b80160a0c2348029059619b40b58af7a0e644ca0b5c4c517d22fb45f58bef00aa00a403f866d22661fd43f987d50fd2303c22d84590ac2158c0b58031007e00f430986110a1a20546c08feb0f22123c8338275070a2bda59ac19119312ca60d390dc962710542e04abf9c0219642d1455d89a6157215cc4911e35002e00582b90f4703245e943df8546200215cc2b907be02c43d18c77016200a404687530fae116c30784590e9e002c26f807f09a21ec42a88b131f0e2afc82682f720112c4e6fe803f1fce32b426a85ed23252afe26f8ca71f0e134c7778cab0af617fc58947a3816211a40c58c1319490ae605882b887bf02c4005846900520a8464a8b6f16d6329463b86791826021c39d87570e9e191c32588511bfa32ec24884d123962afc5a58b2907c60f7c15a82b7166a2d046ef835b0f4532ee26f82ad09a2198c7008e0f0c2e329c7c3803109a611ca609cc9502fe063464392a71955303e6fe84d1013e059c3d84bd79bba18fa5e9c49120991dc624885a98bce13ea27ec31b197502c600580b1005202243a98749225a143442e860f09223fe2058c00b053202c426b80c9057e13f400b8291094a163e33c849109ed0c2624384f2816319e405882cb0b1e0a8401484d1061205fc0c685a91aba36bc6078c130ada12d44358770861300cc014807f2112021c39d8647061116a6268807f02fe06342d48c23184e358c8788e1f21bd16a62688029254e2f4c5eb886b096a01fc5e98bd721e21f543f485510b51163e01492470fd6021c39d874f0eaa183c323864b1bf6386c6df8009007234d42438b4b157e06e40cf83df1a72346c5a0858f041a46726dfc7eb010e1d4c3a48ec304da216624890088fd705fc0c68d1b254e34e23b8d0f10faa16a62f98f628abb121c78d43098eae214443584d1208502c614c846917d62fbc33c855d1a4a032426b82bf06124b5c05880491bb915760198469054235fc5f68be9059600a403f886b09a2496c87887d50fd211642a8858321be36146a984b51eae3d8c2f08d8681e30a846d68db9254e3582005c0f11952002c07885a91b7e0afc01480890ea61f5c3a4874f225a2174309855d1cde36cc01c805f026e1dc43f58dba8ee303c42d480291b7e02242ae874f00fe1dc480a8edf1b711fae7378db3183e306c2d287dd00fe132495d8c151fed15762d480f1005236fc0448c1b183e1d3c42e86110c2644b4005855d10b236ea2aec07f099a40543d8855d0ab61faa6dfc5a901e2002c0148299054236b46df826d04fa0a0415f8e711cde36cc0f887470ea22004043817f1ac139c66108c1d00fe06fc79390111ac236ec0bf855f1d8936fe00580f1054236b414c82bf04a1216660f8c1b005201fc0f6902f1ac236cc0bf873b010e217c30986110e9e01ec5ec42518cee0942400d0df0962467a3b8cd610ee205fc7cd47db8cee18da2d4c0f10b511e5e15f8e6e8b5311a46c1430f9cfe1c32078c0f1061e00a47b48029054201fc65284c30cda16a4274430f81e20ae62348c9481e303c43ed41698cee18fa078c00b01360b2c15c81690052130c336920b249242543fa87f30fee1f543ee874908b6116430985011b7e03c20b4c2a108d236046bf8039005201fc336920b2492216494487f50fe61fdc30986110faa1d240b484588573002c04d82cb08c203c4187425188860c1a078c02900fe130c9059249212a1fd43fd87f30fee1d443ea88510e923cfc22d845902fe184c28080f1006e0ae4401851281e3018402f81370a26200440180f10572094439a430f88c20a8404d8469059600a403f8be917da35fc261920b24921fd43fd87f30fee1d443ea88510e923cfc22d84590b06184c30885011b0a05a401b82b9102a158c2ae8d531ce2361a15cc66d098620dc3cb86071efe197c1ff82b882d314042a88bed17d2018486f8d5302d2158c8f087348017) (ReplayFast.packedGroup 6 0x3e2473e8b989f132d047b7c32b16cd1db6240876c9ebb3dbc7ae8c0a9edf39f46054f5d89be01ea793c31f064211447c44f1f88a20c7c190802d1f113c0e28e8ce49d530d6c1cb8e890fa134660df8efe834f069c1bd4ce5805a055c98c4c578d5a48ca521c33106fd288651083251485314e3568e8897670194073437b8ada4aca078c06501c901ee00580f100f60dec67d866d09862d0419580ad005211e45d99291197d2ece9608b4116f24a842ef851d191a05fc04387570b9219dc27f8cb7054246048a686ed0c1e1cac3898d7086f701ec078800b06f633ea5c0c4a321bd0dee3368b41065633048d387f50ea243ec8708cbf0316315c65b407b809a40b4078837b168201ec6388b8118de122c2a985d31edd2e065a08c710ba6130c6388b55009a136c5d6887b0916188482785210a5e14a47df8c5318c101ee078837b0b262e0468c807a9003001c88a407b89861fcc3f684db0916413c290866d0ff62144026887b0c2e3dfc1568e6f037e2ecc3fa87d50902009c87c845b0c1e1844309807b1002339493d8ce6900307ac4004bb3976a49ec5d7480189b6122c827852f175a20025c0c5930cda1fec428804d10f6185c7bf82ad1cde136c245904f0a5e1fd43ea8bad0902009c87c845b0c1e1844309807b19b606842b681eb256620066ee816880f7130c33687fb10a2410c3f98083257244545d9807a8b271204924437b809a40b45c0832b0b261fec42887f50ea201343368b4110f6185c7bf82ad18ae00a40448087053220041bd4c57968232b40148f9b21a2321a5c0c32b0b261fd43a880291682022437dc2a11949164e02684db175a19b45a091a1234e49242e68b8f08f221ec33b904f0c42437429784488657120405640f1801636cc5a080f118da40bc5a08cc507160cac661438b80fe40543a790fa8657013426d8b41015a11e423986210c3e413c66284cd071606e42908cc517022eb4294851d0df616742e685391f7e0444647832b25d50e2e6d6902f16823314150818b00fe02b40148479011a1d3c10e9015191e330c33b85f52265094607a838b261d03c607882508503063c2c942519756013426d8bad205a21ec2458d170c42413c26685210a5e3aa46718f2718ae05641408d151e0609446d64f038ba213348cd88170fda440c93d4ea99756020c0e1855f1f7e1fa42e688230b7619dc224900298af136c245904f0a5214bc026887b0c4240b45d58bad18a74bac0ac8f0297cb424c1e1d0150e9d03c6817802500fe03c41e18f5d18a50f0e01283c3010e02240c582991fc636b21e1c0f100fe1d3c5f2804d09b62eb443d848b0c42413c2978f2702b219dc1e14c53810e42243a74be598ae405462943c3809a136c2398621209e14bc5d68f2708920a0495240f181e2062c0bf8dad21a23582078c0f1004a021c5f285f50916147478f83c297cb14742fa8ea881e315e40128be5010e02240bf80f097cb17d45f243c389b6122c827852f009a21ec33b83c29d5315e40b181a10b3a1bb40788ea897cb14742458f1f0cd6013426d904f08e614bc89983c3975a18841e18c5721e10f0e3aa87870a3a2eb427f90dd1b5a105c22483c317c944ce28e81a10b3a2eb4805831d1dbe07ac26d904f0a5e37748584f6fa342013426d84730c2e413c290866d09861fec3f988510fda3dfc7b785b69a3317542e98d188fcb1f943db512d8d7a1a72881c1bf0f2d43ce6ee8d54a1e3112486ecfa70e620b0c20a8e6ea1a30afc1518e8ea11336e480a8dba81f714a407d4f279e4e0d6416180b4816311247d3400b9cfa2d04058800b18c6327423092c501593fae8c085c90ff62152005cfeb08fe02c45a0800b19d13da60128f68a0e711f405640b19cfa02c2838c759011502c6058847b1fd502c605680b116823192789c47b015903ae20b8f12816339f47f5847d168202c4013847d0072132416580eb19fe41e43fa87f30fee1f543ee874908b649b4030906b8c1e185c13687da81d715e4013847d0cda49248dc87f50fe61fdc3ea87dd0e9243e422d926d01d64aea7eec02f1f2d03ee07d8fdc8c371bb439540eba4de1abc30d80eb22cd419e2b981ed20e110ee33b843aa09b00e423d87f50fe61fdc3ea87dd0e92116c93680610c1e185c1368636a0673aec39950118cee1cca7f5c7a316823faa806c0f5261d3fe630b826d0c793fae654847d015a39f467e4fe586d609ca2c9c6f30b253a3e2b681a71d1d3f8e15f88009f3705fc03f808725721d3a7cbc2a924e93e1e38385c09ec706349584f5d82fe06346bc41f9824a07e27a9c70120651bee37d91f6960f2c1c5084f4b8d9a1a1434892a29e3743cc044437b86f606340bf8c909bb741840bc444181ba1102677c1c11bb6467242bc51d10ad1226023848924bd036e2f980db19dd3c5e25f90d09d8b43641328358982b1fd43f987f70faa1d2460a4e8f871246f273cc6790ab939c67a58f988613134c1844e6b82a6122c7c84c8586d200cc750809f04a63212220c1ab0881392e3f580451aa9387e2b381ad24e50be60e18d2085df0be41778290957f00a4044874f0fba37f455f91849b7f37f43ee8abe9977179c2698e6a990b046c1fe8e4a983f092c14b4c1b89864252609c48b09d9303e307885897df124428e85f31e9e3c6a5f6c5e11e2d2fa60ca810c8883110492b4b6f849a)) (q (ReplayFast.packedGroup 6 0x42ae3a78dfd1c29423e2b390cea1130704832508581ea06742b981bf02e941de2469206a0cb1314019908522bd4186068904f835200bc7c0504d899e411e04087b09f6f112c7db4f7f8cda3dfa7b2c48522191d862688f650e9e424400080050ec1407e0f7838d2061402e23d8abe9d8f00a423d8ec69ccb1fd473287f2a013125c31e5003817601927f6c4e920ee3f6a7f1c4bf08fe423a746ce8d1bc913de067849509ed3f2e3ab85c91c093efe136860f20113eee269884a9f7302b423c91889c1b00bc7064fb39f720542715c4d11c553e5e0e090469f13135c8c545778be612d428e85769edf134c2438eee9ebb14c42a64f0582a6180478240d981b2125433a92389e4f0f2414a4e4588220b22707c4112531207e1fb90ba8ff347ac707423d80c232147ed41dd815e02cc0068265028608f40ee45778ada06842cd42518aee09422c6c1c90b9e154c2c68817103e386c6fe87890ff2028c10d82d5235138e671c81ad171e19047224f1f85660b82781c06501c53bfe3388dfd0fe64792732c7731bfa33ba70cc02900fe3eca430c5e110c121ae3a78dfd1efa21aa6fdc1bb23d133963378f1498b707b42e34c398ce6479460bc7f51d163c525fbcdf924091dee0e0904a83270c9c0c9877b0f551ea610490bc84ef0c9c3d482768dc31b841bf4be9830e021a5f3c185053602325f1c40f1f75035e0d280d6940717d490949fd806648ea4fdca0313fa0b544fd4bd5a15649b25ddc04d09b611ca5c7c1ad02a63f2a59ec02d16792e2601781a9166d2dce18e832103ae06540b94b3d86360c840a78be8966f0c6c1908e64944f13147504a1f805a3862413c31b064200bc41341178902045c8ad437b83360dea50cc5311ef5285e0ae84971f21139603e8022834f2d04032402380460b2c26f8065177e069c1598022834f008c16580530532139426f80e506920d1c18e831b0ce6069c51382e10592285c50c8397143d069e01182cb00a60a6433981a7177e131459b8df301461d5c3a8879f0fea0b8410684ea966f1d743b18dfd0ea21e7c3f9808b05c2084c27541a7804619cc1658053053213941a3834b17322e4c2628b3720d2028c2108dfd174a1fcc8f284eb175e069c5fb4b379726070459b4a278f3237f43cd875109ca2e646f98bba834f069c0fa4a1f864a287a511c7150e5527de013904c93db1d8c3cf89eb85663c32272c0230596137c0328bbf004613944f58c170b2711ec01f83a18ce60e82272c02316da0b2c26f848100ca19cc5df914907430acc857422b859601920fdc4df00c9014e1a48347063e0c74164828e8047302c7ae8053177e13140fd8023038205fc1158299063e0c7414782ad014637fc870422b83f602b40fd802302fe022c11584c503821d3c6fe809f00621d543c383470696058c0fa802d08f20c7c19083a109ca0bf417b8079026a086427188f9004113964498eaa874323ac755422b804607040fd817f0e9e13146fe809f0062412c414921b16f240b45c7402383f63c4c0fd802304560cac5b1422b804607ec2628081068e0d2c58a817d09ca1d3c3a88dfd0fea08ac5bc83a10062164c81681fc8b270c74190817b0aa21ec21d0c31d0642288a115c03324363f9c0df822b13ee0e82272c17d1e7e022c0cf82a116e5008e0fd84e50e9e2f5458a817d010e008c7938c1684570c74190822a89cb37f4262831d0642139404f8fe7037e3c7c51344e583f600c405684791fd907ee2c989ed167a07ec0158f2709ca00fc60b4a2797c63bfc62644e5898a37f404f81bf17aa0c74190817b0946406a0fdcb3d1bfa07ec2c984c509ca2e240198a271e6113962c989ed03f62f9c0ce859309ca27b25f3cb1517ce13965b1848109c92cf60fd89ed0b261fcc59e8b1513ee2f9a59ec9f7033a2f9a4fbc5d5234107ee0fd89ed8b260c745cb8b3720162ebc2ea89ed1bfa301a4f6c4c520963cc46724593898a316c2c98baf167a17546034593868e0d2c0b181f50b2527ae0158f268b27070426286970d1a0c7c18e831b0642164c066802b112627b44f580210062027c3ae87831f2e1c144fb8c388f0713146fd4593838213140178593171217540c18559167a1e0c40b82190b1a04d428693188b2707042628f311bfa1fcc2c94dfb810240fa4fbc3a313ed316e62d81fb805e07ea68cc2a52135316e1a3834b02c607d40e084c518b6407c8258ce596aa3c7c5d34c5b9bfa2fdc603c7f323412fde6fe87f30b9a174c5da85671ea22e9c23d9248967b37f46fd8cee966f06fc18e832117262e5c0e4817b0ae62ed258ac34706960c74190817320c24aca560d0650e9d289e7f381bf074113962ea8027176e48f48b9802f0fea04d43ea84e52631288e7f3809f07cf34645c743a1863a0c845f38eff18b5014e7b78c0b1eba00bc0298c0703f706dc0fd4053944e00bc5118b6709020c7418d8053055206d422183e680a715e434b868d06920d2c18e831b17ee1c143798ce51d56014c2458b3d166e0e7c1d08b15011e2b02672c31d0636252c4af83a1073e239c0478928944f00bc5118b6709021a5c3468349069638a47cb8c0717ee1c1437988bb14663aac245805294471a5c18e831b019a00ac7818ce51f2e301c71a8bf70de6289c511839f054a28521f4c44307d13dbe6058b991ede2e64056847b02d62ff27aecc0b1eba) (ReplayFast.packedGroup 6 0x291e2a1864107aa0f145648107159e35c4320823700de0f643958a4709e24812567c0ff04c92b2632083d907ae150c51b8ac9155e0f541e28395020e02445668a05941e28545098a050d5221f443486d095932b2432083d9155e0f5c2a18da715a22b3c6d38ca300de28da56ac4b701312b462488da4959f137c02a8bb3146d2b262228640956f13147f642659592092c132828e84bb0a1c12e8ac895472a8c5678ab7163d2b3e2c5858916312b3614f8cfe959740341288fb49593092c8e78294956f161c58d4a05942a281450986a1246528ee55b863e946728ec52584571465099e133863a958f0a4c562c40521b1099e1338292957b00ac5854aaf8bea2aba55bcdef0c692abe32083d707b204242ce435581ca019c05a42c186aa0b0251bca3724752a6e24092c8951b12848ef47db916a226c1698894897b1b642d7840109790e061fc838083a316940e846418fb60dcc320834d159d2a262d7840124392a161d3923295071b4477e85d69503238401048db91b60082523c06f046e13c40744a4593b21a944f049f393e6464a4f8c8810da11906081864093af0dac7d246418c8204244eb87250e5216724ebc641159627c45228d710bea275a522c64102120dcc2e68a448c830dcc90f864093af2b54557865b15a519060ab83730fb60a1c18d916906a23abc4f88407159635c43ed864124b2493c4eb85c50a7614ac6ab8a4693af0424081872b10b2275c542853b15922a045628ad108ae2af2540c5af15062a0422b8a8893af19ac6d88a8d13ae1bcc56e8ab715be2b5c91390da93af331c6ec80650902039c4eb4a8d826a11e429d848b108a2a343798cc71bb2009c0328fed1aa12a3656e8a8d15362b3491c8ac695932b24561845715b1493e394924ea4b30dcc82d52578ba2173c6c552279102465a4f8d169080e19040be923713e208e42fa9226a49f150c31f5227a49e489c0c081891b09489e913818f1aa5493e6ae8d7f0306489a4f8c17d22d2101c320810906e6054c91b89f119b2291690f859c93e319048b484070fb6054c565924f148a27c4737815702fa48dc084859d01ce28dc913cd851ac606046d749f182ae27c2716c06d0c7527c6522817d0212493c2ce9169080e054c6b887db06e638b44f9806501ce28dc197868b0a6227c46de4e2d82fa2ecc7164a45a49e35c433a872a946f05f451b8a44947f32446378185197127e66d08191031233724f9c49f0946171a4f8c9f3147e27e42d589f0947f16b42d78a3ea2d31f6c1b98ace95971f6c1b98405159d182e305848b0c49089e1138aca8fb70dcc19786850636112421b905b0c8237743ed826704c64bc45544fe584a6428a72cc2531fca0dac3529168948f189431d4a3d8b6a05024f9ca47147a16d44f94ddb8d961caa404c1230b6a2022565c407159535c6365840909f9099e20286cd04ce13f2565c1f502e7376c0b94aa984c62b2a320c40306e60cbc34284fd04962aa43208acf82a6113a554c373063611447f49226951f162c2c4898c8c83100c1b9832f0d0a13f4320905b02122a3c5544acb84d2489a554c68b1552150c13e8168955309f433b8aa90c6d2a3e2018373065e1a1427e824b0576040c07f81070c82416c084831b0bd209f433b86371ae209a423c9227095e0a4417d82a50b3a2a3c52292090b122242547c0ad19fd28de2c58589146d2a1e7f286a11cb21b42542ca85150e2b2c2da8ad4950f16bc2d68ace950b2a1c54285ab151d453e025914ea47729144ed858513b129164f18a3b0b0e291291cc12306d62022554c5311f461514313872a95472a9455485851545489e0839258a3bf09748ef4e4584b602a4722504182ba41027afc04702ba3d7a905c15d008e12348844203804a080a431c1c90aa613142ea875d0fea208c051886323c9481680180e6a3f3135c4254fd78a563f5c7a851f78bee122c0a991f8a3eb12a442551eb80663d5a7ebc1e51fad2f9603f8be4a3d312dc425510f810237f43d8809f0aa2443a7e4c0291f923f9a8f0c4850a9d462e26a918a9e03424c0c68f009faf3f5c8fa4783898a070404f87830eb9438e0e48e2a9d87438c771874e990b37f43a48c851d85477e12c8020a2f3096c1644e518bbe159c29588211ea245e40278e50a3bb1c4c20885c6a13f129484f51d38d0e1a4c30a51c9869a0cfc14351bd898a399491e4e07898a381a799c52b02a617ac245854c9b7f36fc79951b7a096420478b4e1f8a3a387a81ed03d0e9e424a8d8c17f23613e6e0148f9a980f445460351b190521d3c8b151ab8a3a4b92881c7bb2205467e2b98f50a33b17ac2b992b49fc700e47f1519389aa13ca8c3c4b723bd36fe6df874ea2f72fa40c3917a9f4b094c16682729c1f0dc490f442d84b6383a214c4131f490cc62168331085145ce11d844ea2d70e447855167895212ac375515d9ca640d28a6d24521023f9a899cfe72102469a7dbc6031f6d13de25b84f698af0e8c62b47a986ca1ea2773c491230d2cf628e8ee683ab2cf40ea428d80320a32441c4d11105423e2f2908ea00702f4801502b81ea40aa881c3fb0dc103ee2ba80faa1f7010c983487b809a21ea878c36b244d435609290d49803008c60040a189960282372c4b10dc943362f390cca1bb17fc8c850d189aa212a85dce0d1b5921e60eb80c510f13bfe25f8eff1bc9))) (q (q (ReplayFast.packedGroup 6 0x3340688d33194a35fc2ea803309024224832914d16350c7e7068dad163e36bc5b184a316ce32945a0802b1a662e246bf8b8f08f60c7c6d54b8f898a00ac91e91bd0fea1fcc6ae81570faa37f497390970a1a06fc875845897132d9c93b4b798b9e154c8e64b679c1a36b45b1848109462c7c6d7904f1afe39f4699907d210606fc84b8d5c96c700bc80c4b1f963e3d146bf4b1fa17639f46998e29019a32940198ef51b6212048a64b1b9aba42146d84b19853e381441f88491bfa1d6470a800123192c2e0d0856d1dbe40ac0fe43818dba0e0256ec37515b3096c1434ad79e0e444a568c1b5013115f62be9110959f037c5e94a4b8cde47b2523c6730dbd275614180cd018127464e889df05ba2752521c58907720c82444c36d0d42485a409c367100f081485e47ab841e42da1aac35501d11d2e1b38213216a2c323a0c2bf00c91aae208930c8c831ab48624473842a109a1f3c5b5080228f490e881111110cd60b88131815207da095c1310255082e08d820b06690d2e1e9905286431aac19387ab0e82201c43f85130d021bd218fc283219105260a480450086204a0a4c07500ee09fc0a4428f899238620adc47d231d0376242847281ab0a3c60580dd01aa1db4248918881bb302c06e80ad173d037606e874b051e1394605876d063e0c7423c815b148619045bc832123a2292a190cb6700520d1c1a5831d06422d747f0803f16c605cc0be90e10e9e37f47f383e72095190623c847d17fa291c0648640948f1db418f831d148e311c81d82b8948f2f243b6831f063a424c3a78dfd24a631348e88abe94872d5423e8ba682b72e7c147847901ba1db41a3834b063a0c840ad8f650a562afc2f384a3197607d40b98f2b020a40a20adc15b18550fa6346861482b71a6c3468615051e1db42ae80dd0e9613946058beb16da309401484d308f2063484985530ba240f43aa8f9d1c361bb4379815b08ae0fa45218bc70192283a1f4c31d06360fa206ecc0b051e03743b68f0e8e971a6c346861518161d2c17b8859051d1fc626887f08e970a3c605876d1f722e7a320c0ad08f21902147cc1d18160a3c73e8c0b004611a45cf428f9816008c2348b9f0cda1394605831f063a0a9414782ad16da12043a544e598160c7c18e84e5054a291a272cc0b159e13942348023183913965678bab09ca302a567c68d18161db424a828308d92b2624985a8958f14347734abf89aa3c62557c5530b9e3e72554cdff13f92a8e2f48ebc953f05fc0e089ce951b14f43994a4b8192384a320c76d2311028655f80a10faa19023b6c6770eda0a640298a498cea0192523d1d12035290e5cf82a1182121d643a8ece8edb19dc3b64a37804a28dc0444a399f963b3a3b6c6750ed91fe615984d10ff128de78e81f0900312048dd46df898620fc3f7904310921e846fe82b31106385405182e124020fdc40085b3241a1b7c7b64a338986410c6fe82b31106385405182e124021b641fb88010b6648347b6476d983a008c3358c0b0eda289618d8b8e8edb008c1a48347067a0d2c5128a330eda06ac0ca8c3b174a3b0c5f0476d94662894011876d143f0c6c1908a1e8edb008c18d8321182228dc3769181109217243ac87fb184a46a48138153021a00340a8876d205a2ed251bc31d063611141f54a339712008a512cc250d2e1a341ca870500463c5441f8eb7144a008c0d481951dc62e5a512ca9f17120aaa50ac4270f9621a436a4a0b8b121bd23a5d149215e2efa32ac757085e1724286874b0ca9099624080270066131432384e9215e2adc8dd87f304a60da46fe82651f49190623f8033098a116c32384e9215e2adc8dc87f304a60da46fe827304cb027c3c7810787fa046c3d740ff89022ada033c64100ce1af408380ff04ca1a4430a44fd8cf23ad2132c6bd07aa0f1413284fd080a355c30a4a059b1e495c6c649dd88aa1852217c0291ce6117a1ecc6eb108d09e62b9900c84cf43c41b58278844f039c56a80de80cf042432083d507ae0f141b98a47020e03fc03382270132129421783d904cd10be32083d507ae041c11380990942019c52382ff1e9610ba1ecc06d151a0a1a113c2270c82041c5d180ff07aa0f142198ac880cf019c523864107aa0f5c1ec89dd1416192c51949dd8c820f5c03383d913ba28e42c58a4a90ef030c0d34067820e190407f8227155e0f541eb83c506e633fc04c84a3201a019a217ca470c8210bc17f830309fa2aa431c4067813212dc25284a10122400c11b81351b0a36e46b18d39098a07040338cab004e120484540679852019c563425d8056024211cd2152465089e1138a470c820f541e28373020e03fc11c806d05fe097211cc3d5078a09947a5843309f9089e5238aaf0c820f541eb83c507b221dc11c8a051416055c29c80ff142a06347b19237044e458414f8d7d192a41cc6c04a1593c6192c4ee4a0b942a274c2c58a0a940b021432083d5078a0f641ca8a05155e041c5688a2490ef19041ea83d7078a0f641ca88771546281243bc64107ae0f6451b8876944b2b346d34877948e19041eb83c507b20e548a88a330c96292451c8a250d421b74542887d10ee21a43dd8a431619291e32083d707b2150c5678a37148e041c568c64101fe0f542178aaf078a30a45644acf948e041c32083d501fe0f1421782ff06064a5c564c26509f9) (ReplayFast.packedGroup 6 0x22e435086d110e21f3c31586590c92185444b86bd05ea0b9c44e88a111360d6c1d68eb48cb3115422886250c6918ae87e88bb05de22d4318862b115e22c432c889b05ce192c44b51499f46227a177c4af003e0bba88fc45508a2094c12a889b1bce22c287ec8bb08aa114433b88b521fa447c45e865b113645066f38e50a23f225433b88b5117243c443887cf10ce1e9422a845308a21c84450830d06e637a444f863d0c6e390c2a1853d0d7a223c45390c7113943f645d86770e5622e435082cb112a43f485151098cb222c287ec45508a2094c12a889b1bd222c2875c4550d3e1aa43508615136143664c38951127e0e8c19250c9824a2e3a4d0c5ad134142ee350922d0db210042da830f10c942d61d6839d12753aa64ae8ea912910dce1b183f1073a0dca482c903075a24121ecc40907b13096013916c87fb06cc612409d87fa0272855c6b3064d0cd6110833497130d8c5c4508986da48a2430c56710c137ee25c8dfa81bb134c06e4381874e0e02305c2630c152fb625a8beca10b00bc9734e4585da3912841c0d3230d2f8e3658be298a70e8c629486b804a21aa321c2850c85414e01391769e9b19b497a46e5894a1b926aac7eb1aa9218625a886080f7080403d437b86f63d32827c4af003e404617d8290914b22bc4528457114d2636808898ca07b072c6a9503b890232fa11ad03b046a08ec448503b803e004c00c801d11be08c490443d9895e12b41a8840307b140a64c98457136526d64c589b508ae2652811c93308ae24c2478c8f708ae23c280cc36507c239cc12988b10c522252809c9810c52241a808c45713453fee1538dec9fdb0bcc1484fd785a23f927e5c3e5003e0f4a7e4c6bd0c29263e47c88cd1376263c8a089469f73124455f49238c8a248a7dac4af24b90cce250801306653e96009801d021a14fc08a4f9d935e192c4de43c5878a0a52199c0990462025213dc45508a2379a13ac27b066609d27b6c403052d3d8e36586e3108d19061ad86409e97161446f4f1d83923f7a78dc671258d397e01f8fc89cab097c3124e519162195c45e43d387a60a5271fc93d0746253a712d01312c90e961d28399073a24a21d2c91b074a25ca1cfce2512360e7c49e4e2587320e5c48b4b43895e2d0a6dfcdbf12320edc4af4dbf873e0e8c4944c5b8baa39425fcc6712559041e083878f04e52d9e23d84cb00fe36fc8704b4f82ba125c8844b4d92e6252c1cb895e968f23644a783a712e511c60238470906720cc09d4b43803e0a5259fc02709024a4a59cc66f053e1fe415980011c492cae0568c6494171a8436c8a0a962f0cfc1a080a90591088e2038223089d2be61b3928f15cf397c75a4add880a0bc45614ad986da3952561c23706ed29de652911f1a6528d620b866b05ba27ea36fc66f0dbe4602408c6e70e091b262b984dd18b51aae744833087c3046c1fa87ae879f0bac56e437385ba1092166ce3f10c904fe1668b17169e2ce409f83730e5e0ebe1f0921e859b04fc5a68b4f16723c6c43887cf16862d1c1b3872f059a0dcc18d81031586084c403842706622b9c1f983f105ae2cac59f8af9146a1aac1e7822517f10b361d78103158504fe5a68f1b10e21f3c5a18b4706ce04fc57c8811059a2c5c16b8b671bd62b9a166c811027e2be45a38b4314ee08545a68b4f16723c6c43887cf06ce0b3421583f307e21b22166c39505960b345958a3505122cfc1cd8de11585204609f8af9168e2d0c53b8215169a3c6c43887cf06ce109c19883f307e20b5c4088b2a827f2d3c59c8371168e2d0c53b8215169a3c6c43887cf10de1cfc1b3813f072a0cbc19cc6bf0a9d04fe213833106720fcc165813f1656015456c4f1b96863c661b386d4969f2d3481a8b4d16862d1c5a786a71ca70d9c7294b4f86ce0e541d483ab075a0e5c58b8ac3169e2cfc87e8ae7206a21c43e78deb0596378451a4efd8b2e38d25b3c3b1169e0e641d78b3f158610360b8840d06952d261f08e0e859b0b3458b82d116860f541b7905b16920b2c77e844f069e2d9c0338a769dfb48bc437873f05a22d0c51a836b040208dc1148a7715ce04f608d813c96cf1b0c1b48403080a101c59f8b2b15ce0c54129810716cd3af61ba82f5089d3ad61f984249d230dbc1ea844e91130ddc409c3950649204659f8289162d1b2659f82891655149609185ad10260d9c3e58869101a149233ec5670b3d1496291867d0da511de15380e287f33fa423b433b8d920cec4088524839b1b74444416582ca0fe2090cffb0169027604e8121039909de35882769ce71b1c12b8106911316244444e659d024b72431c081220a218a728c4c51cca13aa42bc4b510ad393e7be82b309a2408a709c6cf0a9913d625484a309e937be8d691a89ae3443472846ab84b61aaa27fc51d0bea13fa6aec4451f55311e2628f1a987717f48084c258bfa484a608c49f0952280a5fed18d1d22444a5f5c6cf0a892f8636786cd08dd2f263769110978f42ac8c64bab8bee159c7eb4ba786860cfc0fe41938b0e064a5d2c58518ad2e7e2018405052d2e5e19289708f7f1284253884a8f03472472743f987f23a0c0e787810f7d2e3e20381fc9713094c168827296cf219436a4b6387e642da58fc4c5013e420491e428d9ca240b426c828c96370a0c060431f8aa6413205dcb1f1b5e38346d6831f0176)) (q (ReplayFast.packedGroup 6 0x1db406a90ad0d3d064e1d48918812b051404986f70dfa1154229831b0d3a025428e913e812b12b425081031cb5024e0a280130942064c04a809307ca0b34256801f08a60064253801d08a22284904833111721c5c3618223113a0b6418990350dce103414488651dfa224c2e3889b1c7a229c91890191152223c29d885a8447064c19881450942004c04980950e2e22f416688a107ca22e400f801d0032482435c810302161c1444788a70dae088c9154331803e0074009801924120b340a290ad0662227418d86b91ec61cc2198c2cd114222d419881450026128404a809307ca0fec1cb87bd8ce636b20c9c193003e0074009801924120b3416581450662227418d86b91ec63d62198c2cd114222e41b38145206a21c43e78deb0fa2224c44f840d1122084c1d583308dff204414a469f9b5a19cc45a43fb913e22d414482d511350eee08290350da61a944a042d9803e004c00c801d05b248220c9c3fb0776064c0a284af003e06ac0ca8e7087f705140c983e50555088e1fb88651cfe088c38643bb9172064c0a2869f07f622941dd82ab12410fee2578fca87a70f941e943bb832606f40b183bb0d3e1bfc0a28f6307f612b4408870525a61b5c44a87bd113e0fc41c1489586ce22144338b0d112a25841fb870d0b4a16ac87e8954912b1f2444283f1084e0e5c44a8223232d22564a6810b13290fee0a28f63059a12b44ba8895037a058c408870525a6253c36b83fb07061ef444291970b4a43f444b48a5914a44e467548a5853e0a746764895859a051422a845307ca3aec48d8bf5053e2e6a34fc193059a22940828103115a22840a28367041a229c44e8b0d11261a94433840d0f4a227c1cb832686530ca449e43bb8776051435c889c877722e434f83288327004c00e81931f9e0b340c988a5048e1bfc0a284ad094e3d8c4568891117a0eec1118ec918110eee22a84531d760eec34e46ff8eda42b4600419383260b3400f80130032007445088912412084c37f876d215a2cdc60046ff803e0074009801924121bfc16688a11122084c0a284ad08aa114c2538ebb1ec63b2445e822302a6302237fc6ff0289064e1668145095a007c0098019003a22540b192b31f7a22844489209042622bc44e835b075622ec34f86b70326229a45dc01f003a004c00c9209028a12b422a8453094e3d8c34e88bd1d92088c6d848af803e0074009801924120514256845508a6129c08486b9114e3d8c34e8587117a3b241118c5c912b054c44a489792ce16ac4ba489599b222421ddc4ad003a1b9c37b817919b10b6645e889d0446227c91382d886c71adc7b142e788fa331216cd03511710b360a287250e3622d445e865b113622d422a84512281088e1b188ae828b051444a8a8705b222ec7fe889b0446228416b889705120b32111c8b911761a840a2889506d61b4c4328e7f05b20b9c00f80130032007438f8729117a4824544889306c6465c44f8289112e45241dd8395076e2244111836f1139452636c86a106d61b4c43387ff1cae37d4505889d114e042c4484ffd803e004c00c801d05a2228438f8729117a482445c83ff06d61a8436988651cfe2a2490e836311252a0623e916c86c716942d590fd11510b660a282d9112a22ec45a88a106c61cb439988b90bd21b5443887cf06e6452235ec8e311cd0b6616c86bd07aa2a0445d46bda2ee0b641b7831b028a0b9c22a8451089e0d341ec86bd1ff945de8bb8fb505ce0aac2508e2ea2ef0b641b782e7080a113c16c814508aa1144301872b1bd2416c31b47db8c8a238c1d3895885b322e444e8325150e051444a88b505b2225c3ed889d11760e8c144889ea23f474c38a4a87828a225445d88b9223e2a1a8b6c47b196144263538328920b24144894b4d9c7e2d32492c9130c8a243a457c5af112518c649283b7128d0bd648b8325124d051645d82f508aa05143468615115d05168b69109079e101422a8013003245dc30a86310d0a01d40a29016a2ef22ec17a88aea2db45b445d82cda1d60b328b6d10905ea22ec1448a81916a192444b48e3803e004c00c801d150219144714fc988aa3f22896c45508a60c6c896516992360eb448b4e3fa16a38fa166c2cd11414546365872c9ca3394445a48af915e191445a510985ea226c45a91091cab11542288e5486530d8419450fd88a6114409785309f3b0db43694ea586da0d944b84d458d5a1a844a44c1f84b649fa452c01f0026006400e88a12412085444742f585ea229438f88bc914b0bd445284030c520b9c60f91791162197444d4c1f8cea0b9c03248a585ea0dd431786290eda1ca438f88bd114a26e44df89b312be26a486d88651cfe19748cb920f127216ac47e842d133d229631782f506ea1ca438f88a51179248e228847b1a89229636c86290eda007c0098019003a22c445c88af113e48241fd90db10ca39fc32e870d1512226c2d58893085a22a217ac2e70cea0bd4257801f00ca3f621bfc6dd07e20e741bf42cd9172227c1b386d307e20e74166465986ce10ac3e588690da61a8435189b28c8f114c228812f0a6217a496842f5914222ec17382f5117118ae2288ea51b490bd63178633095e004c00c9303113a0dc445286bf02120cbc03a83cb050e096c60f42ef85de24a4491892485df3e74324864713650b9e87e82cb08aa22ec17788b504fa) (q (ReplayFast.packedGroup 6 0x464093836b0732258c4be898706ce1c5c4c483e707de1b5443887cf07fe101447790bd075a042449f4405823225f4093896306d60e644c3871713120f9c1f7836708a21b541ff886f105e219c3ff86a10cd6223404984ad0942007c0098019003a0894082859f11b616241d986f50bba175c6cb86db098241fc95543ff803e004c00c801d0426041446d43ef930e26244b1836712fa25dc2c28b0d10de20bc1f7820d11de0fee323854487df25f422984510bae16948b743e78a9e258c38b898908aa114c1f383ad073a24fc4a886bf1c850f9e4be898712c61c5c4c486a1118a3e7443887cf10da1e4c10a83670126115422990b916c6109c477892f07e225447228e4305121aec29943998eda258c4be898b07ee261c397836707320f9c462821514290f9e4be898b012612b422a801f0026114c00c84a7003a0f9c4bb81050a6e236c2e08979042616ac2928db111de3aec1128c0887cf0d9c1fb801f0026006400e8b0d0e96219443888db0f9e42fc10688ef081a440c4a843999316261c1b3876d095a114c253845107320f9c4bb8b0d10ca38f41f78103127e0e5c4a8840d0b8e23bc42d8a3d12f10fbe1ca84ad0942007c0098019003a236c2cd83ab073624fc4a886b910210f9e00f801300320074082810911b60eac49f439988aa007c0098453003200742a786b71c261a743738951072e0e6c49f810b11b50dae09381190e620dac09381190e650dae1b5812712c604644be8985130e0d9c00f8013003200747b186b50d7225fc49f903510ce21c43d287cf1bbe24741cc8951051224bc16a8af91bd60eac477840d11b50e661cb832486d7049c4b1898508aa114434680d505aa24bc6f486150c69049e093871b024e1c941b54381813203c21b5c98b130a0dac22a84510cae379c4c0436b9316261432d892e844f089c049433185e24042093c093024e089e1788398824f262411389870d421c7c2048093024e2b0c4628f9d10ca1eec198844f06ea0c3e187863c8663024c256801f0026006400e8229046223bc46d8175070237b44a8430f88aa11441a08624824f262411389870e3e26142048445024e23141b586491239049e1878227130e10240938067111224fa187c989044e261c38f8985094e046425084f301261154228830f130237a4497854d046e0cc448382d304a6099c02a8bb30733413c049430f844e046438f84a7094213cc18783310a990dae1ca8e9115b224fa198c09305fe01b411b8bb2861f185c113871f0c79089e4c4811912fa024c25680130032129c4c58331120e0e642e089790b560c3c4c089870e561a8418186d110ca39fc32e83fb243a465c49788ef07de254411490d5162e0cd4054844f00f20f1c113430f8732262c4be89790b56262436c898706d609ec36a892f10ca0ffc18743999312262c36c897d073226044c3836b04f61b54497886507fe39fc3868a890b4a43f447743999312262c4be8093003e004c00c801d130e1cac35083030da221944338e7f0ffe1974544892f11de2e1411490fd162e113c2d28395232e282c4a883c911b50cc64c4898b023225f41368375066226143b69013130e1a841cc83e710ca39fc32e8a89125e10b447743e7a06a3e7449f88c5024e019a1ccc9870d4225e44f880930cba0fec4978e4511dd0cc608c866b0e55046608c8331130e1a7c4c5839906ce0db41b08963118a24fc393853f00ce26244bb8127024a25e41f388ee873326144c580930732258c17f823b0e4e0dd44c4865b125e10142278649123a3a441e390d88733261c4c2898b082e1cb436a886510e21eec3e786c3072a0e64707893e87330e644a8898b07522474144892f1caa19744c04399872e0e6449f8b4912391b0e1fb842505aa0b6c497891d05121b844a8469f82320cc44c3871913121c844b186a106ce1b4c43387a506e63f24862893e86e7395431a4331930e046431f8119130a241c19889630e4e1c844c4898b21e21b6443387ff0cb624bc2ff837287f710042da921c86e7101404982f1131208ec08c8985003e004c00c801d06e61924078891d011e11b446d86bb219625da1b9c0930476004c00c8395158601e45d94331920e0dac08c898508aa114c16e80d506e6262435a871913160fdc36a88710f9e10943f5869d0dee0cc41ca86b5072e20444a84373882e0dac4c2845508a61bb487891510e5a219c43887a50f9e0dcc4a886e91c8644b435d893f12ee0eb485541198232241c4c3836b0e521c8c4b189890d421b4c43687930d3e0fec4bf469f920e183c31d827b171224ba299c987120e24744eb892f04f618ea08cc98704da404c049845308a21ca4391871d0bd2258c4c4898b06ce1a8436988651cfe484432e892f1c8a23bc2da89790a7214cc29888c512ee046410490c087f71c8c4c4872912c63f24981893e86633f2449f42d9828a2642166cc9b08f632720a2c98708ae26c204ac8c508ae232a049c0950c2e024c0a287190e463942111c31b0d721a7204ac095028a024c39188b4812b22c404981450e32115422888bd0cb6379c44d4093859a2284049814505b2165c453845508a61bf437b8095113a0d6c1118397113e0c742068e430d3a224c45e86cf1152202445c4223828a024c37b86fd0e02088a16cc093028a12b425088910b361adc38086f7012a22741d582239176) (ReplayFast.packedGroup 6 0x13cc08281190126004c00c84e303a207e46d683b907460edc472895d124e08c404786e905120bec75e80e907260d5403c41f989c61ccc25684a108a2110c22281f907b6167c47285891ba6366c23e82111986055c46741f9812612840098ad101e1074608286ad023240d443387a506c2138c437873f024e05161ca8326824f02743998409094e128427981050126004c00c8dad07720e8c1db812705f62b0c0a2826711ad051622a84531c861aec2a74127812612bc00f8dbf11a61ba41c9829111d62b7410588c0820b027408c84a1094e0d8c09384090e4213cc08289471a8a250c4a484e30da2219c43787ff105e05140fc80930026006417d8ac31186074446a8267846208e60478ebd00f203a20e8c589042217720a2c23907b60f1c46a893b0b122a12082c4a7013a1284093872109e6024c009810506de416a093c1271f9224f2093cfc912923f241b181d1013a1ccc0498019094e251c11c8127076638fc46a86e9081e0a241c98233011e24ac05a8de305aa240c129826700aa03842f6911e824f251c1b386a10da621943dd8093024e0bdc6d082d512560a240a24239928e07e6324891683a30d8c7e4893d013a251c4a48d4506ce1b4c43387ff100621943dd845508a6074436e893b1c861aec4a086810dde144a0e8c39508aa192448b86150d76250486588d507a205161bf893a824f25244a3845508a2240c31e82dd1bd224ac084c6a106ce2b9c3694105888611141ea83d70701027638f871d065207e408283ad073a02744a4839912b9027608c81f9065204141d6839d076604241d881270842106420e83950cd6051485a891707de1ba42078ded07260a24432816311da24ac3be82d1013a1fe40e88714828b1a841cd86d310ca38f408586a10232114c228898d06721ba41c988f1028a115c2c28a832462169442d8998828b024c48f828912620b446f1890882131b2c22a845311aa235c3748e43225a1afc1f3410583f2046419481091a8a04140a28367047245744a14239865204640fc8109020a05141b38d450cd61b54432886710de20d43ff882f0472222c46a82130b1242dc5b185dd0dea0cdc23d84e10cfe1b6c30e90568473046419481f9021204140a283670daa219c3d28d45064d051625684a10e2e167c22889a711ca2524109858906b60514403842711f60fcc3238937133a09ec4db846307da373a0a2c7cb0f4e1902082c10906521b2c22a8453028a08e44d3894905ea257472186bb13620414194809307ea0fcc47d893704f6391431d42f587e20bd44d8810586b6041466f88cf0f4a1f2418942f58eda115422982f4847307e40848d4506520d9c36981450eda1b2c22a845304720bd635d91d30d3908e64338329028a07e40848d4506d6394c4a288710f9e192c17a823912760fc41898105118508e637483d105120e4c495823911d90dae3d28641128508e61068b62828b07e40848d4502320ca438b845508a60f3422b836b0d8226340a28b331c86161436a823906710dae093832903f204241e6809306d621f43d3886907de431c81a88cf045a0b2c049862f0cea244416b8927011e03c21f7cf1912910dae19481f90212049c1e68d450c5e0dac4a189030b0a0b5c1689233122e24ac144893a86d70c944d389110b0a0b5c1688c5706d6249a1e6cd45132225041b3915c821307e408c832907360424085898d07de26441b386a10da6219443887bb0f9e0dfc19c86e907990fbe08c81450d4a0d9c369886510ce21c43dd87ff0f9e0dfc6fa83390dae0f361e6839311e2083485e433992a6115c4ac43139d4a11ca084c39b03f20ca418989a711ca0e644ae81451362084c2c483f113221aa4919810910fe233c3e78ea5084d0c4e1948717073607e41b386a10da621c43e783ef06721db4365845508a6390c34e86d706250fbe1b3811902120f9c40383ee87cf237422b88e087371b2c8e9912c86270c4c4ab88c911be0fc43d543138d420d9c36a88670ffe1bd42c488d7117e0fc410a90b683f30ca438b81270d9626fc4d483670daa219443887bb0f9e0c4c1cd83e712be0fc4213820d11fa1054192894b225a1b5c38781f887cf1c5c36586e9225a0c944a5439b8e2e0b2c3658093072a0e6c4af86e9225a252c1d483ab12523784473439b872e0d8e7e4894a862704643b68717137e26a41b386d510e21f3c43387a510ca1eec365845508a626cc22b89930626252c35f8e430d3a257c36b870f0e2207e41cd810b11cd07e61f88e83084e058c100820d042a23f40fc88d086271c5c6ef8929064a0c4c1b380930032129c1ca842107560e5c473895f0dd20a241c9893911fa02d416889130c5226e473988d1056608b469243298eda0464194897306c60f9c712432992d604644b881270dda1a84202896d08ae436c4b288670f4a1ffc194894f07f60ffc216432992da115c4b2845508a6390c35f86a1065110164b586a10dda0b2c365809308aa114c36888670f4a1ffc20286e91c8644b435d893d12ca0d8452188d924420e541db8de1123510164b98fc9080910b636e8df5246625942c4810b11b1101649e894f08aa2e947c6896487ff042c5a343fb927a38fc9104127823219dc0934125824a15321f7c3fb11e10f9e35a8f6287331b2c22a84530dd2390c89686bf05b10dae49b828912b9049e33a862a8233)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4160938066812b0acc0148fd480cf019c33a810480cf025404e8119012612bc2508455003e004c229801d08a2019c35b824f03f2088c398876d0cee082c7818b7d0d3a1b9c0a981a9021a02645a4863b04f60a5a111c22300cd093e033824f0d9a18d439182350125093e127809500ce1adc04984af08aa007c00984530032007434e86e71d7620c472081571f8a378c14a424f8eda041211ac6cd1c5a384a111c7230209083e33b820a83f3019c392810480cf07e404e80950232024c2568455094e1144107872b0e5e19ac1818065046a082c02a82230a6e01b42e0863b219218941a9824f00ce0b641768277136226644d9890d217623da176c94b1292250c48188ed21d62a24440922c84ef1ac413b89131222242c47489f1151109de1ae827685b32704192894c847308e44d589a111fd08e611c88f50b5623ca11cc5af0b6a265a111c119013a07e4107872f0e5619ac049830300ca08d416c8119013a083c39780930e560c0c0fc866b00ca08d4257801f183e3db41114235812612b425084a7003a114411484450462171c0ba8db11b4236b42cf847b1246373c6b782b31bdd088e04e820f0e5e024c395830306ea1284009801d01e2113c0da80991d220432107c223012a14fc08c809d012a180c0fc82d90e5a19dc301820b050a024c078876d095e12b425084550026114c228820f013208d435f8fc307961bac34e8c2108f6306211ac01d00260432107c72d0cee180c2f485f5012603c403285cd0c5605f422888450a1a083c69b847b1a9a352c2a98ad6841f083c23d81b51b59083e0be8451108a14340da84511b6236b46c8858d1b9d07e604e8119012607e410782350e5a08e416c83010cd611442fa85e9108a18ac14e82ed08f6360461c8db485db4c7c6c142d98026006403c8169041508e6107853f012908d610782238e520412107c09d03f21cac049872f0606082c1ca84af003e083c56e8f6d1585083e256872b01261cbc181801308a60064253845100f20dd4227834f080e171c7ae420b9766024a0fcc09d0c061cbc0498231046e0074225839500263f1204ac0950c06082a04ac119013a26d408281f90cee40a416c809300260064111867500ca03c407380951c4a1ca44c690db10ca219c73f87ff151223c4203820f072a0ddc730844e841f115c049864b1416247c04783e6812b046422b86a1012612b400e836707ee1b4c43288711cfe1f3c908864b0b4a247c04783e70766201c21388f1041e07dc04a928302f1088e0828675013a07e416c811920521a8408289b50cee1b44032809301ce21943dd822300324c22111c62904fe26b432e9023059249fc2058e2506fe0ce20fcc1050e46082c33b81f884170274229845122de024c25684a71e76171a0fcc2d9023204143928e2506ce1c8c4c686ed0eda02744da84ad08a6129c22881f90a9e151442d85a50b8e082c10983e7020610341dd92270671082e0df83f706ce1144111820b1afd088e2158d890f9a11ec90c420b8cd60a74328883f1bfa38ac5248d2483f311542298beb1d7504161b9863e812b0254463409d820a02741b98105013a18fa0a2d0170c7d04c622a84530445041608281278d6a2772082c09d012612b422a8453020a0c8c0938721028a0e5411a81f9137625c44df899106b61aec721895d07d608cc29f88cf0bd2314c3d4820b201a23ec098893683f305141ca81f8846b05141ca8105024e1c845cb809d020a0514359839506b608d48ae89ba846b04140938145046a0e5411c832506b61acc1ca82ed119e3a24049820b084a24dc1fa88fb0b7a4352176c35b0d660c8c04990c70f4a0c843558ea90f92162c104820b11ca23ec49b85bd066908e608281270e42051411a809305960b5416e8813126e244412d8267119e08e472690c684cf01b48f142398a1a0e5446787a911f6191c2a54235872a0c944df420b85aa3ad20a2c09d02320414093872108aa114c0a2820b137a26fc4b98361064a40d41cb83ab10ca21c44af88e71c7a1f3c3748e4305120e4c35d893911fa264c16a83f3085608244688235028214e44cf42358b4a3e8a105c7210646082c4b883ad0bfe114414c860f0126004c00e8dad08f6120465b8235132210bc29f87c31a1508d6009801d0a1a398a105c6ad0646024c00c84a7064a0eb41dc8e3f11b21ba414483930466023c05a892d0bfe039407082cb05ee01543d68904828b027408281270e42051410581f913761924493420b86460edc8b441f9864a04120e8cde9052105c61768290828b024c4de89bf12e624a41b382db0752395c84e8da112260fcc1768938824f041404e81190942129c2798733024e26f44df89a909c61a9c1b0903510ce21bc3d2873f028a26a42048093095e007c6d681d1125236fc1da86e91e22239c0b8829111fa2b7410588d083a30c8c0498013003a0bec561810d01260bec56180130032099a093c09d0e66102425384a109e6041404980130032049c4d38361206a219c3d281d103f20bec56192250772237c11a823883f32694324892083a340d443387a506c21ab40a24127820a1ab404e81d113760d8436a88670f4a051404e81d1137604141b086d510de1cfc3998323024e07e4318832483f30464240809d0812024c17d8ac3119a435c47c8229089e3af418741d1813a1ccc20484a70942) (ReplayFast.packedGroup 6 0x640368b4c803301bc03880b900ce024c27885410c6611e438f83030eda19ac086841700da12b4250801f00260064253801d0c4e0194085859f022a026414c8535092e07442e082290872112c2228239026636c40b2835904d60ab40c98f2482cb02e4033806f0a6a043438f8093060607441148239095a129c2e0849709e211e433584511722316413b8c50822b02e4049806709e205c2085c09301720c0c033823103a102e604984af003e019c0858231017245940e8410b80de042c35d89dc821701bc08680670a8214d403680710e56024c256801d03f2238c0858201045211140ba8ded022a19144d2899b12b623e408e86dd074e16b40b2411591c6268c4d789b112b21f6c0e6410b812601b417782fb03a2019a05cc09305f60f6c6f0407180da26fc033806f00da1504468836d0daa01b403780670a82234429a899f021a26a4437873f2212252c08588e704224222037c22700de102408a80930026007403880b8822b089c0378409012612bc00f8013003a08dc561820f04660f1408a4233812608dc11384af00de1024561820f003e3c9a107c013003a3a441ed811483f3233432288ca83a3024c25084a71096074208cc549258643f2087c10f1326239c2c389a8821f2a3c7a588dc80df01bc086c09300ce13bc11d810c8173004c00e811301723b6a037c06700da024c087811900de08dc107872a8233024c009801d00e2024c036810f0e560c0c0e8410f80da024c278872a8173004c00e8ebe80e308c4087406d8f7e01b403881f90e6202e4257801f07a602e404984af003e0464098820f011e065c73841f98172024c1188067021b089c0e840b980da01c404984af003e043439883310172019c04981d1892e2eca086c0b90232083a05cc01d00ce02e429d80130a6a043a05cc067021a12840098099053201b403884790dda07e405c8239098208cc33591a509d102e60fc806d095a01c425385c108a2019c049810d019611e405c8225046619ac2a4850d108a43940138cac817307e403684ad00e2129c2e081d100ce024c08680cb01a202e42508013013211e4376801d02ea093c33584a10026026414c80930172032c2288cad04f63fac6eb427b88a209dc6bb8e071a9909de01384bf10aa43943fb850d0e9242cc09a926e849f01b42568071094e17042288067053211e4376824f04ee331c64992cb259a020c852427780da12b403884a70b820a64376845104ee375c3398fea84ef01b42568071094e1704033847908a209dc6a686731c0e35da13bc06708f227dc8ad424f9ada372c6a1866d1c0d08ce40d809284172ea43ae41f9821a12840098099054e024c038806d095a129c2e08dbb047208940e8810d002602e400e90b30d6e20445068e971f890746009801d0edd064e228906f196a371488e8d42826304c4049410d821a019c0b8c093092e04c633b8f02821b01b4038810d089a1cc2036c01d00da0744033406d82e2064c0498233011e07e41a2806d026107e60b883af0327064c033801d03a3150c009853d021d064e0b886b90b2a0f8c257801f0dfd05c603385430026007429e8112824f0bf47f6410d80ce074404940718e2e043436586e30262019c04984a10026049c03881f902e20b2c0328f0301ce472404c8201032e08b4110833306963bf44c781930f7905c60fc8013021a1b2c371813100ce049c0498071094205c40328da11e06039c8e48099032e0ccc1a5819282e3024c257801f02e1064e1cf894f032624ea0fcc067024e024c038810d0d96115422981f90596035475d41f98126128400980651e06039c0d7809883a3125c7814127821a049c38b84af08aa007c22881d10c6d043604984af003e006425381f9021a023c08c8f0305d20a5c6f6840d016a0654070410d83f21b2c3718131021a1adc105422388a611442a48241025e4b0c298410d8e321b2c371813100ce12b42508013003a1c142cd8541021907e6365806708aa114c75d80d5059601941658093092e11da08cc49700cd04161a981fe813b027423d8481198102761738dd480f326f44b982dd122501b604984af003e1b9c07882e9052d019e03680670cee049c25084a71096024c04e810502322ecc03c80191c8104660498013003a180c397823704620432082cfc900cd01e6036862f00cd01b604e8093002600640fc824f00da18f4082872d0e5608ec111807902310416858806d85b20a14049806d049e07e4033809d08a61144082872b04ee09ec2f486bb069e20aa16cc067049e07e404e809308aa4724686827b8e5a1cac1ba917284ef024c396872b22e60d1c1ec424f84ee0274033827b049e245431e890f01260b64178865b12010b6622a84511bce0c1a13dc09308aa0bfc686872c84ef093c04e8093095e007c13690b122ca1cb2127c06708aa34340fc809d012612bc00f872d0e5608ec1278b9f1d79093e04981f9013a1cb439582fb049e11446aa424f86820d348b9422388aa114495b837683f30274082872d0e5607e411183db012608ec22184331d223e92111c72d0886024c7da8c1f10ee0f3a0fcc06708aa1fac1f4809d020a1cb422184330e56024c11d8067095e12b422a845303f20f6c74883c70dd61a7435d820b8026007408a41f9813a0414396806708aa004c00e8fc90c2a1aec5a183c90229046604985ff1765)) (q (ReplayFast.packedGroup 6 0x148c40585650db644d4328414188f612fc92487f30a3a38a477a92e5200634ec9208d1a81770a9c55e406f897201ba05cc1a3003a050405d85d523421fcc6fe84bf239602043fa8ba90aae1f74778803f0f06336c4318d010ae62e745d0847b0172455c30c90df0e160a0467c41a38176064e66684df001607ea0a0ccff01770074135819305ea0b9c01f87830baa015423d90ef236e45343fa87f3037e3bc43ee915705fa0c040668283034602ec1408141101e125c3c9827513fd0c0684c8da885fb27546ad42f78a5a43ea17ac2f505ed068e06681a285ef137c0d389d51a610bd625f8c3909be0bd412e81a705d90bd625f85d51b9a444a177c1a71a750bb67798d3284bb069c68d41a38552068c12e42e79dfe0072135c19305ce09ac01f802b004630a46d3847b019a0a0c80d82a5094a19b485782ad05260a441828403002e092c932426b8596026c13542e9886e4002173c19309be069c69c42d998e63bcc63d428b8de63b8212bc9ed1bc9064e25f801d08f60b642ea90ef0fea1fcc3ea8dfd0fba064c00e82d904ae43bc3fa87d50baa39f414542d9803a095c16c847b059632ac6118c27004e041e01f92490cda1fcc8578dfd020e412a16cce7d1a71095e23d84bf04f6175487787f50fe61f546fe87dd05b2064e040803f229a46f458f8e012396168c8ab81bf038e095c3638193195a42646434193804e3f8c87c81931fe2050216cc7d509be019425f8c77004e3f8c87c81350a1a421411d8d1a851711ec63b8227004e3f8c87c8d1b04ef04d413b427b89be019413542778a1a4212135cda70b2634e2134c2d315fd098e2f489da849f063c0c18c8a8477020c81f401d803a36020e7c6f3155d04b6336803f010212fc9248227215e2de43fa87f3056e2ea46fe87dd0aaa412c2328123039d004e009812c8473004c762412b802604aa11bc013158908ce0098eaa845b004c2b84223802637c2010c0130041007600e8f13003a088c14f8d7c8447137c0328ec7201619cc693401d803a33a2050c283092e392c720401d844638a400e822316360282113cdcd2491088e11180cd0143028464a4223844635f2112d295226e1bdc733859a844736042c98221844a349200ec22d003a36343368d89255608843f9401d845a089c1118d810416156400e420b8102082c6f24223898608946958bf904461fca113c225044d08b66be8671044a089c119823717f608b46c84237844a164c119c671098634ac6948c1717f108c6015819d01ea055c4188fc4844f130c1138d96845b3c5414e8a46844f34bc6f2908117f1089673e81fa844734bc110cee30039083e04084bf182907e67718d52820f2f5412b847f23722adc1b48106839f083c0e740a19b0207e4050420f8efe203429141f98cda12fc013847f17aa46e4835928a8143083c0fc8ceb014236020fcc1f900aa137c108420f8ce6083a108cbb31c51083e6c081f9097e11fc01390e5255614343f987f70fba1d248738311184902860128bf317e211fc26f80650142349a0fccd811b0a137c0fc8bf117e601946938081097e11fc60a924883f319c426f88550fe637f40328de51a4907460c88f2e839b065491b4193862e0c6439a4175836e426c2b6813282e3009c22f416580ca350a099c01301ea00bc0ba902b03fa0a2c0964131950237042408cae823319bc7274115a102438a089c01304c609a4010410f869a1c52086c2ff0f01042e1b283e10ed1042603f857d2229041600984b509aa17842598efb1d921b9207fc0ff02fe3a1207fce991aa5024e1c48199253e0a5a03cc48522c101c61ee844e80df06ec501406d8bea3a7a033c2251ef5007e1368b38803b3bcc6a94019831a3c72009c067002601b400c8733003e01c403680130126007417b82ee803f004c038806d0032115422880670e661cb431b85431bd201e44b689b31362232c486893307e60b440848659072a0ecc1ce820900de256400f88f680f3114422a801300da006439680710c6e37a403c86a9124a19144b789351fae26ea05cc4bf1e2e41d4233407988a21154009806d00321cb403886371bd2244c4df807912721a8c7f2406f802601c403686bc803f1ba41c9401380ce19dc009801d8c060742009c06d0032024c03384f108a2007c42280130cee019423c866b0e5e1c1c7d181d1092e04c400e84e90ff61fdc4288749020a01b425684a10b32024c2288135045a043c0378d4b184a3202037c06f011f009c07f406f910632ca00ec01900da1cbc25684a10b32019c23c806f021e088c00e8d4e80df024c04781af017236b200ec06d095a12842cc8093003a04d4116810f02f237646618d79004e072c845401f80da0064033806f0bd21cbc3878677012613c4257801f03a2125c098808f032e06bc7cc406f802619dc03381d100da019c00c80930be21cbc0378225023101be25684a70b8614ec120401380da006433b809300ce13c403284790eda19ac25784ad0942007c00984a70a82074429e8535092e1cbc09886cb020a170c38781db0442211c04c86bf054e3fec03782971b5a0ab453b4105812612bc256801f003a3e8c14a8297011e104c164824102f20412038c0710c5a019a038c07100da0064546806680e33f2403840b9803201b41d2894f12be0ec448c407180da019c00c87330a86004c00e811280df) (ReplayFast.packedGroup 6 0x113c339809d09820a7c0148bfd258e173c23c83fe88a322cc19a442b8b9e10aa227c09d19fa112e03283cd1c461d3c6dc8553209a34da213c427208d10e692984378aa60fa2133c7570b92099c8884377899e0dda216c7311f4e10541204377804a0dda215c6031481000e001832088530d2c0fb89f4884f220c2d98e2a87ff0ffc69c43978b9e0e5a212d1611f1639ba20ec73308521cc20e8c1911c3a074220ccb0305a22c3a1afc553031a17441af44019f821cca133c6ed0de63eac2228dac82bf0d0c0af8a1884bf3e4431a863f04be099a1f8c7110e610f3614f8cfc813b02746d4435d8902421a04ecdbb07e202741ae8f3d1f1e34ec08b8cac86bb36ec33980b700ca100407183cd0ce6344c1ae8cc1081b0a7c54d4401880202dc6898c4b189e0fbc6a6440b84aa388a202c50d1cd50fc603283f1013a36ec202840b1aa2045c663440b816e102c2458673195a180c24080270986260c9018b450af643920a5c48b029614bc7bd440b9982045c6a64405816e00ac0658b4f02ba482c24b804500863134628814887e336ec202867307e2019407183cc880b36ec1f880650803123c69d8d0107ff2ce413682b3053e2c6430786390c2e3dfc42688530ea21d946f943f187e236ea1fdc06519ad0fc605b8d131bae0a7c03280291c460d745fe87570e9e1724084409d9b520fc4032809d02820fde0738e2887e3361c6dd83f101390fce1598f7e87e336f426183b918721c2204ec09d1b510f6e336929a813b36ec011867307e20194072809d07b60f362458a2f07ee0a7c2408e23171a320c3ab874f0dbe1e7c42883cc87b719cc1f983a98bea0aac1d483db1821027603280b706ba344c0148303028202721edc70107b61cca1b1c60f06c50fc61f88dba87ef120463843a989162f8423891bf0a52188430f8ebb0e6610cc21f83a887eb120465643f394220a7c68043f18ce6361c6de8d010986498a0ffc1ff1b6d0fbe01483ed853e022412ac7570e9e1e7c4288dfd00770a7c33782b309a22c6459c8e151106379471592010cc609548d1803b08023e82118cef304610fae71583e98eca0ed21f3c02709024a2a1f1cef305f10f860728a4087bb061479f43d983220c021ebc4811d250f562608da719ee00a494d80b7030e368c0ea8d5a87a72aa4767439b89160e6c1d142d393f60f4c51a82d287a728a41688a1c87a32eb473641058ace041207fc08501fd0a36245828c87771a541dd43998d960e621e7c4d91545041e2b58106829b053470b42c186920b021aec4bf06b90bae1758c1e879b19bc51943c9863a2f8a1e3c4c118690f162458baa851b443414643bb8d1e45aa1dcc4c31e990ede2268c3a876b02043f842c186a60b02169c2d314350ec681d8dd2875f00746ca43ad8872112c0ae911a825b340c0968dc2825704ac29843ab808e123472342f986960be469643a9808e0e6c24683a2874f2f841d143a5940a174c98b43a39fd241241ac439f873e2ae454c82d115610e7e1cf82d505a62a4a1cfca9105ba2ab21cec51f02210e6e36792be87331adc72443978ba6327a1c9c03322990e062ea8c0c82170824085437f82a643d21bdd0df19310dde019801886e7072c2e7906486df11e4273436b80123f7a1b3c04720ed0086016802086cb00c4903436384da4a1a1b0c5cf0aa63c1c8d4435d898213146a642f783be0bda1adc5cf1b510d560568c5e869b183c22e434b839240f219cc1d703990cde80b926486672fa48488d52804303d40104323804e414422d420f830e321a089c1130c4904b60c88da0820f1bdc7ff40b98c1e3baa05bc12d06660c8c23080b9066e02dc95e8107199902de0968333173a2e8419b847f1a020ce466680b719fe083c2734339825a0ccc680833708fe009c19182cb08c202e425f84df018a0ce467f85cf0aa6301c33690e523721d0428888991fca22da19cc12d0666118405c83231746340419b847f0bee0dec66d80830abe480a05bc461066602e41918677060a0ca419f80b6866f118419980b9064604b403e8c64866b154c2e78c0686673c4c19140a18cee0282198c553180d0ca62268fa8864f19dc4fa432386460c9c0968cf6864f00a403f832308f612fc26f80651a62402c5b3866d2556439419387f50b06369a193d22305322d9c01f807f08f612fc95590af0fea1fcc15687e91bfa3a3c82581671ab50c8e191812d09be01942c98ccc864712fc23d802906050c86882929c8633105c39943178baa063494d431382a614747c84311837e2cf2187c5f7092e3a7a182c7011ab90c0e14f8f1a829305247c8849b1ef607943f343018aa6173c76c91a885fb0a7465242f59cfa31ea173c143048909d62ea801c825b04b48d582e7005e04b476a84b9005e47fc13a42e788c2021405c427ba4a209d670f8b3d04333a5c05b412d810a118405c81a9005e086413d847b010a118405c84df025a019413a412d840204b213acd310cda49243fa8e8b044e3c541768d1a84d715447bb421981a23e020fdd02b06b1068e14082770431064e236868b0a3645ba0a0c49700d902e60a080b9003a11ec0c992490fe637f43bd904b037e3b7c66d41078b2612fc336847b24921fec4289043004e1cf40834141817215e425f801d08f60504040803f229a19b492487f50fe63a2c5d48dfd0fba1dec8e591570a0a))) (q (q (ReplayFast.packedGroup 6 0xc67580f918ce019424083658726333a07cc0b708aa340a001c335013a0b4c07c800f06ca000a1b9c1c920c9000e07483a909fe0e941b9848b0cda000c7438a2e86e713046c68bf317e2325c032802909020f5c1b98d26875302dc1d484ff1b850ea600e866d00050d9619a82d3013a03e4007806506c9000e0c685d30982000c94d436581ca0d9c05b80e5003a34f405b84c1092e13fc0148dc306ca00621b9c26525250cd6301833501f211147818310866b03e4007833501aa0c141b94335813a003c07c82d3066a02dc6814335860a03541b980b700fe0cd46e1431182a646d20ccc19906fd0b4e0078da483a3127c25483fc825b1b3423a410f8cda290207cc00f013a04b407c80f1021e33dc0e892231c461d443fa82d309023da2169cc3f192d074691185f5092e0aac583410f80ca03c46d08d051a7e362c911825f031635a415581a113a503e6096800f013a074467b80b7098201946d080d52446388c3a787531bfa1f5c07c8f03021e05f40cd82d3062243a468e431184be322424090f9200e289c2458e591461043e78192231c461d4401480b70bfa01948fb810e8307183c0c1410f995e04c47a48d3c81f302dc6d080f9021e0b4e69e825f1acd03e60cd856d01f2043c2fe815d142e44bc28a853083a30274007812d08a2019469f8d052446388c3a780d5021e0fa20e7c6551c4504b6032800f013a04b40e783a51b4207446758ccf1a0e063c040919883a33684014922305f235043368c46839f36846e38d051b16154c91185d103a104b600780d5013a0b4c0e7837302590be691185530b9e07420e7c09d001e0b4c781866d039e10ac68341cf898236849118a9b05f232ca096c0b71b4204b46818dc30052073a17cc6f307b10b4e0328da11b8e341469f8553032200a4911808d05131d641da427b8abe072c1f5425fa2ea1d3c89141c3804e200208ac5d30229043e24785fd02ba285c0a58e130a3611b413f90171d5e10242cb842c81e731d40e18c72801f003c1ff80f30ce60194087809d04be2ecc05b8d350bea122c5208a2f0ba6120463a402386a2384c5619194801f043c011809d01e619cc1ff825f00ca2ecc007842884bf043c0118065060a12e413d42198696027a011c09d00ca03cc10c80230512043c03280f10ce617d41f085d3003a097c63142898ce6130414f802901122ff454d87570e9e174c63a879f10a237f45b28b690075008e0798065043203c4339810f013a0b4c0118ccb0ba617d41f04023804619cc260829f00520a245fe42d381e6019410c80f1013a043c16986730bea0f842e98ce885a7008c339829f0052311c144ca110ba60ea400e42258ce6089210cc0f30ce6019408782191e060c14112c2ab2262284210cd285060a0aac339913106220864571421182820842007c0651766003a094c74f1bfa38aa079c3e3044a0ffc087809d176638a4079400f897240dc0d2800f012e423471b8ba705a60d4c1438dfb1ab20a22079c065079a03cc17c812908ca46c47ab803318d9119667183d3191d04a664e83d319e103ce1e68065176603cc0e484651d820b4c0948b2885a707f45c791c905a511966d682ab0842281c6ac89e881e70f3464e8cf101e60f4a169c41105a50a2614482d2844b0f8c08783051b5a0a74232847f044a122c08c8ff91495089601381b1097217f49808c1d184208947be81190eba185c3ea845b0937183c306447f87fe32a2232c09d021e0ffc78185fd08ca31b4019866f03fe0acc8eb85a7148111961828dad053a00a404487570e9e1e7c4288dfd1efa2e0c5bf803a88a33c0c71c43ff8282043a1f4c5fd060a057450b912f1b5a14548ba85311ac2066c7104115822a3a520c1c50d03050dce246815d0c06384c50b814b24e209fc80b8eaf08120fc421681ab1c6909de8d487f30aa61304823425f8902476a0d7c7490307180c609410f80ca060c08781af1956045c69c41af821e01940c1809d07fe19cc0958d391b0a04548d3410f830602741f4810f176619cc228410f87d2060c04e806507fe09dc12f867304ee122c087848113060c82087c1af16da043a12fc67323521fd43ea8373194a2cfc24090f90c1e143412f43738ce6305c8d4425f8916097c51742778ce646a43fa87d5016e329c69a8373011e43e413b8d5e87d3060c04e806507fe0fa43398553098246a43f984651de6411c69283b91a35119633991a90fea3a2c67285531a6611cc6bf43e982560ffa0c1cdb903060f8e0328d368307060c04e8553195207fe1f48f7c821f3bcc22286030916052c7d58f2d232a1be4858810f239207fa0afc1531f263dec28b92fb02be3f12095d20b0255060e6dc83e300ca0ffc04e920b08ca36b40c184651b5a154c1da8ef30eca0be4715446588ca34b48cd881d08ef1724672447387d2438a232c5530102133c97f43e39b720f8c6d944638eba028a1f1c09d00ca0ffc231846508e636b40c1c66f1a5a3bcc1f181f71a42060c0da8a8a88e734b42e88553053a1bcc145818f0842206440e81bf05f21f141df837d25b511962a9820a88131ccc204872a88c70ffc095c0cb0056180c0ae8497142e44bc93c8509025511762e7855308a70204603444f9892311401d8d4a87ff0ffc67f83ff00ca113c339809d0982154c8d484530fe51156078836688a7411c66643ff80ca) (ReplayFast.packedGroup 6 0x6ae0628f72835314ac2f48544829319dc0a4415d837e05720afc0d11fb9057633b815c8293122c816852b029105762f48f3505d2122c0a7d02d0a5601440a5cff30a99052602885eb1ef60ba40a1413b8baa06341ed40cb8cda3ada05fc1bf1fe901ce3378ce5056621243d08f0c804719bc12b401b89b208b2002c01b00461db405f81490276032c05b80051b46125c0ae85f71c2606cc011876d1f22111438081d100e504ee0a48005004619ac05b8da71b4640e41ad83d51b51032e0a78005019633dc0028da10542052a065c14f02920014011866b0196333c68384c50275053e0a08149000a11ec011866b029e333c6818d07010240e41908d08829f3684011866b005218246d3414b82ba17dc24b88aa829300146d2413b816e13a468187f303aa40e466e89f910523422065c02924464614698407388e246fc28486290c421cbc81c851b1cd20eac7d1841500220b247854005861e032c002801b80e6008a002c00519fe052405b8005005a008c3358acd1c461d5c3a7879f1b6a07541d5903904da0b7c15984c31aa249046914005800a006c0d5814f005a0524011876d092e11143018a170482384c28b813b025f02dc67d4005803605240118445016e06ac0a7802d0eda125c3018a171cd2384c28b8005027634d2002c603088a06ac73481bf029e44bc0978a170a2e125c709802d0eda001409dc3ab0c5e190c20a872f24c23aea002c4c5053e14c40028e33048d006e016801b1ebe053c0a480230402015405b81a9208218bc1558a0f138a284c09d86a306da397200dc01b0292008c0a581af055644c43148b2119fe388c61182551a71052e05b8d111a96311462481a90815006e24b814f005a0524011876d0cd6057c02381af03aa40e441882ab226209b4314862f0c06285c0a5860d237e08d4286851f0a2e405c34e84ab0e220e3c8b38fd905261bb400d82ad1f8a0b7c0be879b06c21d447788db123fa16442ac8ce682bf052405b80230cd60ef40d4815f044a342c7618d6e844b008c33580b70de63adc6688ce101023e520d4c29d053e342a0afc02d032a38cc24b815e829306a4065c0230eda02fe5a780430196410413f849702ba482c01586031c260522039c041017e00b40a78072835f00b41d541a999fa06bc81c81a8835f069c1e68db3012a34da0d4c44b1b75008e01181a90005008e1128003004606bc05b90390282370a112c023000606bc05b8e331dba40e46818d3d1ace131470c41df887a10c41ac4005830e39dc002836a8047077c01141e5898a3f7a0efc003029e17c40d58445048207940ef9195143e043c80b849708d9008e0d78225000606bc0118231016e40e40a08dce8463000c76e81af1c6602dc01190390462053c2d2820100aa19cc1de8237224606143ab874f0ea21e7c4288dfd0fea444c2eb882d0ed604ec52a81ad089d08de0a08d10846305046ba4023800603dc17b82ab0af217c4719802d1dba014c24b8a170046147c1188ef908da38d4738881100d2405c14283f1003608dc1494247816e357a0d4c5f10196053c0d48247088a09620d7c1af019600ac8d981af000609660ae85f1019600ac77288271c5e38cc17b81a903ca129476582471f6e02447578f8304b6096414b8ffb1f9a1caa118c4971f56102480b83ac84231c1c8eb41af842206bc0a08dc6835f33f410880031dba06bc11883051a9d08c658c8363167106be0018edd207236b42f5815d0b4a080433783bd1a6e19bc14d81af02fa022c3ab874f0f3e21446fe90431bca30f401d41af8cde01540d78185046237946b992851ba508c6159866f05361d743b18e8b0f3e44441d982e08423000c108817d046234140d592231dba34fc7198d690ab241c41da4231842206ac00190391dba36b41698dad042205f411842118422000c2f590391dba36642228e69037e099c6e08d3f1ad21324180904a84cf000c2f584451cd206fc6cc90391dba099c6698d0f19c6132c715830184761d72133c0031b3240e476e829f04cd06be56981af14a9099e180818704cd0c066b980951a41099e133808a842308440018edd1a7e13446828e331c3235a2108cdad000640e476e821105a7334c6878e8d19c908466d681910536000c2f5815d0b4a080402a82ab042108c614d808b08ee1d5a108caa514a606be41985da821f0cb41ce40f98812288a04ecac10115003e2af8c0680070274007800301f206bc16982110602174c032823101ce0cd42fa810e866b174c6a08373196508c6032809d001e000c07c81af04220b4c180806d091a011c2e98d410102301c2af82311ad50c066c6806500da039c1ae8c9685a708446e3806507ee01b6246806c84230194108801d0ba602dc6e18d3d039241940a08cae842308446e341af80ca0274007800301f206bc1698da1060211741dc8ef31a390c062e7855308a6349a169c6f308ba349c0c7866d060106be6c580651a7e133c2a981831b5a34fc1da87650ef233bc3bb41838aa6466c826881681f303e404e800f03060b4c6d2833519461304013866d24920f9c87287f70c1e14340d7433588f212041898cb28307027400780f91b4a173c2a982d300ca0cd42a984e70fea1fcc3fb87d50e920e4c01390f903064a4a1c9d04d18f10cd6240845318f10b4e6d2812b816e368a07cc12b0007003c04e82d3066a)) (q (ReplayFast.packedGroup 6 0x62605b85e9031232fc64084c32492059626c852b02ca1fca0c4c0b70986492411387f3191a31cc26c852b02cb443c0b0c031205903a602680370006137c0de8cd901d2059407081610cee277a0b2c037000611ec23c84df046a443416683b907610586271826281d302b40748c6e809b013401b8f45000600dc0268b2b09be11a48fb8e3a827b0614643413989be11e40e88e3a809b00dc830804c81ff19b42ac8ee3107e205c97c864c809b00dc001812f01fe013409e813908d2052662f845d18e104e6001803709be21e409c8e3b165504f62348063816e018a07fc46918d10136001803701aa04bc07f813918c231c4041804d233104e62348036825f11a463740ff816e11a45ac814918d503a6056822718c1023e0ca8e9a80c74674635404d947e061c0c48c68806f328c001c04d0bea137c097808f000604e40b284810cd613a43fb8749027a0f9c01390e50d5e143403280e70916153c51881352296018c01b90a2811f0134097813d011e0a3409c408f825e137c032813d01ce01340138481011e059400180e90cd6439427483e7153614343fa875121c205f491183950e02167438e87290c9628ac527881f1499023e240808f0a1a0b1487c408f809a178c097813901fe137c03284c3027a039c24081b102fa023c0b041b18b3a1c04155922314110586097813901fe0134240817d21c21cec3a9860f0e920ca209ec12f09be01940268027090203542fe813d036205840b280030cd6439427483e70a1a1fcc30790a1219e16746fe86fd038615a4930813883872f1461b915317bd05862fe80d50ace04e426c8ec9053504f6026812f09be009c240813d02ca000c33590e50a1a15bc3358027090203fc9118f42827b04bc02685fd0ace0cb409cc4df00ca02dc09c8d3c81ff137c0328139199d03a6684836519d5023e8a190e0809b023c026812f09be01945d980ff09be019407483a502ca457c3fa814302ca137c032813d047634720a1c02f033a47bc04884a3026503a626f806501d2099469840e989020964074408f811e04bc26f806501ff04e46a0408f811e013409780fe827b04f46ad40ff82ca009c240815304b203fa09ec0810902156490140ff81d24464842408f825e137c03280b7027a12048ce80e90986023a074c4df00ca089c68e408f8a56136406a902d0592122c028804f0cd62f847bd8eaf02861c4c796404d825e120426f808f01d202dc02683a501fe341c6848ceb1a0613042a992450fe61fb418f8161199d03fe097808f09be013407f8d8d1b96019419a40ff890201fc26f83a5098642548af8d8f220a1fd2026c12f011e01346838ceb025e120405b8d030386333c8de907d017e3372026c04d016e370c6c680270902130c0f08d410066080c07f91551fea081c0f241e1816e0782026c4810986013484a8bf0809b1204129804d098642548af8bf31a4e1fcc3fb8033190a45f2026c48118360132129c5d504ea2fcc261902f1a4e414c870857f0b0e43e473a87d282cb137c26284c102c907868178dc2838702dc8178d02811f04bc26f8f0303c2023a09ec2591a79023e10084df000619ac04784450c060c42047c4df00ca120416984c50066023c85781c309d2094c1b487f304e637f43ca8f310e7e04f2169cda11a82333c17c8d4283c3137c0978f030be20784222831083c304bc26f80651b4204e43368d411d6e333a097c12f1cfa04bc169830b03c10ca624585f509d90786195801d018a0afc33b832906b6078425580b286b70afc226867706523cb49678fa31da10cae195848106b621e4674435ba4921fcc68090e919b50b4e09782d30617137c03d42d3825e0354223804d803a0134169412f86160a94097909b06150c3e2f28567061d0cb606a830f89b23b241e2430b8656333409cc66d0986120492487fb10a2410c3f98dfd0066070c047873d215e3cc408d8369056e0ad4701412f825e39f409c40138c16004a132c4c5004e120484c81bf0eb63cc409a875d0b7e421209cc139025e099418784c320c2120469290790fea1fcc3fb87d50e92001e24082271a76346c80a800706150c3e83084c30902349483c87f50fee1f543a480b70902089c69a8d1b205a00c4185c02f24990b4e816801c84cb04e412cc4c50102009c240866d2492480c87283e70e7a1fd43fd85811d1621448c0904304c904e669c8139025e4184019866d04b104e60978d39016e0b4c2d284c3090200cc6c28301184e308c33690af07ce023c245852b056e0ad41328139026e0cec1528b1085a70b4c180c0b71b690b4e26c80d505a50bde29585ca85a7122c5f081488593009c24090e5011e143409a8790825f0cac09782c90656120426f807b19fe33a4113887919b50b2619584c3004e1204336924919fe33345ce8ba1251643943fa808104ca3a2c3f485810ca10a6e1e2828c81ff35ac07f8d8d0382486a149c23118bd0a4633687631bfa21443f9865f0cc6468438382ad0b9a389c14842858bbe47520e8c1d10789099e1508daa84b336f48998d84825b1b3c0964257869627f2123c18f0312354a0f2c1bf03c9090626f866b000508de3a88773262a424211ac07b1aa508c603d8c62845b0bd464c8c5b191503ce1a580f2844b00c47f741d5849a0a420e8c6cd23b106ce151830a835f173c260874f0ea21fb43fa836f0849) (q (ReplayFast.packedGroup 6 0x403c32f40ff8cda000c079812f011e025c040832108f2035401b84c3003a354c6508821047600c43ae815d013d03ce0018cab0cda409c3f980031dc6321a04bc00318ea0624640408f830200ea003c3970702331a001c03b0986137c24080270006456c16586710fea01948728e8b0a1a001c5d9808f097203cc0d285a10e86025a079c03b09be000c165800717660194047848122b61fcc05b81171a6a346c146821d1a75023e2408027098619c4872915b0fea3a2c08b808f1a721434672802f033a050c07a8f09012215cc0bc83cb1a65001e2408027098619c4872850d09be0b2c0328117000e45642a8856d2406020c68d4007811e045c69c848122b61fdc3a487f50faa1fcc08b8e33000d023e24081171a72089c68d40638566020433880b70986456c1d0920325be1fec000803d10a24a2c87288830c26184430385011ef100ee0318c6509be023c16580650ce202dc031803b098601fc014829f060646345fe84790eae1d3c3cf88511bfa4454821855101e60acc12a8e2b05c208345b240f3898631f463a85d319060f3c7b391d88197458c0e08128811f02dc03180ff194d018e26184df0006045c165867100ca1034666403b81e6137c1658f030076018c0478c650af219c410084c30052032c014807f033602dc26f82cb00ca19c42618c7d16b62d7c14f918d17fa3ae43ab874f0b9a214488a81cf233a1b6c30986111906156c1e385a7102a199441b82af0c39023e07984df05963c0c01d806300ca023c5aa8b5716a6318462f8109027209ec63841098566020c05b867109860e8490192df000200f42b085632516181c3098ecc811f15e43388201098600a404780cb853e46345fe8eb90eae1d3c4288dfd110612f4715408f805202dc26f82cb00ca130c5ae8c7d18e60c0c8c684790e9e08740e88c8280c702dc26f82cb00ca19c42618481004e045c872850d011e066c0318cd10bee4674245859d07f6228c5178a2d24061c5c39285a7027d023e240915b0fe6045c05b84df059601940318b9519a22e4c664821d078a0fea031c6710986103201dc4df01e60b2c032867102be00ec0478c6f18be018c13b8c70811f00ec07984df05963c0c0ca837f007600a407984df05963c0c0af80650ce2032c14f82b31c46311c3ab85cd011e1e7c420403b81e6057c05b84c3007632fc6358e19191900ee07984c309be0b2c032815f03860acc338803b18de31846f78f3318e100ee1598671098600a48c68bfd0eae1d3c2e4879f10a237f4084813d170e00ea0e1cc5f1902386463941b1853a1bcc36f40cb98be32040658c7a82bf02dc26f82cb00ca120408b815f19a20a7c7b441af83ae07347d78195071a12a40ee41819cfa00da0afc4810ce2009c261840521c9052612d8120827b1b14363866681ff013401b813d01fe04ee38084430cee17d42048fa681ff04f40978037000603fc6378c710702154c09d845318bd04ee26f823081ff000c097813d0292057c65580ff005204ea0afcc9f19420e042a981808293137c0018037025e04f403d807f193e32841c08330827b013401b813d0bbe10ea09ec12f009a00dc00180d5165632ac23c910d104200c409e84df0292318c149878318c1052601483330e9e07e40d78188827b2084028800d002a13645f08279033e0e1c87683a2825f013401b815f01e703cc01b8003016e11a463540ff898a03fa079c04d006e057c07940ff8982320a079c04d006e03cc38083b681e700dc7b08003025e11a4799814881d339ec895404d806e03a468c8003009a02dc653404d800632940018c65000603cc0268c95031643843a887f50cda469c65640f381e603a406a84d9034203d480f8fbd050a177c07d852b0a3a1b2c2ce86fd0d3a15240ac8ff30c460fe2079c03701d2346405b8003194e137c02680ff01c200dc00180f303c2070c09e81b1191507866308c6318e2020c2af85d3180d04f60fb81c3027a43843a887f503c230fc64941e19f36320c0e0866d064d03ce0018037009a03a463280f3015903fe0268037000603fc04d84df05260c2c0e1c07f1932354c65084c30abe3ec489141b19f3636c207fc04d006e40bc185801c81e711e46b840e9800632ac07980e9009a00dc73e80ff034700bc07a819d203a128c84b902b208903fe06a8003006e013407480ff01e505866fe8ff5044a208207fcc950baa42640df8161031e03fa0b0c4c3016e0bd465b91a10fe637f40b0809e81ff03d40ce8fbd213206fc80f84c301fe0a940178099093e02dc653847917c2068c8ec80f70a3e3d6a0d1d059225503fe2ea90790fea1ff47788789034503ce0018cab01d2013401b800301e603fc64c8c6918f600a40d7c4c5027503fe0658c6481e70c2c15f8c63193200740c8879703da03fa074c003009a00dc07480f31922331c041855f072e301a079c0f31cfa4b341c0818108a606261dc8c728303114c63a40f38302137c0de818901c207dc4e780f31942324c0e08c8283130afc0c081890616327a0c4c30b01ff318c00e8ca1035e4382074c003009a00dc074818908f611e41528e7d0302137c2f480ff193e324464084c3076205960e084d90a5620848ec80170062185c148809e81ff11ec261866d045a1bcc07f8d5318e632340b291e4831339f40c44181836232e464f8181192106c6123824f1931) (ReplayFast.packedGroup 6 0x5ca182c7ef006d0c0e0738e29028506960e081a4857b19d42d44295839e0acc14f8874807706e401d425185460e2486f819f09622c5414a8011054603d486f83df04a2067c1c484b10aea0af40b99237052a0d5c5b7430199823f8464942fd9de6099217cc23b0eba41ea17ac67506090bbe234824e82671564169403789a200da08dc19d0265042e08d810a8433133c10c41af96e606ba176c6970775092e1258fd285830d0416042d98aea142a169c4d1208d0b369118ece828b17b433a89f30e26051208fc11f0e690b265b48b6507da325a13accb317162e1c1f640079b4e309c6118007195504ee09e813b04ea0fb2162c7c107050aa66578b7b16ee0fb214dc1bf1dbe0d2a149c34b03c10a462fd9182851b0a8404641a583920692142c5f91ea50a0e0e481c119cd09e62f0867c84ef3df43b1885103fe16c4441400380064b5213ac00316fd09ce0018c5484cb000c6d642638006310212ec003187909660018bfe84a7000c601424f800631b2123c00319e109060018ce2846b000c602423180062f32116c0030bb1089e0018482844b000c6e34221800630c2103c003185d080e0018c3283f3000c68a41e58006345a0f0c0031b3907760018cc483a3000c6e441cf8006362a0e6c0031b35070e0018d208363000c6b041a5800635ea0c4c0031af106060018c8e82f3000c6b9416f800635a20b3c003197905960018dd282bf000c6e0415d8006310a0a1c003198504fe0018c9c827b000c658413b80062e0a09cc0031b7504be0018da48257000c65441298006360a08bc0031b7104560018cfc8213000c6824105800634b2072c0031a6d02de0018d4e812f000c5e5408f8006352203ec00318fd01360018d3e80772fb428c8104803b14b40f490fa801f07047ef40038006137c007801d0076013433981510ea21fd48d3807d20720bba026c01d00fa013408a407d816e000c26f81a7003a34d201dc00f0076000c26f81a7003a349201dc00309be11a4002401d8136003c042803b0596137c001800501ca0d9c007803b02a21d3c6fe87570f3e13140148bfd0136021416584df00060014072829f0ce6007479180c1006209b4047403b801e025c03e84c5025600a433683171b4e00ec6d491b10ba6356c62392a72445025e001816b00fb02dc6d1800f0cda01f400e8029098a0c5c04b830081ff354c2af83ea817f12e405f400f81fe04a412084df0006001408b8109012e04bc1108139234e1fcc00184df034e43a469c825d001e0bb209cc0ff09be000c08482ee825f042409481158006137c0d38d308213042407f81290482025c09784c50ba613ac3f98115063e369a097c4df0006001413b8d848257137c00180051af902fe2b680be821303fc0948241022e04bc09581391b7a316c0844139822e04bc05d8002825f03fc09482411b6204ac04b84c5025e47946de412f8ff61e7c4f58da88257137c00180051b0d04a608b89d50005045e00184df034e333407f81171a0204a408a8cf68253137c001800519d1045e00184df034e3334094811700060a0c336885d226504a607f8003016e05ac689411780fa000c0b5801c82133bcc6b240ff812e042407f8117025604a2007c5d50ce6003a095c4df000640e405b80651a6a137c00180052072007405b8673098a316c61c8eec8253000c81c8300822f000c81c812a8213000c4ea80ff816e000c81c8cfa80fb01f400140f3a26233da05fc1a50b3d027e326897b08bd025e0a08002811f0b94106809e80df01f4002406399c23664689404d8006011c1419309000500ee81c8002806f37f4213400f853a003a00ac55920ad003e61c818f0931001e12a8ea28007137c01d80070596000c5d98e290029000e0038015001e00ec2fb84b925021bb42b6803700062dac36f83fd05f9003e01b804d000e003c00183f504f6321a00ac037000600546558007001e19c4001803b04ee2e340d88682809b001c1598081001e19c4001915b24064b7c3fd87f30d8e21446fe8063110638ac2d98b8c802b001c01b800f0006013400a8cc704f6324200ac007006e003c338827707e9003e00a800f016e000c01d828d194d0056003800f016e000c01d801501e6023c23c806f16ee32fc0d88ef3196d023e079800f002a001c15980b70ce2000c8ad92df0fe61b1c6fe80631c5602fc5bb4015800e0b2c26f8065000600ec261809718ea32040b18c3905b1003e00380370076003c847850d002a11e405b8003011d003e0038003007600dc15980b701e6065c07f8479001e329a07fc0f3000e00dc05b82b30ce2000c96f86c700c646745bb40f3800e00dc05b8003009a11e4047cca700df20848ec80310c2e385481083f2809b001c15980810ce2000c8ad83a124064b7c3fa87f300121b1c3b98dfd00c638ac18a8b8716c2059c0b7403789be001c1658065000631da00ac67109860e8400090e4800f005402680370276001a00ac04d0076001c2b3806e800f013401d8ef3000d003e26191d91042185c00790211efd003e00a80311fde3b5a003c08f009a00ec01b82a9025e000c04b808101e611e407f8c9f19220424003800f198d042605b8cbf0986059207fc003025e03cc23c808f012e020433680b709860c8407f83b90baa47946468c93180e1fec3f9882109b24764295855110a237f40188617013e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8c85481950e9e37f49468218832b0094043817d246e0ccc6b14169810206543b2816906ee36ba0cac0331fce35fa0b4cf711b25043600c814706de03ac33d85ff0002009401984d1072a0a8476787570e9e1d4c2e48dfd0e923cc410c81bf01ea043407c872b1bb61a1c3498fa3224904365e984910cf617fc37686890ca6183c42c863504da09f4086862500ba1cc40cc813507323b9a075c19501ea134400081691b620a84767874f1bfa3cc40df87570f8a006433d85ff01021ec42a88e3102f605f41be8fa30e6203ac3954195824e35920b4c0190cf617fc0008127088605a483982a31aee0c2420e8fa7094a49a20b4c327028f006430281690032051c0938195037235aa0cac019024e051c0b481f702a6180400080f5032a07647de87150452488c16683d30e9e06fc135904c845311140fec6751e5907de2348d6d0aee372a0b4c1f7028e05a40938d6d032a03d47de80190c02054c0ec871503fa00040a381271ada03d47de8579003200942688da124461bcc304819110ea196c7738e3515bd07de00c8147000218142a9815303ee368416686f303221d5470d836883ef054c30081f683fb0eb486f41f789a202047b887651e6206fc88541c7833e0e148158ba703fa0d4c1d341a1804a00cc3a3875d0479066628b82d8828f3ecc00041278002009409381a11b62051c7be8dff17cd051e0d08199000213440938db1030a00643ba81c11b1e43843a78dfd1c32051c0dcc491062506860cc81270002454c3ae87510599066600091eb00321814000812703321d3c6fe8f971b0d06661ee8db082d3181400c4127833205a400084d1024e1d3c6fe8f9722a600642208e191b3d06660b48001024e1d3c6fe8759028e15641da416989a20004093874f1bfa3cc40df8f9722a63df40b48b3d1b1d05a600c85f30a3a06e47a78168824f13fc09341698032055605684792485049e0938001004a2fa400c9163088247ac6cf4127800200940198bc7024e00040128be900663d5c6e541479efa454c6e54127824e026c042813b81be2f4c00c412785ea006609c80010032454c3ae8751027613fc0934019803206c209dc139003200040128033027606241bb8d53178e11a40b7413b800204e4012917b022d049e8918264803304e400084d10032049c07a829b165209943ba818b0251049e042809b022317dc0cd856d01ea147476f8e3920561dbc84f822901c600440938fa68033045c00080250aa6006413281910512021a00cc00106ee134400c8295010a026c071819880330c9c30184430622492c1ef82f32329000600c81dd0136055409f800102d200a41d581430bea147476f8b0b034216745d3814702221bf41974001803207740aa813f0392021404d80e1027604f4128818103ee0cac0bf882903721d3c0a19091046e00043ae8fe682d300640aa813f04ca062c0ee81c904bd055600c813b027a0214177413b859604ec00cccad005200640b4851d0be60554234815323c20aa20aac01902aa05a40148c9b1cf20b220b4c15500521344040816904ea3dc43ac8151194505a60148081013611a464f8f7122f61d646a990e104a22cd20aac029075632ac8d88201010a026c2bb85f3096a32348c8923f0611006604d81c7015a11e41d98029007e1184268808100323284180867901ea15dc6639091031a09443ab874f1fbe36c42e48bd9037e0e942a8817b0c1e3e8c2ff8a9502d20bfc39840198136071c1d9803f09a2020400c81551aa609442bb8c99193e0a845b88f70803300a401f84d11fc2006464385771955071e1d981c7005200fc2688081178e32d47f383b11ea90ece0148605007e2f1c65143b18aa6157c13a8577191108fe0df829b035a08fa1d6c4a323e90eae848831f0e9d032e14990e3019635921d4c6791f710e961508e108747021419843a18c1e13541da85511832357c33c88590bfe0d6c1748ddc844f2dec1da82270c22184c2aa85570fc9089e113845885db099437984d10af2021404d80551d4203844f1865b13ca0ed438c86e313b638d42bd89d882ef1a1c1764093871205dc049439d84da1002145cce51d620a2a1cbc07b048d0e4e00583ae871f19bc17092110cc90e1e14f8ca285b314a416c425f899e097c3ba818087070364002438184a205e21bfc18d255d0dce14f8da286df0b2c06a436d8bfe2f4c06f81571e550dae6da847d19550da6563859086cb147443043638c1e09b4191435782ae00b480b911b20da11b2087c47d0996009c798905d15421d7c307826d0fc20d5c31c402182ae067c087802086c3026c0d1c25103450d760a0824e86b707a491a43578c2e056a1a8c05506610cd61368c0e8663026c56742939b5246c46ad41a5834a0a4a126c4b70c02034c8c84173800a07720aacf571941008607a819f02aa2c541c48173246e1a441268d5708220082142c4b505090cb61659223053a31a2195ca9f190d0c560da802f06290ca64fa89e705ba27ba193c09b04a109660e7825304b20fba0e3cc9716ca2da41f7403d9966033c11240238cde0acc2688421053a008c78690690f361e640e481c71d1637f43f786511c0a385493e88830c2200f490e88390c390c862a98472862f093c09dc029027500867a08020813b062c04e4315854e2b52185c75d1c2905ce07a819f07122c54565835706a2) (ReplayFast.packedGroup 6 0xc0978ef304ca339401b8073107e0c140f04003825e000c1328ce5006e01cc41f81331aa5000e01781b5054e026425181b1025e156410584d10566027400281ff04760fac42688830e0e000c00a8172800706fc0d28003075d0016097843705663df47158fd1030200141a5405f8ab2134417c83b500121de45a54037800a339441f8dfd0fde0b4c01b8f7d1bca38ac441855102e6059c0df87070005004e740852b00be07d400983f88123018c15280c104ca01cc06a818f0de613442b98579005e426450680f5033a40ac07081e90722024415682bb05e208e40528ff320b21d742868e351de22aec52b821505010386152857301ee00bc50680f5033a40ac1c8901d01c212947e7824b1fe5038677c81d50d39032e33b82e881833bcc03140a5a04a4262050c47d08b502760e0823b08c5025607a819f21da07ea031c0010229003e000800f022a005600a9061001e018c719816e80c700540079061070604f404084d10ab21ed43eb823b0fbe009c2f581531e66057c09890f7058e116202fc4d917c244aa00acf33001e0b2c1c1801502ce00fc0408e33030215645d4830a802b13447be875d1c6608ec0d8400f801e17ac0008015004e1814268849100be3ccc681847d0fb202042ac823b0f6a1f7c3eb915702a63eb422c405f8bd616947998f7d0eba3a2c268800100be11f4672823b00c6342a02fcf7d0ebe1f843a4875d0faa009c019800108b2017c28681350a8e148487b8cfa802b181400080d909a217ac0408c67056612443378095233a4764630861700290256000913d18d6082c000866f056613542a8855918c2076c10885c6803f13448e380a4803b00cc15991d6801f12448414007890a4762001c4d905ed00060018007003a00042b3885702fa3b4c376800f06ca007c911400f803a000426a808b0eae1724328866b0571001e003801d001e04f406a80030002021404d82ef005202b409f8479012a059c7f0818104a23b7c13281bf05420272007c007001e11e4056812e801f00740008003000e035404a800f20e604ba007c033000e000c268809b02be11a41d780a10eea003c0df8edf02f102861d7818b02fe0e0413240958bbe14745f585671e663d446b881ef029d007e26a8154800f1344159829f10ea0b2c00e80010006159c0428317053e215c769817d0dda022c6fc91108007007c003802900060074000829f178e0254018902d0551007e00e8001010a000c0038317005209d4268809b1c3232247198ace800f000c00e8007005200cc5e3800309a200740008e190182081c110816f1c662bdc0e7826524460b340c686f3003e21d43ab874f0ea61dd473a86110c260ad415b87c50e9207142aa8557058a0282060c4d11c32000c0148033178e302c00e8001010a020404d8047019608047198bdd01822f6c23e81a110d61f543f492d921c1011e24885e709aa3ccc5f0804701be13d2065c01d00060e8a00dc04709463ee2001c01d0002006c33c8fb90946179c76582cb00060354023836b0159008613e824b05f6451200dc003003a050c00080f704e60b2c06a8085097602b4839847902ca476400d861f0d3a147c0d44003803a000c095801d0042032c3b08c868197181401084d11c32354a010c01d000215cc26886050922038401480cb010e00840b0874e81c306340c8837a819700fc00e80010bce135426880871fbe1d3c0df87dd221e148423586170ae6179c26a85c70cf212441ad83c92061008600e800116ee326c01480ad15ee424465b87530eb2007c3eb8457044d000e2348003004a0084199874f003a00042f384d50066134470c9073221e14ac6af4021803a00042f3802509a202040b18af700421dd404381bf0eae1d3c3a987592062467c2e487d7063a41cc3d88267019638240b840cb803a0e84000402195ee15cc165818d0322035401090731b21000e00e80850136038401284d100060ccc3a78dfd1d420ab40d9802506661d3c6fe875906fe021413281bd05da1822001c01d010a026c0708025006613440008af704ca000c30486f305420a343ba866b10ea1d5c3a981bf055a0ad43e2874920620f041be83bf082e0c34136805d0412094c08540a1877e107c08587af00ba1e3c5c44021890a208402884d517c214ac2f38020808f12442f384d50a5632ec589814e804332ec2e084150295007600e816b0142007200fc2a117ee0e92007c029001d007604d801d0042007c1c180291ab635f47f0829320720dca010d2230706008200fc29f003b007424980471c461d3c6fe8e150062007c7204047808e0e0c6be404789ca007424984d10102026c711874f1bfa1ec42a880eb24e2011c81c812d2382122429790170c52032c269903909ca124c1c180f5038e0e340bd8d59082a03c62ff873081d70074249838309a2055c711874f0fba021404d867506da3b9c290850d085e183c31a8da30c2e00fc23540c19b8638646b3401d870600a404280f104b20d9c075810d09ca080c0af8fe11cbe05bc0e88f230182007480f80451e410436711809504ba098c12a40eb853e04ba00cc4930be63a7a000c1470136021409d8147024e006400084d101d615dc839810d1cf235da086c577010208fc12b87750eba05f43f4855110ad03ae07580190cf617fc0a38001024e00cc268810d02d2110c7d3873107e2)) (q (ReplayFast.packedGroup 6 0x404d803d006207e408882408063181400fc005003200cc00180010212341c2bb8f5719b900160028031003d00fe2f98f4f23d1007e0028e0d1ba212dc00c8033099e1694001808101363634929875d1eae1fa46b58551006d00162d28003003e089401e8189000a000c01e81890b4a0d8201ed1eb0031007e00c80330a3a4b9468c8f5702dd006600f803d0032000c01f814313aa089201fc03d003200bc00f85a5013606dc714805102ea0254066816f1eae00fc036815e812b12e480e813c807b006400f84cf010212dc706803d036e15dc84d85f30a3a45fc14c8c891eae429c894866b0ab900f600c8e0d003e000c01e8bd28033007c0018001012a0064683879d18dd006604a801f000215dc00c8c6718c219ec2ae913d1ead0256001800106ba07e200fc2cb0002007c04a800f0aee026413d8c6081330b2c0a0800e812b007c1658003000207e412792850706090404c8246803f0b2c001809b0196025400f8302812b0b2c0018383012a072414d81cc812b034405280d101ae479c04a40d7800602640c44095812a0992068c2cb0706000c0e680bb24a203fa065c0cb006200546e88003193e000c239855f1ac5032e6e884b70b4a000c04d857723de00dc067855108e6327a060c65110861162052c2fd012b108404a40519e7a3d1409e401f85960e0c09540058c06065c00182cb01a2035c22680d5048610d4139844d000a19dc79c400f800600046838baf176219bc0078d1109a6121400f83830c0231bc08c801d0c2e1c1c06e912100a23abc04e401f800600040078d111a0e0acc267809b19e6438c3b1885124fa185c8e08ace801f000c0008d070cde0acc267803f001e33cc0e490e3003e1d8c38385ff0cea02743cf88510662105c93e82e30c2e09b4804400f8006000468383830c0231bc7be84910cea003a050cea70e5d027633a87308133157c2394095853a19bc78f83050f3101ce7a7884a80bf06dc5f7400f8ebe1f8401f84cb08fa119c87b86170a42009c3ae875f0faa1d247ed8061026a003a018c1b70cea2fba007c54704da14341a686388007000c0078e0d006100de017819d02360262018c031012a017c01b80731ac9024633a863c80e702740188073012a00dc0488db0813b0254001800f096e00dc04e8fbb1b89027601b80950062000c00784b709222f4c33a884b019e12a465a810f037e070484b8d6c812b00c404a809d0306368204ec003062a003a04ac55308e600c2048cef3001d00de00184d523d2003a018c00f0062374400140318062000c00784b721a2361a018c5530006003c25b85ff0cea0c24018820b1b0100c66be80031c1a003a010cabf01f100560678bd2801f008400a800f005a055c00180d90926026c2ff867517a63b9c709851f006213540a68fb9094611b413f806904660cdc38990050b8e1cc40f78e64804300dc0074015801e000c3ce80150392133c001800f01b2020404d809120a90056001800f01b20004674400f801e000c302800119d2008400a803180023402010c4390061005600782cb01aa000c027800f000619e424885e7157e3b2c16580d5002a135425180931bba12943b88605013607d465d8020812714b40929234809f19e424885e7157e3b2c00a84d509460d6c6ee84a50ee2006c010c0211aa900c6000800f059603540018b5909a21244302867918c6024c63884d50bce2afc02784a300be31841ad8015006237745eb863d0c1e185c329883f0fba006c89e8c6b1eea443a049c001001e000c3028c630cf213440408553063e17440e487e9102e208c8cd85b918d21c1c22180f0809f000400780030c0a318c33c849116b20b2c06a84d50bce2afc25184a500be31841ad80151bba451414c8b5904961122018c6ed0de61ccc2218c68801f000c050848509a6000404d809318ce0acc337804f18e2003c2f3902d0a56037c01884f51f0e475a027c0010006134c0518b55009e13442428be10102154c19092ff0f66318c634885103be220c38381fc8127000c05080a3090a134c5f0800101260464605804f013a342421c809519d5027604e8002809f0d0c1a7804f0735028e028862101b9025630086751d5e3eac7d391c92161024e05080030c2e03740288017090a134c2378521224247640198be10af2000404084d1012a302c68485531ee210e424e876519d620948e182ad0cba16ec0df81cb19ba19d4757809302ee3eac7948634812b000c30b80dd00a200342698485224247645f080011efa19bc0ff875d0aa215642a98e8b176a339c78a80951b61028600184910002029430b80a118d6319c268866f0566198c42987651bc9028605286170006009c06084cb08fa056c3ef87dd01461f541368c0f0141030600081191a0502960008003013602946358c6717a6037c105800f0aa631c2052c0a50fa6009c06080030002026c5e980df0c6a003c30780a11a06344c2a981fe814b0304000913d1bfa029423e863506c618f2060c675000502960008f7d1a05028e3a28027224d0276248809b001e037c15e40918a420db201bc79d0007000c03140058c0619dc226841c8007000c8308004802b17a406540058252017c0d88005005e000c04d81a3203a00542f48eca802b0244001400580be06740d84003825e0acc2688003000a42640df80a30eba3a2c67282fc800b) (ReplayFast.packedGroup 6 0x99471980e7030a08042d285f1004606b44ed822d105a21a428e8045148a3e744f0404580de01a401f804d061e309402240638a1a01bc034803f009a04247c283c50089008e0348063004603fa031c069013a0146234808e804701a403b84d5013a023c001802300c601442f8829f0cde3a8c3ab874f0b921f74327860f01a6128c07080e90182035a074c47d146e3d1c8e240e1892201da069cfb900ed008e0348022813b005403b406b8ea61f5c3a7802500fe132482f8f8480d301a4029806a80e305241ac406b80d2078c2f88f3509ba031c7cf824500e24774209806b0b8901c606385f103c63cd48a784dd05cd01ae29d84f480d34af4032406789ae02f488040538eda014c7dc836f092201a41a4833d00ce0a1c048406780a61db43b88491096e128c34d83490c4a445c2958067197501a602985e70eda13541a48ac92072124c2798d5500d601a4756405381aa17fc1a386970e2a1db402984d7003a124415c84fb018e1db418d866f00e22e645da8baf0aa617441458b3b064a2d42038c29f0cde1db4014861b1d71014e06982cb068e17fc34b87150eda0cf404e80f900e2014a069ca250bfe0d1c34b87150eda1a3404e80f9088a1c12060d0630a5603a205fc3c31d4502ee23e811680bf17fc04e40218066005600a8e0d01a1005608c8015096e19bc18a80bb053a3acc868807c802b00ac0db9135002a19ac02f40159c1a03442488021002a009c2f9808901a6093474e84f501023d3c92a847d0a1a1bb406040218be612dc06580a1017e038405d87030d2612442f986750e020082070c4910be61084172826d0cea2afc2ae8192817f12dc3cd87991d1619443768279017e01f410e80e0802b02dc00a803282333744044411780720c8a088c1910176061c5c080e081170a7c045810f8eae17245e48732821b2eb40ae4037806e04aa000c001248d042e00083548213000411841058002074a07fc0011a8103de0008c7881e3000463940eb8002347a073c001038503960008bb681c3000468d40dd80022ee206dc00118f9035e0008d4a81a3000469840cf80023202066c00118f5032e0008bbe8177000469940b7800231da052c001178102860008bc2813f0004693409b8002041204cc0011905025e0008d3c812b0004695408f80023332044c0011a4902060008d3480fb000469d4077800202da036c00116b9018e0008bd080a300045e7404d8002025a022c001011d010e0008bbc807f000403e403d8002013201bc1a7006700040724031872e02b423c910d00f60e4a00fce7d00f5006603d81e08007000c0038019000235049338224803300040038b410f3a02da003c0010286000c6598c810032032427e4003800e000c01581a70cde007c0158ef7092a0ab467f802901121d5c2e4879f1c0a3efc16f402b800234e200fc00123f602dc5e78bd1228e351c0158017008a010c00f86752186033c24a84f7145212ac6aa8031202d007e00080b70842007a018c40305d60a5a015c001016e45fc0be8d47019e1254015807700ea09b409a802309f617341178d2f08420b94293821e8047000433a80b6803f03646974007800e00662ff8142800f000400c8c8102860074637866f000d007626b80bd096e13e200cc6750285003e25b91f8800f000c0a887570b9244443768e050c1e1e7c0a186750bfe0e7442c4005818e06ba001c001053232ac00180b71bee0a7c66a4003853208ac6fb8acc8003000c0028001003a007c00c84b7000e43446634007801e046430b8019000200140018023000e36f2011c0230032007425b8001000a000c8688dd68047003c0138f7d0ebe1f843a4875d0faa00140018c2521ee11f408e845908b6184c7fb401f803e00660008018803f005400ec03d00030074031918b02820014000801d03ca17cc0078c71004e3df4248875d0ebe1f543a487e1003e344c23e8c2521ee3cdc22c401f800a000400e8f6f03c9007677a801d000a007c0118db1037645fc6564023803e00740028023006232840678bd3003d00c600e80051e7a32b2011c023001d007e007801d059600140b981e1003e008c6d8401f800a007405d81dc803b003c002801f1b620a7433782b31efa00743ae87630e0e3a2c3cf8f0d05c2105c01881e10bee0282018c00f000a007c6d8829d149609b408c8617005f1244048401f837612e400780050cde3df408c875d0c2e30b461581391d161f542f98703004e126c04f400f806200bc002801f001e07442f984b909a202040db909b00be147414c866b214d00c600f82a5001e426c00f402f801e3bd400fc001003e003c08480052316342200fc063001e0014000801f005e39e4689402f803e0014000802f0c0a33d2017c01f001e001400084910cf2036c638810f0aee0a0a00fc00f096a0ea2007c00f007900660018116801f000c08b8e0d1b4d0016017800f003e374425b8019000a00cc2d2800301363df43af87e103fe09dc7ab855121ee00dc7dd8d74805f147400781b7007e007e00282cb0b4a006400780550006026c08b802f1c5214742fa80e702a639ac3b792fb0a91003e03180050596003c2488313000a0b2c1a88018800b00640198f570062007c002803d8006000467f401f807a007c0028019000215dc14d86791cf212440878ce0807b00140314031800a006402a85a50006))) (q (q (ReplayFast.packedGroup 6 0x2010c0a90001007e0058d088037002c6754019817a000200ac4db0001004e26b8000801f3ba400040078016001a006c001015247ca005c00b08d20032005c00f001604a2007c001003e002e33c800a801b003433c8001001e00340648f0e801f0034007800b8002032426b87710b1e129400080c909ae002c15f8e0b0166005c02492e3052d003e33c800d800239f408a400b8002002c2fa800f001a03140eb819b1ed5003600580150dfa1bdc165800d01aa006c1238235002600641d7401b801a01ec0004019800203ec7ad887a802b002c2fa851d1009002e000800d002a003c018800a802700045a090730005002e0058001001a0054007807b109e0e4a005c001003607ac0f381bf001a003c00a83970152006400985530002006433b800b059603546ee8b410006009403d84cd072621ec245862122c211240588521060e17342db82991f8e208a00dc001001a0054007807b0f2e0e4a00ac1ab0001004e000807b0399002e000800b0219003e73e8000801b19e400080c9109e000406484d7001e003400080c900a6135c160849121e60d1434286910c2a28ea007c0010092079c057400d8002032426b82c303d602ca004c9cb13920b744e14007a44603ca002c29f1471000600280330f3a00840478007006617fc8b8850d02ae1244709867501b20084047800100a610bc307808906be01f40a6814506ae101c89d4005800a0002003c29f01a100060158009006614742f984b509220034003802909fe3bbc08386751dce134c7a780f90a8a03f4080817d0dda000442d80870d321d5c08985c9098d00360a0802a801300cc28e85f3096a023c0db8072800f00cc02985e709aa00140018015011e001c33c83a905723b2c839801b01ad001e00a8023159d00160108007000a01f40118009159e00f2004c03300060084047800500fa02840659073015a020423c800c800f19bc010808f053e000c75187570b92193c05286110006008404780050cde009414f8eb91d461d4c3ac87550f0e1d5c3cf803f0e9e010c01d807f0aaa2f6400382e504e20b8415880370fae009403f818d0012003c077850301da1e2c3bf810500b61162007c5550e7209243c68137042e143c091850680131554004803500ae0cec78085850a0d001e010808f00063a8c3a7803b00fe15545ec8005053e19bc3ab80430f3e00fc3a98749004a1d6401b818d0836108c00382d100261cdc00780450012155419d850f0a0d01162aa802500fe017439a82150a06441a003c29f0cde3a8c3ab879f007e17243278851004a3ae43a7807f05be143c42f8059008e001c41b883d0e6e01143dc4047910a221c39b878b008b03b439a403f855e09bc16f403b804200140478003053e19bc75187570e9e010c2e4864f0eaa1e1c3a9874910a21e7c0128eb90dde1bc43e387b7102a221c41d800705620abc4398037004a01fc0c6801305ca09c43b38137006a047c10b401385a2004a01bc00500fa008c044401388461d9c007c13723e1001e337838f05c20b7c2648660800b0084047800300fe02fc0018021011e133403f8f710eb2424c002847d001e11a404d80950cee17fc003400f807a027c04b86010cea001e184811121c1001605680d0800702dc01d804500060014003802900fe00dc046874f202a32b2003c013070d00160228003000a0e54095818d007e083a002c045000e04ac01b8013001e011c5ac8c7118ce31a42a984cd065a19bc97f8eb3010632540028c60808f0114003812b00fe1bec0148047011a06341078191007f00fc64a4047806e004c3ab874f0b92405465a8ce51b6101167c4812a807f031c19c81af07122dd201bc0370077003c6324037802600fc14f80372446302c01d8cb301ee46bc6438f65051e32ba01fc0370922008c01b84d50026003c2f686751dde0af4279802901be128c7658e2300061d5c3a7875310a21f743eb8047181640bc0268caf0126132470c8c8703da1b2483380450e0e148430b803e808f388c3ab85c91c0a008c64a80370bda135433a84f30946024c0078013057a037c026902f00a63bbc001818d0c1e28ec023808a809b13540f987132551011e1a083751aa9011631a80910c1e01c422f8379158d00fe264846b21a619a2009c0130f4604aa009c0330cf2011c00980cf05223254022800f011e00fc142874f22c6321a023c00f08f2042a009c00f011e011c64a801307160262023c00f00a10116007808f019a004c04c802908d232540c5828d0e9e1d5470d919b019e00fe0098099006608742bb8c86802700fc05b400d89aa433425185ed0cf2008c17488211976013c0068012807f00fc01b80c90ee100fe33c8036801f04ac00780150255008e011804d00d20342011ce33008a01a4023802301b203c2011c04500d2008c01f808f1d461d5c2e486751f72128c24880dd01ca17bc26a911100d60304075404780c601a40228dd1011e3a8c3a987d7004a01540268053008e3c142868f850101018e0348083004615640228dd1011e061c14f8029011a1d3c031806d009a011c5ec80da80c70364022404d8c0a01160348032807f01a4010402380d2008c010808e804700fc034802308d200f2011d18b004500fe011918b004601a4037803f004a3a8c3a987d7008a018c2b7404580d201bc01f8ea30ea61d2404282cb01c6) (ReplayFast.packedGroup 5 0x40c5934045964629a419281031611008e037805304020f9479481bd0046124451d4041803610845a88b2d064a0b3c59d8b491639005e00d8017169201040228213165a0b3c58e404595620b3c553404180360b6c16a8a9d04262c0200bc01b0842005c16a8041064a2cbc1098ab28083010400d40178036005c1928b3b04262ad200bc0450035004e20b8009002217fc8ca80530026012c0328017081e43fc033404595b6084c5a84041964a084c55540118006096c008400980aa000c01e802b082e17fc8ca805300361cc43718025082600ec109820d042a011402380210082016c00440478036084c106804500a6105c19480470092016e11182611fe5011620b89d100422a2c16e8a7e808701bc02d402580de006c001803d005617fc20b804504260e7c021802500b70f94794885880870b5c021404780360854106804680ab17fc18c404794ba0b7452c403b8076011c16e804d94820084574404795c20084500403b80a6006c20b8209040a00ec7f9804704c2088c54b82dd15a5011602282dd05aa2bca022cb2d05a22bea021c2cf05b62bd201ec5ff082e018c3988733083a1b8c854804e8037006c01ac07300b100a602d85290bfe014c33a803d2065006e01480590bfe105c0268675003a33a414f810f1d9d000e00d8002805b006c02c4025804a106416e8268804b2bc457682d515dd000e0168035004a000a01ec61f00b900ee53a8a7905ba298a01bca6914ce0b74530401180aa00f2001c011000500d60ab8002805b12540014025805a000a00dc03b0005005600a83a6802300dc03a400d80b201dc01280190056006c03f800d001600440c890e100c61d3c80a80448023016403b80250056121c008400d8056016403b8025090e006400d800d1aa6004470c84cd00c60112008c05900263bbc021400d80b201dc06a802b090e0174310838901ea067c86f800d09620a5c035801121d900ae03b8059004a01bc01a802b006200a484987530e9207c4136847d031a1cec307807990b2016201ac059003200d203bcbd300b101ce0128bd280e312dc033406f80b212d4033c01310950136001804d00b100060338000803b0074000406d884a0002035c3d1000101a603c800080cb0484000400b80163682031cf65000101765dd800080b7458400040598002002c0324057975a0002028d02f0001013e7378000809b499c000404b816a0002024c0a70001011e0258000808b002c6c7404380163632020c0ab000100fe00582aa807b002c143403b8186000201bc041000100d60058cf68067002c6d440318016369a015c00b1b4500a60058d7c804b031c000402383ce)) (q (ReplayFast.packedGroup 4 0x1a402c404180de2b3201ed0dd00b100ee77380588007000c0b640378006086a018c00312d100a625b8058804f000c170402580060b92011c06f19fd00860378030803b19d402c401b8922016200cc01900b1005e2428058802b17fc02c400980b200240518485005210cc21f8014802701c402c401180b2009c3ef87e30faa1d3422d833500c1003e004800f06ea11b2004c05300b1000e02c86750bfe000c00d8417007a00ac210800902b21cc439986e300220b54009802506e2005c10a8b2f064a2c9200bca6f064a29aa009c003007a00ac00882dd05b617fc20b80090e661cc43718159003610848ca8013002e084c1068021003a29440218036803b0dc4192801c8043297c01089cc803b296c01089c6802f004c0ac833f0036108401d8a7b06e20c945384013867e006c2108215041200ec1b88a2100422bac1928ae4802300240ac801b0bfe0044009821504120132009c01b14f2272c106802114b900462ff841700121ccc39886e302b2006c001803d00561084012804106e20854539832514f9002620b805f0012004402a801b000600f401584210bfe00743718013082a005c02282db05aa008c5978b01064a2d245924023803608540118b0514ca0c940818afc808b005c00d8421003a010410a8023008a0b3c5988a6d064a) (q (ReplayFast.packedGroup 3 0x15c0028017008601442978009002a007400f800b0ba2000c8cd84cd026a205c80a803b0fda00c428f800f00d9001e0038029006a011467440078052001c00987850ea23a8c33780208027004c003c057001200a400340138cde004c014802180ae001400e8009002a00842e8803f163900860288d00802701443378057000a3a8c0c687570b921e7c012802704da0ab402781bf006e17440048079017236c2002c0210026008c0098041000a3a8a014c019005200f2008c47d0072006c008815b0c2e00bc31a826d0c1e02ea022cea3053e00163ab879f0cde0014012860f04da01e2000c00100b100be01780588087) (ReplayFast.packedGroup 1 0x1dc016800500360074000800309920042001c00319f5001600180450055000e00380510066001c006800517ca001c03b8019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30905 : (runProg 6 (evenMask 217) (s30905,get4 s30905 0) p30905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h18 h34 h38 h54 h55 h74 h82 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,(R Z4792 u8 8),Z777,Z777⟩,⟨(R u27 Z1572 27),Z6318,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u108 Z2479 108)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3880,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1033 116),Z5063,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u34 Z1831 34),Z6742,(R u34 Z1831 34),(R u34 Z1831 34)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u74 Z496 74),Z4260,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1246,Z5424,Z1246,Z1246⟩,⟨(R u57 Z2070 57),(R (R Z6954 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u128 Z3200 128)⟩,⟨⟨Z674,Z4572,Z674,Z674⟩,⟨Z1470,Z5998,Z1470,Z1470⟩,⟨Z2335,(R (R Z7402 u18 18) u82 82),Z2335,Z2335⟩,Z3465⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3750,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z805,(R Z4831 u8 8),Z805,Z805⟩,⟨Z1620,(R (R Z6372 u18 18) u82 82),Z1620,Z1620⟩,(R u116 Z2630 116)⟩,⟨⟨(R Z323 u8 8),(R Z4008 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u54 Z1115 54),Z5090,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 Z1890 101),Z6788,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u27 Z529 27),Z4344,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5500 u124 124),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z7060,Z2170,Z2170⟩,(R u128 Z3300 128)⟩,⟨⟨(R u74 Z704 74),Z4648,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1506,(R (R Z6047 u18 18) u82 82),Z1506,Z1506⟩,⟨Z2380,(R (R Z7501 u18 18) u82 82),Z2380,Z2380⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z826,(R Z4885 u8 8),Z826,Z826⟩,⟨Z1646,Z6571,Z1646,Z1646⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z385,Z4064,Z385,Z385⟩,⟨Z1180,Z5155,Z1180,Z1180⟩,⟨(R u37 Z1960 37),Z6851,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4436,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1380 91),Z5713,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2264 108),Z7112,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3339⟩,⟨⟨Z726,(R Z4728 u124 124),Z726,Z726⟩,⟨Z1525,(R (R Z6115 u18 18) u82 82),Z1525,Z1525⟩,⟨Z2429,Z7652,Z2429,Z2429⟩,Z3596⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3841,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z973 91),Z4937,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z6715,Z1765,Z1765⟩,(R u55 (R Z2828 u53 53) 55)⟩,⟨⟨Z401,Z4168,Z401,Z401⟩,⟨(R Z1225 u8 8),Z5201,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2016,Z6923,Z2016,Z2016⟩,(R u57 Z3118 57)⟩,⟨⟨(R u108 Z611 108),Z4512,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z5965,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),(R (R Z7312 u18 18) u82 82),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3386⟩,⟨⟨Z758,(R (R Z4765 u8 8) u124 124),Z758,Z758⟩,⟨Z1544,Z6250,Z1544,Z1544⟩,Z2463,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,(R Z4803 u8 8),Z783,Z783⟩,⟨(R u91 Z1586 91),Z6332,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2516 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3885,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1070 85),Z5067,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1851,Z6767,Z1851,Z1851⟩,(R u121 Z2932 121)⟩,⟨⟨(R u74 Z501 74),Z4280,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1250,Z5439,Z1250,Z1250⟩,⟨(R u121 Z2093 121),Z6977,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u55 Z3225 55)⟩,⟨⟨Z681,Z4584,Z681,Z681⟩,⟨(R u85 Z1481 85),Z6006,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2345,Z7425,Z2345,Z2345⟩,Z3475⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3756,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z811,(R Z4855 u8 8),Z811,Z811⟩,⟨(R Z1630 u64 64),(R (R Z6380 u18 18) u82 82),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u116 Z2680 116)⟩,⟨⟨Z334,(R Z4020 u8 8),Z334,Z334⟩,⟨Z1135,Z5100,Z1135,Z1135⟩,⟨(R u101 Z1895 101),(R (R Z6798 u18 18) u82 82),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z550 91),Z4364,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5547,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2198 108),Z7071,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u74 Z708 74),Z4668,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1511,Z6068,Z1511,Z1511⟩,⟨Z2386,(R (R Z7507 u18 18) u82 82),Z2386,Z2386⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z852 u18 18) u21 21),(R (R Z4891 u8 8) u124 124),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u128 Z1650 128),Z6579,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u54 Z2768 54)⟩,⟨⟨Z389,Z4096,Z389,Z389⟩,⟨(R Z1199 u119 119),Z5164,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6885,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z596,(R Z4460 u124 124),Z596,Z596⟩,⟨(R u91 Z1384 91),Z5778,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7137,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3353⟩,⟨⟨Z733,(R Z4740 u8 8),Z733,Z733⟩,⟨Z1529,Z6134,Z1529,Z1529⟩,⟨Z2433,Z7662,Z2433,Z2433⟩,Z3615⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,⟨(R u91 Z982 91),Z4962,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1789 u33 33),Z6720,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u55 (R Z2832 u53 53) 55)⟩,⟨⟨Z405,Z4192,Z405,Z405⟩,⟨Z1230,Z5294,Z1230,Z1230⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6932 u18 18) u82 82),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z625,Z4525,Z625,Z625⟩,⟨(R u27 Z1402 27),Z5971,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z7335,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3432⟩,⟨⟨Z763,(R Z4769 u8 8),Z763,Z763⟩,⟨Z1548,(R (R Z6293 u18 18) u82 82),Z1548,Z1548⟩,(R u128 (R u108 Z2467 108) 128),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,(R Z4809 u8 8),Z790,Z790⟩,⟨(R u91 Z1596 91),(R (R Z6358 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u54 (R u34 Z2547 34) 54)⟩,⟨⟨(R Z294 u69 69),(R Z3980 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5074,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6773,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 Z508 74),(R Z4304 u124 124),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1254,Z5465,Z1254,Z1254⟩,⟨(R u34 Z2134 34),Z7003,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u128 Z3241 128)⟩,⟨⟨Z691,(R Z4612 u124 124),Z691,Z691⟩,⟨(R u85 Z1493 85),Z6012,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2354 u38 38),Z7435,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3509⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z817,(R (R Z4865 u8 8) u124 124),Z817,Z817⟩,⟨Z1635,Z6463,Z1635,Z1635⟩,(R u116 Z2689 116)⟩,⟨⟨(R Z349 u69 69),(R Z4032 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u55 Z1157 55),Z5111,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1901 101),Z6821,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z558 91),Z4388,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1363 27),(R Z5581 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2222,(R (R Z7083 u18 18) u82 82),Z2222,Z2222⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z712,(R Z4684 u124 124),Z712,Z712⟩,⟨Z1515,Z6080,Z1515,Z1515⟩,⟨Z2394,(R (R Z7517 u18 18) u82 82),Z2394,Z2394⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z938 27),Z4905,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6584,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩,⟨⟨Z393,Z4116,Z393,Z393⟩,⟨Z1206,Z5172,Z1206,Z1206⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6892,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z603 74),Z4476,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1389 91),(R Z5847 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z7158,Z2276,Z2276⟩,Z3373⟩,⟨⟨Z748,(R Z4752 u8 8),Z748,Z748⟩,⟨Z1534,Z6148,Z1534,Z1534⟩,⟨Z2439,Z7700,Z2439,Z2439⟩,Z3620⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,⟨Z1006,Z4984,Z1006,Z1006⟩,⟨Z1813,Z6726,Z1813,Z1813⟩,(R u55 Z2869 55)⟩,⟨⟨(R Z429 u10 10),Z4220,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1235,Z5323,Z1235,Z1235⟩,⟨Z2056,Z6938,Z2056,Z2056⟩,(R u54 Z3175 54)⟩,⟨⟨Z647,(R Z4544 u124 124),Z647,Z647⟩,⟨(R u91 Z1422 91),(R (R Z5976 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z7347,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3441⟩,⟨⟨Z768,(R Z4776 u8 8),Z768,Z768⟩,⟨(R u27 Z1554 27),Z6301,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u128 Z2471 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R Z4814 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1608,(R (R Z6368 u18 18) u82 82),Z1608,Z1608⟩,(R u55 Z2606 55)⟩,⟨⟨(R Z298 u69 69),(R Z3993 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1095,Z5084,Z1095,Z1095⟩,⟨(R u37 Z1879 37),Z6782,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z512,Z4324,Z512,Z512⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5474,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2150 74),Z7022,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u128 Z3293 128)⟩,⟨⟨Z700,Z4628,Z700,Z700⟩,⟨Z1502,Z6042,Z1502,Z1502⟩,⟨Z2376,Z7456,Z2376,Z2376⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3787,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z822,(R Z4870 u8 8),Z822,Z822⟩,⟨(R u128 Z1642 128),Z6510,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u116 Z2696 116)⟩,⟨⟨Z381,(R (R Z4040 u8 8) u124 124),Z381,Z381⟩,⟨(R Z1169 u21 21),Z5144,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1940 101),Z6833,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z582,Z4416,Z582,Z582⟩,⟨(R u27 Z1372 27),Z5616,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2256 108),(R (R Z7089 u18 18) u82 82),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3321⟩,⟨⟨(R u74 Z716 74),Z4704,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1519,Z6108,Z1519,Z1519⟩,⟨Z2406,(R (R Z7540 u18 18) u82 82),Z2406,Z2406⟩,Z3579⟩⟩,⟨⟨⟨Z151,Z3835,Z151,Z151⟩,⟨(R u91 Z964 91),Z4921,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6612,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,(R u55 Z2813 55)⟩,⟨⟨Z397,Z4148,Z397,Z397⟩,⟨Z1214,Z5182,Z1214,Z1214⟩,⟨(R u101 Z1995 101),Z6917,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4492,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1393 91),Z5956,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),Z7301,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3380⟩,⟨⟨Z753,(R Z4759 u8 8),Z753,Z753⟩,⟨Z1539,(R (R Z6240 u18 18) u82 82),Z1539,Z1539⟩,⟨(R Z2459 u64 64),Z7803,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3637⟩⟩,⟨⟨⟨Z191,Z3874,Z191,Z191⟩,⟨(R Z1014 u52 52),Z5038,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,(R u116 Z2904 116)⟩,⟨⟨(R u65 Z443 65),Z4240,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1240,Z5381,Z1240,Z1240⟩,⟨Z2061,(R (R Z6948 u18 18) u82 82),Z2061,Z2061⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z669 u69 69),Z4560,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1428 91),Z5994,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z7371,Z2329,Z2329⟩,Z3449⟩,⟨⟨Z773,(R Z4783 u8 8),Z773,Z773⟩,⟨(R u27 Z1565 27),Z6308,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u128 Z2475 128),Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z778,(R Z4795 u8 8),Z778,Z778⟩,⟨(R u91 Z1580 91),Z6319,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u128 (R u108 Z2480 108) 128)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3881,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1034 116),Z5064,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6743,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u74 Z497 74),Z4264,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1247,Z5427,Z1247,Z1247⟩,⟨(R u57 Z2074 57),Z6973,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3203⟩,⟨⟨Z675,Z4573,Z675,Z675⟩,⟨(R Z1473 u21 21),Z5999,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2336,(R (R Z7403 u18 18) u82 82),Z2336,Z2336⟩,Z3469⟩⟩,⟨⟨⟨Z35,Z3752,Z35,Z35⟩,⟨Z806,(R Z4836 u8 8),Z806,Z806⟩,⟨Z1623,(R (R Z6377 u18 18) u82 82),Z1623,Z1623⟩,Z2636⟩,⟨⟨(R Z324 u8 8),(R Z4009 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1123 85),Z5093,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1891 101),(R (R Z6794 u18 18) u82 82),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u27 Z531 27),Z4348,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,(R Z5503 u124 124),Z1307,Z1307⟩,⟨(R Z2193 u44 44),Z7062,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u128 Z3304 128)⟩,⟨⟨Z705,Z4652,Z705,Z705⟩,⟨Z1507,(R (R Z6048 u18 18) u82 82),Z1507,Z1507⟩,⟨Z2381,(R (R Z7503 u18 18) u82 82),Z2381,Z2381⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z827,(R (R Z4886 u8 8) u124 124),Z827,Z827⟩,⟨(R u128 Z1647 128),Z6572,(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,⟨Z1182,Z5156,Z1182,Z1182⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6857,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z592 74),Z4444,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1381 91),Z5716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),Z7113,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3341⟩,⟨⟨Z728,(R Z4735 u8 8),Z728,Z728⟩,⟨Z1526,(R (R Z6116 u18 18) u82 82),Z1526,Z1526⟩,⟨Z2430,Z7654,Z2430,Z2430⟩,Z3602⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3854,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z977 91),Z4945,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1773,Z6716,Z1773,Z1773⟩,(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨Z402,Z4176,Z402,Z402⟩,⟨(R Z1226 u8 8),Z5218,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2028,Z6924,Z2028,Z2028⟩,(R u121 Z3132 121)⟩,⟨⟨Z618,Z4516,Z618,Z618⟩,⟨(R u27 Z1399 27),Z5966,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2296 37),(R (R Z7314 u18 18) u82 82),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3388⟩,⟨⟨Z759,(R Z4766 u8 8),Z759,Z759⟩,⟨Z1545,Z6258,Z1545,Z1545⟩,(R u128 Z2464 128),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3718,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z784,(R Z4804 u8 8),Z784,Z784⟩,⟨(R u91 Z1590 91),(R (R Z6354 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2529 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3922,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1073 85),Z5069,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6768,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u74 Z504 74),Z4288,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1251,Z5441,Z1251,Z1251⟩,⟨Z2112,Z6983,Z2112,Z2112⟩,(R u55 Z3231 55)⟩,⟨⟨Z685,Z4588,Z685,Z685⟩,⟨Z1483,Z6007,Z1483,Z1483⟩,⟨Z2348,Z7426,Z2348,Z2348⟩,Z3479⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z812,(R Z4857 u8 8),Z812,Z812⟩,⟨(R Z1631 u64 64),(R (R Z6382 u18 18) u82 82),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u116 Z2683 116)⟩,⟨⟨Z343,(R Z4021 u8 8),Z343,Z343⟩,⟨(R (R Z1147 u82 82) u118 118),Z5102,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z1896 101),(R (R Z6800 u18 18) u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u91 Z554 91),Z4372,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u74 Z1345 74),Z5550,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2201 108),Z7073,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨(R u74 Z709 74),Z4672,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1512,Z6070,Z1512,Z1512⟩,⟨Z2388,(R (R Z7513 u18 18) u82 82),Z2388,Z2388⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4892 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u128 Z1651 128),Z6581,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u54 Z2771 54)⟩,⟨⟨Z390,Z4100,Z390,Z390⟩,⟨Z1201,Z5165,Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z6886,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u108 Z598 108),Z4464,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1385 91),Z5784,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7139,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3355⟩,⟨⟨Z739,(R Z4747 u8 8),Z739,Z739⟩,⟨Z1531,Z6138,Z1531,Z1531⟩,⟨Z2434,Z7673,Z2434,Z2434⟩,Z3616⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z985,Z4966,Z985,Z985⟩,⟨(R Z1791 u33 33),Z6722,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2859⟩,⟨⟨Z406,Z4196,Z406,Z406⟩,⟨Z1232,(R Z5295 u124 124),Z1232,Z1232⟩,⟨(R (R Z2035 u8 8) u38 38),Z6934,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3155⟩,⟨⟨Z628,Z4528,Z628,Z628⟩,⟨(R u27 Z1403 27),(R (R Z5973 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z7337,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3434⟩,⟨⟨Z764,(R Z4771 u8 8),Z764,Z764⟩,⟨Z1549,(R (R Z6294 u18 18) u82 82),Z1549,Z1549⟩,(R u108 Z2468 108),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z793,(R (R Z4810 u8 8) u124 124),Z793,Z793⟩,⟨(R u91 Z1597 91),(R (R Z6359 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u54 (R u34 Z2558 34) 54)⟩,⟨⟨(R Z295 u69 69),(R Z3984 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5077,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z1862 108),Z6774,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 Z509 74),Z4308,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5466,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2140 u10 10) u44 44),Z7004,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z694 u10 10),Z4616,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1496,Z6030,Z1496,Z1496⟩,⟨(R Z2355 u38 38),Z7438,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z818,(R Z4866 u8 8),Z818,Z818⟩,⟨(R u128 Z1636 128),Z6464,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u116 Z2692 116)⟩,⟨⟨(R Z350 u69 69),(R Z4033 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u55 Z1158 55),(R Z5112 u124 124),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6823,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z560,Z4400,Z560,Z560⟩,⟨(R u27 Z1364 27),Z5602,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2250 108),(R (R Z7084 u18 18) u82 82),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z713,Z4688,Z713,Z713⟩,⟨Z1516,Z6081,Z1516,Z1516⟩,⟨Z2398,(R (R Z7531 u18 18) u82 82),Z2398,Z2398⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,⟨(R u27 Z941 27),Z4906,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6606,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩,⟨⟨Z394,Z4132,Z394,Z394⟩,⟨Z1208,Z5174,Z1208,Z1208⟩,⟨(R u101 Z1985 101),Z6893,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4480,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1390 91),Z5953,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),(R (R Z7293 u18 18) u82 82),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3375⟩,⟨⟨Z750,(R Z4753 u8 8),Z750,Z750⟩,⟨Z1536,(R (R Z6237 u18 18) u82 82),Z1536,Z1536⟩,⟨Z2444,Z7770,Z2444,Z2444⟩,Z3632⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,⟨(R (R Z1011 u18 18) u52 52),Z4987,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,(R u54 Z2875 54)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4224,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1237,Z5333,Z1237,Z1237⟩,⟨Z2058,Z6940,Z2058,Z2058⟩,(R u54 Z3178 54)⟩,⟨⟨(R Z665 u69 69),Z4548,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1423 91),Z5986,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z7362,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3443⟩,⟨⟨Z770,(R Z4777 u8 8),Z770,Z770⟩,⟨(R u27 Z1558 27),Z6303,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u108 Z2472 108),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z801 u8 8),(R Z4815 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1614,(R (R Z6369 u18 18) u82 82),Z1614,Z1614⟩,(R u55 Z2613 55)⟩,⟨⟨Z300,(R Z3996 u8 8),Z300,Z300⟩,⟨Z1109,Z5086,Z1109,Z1109⟩,⟨(R u37 Z1881 37),Z6784,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z518 27),Z4328,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5479,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2155 108),(R (R Z7054 u18 18) u82 82),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z701,Z4636,Z701,Z701⟩,⟨Z1503,Z6044,Z1503,Z1503⟩,⟨Z2377,Z7462,Z2377,Z2377⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3789,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z823,(R Z4874 u8 8),Z823,Z823⟩,⟨Z1643,Z6512,Z1643,Z1643⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z382,(R Z4044 u8 8),Z382,Z382⟩,⟨(R u85 Z1175 85),Z5146,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1957 u98 98) u118 118),Z6834,(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4424,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),Z5634,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),(R (R Z7090 u18 18) u82 82),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3322⟩,⟨⟨Z717,(R Z4712 u124 124),Z717,Z717⟩,⟨Z1520,Z6110,Z1520,Z1520⟩,⟨Z2408,(R (R Z7541 u18 18) u82 82),Z2408,Z2408⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3837,Z161,Z161⟩,⟨(R u91 Z967 91),Z4924,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6654,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,(R u55 Z2815 55)⟩,⟨⟨Z398,Z4152,Z398,Z398⟩,⟨Z1216,(R Z5187 u124 124),Z1216,Z1216⟩,⟨(R u101 Z1997 101),(R (R Z6918 u18 18) u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z608,Z4500,Z608,Z608⟩,⟨(R u27 Z1395 27),Z5957,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2287 37),(R (R Z7308 u18 18) u82 82),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3382⟩,⟨⟨Z754,(R Z4761 u8 8),Z754,Z754⟩,⟨Z1540,Z6245,Z1540,Z1540⟩,(R (R Z2460 u44 44) u64 64),Z3641⟩⟩,⟨⟨⟨Z192,Z3875,Z192,Z192⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z5039 u124 124),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u34 Z1819 34),Z6737,(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z450 65),(R Z4244 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1241,Z5399,Z1241,Z1241⟩,⟨Z2062,(R (R Z6950 u18 18) u82 82),Z2062,Z2062⟩,Z3194⟩,⟨⟨(R Z670 u69 69),Z4561,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1446 u124 124),Z5995,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2330,Z7372,Z2330,Z2330⟩,Z3456⟩,⟨⟨Z774,(R Z4785 u8 8),Z774,Z774⟩,⟨(R u27 Z1566 27),Z6313,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2476,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R Z4801 u8 8),Z780,Z780⟩,⟨(R u91 Z1584 91),Z6320,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u128 Z2481 128)⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨(R u116 Z1035 116),Z5065,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u108 Z1849 108),Z6764,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u74 Z498 74),Z4272,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1248,(R Z5428 u124 124),Z1248,Z1248⟩,⟨(R u57 Z2076 57),Z6974,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z3209 u118 118)⟩,⟨⟨Z679,Z4576,Z679,Z679⟩,⟨(R u85 Z1475 85),Z6000,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2341,(R (R Z7405 u18 18) u82 82),Z2341,Z2341⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,(R Z4843 u8 8),Z808,Z808⟩,⟨(R Z1628 u64 64),(R (R Z6378 u18 18) u82 82),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R Z2646 u119 119)⟩,⟨⟨Z326,(R Z4012 u8 8),Z326,Z326⟩,⟨(R u85 Z1124 85),Z5095,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1892 101),(R (R Z6795 u18 18) u82 82),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z544 91),Z4356,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1329 u18 18),Z5514,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2195 u44 44),(R (R Z7068 u18 18) u82 82),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u128 Z3305 128)⟩,⟨⟨Z706,Z4660,Z706,Z706⟩,⟨Z1509,Z6058,Z1509,Z1509⟩,⟨Z2382,(R (R Z7504 u18 18) u82 82),Z2382,Z2382⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z828,(R Z4887 u8 8),Z828,Z828⟩,⟨(R u128 Z1648 128),Z6577,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u54 Z2764 54)⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,⟨(R u85 Z1186 85),Z5158,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1962 37),Z6858,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z593 74),Z4448,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1382 91),Z5770,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7119,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3351⟩,⟨⟨Z729,(R Z4736 u8 8),Z729,Z729⟩,⟨Z1527,Z6124,Z1527,Z1527⟩,⟨Z2431,Z7655,Z2431,Z2431⟩,Z3603⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3858,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z979 91),Z4952,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1787 u33 33),(R (R Z6717 u18 18) u82 82),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u55 (R Z2830 u53 53) 55)⟩,⟨⟨Z403,(R Z4180 u124 124),Z403,Z403⟩,⟨(R Z1227 u8 8),Z5240,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2032 u38 38),Z6926,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z621,Z4520,Z621,Z621⟩,⟨(R u27 Z1400 27),Z5969,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2299,(R (R Z7315 u18 18) u82 82),Z2299,Z2299⟩,Z3390⟩,⟨⟨Z760,(R Z4767 u8 8),Z760,Z760⟩,⟨Z1546,Z6262,Z1546,Z1546⟩,Z2465,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,(R Z4806 u8 8),Z787,Z787⟩,⟨(R u91 Z1591 91),(R (R Z6356 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2537⟩,⟨⟨(R Z272 u38 38),Z3934,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1077 85),Z5071,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z1853 108),Z6770,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z506 74),Z4292,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1252,Z5452,Z1252,Z1252⟩,⟨Z2117,Z6986,Z2117,Z2117⟩,(R Z3234 u64 64)⟩,⟨⟨Z686,Z4596,Z686,Z686⟩,⟨(R u85 Z1487 85),Z6009,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2351 u38 38),Z7428,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3483⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3760,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z814,(R Z4861 u8 8),Z814,Z814⟩,⟨(R Z1632 u64 64),(R (R Z6384 u18 18) u82 82),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u116 Z2685 116)⟩,⟨⟨(R Z347 u69 69),(R Z4024 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1148,Z5104,Z1148,Z1148⟩,⟨(R u101 Z1898 101),(R (R Z6801 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z555 91),Z4380,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1352 74),Z5568,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2203 108),Z7074,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u74 Z710 74),Z4676,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1513,Z6072,Z1513,Z1513⟩,⟨Z2389,(R (R Z7514 u18 18) u82 82),Z2389,Z2389⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4901 u8 8) u124 124),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u128 Z1652 128),Z6582,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,⟨⟨Z391,Z4108,Z391,Z391⟩,⟨Z1202,Z5170,Z1202,Z1202⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z6887 u18 18) u82 82),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z600 108),Z4468,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1387 91),(R Z5787 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7140,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3359⟩,⟨⟨Z745,(R (R Z4748 u8 8) u124 124),Z745,Z745⟩,⟨Z1532,Z6140,Z1532,Z1532⟩,⟨Z2435,Z7697,Z2435,Z2435⟩,Z3618⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨Z989,Z4975,Z989,Z989⟩,⟨Z1799,Z6723,Z1799,Z1799⟩,(R u55 (R u54 Z2862 54) 55)⟩,⟨⟨(R u1 Z421 1),Z4204,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1233,Z5313,Z1233,Z1233⟩,⟨(R (R Z2037 u8 8) u38 38),Z6935,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3158⟩,⟨⟨Z640,Z4532,Z640,Z640⟩,⟨(R u27 Z1404 27),(R (R Z5974 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z7338,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3437⟩,⟨⟨Z765,(R Z4772 u8 8),Z765,Z765⟩,⟨Z1552,(R (R Z6295 u18 18) u82 82),Z1552,Z1552⟩,(R u128 Z2469 128),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,(R Z4811 u8 8),Z796,Z796⟩,⟨(R u91 Z1598 91),(R (R Z6360 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R (R Z2592 u82 82) u98 98) u118 118)⟩,⟨⟨(R Z296 u69 69),(R Z3988 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5078,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u116 Z1863 116),(R (R Z6779 u18 18) u82 82),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z510 74),Z4312,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5471,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),Z7010,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3263 u119 119)⟩,⟨⟨(R u74 Z698 74),Z4620,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1500,Z6032,Z1500,Z1500⟩,⟨Z2371,Z7453,Z2371,Z2371⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3784,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z819,(R Z4867 u8 8),Z819,Z819⟩,⟨Z1640,Z6474,Z1640,Z1640⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R Z352 u69 69),(R Z4036 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u55 Z1167 55),Z5123,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1933 101),Z6824,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z565,Z4408,Z565,Z565⟩,⟨(R u27 Z1365 27),Z5613,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2251 108),(R (R Z7086 u18 18) u82 82),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3317⟩,⟨⟨(R u74 Z714 74),Z4692,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1517,Z6082,Z1517,Z1517⟩,⟨Z2401,(R (R Z7533 u18 18) u82 82),Z2401,Z2401⟩,Z3577⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u27 Z945 27),Z4917,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6608,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u54 (R Z2779 u38 38) 54)⟩,⟨⟨Z395,Z4140,Z395,Z395⟩,⟨Z1210,Z5177,Z1210,Z1210⟩,⟨(R u101 Z1986 101),Z6895,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u74 Z605 74),Z4484,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1391 91),Z5954,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),Z7296,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3376⟩,⟨⟨Z751,(R Z4757 u8 8),Z751,Z751⟩,⟨Z1537,(R (R Z6238 u18 18) u82 82),Z1537,Z1537⟩,⟨Z2450,Z7771,Z2450,Z2450⟩,Z3633⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R (R Z1012 u18 18) u52 52),Z5005,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1815,Z6733,Z1815,Z1815⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4228,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1238,Z5336,Z1238,Z1238⟩,⟨Z2059,Z6941,Z2059,Z2059⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4552,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5988,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z7364,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3446⟩,⟨⟨Z771,(R Z4780 u8 8),Z771,Z771⟩,⟨(R u27 Z1559 27),Z6304,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u128 (R u108 Z2473 108) 128),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3747,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z802 u8 8),(R Z4822 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1617,(R (R Z6370 u18 18) u82 82),Z1617,Z1617⟩,(R Z2618 u52 52)⟩,⟨⟨Z317,(R Z4000 u8 8),Z317,Z317⟩,⟨(R u54 Z1110 54),Z5088,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),Z6785,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u53 53)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u27 Z522 27),Z4332,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5490,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z7056,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u74 Z702 74),(R Z4640 u124 124),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1504,(R (R Z6045 u18 18) u82 82),Z1504,Z1504⟩,⟨Z2378,Z7463,Z2378,Z2378⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z824,(R Z4876 u8 8),Z824,Z824⟩,⟨Z1644,Z6569,Z1644,Z1644⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨Z383,(R Z4048 u8 8),Z383,Z383⟩,⟨(R u85 Z1176 85),Z5150,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,Z6848,Z1958,Z1958⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4428,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1378 91),Z5670,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2260 108),Z7109,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3327⟩,⟨⟨Z721,Z4716,Z721,Z721⟩,⟨Z1522,(R (R Z6113 u18 18) u82 82),Z1522,Z1522⟩,⟨Z2418,(R (R Z7552 u18 18) u82 82),Z2418,Z2418⟩,Z3591⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3839,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z970 91),Z4933,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6656,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u55 Z2824 55)⟩,⟨⟨Z399,Z4156,Z399,Z399⟩,⟨Z1219,(R Z5190 u124 124),Z1219,Z1219⟩,⟨(R u101 Z1999 101),Z6920,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z609 108),(R Z4504 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),Z5958,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),(R (R Z7309 u18 18) u82 82),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3384⟩,⟨⟨Z755,(R Z4762 u8 8),Z755,Z755⟩,⟨Z1541,Z6247,Z1541,Z1541⟩,(R (R Z2461 u44 44) u64 64),Z3642⟩⟩,⟨⟨⟨Z193,Z3876,Z193,Z193⟩,⟨(R u116 Z1022 116),(R Z5051 u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u34 Z1822 34),Z6739,(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u74 Z486 74),Z4248,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1243,Z5418,Z1243,Z1243⟩,⟨Z2063,(R (R Z6951 u18 18) u82 82),Z2063,Z2063⟩,(R u128 Z3196 128)⟩,⟨⟨Z671,Z4564,Z671,Z671⟩,⟨Z1447,Z5996,Z1447,Z1447⟩,⟨Z2332,(R (R Z7399 u18 18) u82 82),Z2332,Z2332⟩,Z3460⟩,⟨⟨Z775,(R Z4788 u8 8),Z775,Z775⟩,⟨(R u27 Z1570 27),Z6314,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u128 Z2477 128),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z781,(R Z4802 u8 8),Z781,Z781⟩,⟨(R u91 Z1585 91),Z6326,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2490 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3883,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1036 u82 82),Z5066,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u116 Z1850 116),(R (R Z6765 u18 18) u82 82),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u74 Z499 74),Z4276,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1249,Z5431,Z1249,Z1249⟩,⟨(R Z2086 u33 33),Z6976,(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z3211⟩,⟨⟨Z680,(R Z4580 u124 124),Z680,Z680⟩,⟨Z1476,Z6005,Z1476,Z1476⟩,⟨Z2342,(R (R Z7406 u18 18) u82 82),Z2342,Z2342⟩,Z3472⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3755,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z809,(R Z4847 u8 8),Z809,Z809⟩,⟨(R Z1629 u64 64),(R (R Z6379 u18 18) u82 82),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u116 Z2679 116)⟩,⟨⟨Z332,(R Z4016 u8 8),Z332,Z332⟩,⟨(R u85 Z1129 85),Z5098,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1894 101),(R (R Z6797 u18 18) u82 82),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z548 91),(R Z4360 u124 124),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u10 10),Z5517,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2197 108),Z7070,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 Z3306 128)⟩,⟨⟨Z707,(R Z4664 u124 124),Z707,Z707⟩,⟨Z1510,Z6066,Z1510,Z1510⟩,⟨Z2385,(R (R Z7506 u18 18) u82 82),Z2385,Z2385⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z829,(R Z4888 u8 8),Z829,Z829⟩,⟨Z1649,Z6578,Z1649,Z1649⟩,(R u54 Z2766 54)⟩,⟨⟨Z388,Z4088,Z388,Z388⟩,⟨(R u85 Z1188 85),Z5163,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1969 37),Z6869,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4456,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1383 91),Z5773,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),Z7122,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3352⟩,⟨⟨Z732,(R Z4738 u8 8),Z732,Z732⟩,⟨Z1528,Z6126,Z1528,Z1528⟩,⟨Z2432,Z7661,Z2432,Z2432⟩,Z3613⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,⟨(R u91 Z980 91),Z4955,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1788 u33 33),Z6719,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u55 Z2831 55)⟩,⟨⟨Z404,Z4184,Z404,Z404⟩,⟨Z1228,Z5276,Z1228,Z1228⟩,⟨(R (R Z2033 u8 8) u38 38),Z6927,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z622,Z4524,Z622,Z622⟩,⟨(R u27 Z1401 27),Z5970,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z7334,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3401⟩,⟨⟨Z761,(R Z4768 u8 8),Z761,Z761⟩,⟨Z1547,Z6270,Z1547,Z1547⟩,(R u108 Z2466 108),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z789,(R Z4807 u8 8),Z789,Z789⟩,⟨(R u91 Z1592 91),(R (R Z6357 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2541⟩,⟨⟨Z287,(R Z3976 u8 8),Z287,Z287⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5072,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u116 Z1854 116),Z6771,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 Z507 74),Z4300,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1253,Z5460,Z1253,Z1253⟩,⟨(R u34 Z2122 34),Z7001,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u128 Z3240 128)⟩,⟨⟨Z687,Z4608,Z687,Z687⟩,⟨(R u85 Z1488 85),Z6010,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2353 u38 38),Z7429,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3508⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3762,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z816,(R Z4864 u8 8),Z816,Z816⟩,⟨Z1634,Z6461,Z1634,Z1634⟩,(R u116 Z2686 116)⟩,⟨⟨(R Z348 u69 69),(R Z4028 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u55 Z1155 55),Z5108,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1899 101),Z6820,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z557 91),Z4384,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1355 u82 82),(R Z5569 u124 124),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2205 108),Z7076,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z711,Z4680,Z711,Z711⟩,⟨Z1514,Z6078,Z1514,Z1514⟩,⟨Z2392,(R (R Z7516 u18 18) u82 82),Z2392,Z2392⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R Z4903 u8 8),Z936,Z936⟩,⟨Z1653,Z6583,Z1653,Z1653⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩,⟨⟨Z392,(R Z4112 u124 124),Z392,Z392⟩,⟨Z1203,Z5171,Z1203,Z1203⟩,⟨(R u37 Z1973 37),Z6889,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z602 74),Z4472,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1388 91),Z5788,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7146,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3372⟩,⟨⟨Z747,(R Z4751 u8 8),Z747,Z747⟩,⟨Z1533,Z6146,Z1533,Z1533⟩,⟨Z2437,Z7699,Z2437,Z2437⟩,Z3619⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z995,(R Z4976 u124 124),Z995,Z995⟩,⟨Z1812,Z6725,Z1812,Z1812⟩,(R u55 (R u54 Z2863 54) 55)⟩,⟨⟨(R u1 Z424 1),Z4216,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1234,Z5316,Z1234,Z1234⟩,⟨Z2055,Z6937,Z2055,Z2055⟩,(R u54 Z3166 54)⟩,⟨⟨Z643,Z4540,Z643,Z643⟩,⟨(R u91 Z1421 91),(R (R Z5975 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z7344,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3439⟩,⟨⟨Z766,(R Z4773 u8 8),Z766,Z766⟩,⟨Z1553,(R (R Z6296 u18 18) u82 82),Z1553,Z1553⟩,Z2470,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R Z4813 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1606,(R (R Z6366 u18 18) u82 82),Z1606,Z1606⟩,Z2594⟩,⟨⟨(R Z297 u69 69),(R Z3992 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5081,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6781,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z511 74),Z4320,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5472,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R u74 Z2147 74) 108),Z7011,(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u128 Z3292 128)⟩,⟨⟨Z699,Z4624,Z699,Z699⟩,⟨Z1501,Z6038,Z1501,Z1501⟩,⟨Z2374,Z7455,Z2374,Z2374⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3786,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z820,(R Z4869 u8 8),Z820,Z820⟩,⟨(R u128 Z1641 128),Z6476,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨Z380,(R (R Z4037 u8 8) u124 124),Z380,Z380⟩,⟨(R u55 Z1168 55),Z5136,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1935 101),Z6830,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z570,(R Z4412 u124 124),Z570,Z570⟩,⟨(R u27 Z1371 27),Z5615,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2253 108),(R (R Z7087 u18 18) u82 82),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3319⟩,⟨⟨(R u74 Z715 74),(R Z4700 u124 124),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1518,Z6106,Z1518,Z1518⟩,⟨Z2404,(R (R Z7534 u18 18) u82 82),Z2404,Z2404⟩,Z3578⟩⟩,⟨⟨⟨Z149,Z3833,Z149,Z149⟩,⟨(R u27 Z954 27),Z4919,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u34 Z1726 34),Z6610,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u55 Z2811 55)⟩,⟨⟨Z396,Z4144,Z396,Z396⟩,⟨Z1212,Z5181,Z1212,Z1212⟩,⟨(R u101 Z1988 101),Z6896,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3105⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4488,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1392 91),Z5955,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),Z7298,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3378⟩,⟨⟨Z752,(R Z4758 u8 8),Z752,Z752⟩,⟨Z1538,(R (R Z6239 u18 18) u82 82),Z1538,Z1538⟩,⟨(R (R Z2458 u44 44) u64 64),Z7782,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨Z190,Z3873,Z190,Z190⟩,⟨(R (R Z1013 u18 18) u52 52),Z5020,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1817,(R (R Z6734 u18 18) u82 82),Z1817,Z1817⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4232,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1239,Z5353,Z1239,Z1239⟩,⟨Z2060,(R (R Z6947 u18 18) u82 82),Z2060,Z2060⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z668 u69 69),Z4556,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5993,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z7365,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3447⟩,⟨⟨Z772,(R Z4782 u8 8),Z772,Z772⟩,⟨(R u27 Z1560 27),Z6306,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u108 Z2474 108),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3749,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z803 u8 8),(R (R Z4823 u8 8) u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1618,(R (R Z6371 u18 18) u82 82),Z1618,Z1618⟩,(R u116 Z2623 116)⟩,⟨⟨(R Z322 u8 8),(R Z4004 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u54 Z1111 54),Z5089,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 Z1889 101),Z6787,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2946⟩,⟨⟨(R u27 Z524 27),Z4336,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5492,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z7059,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u128 Z3299 128)⟩,⟨⟨(R u74 Z703 74),Z4644,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1505,(R (R Z6046 u18 18) u82 82),Z1505,Z1505⟩,⟨Z2379,Z7474,Z2379,Z2379⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z825,(R Z4882 u8 8),Z825,Z825⟩,⟨(R u128 Z1645 128),Z6570,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨Z384,Z4052,Z384,Z384⟩,⟨(R u85 Z1177 85),Z5153,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),Z6850,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z590 u44 44),Z4432,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1379 91),Z5671,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2262 108),Z7110,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3337⟩,⟨⟨Z724,(R Z4724 u124 124),Z724,Z724⟩,⟨Z1524,(R (R Z6114 u18 18) u82 82),Z1524,Z1524⟩,⟨Z2427,Z7638,Z2427,Z2427⟩,Z3595⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3840,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z971 91),(R Z4934 u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6713,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u55 (R Z2827 u53 53) 55)⟩,⟨⟨Z400,Z4164,Z400,Z400⟩,⟨(R Z1224 u8 8),Z5192,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2011,Z6921,Z2011,Z2011⟩,(R u57 Z3117 57)⟩,⟨⟨(R u108 Z610 108),Z4508,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),Z5959,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),(R (R Z7311 u18 18) u82 82),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3385⟩,⟨⟨Z757,(R Z4764 u8 8),Z757,Z757⟩,⟨Z1542,Z6248,Z1542,Z1542⟩,(R u108 Z2462 108),Z3644⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3879,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1025 116),Z5057,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1825,Z6740,Z1825,Z1825⟩,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z488 74),Z4252,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1244,Z5420,Z1244,Z1244⟩,⟨(R u57 Z2067 57),(R (R Z6953 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3197 128)⟩,⟨⟨Z673,Z4568,Z673,Z673⟩,⟨(R Z1469 u21 21),Z5997,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2333,(R (R Z7400 u18 18) u82 82),Z2333,Z2333⟩,Z3463⟩,⟨⟨Z776,(R Z4789 u8 8),Z776,Z776⟩,⟨(R u27 Z1571 27),Z6317,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u128 (R u108 Z2478 108) 128),Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30905 ok30905)
