import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s25453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353654517827) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 1112519959240359948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 8707529813608332689422) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 8781641067768174051376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080497671) (lf 878304193596047406) (lf 2080497671) (lf 2080497671)) (node (lf 855780697969049742) (lf 1071955128611618852) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832853147) (lf 6493947549655459119124) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 108857557385286) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 14429642899) (lf 14429642899)) (node (lf 1515673) (lf 135805658841176) (lf 1515673) (lf 1515673)) (node (lf 106390194929471084095537232) (lf 1044919782925271066) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 1157564759124410592)) (node (node (lf 88521357615247) (lf 8412679154799943008286) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 738667309266403340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 8560081973902582349860) (lf 15638257865) (lf 15638257865)) (lf 3162439))) (node (node (node (lf 1335435) (lf 878296495806578716) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 990890334245060628) (lf 1515685) (lf 1515685)) (node (lf 14698569875) (lf 738668409583337486) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 17180917828) (lf 2007157) (lf 2007157))) (node (node (lf 5435940877) (lf 1008913530995081268) (lf 5435940877) (lf 5435940877)) (node (lf 12953460911) (lf 1062947930162167856) (lf 12953460911) (lf 12953460911)) (node (lf 105181121517887267174711324) (lf 8560081965106489327636) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445872513900345131228) (lf 1044956066809086032) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828750302635278484) (lf 1144050657881211000) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8523341855) (lf 1153057310131617900) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 792721500716531744) (lf 15504007331) (lf 15504007331)) (lf 3162383)) (node (node (lf 8191210140627843104918) (lf 8486403099391829803072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 647245) (lf 8707655913298387664908) (lf 647245) (lf 647245)) (node (lf 8389501035) (lf 90165859713060) (lf 8389501035) (lf 8389501035)) (lf 3178845))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 1112518860668239898) (lf 3288702989) (lf 3288702989)) (node (lf 103367511432038939215151126) (lf 9530015758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 122060555403356) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161240211) (lf 1008913531800387648) (lf 14161240211) (lf 14161240211)) (node (lf 466983) (lf 15570722920) (lf 466983) (lf 466983)) (node (lf 69825364418591) (lf 1044916484390387732) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106302) (lf 8781713149551467921500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51129505521691) (lf 9371657643955939688476) (lf 51129505521691) (lf 51129505521691)) (node (lf 96718788228421268019740704) (lf 666609715228344332) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1062977070778040484) (lf 140748226822176) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326235)) (node (node (lf 106113677910173) (lf 8412724221582542372950) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695883) (lf 999876089398984716) (lf 1695883) (lf 1695883)) (node (lf 8523735087) (lf 11811881008) (lf 8523735087) (lf 8523735087)) (lf 3539301))) (node (node (node (lf 1646725) (lf 1144001176099864606) (lf 1646725) (lf 1646725)) (node (lf 129754184654988) (lf 1062947929088426016) (lf 129754184654988) (lf 129754184654988)) (node (lf 66526963769429) (lf 891790797451083790) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445950943288) (lf 1044943972181000260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117110136316053) (lf 1008922877850550356) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023591) (lf 1112516664597741638) (lf 2023591) (lf 2023591)) (node (lf 1843297) (lf 8117360110635189665818) (lf 1843297) (lf 1843297)) (lf 8658067553)) (node (node (lf 88521223348365) (lf 8265096193911231774748) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 8707556834106585333772) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1044923081460219936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506485)) (node (node (lf 811043) (lf 1112479277309526028) (lf 811043) (lf 811043)) (node (lf 6241755149) (lf 8191345237617185357836) (lf 6241755149) (lf 6241755149)) (node (lf 7449747505) (lf 8560181059691454447664) (lf 7449747505) (lf 7449747505)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 878307490654584856) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 12013649934) (lf 11745419427) (lf 11745419427)) (node (lf 14966972559) (lf 8707556835206096961550) (lf 14966972559) (lf 14966972559)) (node (lf 2007251) (lf 8707908134668730171440) (lf 2007251) (lf 2007251))) (node (node (lf 5301985295) (lf 963877534318641198) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959783715618958) (lf 98418102403120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569883) (lf 720657309608706068) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 990900775847395398) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 1035953271707844708) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104751532957909018) (lf 1071977669606621276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490653) (lf 90170691190816) (lf 141302345490653) (lf 141302345490653)) (lf 1157563659344150720)) (node (node (lf 122606352326807) (lf 8412616112101741101100) (lf 122606352326807) (lf 122606352326807)) (node (lf 44535120453701) (lf 8117306059743079727116) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 108862657576996) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3342663))) (node (node (node (lf 1597603) (lf 878304192388087836) (lf 1597603) (lf 1597603)) (node (lf 15637881009) (lf 1112518860265586708) (lf 15637881009) (lf 15637881009)) (node (lf 64327672078421) (lf 8707601871202370748430) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121131061) (lf 720976) (lf 8121131061) (lf 8121131061))) (node (node (lf 3288604685) (lf 1116999922052169780) (lf 3288604685) (lf 3288604685)) (node (lf 483379) (lf 1466436) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 9932767252) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 1062977062656868432) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10404369013426366930962) (lf 9150395792063801491480) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114341567) (lf 78074720927756) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971973) (lf 8560081971703559094304) (lf 59930430971973) (lf 59930430971973)) (lf 3227925)) (node (node (lf 1318945) (lf 9371909869724328706120) (lf 1318945) (lf 1318945)) (node (lf 745551) (lf 108861046964236) (lf 745551) (lf 745551)) (node (lf 8389500973) (lf 1062939679261327396) (lf 8389500973) (lf 8389500973)) (lf 3342685))) (node (node (node (lf 4765048839) (lf 878300893987373086) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 1112485875721568288) (lf 7315234829) (lf 7315234829)) (node (lf 1108007568553951430) (lf 120955809267726) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 140752253354076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29139004497941) (lf 1116999922857476160) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515699) (lf 17181892736) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 6051252716781923729434) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401)) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744801) (lf 8191020978444014092300) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 1044923081460056096) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 123708011454623) (lf 9150612004428334268512) (lf 123708011454623) (lf 123708011454623)) (node (lf 1794187) (lf 8781541968785162420236) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983758) (lf 129754184122416) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3178861))) (node (node (node (lf 1171595) (lf 878304193461829676) (lf 1171595) (lf 1171595)) (node (lf 3288719375) (lf 1112485875990003748) (lf 3288719375) (lf 3288719375)) (node (lf 53332287234073) (lf 999877188910710798) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445854497302812360888) (lf 127550328799300) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7822230218758660702340) (lf 1117009268907638868) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 16576610384) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 9445525683944693301274) (lf 53332690051105) (lf 53332690051105)) (lf 70926620958785)) (node (node (lf 720662262378037388) (lf 9371900838335818137628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115943860034904130) (lf 6493974566855176880140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66527500755045) (lf 8560289137286418513952) (lf 66527500755045) (lf 66527500755045)) (lf 3350935)) (node (node (lf 55528894341157) (lf 16577036300) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 8560289126291302236172) (lf 15906480269) (lf 15906480269)) (node (lf 8657936465) (lf 990888681219424304) (lf 8657936465) (lf 8657936465)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 1026904287253135384) (lf 1138821) (lf 1138821)) (node (lf 11879637157) (lf 1062947927880466446) (lf 11879637157) (lf 11879637157)) (node (lf 6510223433) (lf 720654010268516366) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 13288128580) (lf 2023603) (lf 2023603))) (node (node (lf 113811198828687) (lf 1035935128356700206) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362477615) (lf 135801497845808) (lf 4362477615) (lf 4362477615)) (node (lf 53332555817045) (lf 738671707312914452) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025498824900700) (lf 1071965570348023878) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 84628054252200188107210772) (lf 1135032463510175844) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 137451504287898) (lf 1112518865231642718) (lf 137451504287898) (lf 137451504287898)) (node (lf 140752589668572) (lf 738678305724858400) (lf 140752589668572) (lf 140752589668572)) (lf 3326211)) (node (node (lf 87421577519247) (lf 8486529189186280128556) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874311) (lf 8781388846397831544844) (lf 57729796874311) (lf 57729796874311)) (node (lf 909419) (lf 127554355527716) (lf 909419) (lf 909419)) (lf 3260747))) (node (node (node (lf 2483134469) (lf 954870333855924252) (lf 2483134469) (lf 2483134469)) (node (lf 3959808045) (lf 806241100657721370) (lf 3959808045) (lf 3959808045)) (node (lf 134155184283858) (lf 792711605111881742) (lf 134155184283858) (lf 134155184283858)) (node (lf 7852564565) (lf 15838576720) (lf 7852564565) (lf 7852564565))) (node (node (lf 1225023082331226124) (lf 954870335869190202) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1466515) (lf 1466448) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344028) (lf 129752305074196) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634616894) (lf 1062970465587003480) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6862900449933387776138) (lf 8265105198911463276568) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819226783) (lf 8559928838321111941132) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 108862389141536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408153)) (node (node (lf 6509830175) (lf 9371981927318366765128) (lf 6509830175) (lf 6509830175)) (node (lf 1695949) (lf 122055186694156) (lf 1695949) (lf 1695949)) (node (lf 1135037413930598604) (lf 8707854084876131860516) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277151))) (node (node (node (lf 1630343) (lf 900827138461597726) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 891811143248035872) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 130851414065166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 140752387571806) (lf 974935) (lf 974935))) (node (node (lf 83418980732527781374738436) (lf 1008916280780783688) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023609) (lf 135805524607044) (lf 2023609) (lf 2023609)) (node (lf 140202699612319) (lf 6493992588950267789338) (lf 140202699612319) (lf 140202699612319)) (lf 70927023808609)) (node (node (lf 10477894764999764770828) (lf 9150368772665060474908) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 869299194036617376) (lf 6051225687487578062860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608643271) (lf 8560181050895361425440) (lf 128108608643271) (lf 128108608643271)) (lf 3260715)) (node (node (lf 123708011454617) (lf 806225706555179020) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436448837) (lf 1044912086343876620) (lf 5436448837) (lf 5436448837)) (node (lf 8657952877) (lf 96762392510512) (lf 8657952877) (lf 8657952877)) (lf 3441009))) (node (node (node (lf 9887797121271134789636) (lf 1008913530458210348) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 91277957943850287122137102) (lf 98417297195044) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1794139) (lf 1044913185855569934) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 127550328864836) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 1026938372113596502) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 135805256138832) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329681) (lf 122056126218266) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305)) (node (node (lf 990879889489035404) (lf 9298167905236374257692) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115943859833552900) (lf 720652912099065868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121032805) (lf 8781713116566119088160) (lf 8121032805) (lf 8121032805)) (lf 3522881)) (node (node (lf 10773348927599370608644) (lf 98415686582284) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449747535) (lf 9445777877827245113356) (lf 7449747535) (lf 7449747535)) (node (lf 8657903665) (lf 1071953475720052784) (lf 8657903665) (lf 8657903665)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 1144021517937393688) (lf 1138823) (lf 1138823)) (node (lf 1908903) (lf 1112485874916261908) (lf 1908903) (lf 1908903)) (node (lf 6107603027) (lf 8781370833098833657870) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 14898937924) (lf 1859795) (lf 1859795))) (node (node (lf 927837191354310794) (lf 878304193998700596) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 401453) (lf 999897535378866224) (lf 401453) (lf 401453)) (node (lf 53332555767837) (lf 7305703368091958116372) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 122052099637328) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10805780631) (lf 1135033563021803622) (lf 10805780631) (lf 10805780631)) (node (lf 4362592287) (lf 1071984266676387944) (lf 4362592287) (lf 4362592287)) (node (lf 106993846205060452603936802) (lf 8781388857392947822624) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3244301)) (node (node (lf 122606218043535) (lf 8486403089496225153070) (lf 122606218043535) (lf 122606218043535)) (node (lf 57730333745221) (lf 792710505600253964) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726115) (lf 90165322743844) (lf 15906726115) (lf 15906726115)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 1026927927893983260) (lf 4630814725) (lf 4630814725)) (node (lf 1342130966965370924) (lf 98416626106394) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134155184283796) (lf 8560081961807954444302) (lf 134155184283796) (lf 134155184283796)) (node (lf 16712114389) (lf 15570108504) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570207763) (lf 1144021520219095098) (lf 5570207763) (lf 5570207763)) (node (lf 828761849185206420) (lf 14765416540) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 1044916484390289428) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 1071984262045827160) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8043618172539877081226) (lf 7895918118056491204636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11806208975238511067168) (lf 5903624713299868942348) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 134706081112293) (lf 122056528871456) (lf 134706081112293) (lf 134706081112293)) (lf 3195163)) (node (node (lf 4362346521) (lf 9298122900026426048596) (lf 4362346521) (lf 4362346521)) (node (lf 1679499) (lf 140746884644876) (lf 1679499) (lf 1679499)) (node (lf 1135037413527748780) (lf 8781713118765142343716) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3309923))) (node (node (node (lf 13355901063) (lf 1026927928028200990) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 135800424169504) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106603545) (lf 1044913185855406094) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023639) (lf 130857722298476) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670547) (lf 1117002671837872200) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564839) (lf 135802974240838) (lf 1564839) (lf 1564839)) (node (lf 9371954918371161194654) (lf 96767358402586) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023611969)) (node (node (lf 121506840682651) (lf 8412616103305648078876) (lf 121506840682651) (lf 121506840682651)) (node (lf 9445602264933327044768) (lf 693631314334793740) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407143297191) (lf 999887084515360800) (lf 131407143297191) (lf 131407143297191)) (lf 3522863)) (node (node (lf 1008911880453079192) (lf 1112473779751305228) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6241755205) (lf 990868890010189836) (lf 6241755205) (lf 6241755205)) (node (lf 7449944145) (lf 1071953475719954480) (lf 7449944145) (lf 7449944145)) (lf 3424627))) (node (node (node (lf 918828891447050372) (lf 1116999921515298860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131404458762415) (lf 1112511164757819428) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087579) (lf 9445723835731228196878) (lf 6376087579) (lf 6376087579)) (node (lf 8255135803) (lf 1062971565098647620) (lf 8255135803) (lf 8255135803))) (node (node (lf 10671562903) (lf 1026943873429831776) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 135805658841168) (lf 16711622837) (lf 16711622837)) (node (lf 53332555800609) (lf 140747824168986) (lf 53332555800609) (lf 53332555800609)) (lf 141304224751841)) (node (node (lf 52229017165839) (lf 9372080982320913285148) (lf 52229017165839) (lf 52229017165839)) (node (lf 98531217785703672605851654) (lf 8707583855704349605900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 792723699739787300) (lf 128108608659657) (lf 128108608659657)) (lf 3227973)) (node (node (lf 11611185285) (lf 999897532962947084) (lf 11611185285) (lf 11611185285)) (node (lf 5302181903) (lf 6493920524759159963662) (lf 5302181903) (lf 5302181903)) (node (lf 13577380159482921549872) (lf 1062946276331159600) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 878287699444989976) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 1153019920293822476) (lf 6912598055) (lf 6912598055)) (node (lf 16040714439) (lf 6051225688587089690638) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 8560289146082511536176) (lf 2023669) (lf 2023669))) (node (node (lf 3154239495) (lf 878307492130979886) (lf 3154239495) (lf 3154239495)) (node (lf 1071961176731410598) (lf 1112519960850972708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 84672327663636) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 1044943972181082182) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546503) (lf 1144037459983581280) (lf 10671546503) (lf 10671546503)) (node (lf 2039993) (lf 999920075568562268) (lf 2039993) (lf 2039993)) (node (lf 106390194929471084095537184) (lf 8707908122574102265882) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 1157564759124410560)) (node (node (lf 105014166282395) (lf 9298167906335885885470) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486466154191170060422) (lf 7305649320498383061004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 8707655926492527198244) (lf 16712016101) (lf 16712016101)) (lf 3211591))) (node (node (node (lf 1597579) (lf 783712106397941788) (lf 1597579) (lf 1597579)) (node (lf 15637880997) (lf 1044933529773604884) (lf 15637880997) (lf 15637880997)) (node (lf 1744981) (lf 738668410120208398) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 13288210502) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288604687) (lf 1026919680415924276) (lf 3288604687) (lf 3288604687)) (node (lf 12953460909) (lf 1112518862144634928) (lf 12953460909) (lf 12953460909)) (node (lf 105181121531399715324264476) (lf 8707655917696434176020) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153060609606975724) (lf 1062970465587003472) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269787) (lf 1144052856904466556) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 5682236762817187397644) (lf 12953575611) (lf 12953575611)) (node (lf 15772442787) (lf 792721501253402656) (lf 15772442787) (lf 15772442787)) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 8412679177889687191624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 745549) (lf 8781442889593360089100) (lf 745549) (lf 745549)) (node (lf 68726792478821) (lf 990882084149657636) (lf 68726792478821) (lf 68726792478821)) (lf 3195229))) (node (node (node (lf 11074117765) (lf 1144021518205829148) (lf 11074117765) (lf 11074117765)) (node (lf 7315267629) (lf 806234503990509600) (lf 7315267629) (lf 7315267629)) (node (lf 103367511432038389123694614) (lf 108861181181966) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547861) (lf 127558113624156) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 1026926277485690944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516135) (lf 15839158380) (lf 516135) (lf 516135)) (node (lf 105785658228184424664186958) (lf 990873288056700948) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099733975230) (lf 8707908159957497610334) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15944730714125) (lf 6420241642551826022428) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664302850080) (lf 666609716033650700) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1099005867797004452) (lf 891800691847757856) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391773)) (node (node (lf 123705863954589) (lf 9150593984532266614870) (lf 123705863954589) (lf 123705863954589)) (node (lf 1794243) (lf 1044912086343778316) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 120958090969136) (lf 69826438291503) (lf 69826438291503)) (lf 3359079))) (node (node (node (lf 1646745) (lf 1144021518340046878) (lf 1646745) (lf 1646745)) (node (lf 129753983254668) (lf 1112518861070893088) (lf 129753983254668) (lf 129753983254668)) (node (lf 53332287332377) (lf 8707754993589701623822) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950812216) (lf 5906235460) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 117110136348821) (lf 1026937272601968724) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023575) (lf 1062958375723958342) (lf 2023575) (lf 2023575)) (node (lf 53332690051161) (lf 8560081968405024210970) (lf 53332690051161) (lf 53332690051161)) (lf 8658067521)) (node (node (lf 121506840682645) (lf 8412670146501176623132) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 8781343810401557757964) (lf 1728707) (lf 1728707)) (node (lf 9076870067985174806694) (lf 1062937480238137376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869)) (node (node (lf 11208532131) (lf 806241099718197260) (lf 11208532131) (lf 11208532131)) (node (lf 7315496973) (lf 8560280119092047478796) (lf 7315496973) (lf 7315496973)) (node (lf 8657936489) (lf 8707755012281399296048) (lf 8657936489) (lf 8657936489)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 954870333587488792) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 98415820701710) (lf 15503515811) (lf 15503515811)) (node (lf 16040714383) (lf 6051252710184853962766) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 8781695110963702595632) (lf 2007219) (lf 2007219))) (node (node (lf 43433863536647) (lf 1008913530592428078) (lf 43433863536647) (lf 43433863536647)) (node (lf 1071961176664227982) (lf 891811144321777712) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846119067) (lf 8560009907512451268628) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 999907975236354118) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253401) (lf 1117018061242564708) (lf 1253401) (lf 1253401)) (node (lf 104466155454618) (lf 1112519964609069148) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025212065) (lf 738678304382681120) (lf 123710025212065) (lf 123710025212065)) (lf 3162371)) (node (node (lf 105014166282383) (lf 8486403088396713525292) (lf 105014166282383) (lf 105014166282383)) (node (lf 48933166964805) (lf 8191093036038052151308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 11006509092) (lf 1925227) (lf 1925227)) (lf 3162443))) (node (node (node (lf 7158066364012550996100) (lf 878307490923020316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908913) (lf 1071955127537877012) (lf 1908913) (lf 1908913)) (node (lf 51133264076821) (lf 96766553096206) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 14764703824) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436088333) (lf 1135014320561684532) (lf 5436088333) (lf 5436088333)) (node (lf 1482931) (lf 2023492) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 120956211920916) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609204256988) (lf 1071984262045827152) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 87421711769747) (lf 7896161310237346398232) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 7305550241306580729868) (lf 12819325103) (lf 12819325103)) (node (lf 59930430971941) (lf 8707655924293503942688) (lf 59930430971941) (lf 59930430971941)) (lf 3277077)) (node (node (lf 2214846493) (lf 9298167929425630068808) (lf 2214846493) (lf 2214846493)) (node (lf 876623) (lf 9395896332) (lf 876623) (lf 876623)) (node (lf 68726792429613) (lf 1071946878650286116) (lf 68726792429613) (lf 68726792429613)) (lf 3162463))) (node (node (node (lf 1171591) (lf 837756401438113822) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 12013797408) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 122055320911886) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 127558247841886) (lf 991351) (lf 991351))) (node (node (lf 46731190542357) (lf 1135014321366990912) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564857) (lf 108863664209988) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 6493974574551758274586) (lf 123710025162911) (lf 123710025162911)) (lf 8658083965)) (node (node (lf 51129505521685) (lf 9297933718055750565916) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115288670369) (lf 8559955859918876213260) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 1062937480237973536) (lf 61029942616135) (lf 61029942616135)) (lf 3326245)) (node (node (lf 106113677893785) (lf 9150621013826612281444) (lf 106113677893785) (lf 106113677893785)) (node (lf 1925259) (lf 76971720179724) (lf 1925259) (lf 1925259)) (node (lf 1076488969238724782) (lf 130853695766576) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3244397))) (node (node (node (lf 1269899) (lf 878307491996762156) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 12013830180) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 1044913185855504398) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284664) (lf 129749620490308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230220957683957892) (lf 1135023667417153620) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 120958292295760) (lf 8120639541) (lf 8120639541)) (node (lf 53332690018385) (lf 10335322138) (lf 53332690018385) (lf 53332690018385)) (lf 8657838145)) (node (node (lf 990879889489084564) (lf 8265105201110486532124) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926090784102505085681668) (lf 87970325725196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121032807) (lf 8707863089876363362336) (lf 8121032807) (lf 8121032807)) (lf 3375425)) (node (node (lf 10773348923200854310916) (lf 98415686483980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695823) (lf 8781650055176219508748) (lf 1695823) (lf 1695823)) (node (lf 8657936433) (lf 999895880608383024) (lf 8657936433) (lf 8657936433)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 1035935126880305176) (lf 1204357) (lf 1204357)) (node (lf 1368229) (lf 806234503185203220) (lf 1368229) (lf 1368229)) (node (lf 663625) (lf 720654011073822734) (lf 663625) (lf 663625)) (node (lf 2056419) (lf 655428) (lf 2056419) (lf 2056419))) (node (node (lf 783713206178758790) (lf 1116999921649516590) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477615) (lf 98418102566960) (lf 4362477615) (lf 4362477615)) (node (lf 68725718605853) (lf 738671708118220820) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224768237) (lf 8707908146763358076998) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10330573028832560988180) (lf 1144039659006836836) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 1071978769118249054) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 8191093047033168429088) (lf 123709958095008) (lf 123709958095008)) (lf 3514795)) (node (node (lf 122606218076311) (lf 9150611975841031946284) (lf 122606218076311) (lf 122606218076311)) (node (lf 57730333745223) (lf 96766418878476) (lf 57730333745223) (lf 57730333745223)) (node (lf 876643) (lf 129753378816036) (lf 876643) (lf 876643)) (lf 3293515))) (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 7181131821) (lf 1112485875318915098) (lf 7181131821) (lf 7181131821)) (node (lf 120960574963860) (lf 792711605648752654) (lf 120960574963860) (lf 120960574963860)) (node (lf 7852564533) (lf 15972810832) (lf 7852564533) (lf 7852564533))) (node (node (lf 1204243) (lf 1008913531397734458) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 974928) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811278492) (lf 130851816718356) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711701987074490430) (lf 1153042459476590680) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8043492070650799079562) (lf 8412679151501408124952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 8707502790911056789516) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 10738073632) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490073)) (node (node (lf 2214830105) (lf 8265105231896812109908) (lf 2214830105) (lf 2214830105)) (node (lf 1679555) (lf 127552744914956) (lf 1679555) (lf 1679555)) (node (lf 1135037413930598572) (lf 8707863092075386617892) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 954870333990141982) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 1112497970349654048) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 140747018862606) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 129757942218856) (lf 2040055) (lf 2040055))) (node (node (lf 83418980840616371656237060) (lf 1026930675532202056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564851) (lf 130853897093188) (lf 1564851) (lf 1564851)) (node (lf 140202699579551) (lf 90170288537626) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808577)) (node (node (lf 10478164982626875817996) (lf 9297942725255005323292) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119024) (lf 6493947545257412608012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777095) (lf 8707755003485306273824) (lf 131407277777095) (lf 131407277777095)) (lf 3309867)) (node (node (lf 864779649745649816) (lf 693631311851765772) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 6241787981) (lf 1062926485121794060) (lf 6241787981) (lf 6241787981)) (node (lf 7449976913) (lf 96762929381424) (lf 7449976913) (lf 7449976913)) (lf 3457393))) (node (node (node (lf 112711552966797) (lf 1026915282369413164) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318524477583) (lf 135800692539428) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376104027) (lf 1071934784022446094) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 129749620555844) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838675991) (lf 1117010368419266646) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 129754385449040) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 127553684439066) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969569)) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8117288045344570212364) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 96768029491236) (lf 7047258185) (lf 7047258185)) (lf 3547567)) (node (node (lf 11611185315) (lf 135799081926668) (lf 11611185315) (lf 11611185315)) (node (lf 5436465167) (lf 8781713105571002810380) (lf 5436465167) (lf 5436465167)) (node (lf 7047094321) (lf 1153018270220681264) (lf 7047094321) (lf 7047094321)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 711654512359882780) (lf 1204359) (lf 1204359)) (node (lf 12416589989) (lf 12013699092) (lf 12416589989) (lf 12416589989)) (node (lf 14430150867) (lf 6493992582353198022670) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 15570108484) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574514024582) (lf 878307492533633076) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 532529) (lf 1112511165563125808) (lf 532529) (lf 532529)) (node (lf 68725718556701) (lf 792714903646765076) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 127550328864848) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805780629) (lf 1144040762276560998) (lf 10805780629) (lf 10805780629)) (node (lf 8523358271) (lf 1112519965414375528) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 96767761055776) (lf 15504023779) (lf 15504023779)) (lf 3260685)) (node (node (lf 122608365592719) (lf 8265096203806836424750) (lf 122608365592719) (lf 122608365592719)) (node (lf 57730333810761) (lf 8117360102938608271372) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846266603) (lf 1044925280483311652) (lf 16846266603) (lf 16846266603)) (lf 3211609))) (node (node (node (lf 1155205) (lf 1035935127148740636) (lf 1155205) (lf 1155205)) (node (lf 1342130966965354530) (lf 1044933530176258074) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1761367) (lf 8707655914397899292686) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 15838576728) (lf 16712114357) (lf 16712114357))) (node (node (lf 10134659219) (lf 900827140743299136) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 16577691740) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701911) (lf 891794095985967124) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358756543) (lf 1071986461069115480) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705568816) (lf 6051198665889813790732) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 130307766132901) (lf 127554087092256) (lf 130307766132901) (lf 130307766132901)) (lf 3244315)) (node (node (lf 6509830169) (lf 8412724220483030745172) (lf 6509830169) (lf 6509830169)) (node (lf 1695939) (lf 891789696731480076) (lf 1695939) (lf 1695939)) (node (lf 1957999) (lf 11811717168) (lf 1957999) (lf 1957999)) (lf 3375461))) (node (node (node (lf 13356032135) (lf 1035935127282958366) (lf 13356032135) (lf 13356032135)) (node (lf 96768634421388) (lf 1112511164489383968) (lf 96768634421388) (lf 96768634421388)) (node (lf 66526963769431) (lf 1062927584633323534) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 140753327095916) (lf 2039929) (lf 2039929))) (node (node (lf 99516339658901) (lf 1135017070347386952) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564823) (lf 108863664357446) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161129118) (lf 7305703371390492999706) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8658067577)) (node (node (lf 86322065875085) (lf 8486403079600620503068) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027619828400288) (lf 8117261023746805940236) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9076870068535266394310) (lf 1044923081460154400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797)) (node (node (lf 1008911880453062808) (lf 806232303625043980) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7315497029) (lf 999876089399148556) (lf 7315497029) (lf 7315497029)) (node (lf 7449944113) (lf 891809488611885104) (lf 7449944113) (lf 7449944113)) (lf 3473779))) (node (node (node (lf 918828892453707914) (lf 1135014320024813612) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403519221903) (lf 1044933530847346724) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967087323) (lf 8707908115977032499214) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 1062977062656868420) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893319) (lf 1035951072684589152) (lf 10268893319) (lf 10268893319)) (node (lf 1581241) (lf 120958292295768) (lf 1581241) (lf 1581241)) (node (lf 70925010313297) (lf 84667764604954) (lf 70925010313297) (lf 70925010313297)) (lf 141304224751809)) (node (node (lf 52228882915343) (lf 8486403080700132130846) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023060679) (lf 8781370831999322030092) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257893) (lf 792723700276658212) (lf 15638257893) (lf 15638257893)) (lf 3260741)) (node (node (lf 15369347237) (lf 1044933529236733964) (lf 15369347237) (lf 15369347237)) (node (lf 7449862223) (lf 81373390077966) (lf 7449862223) (lf 7449862223)) (node (lf 13577380159482652917808) (lf 1071953475720118320) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 878297595049787416) (lf 155655) (lf 155655)) (node (lf 1433767) (lf 806241099852414990) (lf 1433767) (lf 1433767)) (node (lf 13893165199) (lf 6493947546356924235790) (lf 13893165199) (lf 13893165199)) (node (lf 2056437) (lf 8707863098672456384560) (lf 2056437) (lf 2056437))) (node (node (lf 3154370575) (lf 900827139535339566) (lf 3154370575) (lf 3154370575)) (node (lf 1071953480082833550) (lf 12013928496) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16846151899) (lf 693635712381304852) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 1062958370958999622) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429708439) (lf 1144037463741677664) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 1062970470351863900) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471083827036192) (lf 8781713113267584204826) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 1157564759124213952)) (node (node (lf 122606352326811) (lf 8412580083304722071596) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466157489704943750) (lf 738667310071709708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 8781442902787499622436) (lf 15638241481) (lf 15638241481)) (lf 3227975))) (node (node (node (lf 1335443) (lf 878297595318222876) (lf 1335443) (lf 1335443)) (node (lf 1908901) (lf 1112516661242298388) (lf 1908901) (lf 1908901)) (node (lf 51133264076883) (lf 8191093037137563779086) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131109) (lf 129755660517446) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436088335) (lf 1026927929504596020) (lf 5436088335) (lf 5436088335)) (node (lf 105564995961004) (lf 1071955129416925232) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103322218709) (lf 8781442893991406600212) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 1044957166320730192) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 32437673631771) (lf 7822122132363240767512) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575599) (lf 5903597691702104670220) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8117360113933724549152) (lf 1876069) (lf 1876069)) (lf 3457297)) (node (node (lf 8191210140627843072142) (lf 8486466154184659615816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 876621) (lf 9445525676248111906828) (lf 876621) (lf 876621)) (node (lf 8389501029) (lf 999889283538616356) (lf 8389501029) (lf 8389501029)) (lf 3244381))) (node (node (node (lf 4764852231) (lf 878296495940796446) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 1112479278651703328) (lf 3020201997) (lf 3020201997)) (node (lf 122609976631495) (lf 9530114062) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 129757136912476) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 1026927930309902400) (lf 1220629) (lf 1220629)) (node (lf 319511) (lf 15973376110) (lf 319511) (lf 319511)) (node (lf 105784551419033653416149022) (lf 8707908119275567382548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 8781713150650979549278) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 51129237069845) (lf 6862963500321660567580) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691323553) (lf 666609716570521612) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260004) (lf 87966299488288) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178789)) (node (node (lf 106113677910169) (lf 9150611998930776129622) (lf 106113677910169) (lf 106113677910169)) (node (lf 1925315) (lf 891789697402585100) (lf 1925315) (lf 1925315)) (node (lf 131407411994799) (lf 122057602613296) (lf 131407411994799) (lf 131407411994799)) (lf 3424615))) (node (node (node (lf 109961364422788) (lf 878297596391964716) (lf 109961364422788) (lf 109961364422788)) (node (lf 1062946280693858444) (lf 1112519960582537248) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426865689) (lf 78071231807502) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643491687329514818043960) (lf 120952453726276) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6641530511650192507012) (lf 1026937276360065108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361316282518) (lf 1071965574978715718) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051153) (lf 8707655920994969059354) (lf 53332690051153) (lf 53332690051153)) (lf 8658034785)) (node (node (lf 121506840682637) (lf 9150539909450900865052) (lf 121506840682637) (lf 121506840682637)) (node (lf 1859779) (lf 9445426597056309575692) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 8191345248612301635616) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 1017911383462019235) (lf 1112485874379390988) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15906611405) (lf 8781641047976964751372) (lf 15906611405) (lf 15906611405)) (node (lf 7315726417) (lf 8781541988576371720240) (lf 7315726417) (lf 7315726417)) (lf 3449251)))) (node (node (node (node (lf 9518817198302440767492) (lf 963877532842246168) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419399) (lf 98415820800014) (lf 11745419399) (lf 11745419399)) (node (lf 663631) (lf 6493974567954688507918) (lf 663631) (lf 663631)) (node (lf 2056439) (lf 9445777897618454413360) (lf 2056439) (lf 2056439))) (node (node (lf 9961593105864873598982) (lf 1026916381881040942) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 1112497971423395888) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675162) (lf 6493992585651732906004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619436) (lf 1044943972181147718) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 48930482233365) (lf 1117018065000661092) (lf 48930482233365) (lf 48930482233365)) (node (lf 137451705688242) (lf 1044957171353976926) (lf 137451705688242) (lf 137451705688242)) (node (lf 141302345490593) (lf 7305649331493499338784) (lf 141302345490593) (lf 141302345490593)) (lf 3227907)) (node (node (lf 122606352326799) (lf 9150485875051465343020) (lf 122606352326799) (lf 122606352326799)) (node (lf 57729259987013) (lf 8560027917512914272268) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 120957285662756) (lf 7449976939) (lf 7449976939)) (lf 3195211))) (node (node (node (lf 1089541) (lf 900805696709787676) (lf 1089541) (lf 1089541)) (node (lf 1908921) (lf 806234503587856410) (lf 1908921) (lf 1908921)) (node (lf 48933972254741) (lf 792711604306575374) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566549) (lf 14898937936) (lf 8389566549) (lf 8389566549))) (node (node (lf 5436219405) (lf 1144021519816441908) (lf 5436219405) (lf 5436219405)) (node (lf 1532083) (lf 13289021510) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 122055723565076) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 1071986461069115472) (lf 2089087) (lf 2089087))) (node (node (lf 102815008792731) (lf 8265096191712208519192) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 639588118269378572) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 8781442900588476366880) (lf 57731139018789) (lf 57731139018789)) (lf 3293461)) (node (node (lf 2214846489) (lf 8486529204579442917448) (lf 2214846489) (lf 2214846489)) (node (lf 876635) (lf 9395961868) (lf 876635) (lf 876635)) (node (lf 110016824868412175078228012) (lf 1044925280483475492) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3211615))) (node (node (node (lf 1237127) (lf 878304192522305566) (lf 1237127) (lf 1237127)) (node (lf 59926672416805) (lf 16577200160) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108003719927611542) (lf 127552879132686) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 129757271130206) (lf 1040503) (lf 1040503))) (node (node (lf 46732801155093) (lf 1144021520621748288) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 12013142084) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 87971265249306) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841377)) (node (node (lf 51129505521677) (lf 9371720694350722990108) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 8781316788803793485836) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214782563847118798886) (lf 891800693055733792) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162411)) (node (node (lf 123705863938201) (lf 806222408020246540) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634058124478226382986) (lf 990868890010124300) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144045712696787118) (lf 140749300564016) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3309933))) (node (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 16577232932) (lf 61026184060943) (lf 61026184060943)) (node (lf 103971162662587912732344344) (lf 1062927584633421838) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933496) (lf 130849266335812) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7822230220957885309060) (lf 1144030866671910996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 122057803939920) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329689) (lf 10335420442) (lf 70925010329689) (lf 70925010329689)) (lf 141304359002361)) (node (node (lf 990879889489084556) (lf 9371909845535072895004) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 720652910756888588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274569) (lf 8707908125872637149216) (lf 7047274569) (lf 7047274569)) (lf 3408193)) (node (node (lf 10773348927598900822020) (lf 891811141905858572) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465223) (lf 8707908114877520871436) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 1044931877553176624) (lf 7315529777) (lf 7315529777)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1116999920173121560) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 1112479277846396948) (lf 1450151) (lf 1450151)) (node (lf 794705) (lf 720654011610693646) (lf 794705) (lf 794705)) (node (lf 2056403) (lf 720964) (lf 2056403) (lf 2056403))) (node (node (lf 927828394254614662) (lf 1135014320159031342) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 401455) (lf 990890336124108848) (lf 401455) (lf 401455)) (node (lf 53332555767885) (lf 8707601874500905631764) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224768221) (lf 8781713137456840015942) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10330573028833030774806) (lf 1144039662764933220) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4362592315) (lf 1062977067421630568) (lf 4362592315) (lf 4362592315)) (node (lf 140752589652128) (lf 8560027928508030550048) (lf 140752589652128) (lf 140752589652128)) (lf 3547567)) (node (node (lf 105014032031887) (lf 9150620983040286703660) (lf 105014032031887) (lf 105014032031887)) (node (lf 48933703852101) (lf 792710504794947596) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007723) (lf 130852890460196) (lf 1007723) (lf 1007723)) (lf 3342667))) (node (node (node (lf 2483200005) (lf 1008913529384468508) (lf 2483200005) (lf 2483200005)) (node (lf 1342104577880981538) (lf 12013748250) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 134154714497172) (lf 8117360104038119899150) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980582645) (lf 17180917840) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 1026922978950807610) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 2023504) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9298154428528259072156) (lf 140747421515796) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304358985967) (lf 1153043558988234840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8043618172539944263818) (lf 9150548914451132366872) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325151) (lf 8781289767206029213708) (lf 17114325151) (lf 17114325151)) (node (lf 130307766132963) (lf 10738139168) (lf 130307766132963) (lf 130307766132963)) (lf 3522841)) (node (node (lf 4362346525) (lf 8412679184486756958292) (lf 4362346525) (lf 4362346525)) (node (lf 1794253) (lf 129751768203276) (lf 1794253) (lf 1794253)) (node (lf 1067481769849749676) (lf 8707908128071660404772) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 98417028759584) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603593) (lf 78071231709198) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089207) (lf 130857453863016) (lf 2089207) (lf 2089207))) (node (node (lf 86321931657363) (lf 1026930679290298440) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466535) (lf 135805658841156) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194702) (lf 738675006653104154) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658083937)) (node (node (lf 88521223397525) (lf 7822320292945868685340) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231119008) (lf 84671790792716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108608413863) (lf 87966836457504) (lf 128108608413863) (lf 128108608413863)) (lf 3326251)) (node (node (lf 1008894837821505688) (lf 806229005090111500) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7315529805) (lf 1071933684510752780) (lf 7315529805) (lf 7315529805)) (node (lf 7449976881) (lf 1044931877553078320) (lf 7449976881) (lf 7449976881)) (lf 3482023))) (node (node (node (lf 774704907278172292) (lf 1026927928967725100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221927) (lf 135800692604964) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255152219) (lf 1152999578523074574) (lf 8255152219) (lf 8255152219)) (node (lf 8389615675) (lf 1044956066809086020) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838725143) (lf 1144031966183538774) (lf 5838725143) (lf 5838725143)) (node (lf 1515701) (lf 135805524607056) (lf 1515701) (lf 1515701)) (node (lf 53332555800657) (lf 129752707727386) (lf 53332555800657) (lf 53332555800657)) (lf 141304358969537)) (node (node (lf 18144022454287) (lf 9298275991627431346204) (lf 18144022454287) (lf 18144022454287)) (node (lf 98531217821735768226848834) (lf 8191075021639542636556) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500738633) (lf 792723698934480932) (lf 66527500738633) (lf 66527500738633)) (lf 3178821)) (node (node (lf 12148056227) (lf 98415686647820) (lf 12148056227) (lf 12148056227)) (node (lf 6375989319) (lf 9445804899425009385484) (lf 6375989319) (lf 6375989319)) (node (lf 8657707057) (lf 990888681219489840) (lf 8657707057) (lf 8657707057)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 878288799225069596) (lf 1597575) (lf 1597575)) (node (lf 1450149) (lf 98416223453204) (lf 1450149) (lf 1450149)) (node (lf 14698602707) (lf 90169483231246) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 15838576708) (lf 1728691) (lf 1728691))) (node (node (lf 2214715405) (lf 900827139937992756) (lf 2214715405) (lf 2214715405)) (node (lf 11879702701) (lf 1044933531652653104) (lf 11879702701) (lf 11879702701)) (node (lf 105181121531399715726983244) (lf 792714904183635988) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224653533) (lf 129749620555856) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416393365) (lf 1135043458626453624) (lf 12416393365) (lf 12416393365)) (node (lf 8523341883) (lf 1071986465699643500) (lf 8523341883) (lf 8523341883)) (node (lf 15369789603) (lf 792721499911225376) (lf 15369789603) (lf 15369789603)) (lf 3293453)) (node (node (lf 7010483411371519295630) (lf 8486529190285791756334) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638012103) (lf 8191147079233580695564) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 891802891542118436) (lf 1941613) (lf 1941613)) (lf 3227993))) (node (node (node (lf 1220741) (lf 1116978478823964700) (lf 1220741) (lf 1220741)) (node (lf 1417261) (lf 1112516661644951578) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 8781442890692871716878) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549861) (lf 15972810840) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 954870336271843392) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 14899634270) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690001951) (lf 81369766690836) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 9445732885811436437596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236565) (lf 9150296715071022415900) (lf 18143888236565) (lf 18143888236565)) (node (lf 11806492703664705568800) (lf 6493920523659648335884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 134706081079461) (lf 129753110380576) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)) (node (node (lf 6510092321) (lf 9150593983432754987092) (lf 6510092321) (lf 6510092321)) (node (lf 1794255) (lf 76971183210508) (lf 1794255) (lf 1794255)) (node (lf 8523735143) (lf 108863462883376) (lf 8523735143) (lf 8523735143)) (lf 3391845))) (node (node (node (lf 1253511) (lf 1116999920575774750) (lf 1253511) (lf 1253511)) (node (lf 129754184655012) (lf 1044933530578911264) (lf 129754184655012) (lf 129754184655012)) (node (lf 53332287348761) (lf 1071934784022282254) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621024345) (lf 140753461313646) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 117108525703317) (lf 1144024269602144328) (lf 117108525703317) (lf 117108525703317)) (node (lf 2023615) (lf 135802974306374) (lf 2023615) (lf 2023615)) (node (lf 9371954918370892693662) (lf 792718202181648410) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889590881)) (node (node (lf 121506572230805) (lf 9150485866255372320796) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 8191048000041778364428) (lf 565315) (lf 565315)) (node (lf 9076870068535266394278) (lf 1062937480238071840) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565)) (node (node (lf 1335331) (lf 1112477078286237708) (lf 1335331) (lf 1335331)) (node (lf 5167947789) (lf 1044912086343942156) (lf 5167947789) (lf 5167947789)) (node (lf 8657952849) (lf 891809489148756016) (lf 8657952849) (lf 8657952849)) (lf 3252619))) (node (node (node (lf 7527046286980775231620) (lf 1144021519279570988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 1112516662316040228) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853203) (lf 8781695092272004923406) (lf 14832853203) (lf 14832853203)) (node (lf 16980599003) (lf 1071984262045827140) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429659287) (lf 1117015862219309152) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 135805256138840) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 1044919782925172762) (lf 53332555735073) (lf 53332555735073)) (lf 141304224555201)) (node (node (lf 52231030431759) (lf 8265096195010743402526) (lf 52231030431759) (lf 52231030431759)) (node (lf 127008023044231) (lf 6493992581253686394892) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 8117360116132747804708) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 15369412773) (lf 1112516660705427468) (lf 15369412773) (lf 15369412773)) (node (lf 6375989263) (lf 666610815545278478) (lf 6375989263) (lf 6375989263)) (node (lf 13577380158383141290032) (lf 8560280138883256778800) (lf 13577380158383141290032) (lf 13577380158383141290032)) (lf 3473791))))) (node (node (node (node (node (lf 286727) (lf 878300893584719896) (lf 286727) (lf 286727)) (node (lf 1892519) (lf 1112485874513608718) (lf 1892519) (lf 1892519)) (node (lf 16040845519) (lf 84671925010446) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 8781650074967428808752) (lf 2007267) (lf 2007267))) (node (node (lf 5301854223) (lf 954870335063883822) (lf 5301854223) (lf 5301854223)) (node (lf 1071961176731410574) (lf 16577331248) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070875) (lf 6493974571253223391252) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 1071965570347958342) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14429642887) (lf 1035953267949748324) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 1112518865097424988) (lf 1531963) (lf 1531963)) (node (lf 106390194929469984315408416) (lf 6493992592248802672672) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 1157564758855778496)) (node (node (lf 88521357582479) (lf 7896107278036934131756) (lf 88521357582479) (lf 88521357582479)) (node (lf 1646665) (lf 738667310608580620) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 11006410788) (lf 16712016073) (lf 16712016073)) (lf 3260743))) (node (node (node (lf 1597587) (lf 878300893853155356) (lf 1597587) (lf 1597587)) (node (lf 1515697) (lf 1062947928283119636) (lf 1515697) (lf 1515697)) (node (lf 51133264076869) (lf 8560027918612425900046) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131093) (lf 140750776959046) (lf 8121131093) (lf 8121131093))) (node (node (lf 5436219407) (lf 1035935128759353396) (lf 5436219407) (lf 5436219407)) (node (lf 434227) (lf 1153019922709741616) (lf 434227) (lf 434227)) (node (lf 123709890928797) (lf 9445525680646158417940) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606910172) (lf 1062971565098647632) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10404368998033204142098) (lf 8412490000317058220056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953575583) (lf 6493893502061884063756) (lf 12953575583) (lf 12953575583)) (node (lf 57731139264581) (lf 8191147090228696973344) (lf 57731139264581) (lf 57731139264581)) (lf 3178773)) (node (node (lf 8191210140077751713934) (lf 9150548940839411433544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 647235) (lf 9395798028) (lf 647235) (lf 647235)) (node (lf 7315693613) (lf 1044925280483409956) (lf 7315693613) (lf 7315693613)) (lf 3277149))) (node (node (node (lf 4764917767) (lf 878297595452440606) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 806241101060374560) (lf 7315234853) (lf 7315234853)) (node (lf 122609976533143) (lf 9530179598) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 130856648556636) (lf 16443416757) (lf 16443416757))) (node (node (lf 29139004465171) (lf 1035935129564659776) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123072213014) (lf 17181335680) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025195679) (lf 8781713109969049321492) (lf 123710025195679) (lf 123710025195679)) (node (lf 2105473) (lf 8781713156148537688168) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 8412490002516081475612) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744817) (lf 8117234002149041668108) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611172) (lf 999887084515262496) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3227941)) (node (node (lf 123705863954585) (lf 8486529217773582450784) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925339) (lf 8560181039900245147660) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 127555160834096) (lf 140203773452463) (lf 140203773452463)) (lf 3539303))) (node (node (node (lf 1155211) (lf 878300894926897196) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 806241101328810020) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 990869989521752078) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283625) (lf 122052099571780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7822122132367603810436) (lf 1035944475614822484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543157) (lf 12013207632) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329693) (lf 8781442897289941483546) (lf 70925010329693) (lf 70925010329693)) (lf 8658034753)) (node (node (lf 121506572181645) (lf 9298113862040845713436) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 6051252709085342334988) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 8707854082677108604960) (lf 7047274597) (lf 7047274597)) (lf 3359035)) (node (node (lf 1351717) (lf 12013633548) (lf 1351717) (lf 1351717)) (node (lf 14832738445) (lf 9445723834631716569100) (lf 14832738445) (lf 14832738445)) (node (lf 7315726385) (lf 96762929479728) (lf 7315726385) (lf 7315726385)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 1008913529116033048) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 135799216144398) (lf 15503581351) (lf 15503581351)) (node (lf 663629) (lf 87970459942926) (lf 663629) (lf 663629)) (node (lf 2023651) (lf 8781713125362212110384) (lf 2023651) (lf 2023651))) (node (node (lf 113811198697607) (lf 1026927929101942830) (lf 113811198697607) (lf 113811198697607)) (node (lf 3288719405) (lf 98418102501424) (lf 3288719405) (lf 3288719405)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 1062958370959065158) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10330428900450345598996) (lf 1135032459752079460) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 1112516666208354398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345474209) (lf 738678305187987488) (lf 141302345474209) (lf 141302345474209)) (lf 3318163)) (node (node (lf 122608365609119) (lf 8412679162496524402732) (lf 122608365609119) (lf 122608365609119)) (node (lf 48933703852103) (lf 8707601870102859120652) (lf 48933703852103) (lf 48933703852103)) (node (lf 893035) (lf 122056797306916) (lf 893035) (lf 893035)) (lf 3244363))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 1044936280432230564) (lf 1112479278249050138) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 51132995510293) (lf 7305703364793423233038) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566517) (lf 15570108496) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219425) (lf 878307492936286266) (lf 5436219425) (lf 5436219425)) (node (lf 1466531) (lf 655411) (lf 1466531) (lf 1466531)) (node (lf 8265136760400524181660) (lf 127553281785876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 115457138711704186634747966) (lf 999920069864292440) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120407194837147) (lf 9150539907251877609496) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 8117206980551277395980) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 10737975328) (lf 59930162274341) (lf 59930162274341)) (lf 3326229)) (node (node (lf 4362346527) (lf 9150611991234194735176) (lf 4362346527) (lf 4362346527)) (node (lf 12175328519692063703106) (lf 120955675049996) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 139104127590573) (lf 1062939679261392932) (lf 139104127590573) (lf 139104127590573)) (lf 3244383))) (node (node (node (lf 1368199) (lf 878307491057238046) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 135800424005664) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553853078) (lf 129751902421006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 130856782774366) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 963880284506996808) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515671) (lf 12013207620) (lf 1515671) (lf 1515671)) (node (lf 122610245099679) (lf 8560009910810986151962) (lf 122610245099679) (lf 122610245099679)) (lf 8658083961)) (node (node (lf 51129237020685) (lf 8412499009715336232988) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197630113) (lf 9445399575458545303564) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777123) (lf 8117459193125526880288) (lf 131407277777123) (lf 131407277777123)) (lf 3244331)) (node (node (lf 123708011454621) (lf 1112467182681440268) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679437) (lf 999876089399083020) (lf 1679437) (lf 1679437)) (node (lf 7449976937) (lf 891809487940780080) (lf 7449976937) (lf 7449976937)) (lf 3285391))) (node (node (node (lf 3020136461) (lf 954870334929666092) (lf 3020136461) (lf 3020136461)) (node (lf 7449468943) (lf 98417297096740) (lf 7449468943) (lf 7449468943)) (node (lf 103972048137830297449857048) (lf 990869989521817614) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1153058410315186360) (lf 140746078945348) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 127555362160720) (lf 8120705081) (lf 8120705081)) (node (lf 53332690018337) (lf 120956614574106) (lf 53332690018337) (lf 53332690018337)) (lf 141304359002337)) (node (node (lf 990878240020267148) (lf 9150593952646429409308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 720652911562194956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 8781695102167609573408) (lf 66527500755017) (lf 66527500755017)) (lf 3440961)) (node (node (lf 88255274414894044026257412) (lf 1112497969007476748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6376005711) (lf 8781695091172493295628) (lf 6376005711) (lf 6376005711)) (node (lf 8657903697) (lf 1062946276331094064) (lf 8657903697) (lf 8657903697)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 1135014318682636312) (lf 1597573) (lf 1597573)) (node (lf 15637815463) (lf 806241100255068180) (lf 15637815463) (lf 15637815463)) (node (lf 5839167571) (lf 8560009904213916385294) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 14764703812) (lf 2056371) (lf 2056371))) (node (node (lf 927837190347636870) (lf 1144021519413788718) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477613) (lf 1112510066051481648) (lf 4362477613) (lf 4362477613)) (node (lf 68725987057749) (lf 96766955749396) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 120952453791824) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893333) (lf 1117019164512288870) (lf 10268893333) (lf 10268893333)) (node (lf 4362592303) (lf 1112518865902731368) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 8707601881097975398432) (lf 6913040483) (lf 6913040483)) (lf 3178765)) (node (node (lf 122606218076303) (lf 8265042160611307880494) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729796874309) (lf 7305703363693911605260) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 140748495257636) (lf 16040960235) (lf 16040960235)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 1026906486276390940) (lf 4630683653) (lf 4630683653)) (node (lf 1342130966160048162) (lf 16577151002) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1098999269653364884) (lf 8191147080333092323342) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 14898937944) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 1116999922454822970) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 2023512) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9298167940976408625308) (lf 81369229721620) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887647) (lf 1062977062656868440) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8043618171440365453450) (lf 9150593950447406153752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 70922862469153) (lf 9445372553860781031436) (lf 70922862469153) (lf 70922862469153)) (node (lf 130307497681061) (lf 120957017227296) (lf 130307497681061) (lf 130307497681061)) (lf 3162395)) (node (node (lf 6509830173) (lf 9150548947436481200212) (lf 6509830173) (lf 6509830173)) (node (lf 1925325) (lf 130851279847436) (lf 1925325) (lf 1925325)) (node (lf 1135037413930401964) (lf 8781695104366632828964) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 1026907585788018718) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 135800424103968) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426882133) (lf 999877188910612494) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023655) (lf 140753058660456) (lf 2023655) (lf 2023655))) (node (node (lf 99516071190675) (lf 1035937878545055816) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466519) (lf 108863664291910) (lf 1466519) (lf 1466519)) (node (lf 8265145767599913156766) (lf 8707601877799440515098) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8658083905)) (node (node (lf 88521223397517) (lf 7896107269240841109532) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231053472) (lf 693631313797922828) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407143526599) (lf 990879885126402080) (lf 131407143526599) (lf 131407143526599)) (lf 3440943)) (node (node (lf 1008911880453079196) (lf 693631316415168524) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436448781) (lf 1152998479011381260) (lf 5436448781) (lf 5436448781)) (node (lf 8657952873) (lf 1062946276330995760) (lf 8657952873) (lf 8657952873)) (lf 3391859))) (node (node (node (lf 918820095354028164) (lf 1035935128222482476) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015240155279) (lf 999897534573559844) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 8560280120191559106574) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 1044957166320730180) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893331) (lf 1026943869671735392) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 130853897093200) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313305) (lf 130852219371546) (lf 70925010313305) (lf 70925010313305)) (lf 141304358772929)) (node (node (lf 52229017165851) (lf 9372062967922403770396) (lf 52229017165851) (lf 52229017165851)) (node (lf 98530627489893313900199942) (lf 8560009903114404757516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 7305703376888051138596) (lf 8121032777) (lf 8121032777)) (lf 3195205)) (node (node (lf 12148121765) (lf 990890333708189708) (lf 12148121765) (lf 12148121765)) (node (lf 7449731143) (lf 5682263785514463297550) (lf 7449731143) (lf 7449731143)) (node (lf 13577380159482921549904) (lf 1044931877553242160) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 774704907143184412) (lf 1204363) (lf 1204363)) (node (lf 15637815461) (lf 98416223518740) (lf 15637815461) (lf 15637815461)) (node (lf 14430134419) (lf 738668408778031118) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 15972810820) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288457229) (lf 954870335466537012) (lf 3288457229) (lf 3288457229)) (node (lf 106114751783085) (lf 1112516663121346608) (lf 106114751783085) (lf 106114751783085)) (node (lf 105180088500219139439820828) (lf 8117360107336654782484) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139104664527069) (lf 130849266401360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416458905) (lf 1144050654123114616) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 1112519965682810988) (lf 8523341871) (lf 8523341871)) (node (lf 15772475619) (lf 7305703374689027883040) (lf 15772475619) (lf 15772475619)) (lf 3326221)) (node (node (lf 8191075032088930599054) (lf 8265042170506912530496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15570903238) (lf 8560081960708442816524) (lf 15570903238) (lf 15570903238)) (node (lf 7315742821) (lf 8560181053094384680996) (lf 7315742821) (lf 7315742821)) (lf 3277145))) (node (node (node (lf 1351813) (lf 1116999920441557020) (lf 1351813) (lf 1351813)) (node (lf 3288703013) (lf 1062947928685772826) (lf 3288703013) (lf 3288703013)) (node (lf 103367511432038939215151174) (lf 9445525677347623534606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 17180917848) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403111059) (lf 963877535526600768) (lf 10403111059) (lf 10403111059)) (node (lf 516153) (lf 16577708126) (lf 516153) (lf 516153)) (node (lf 69825498701855) (lf 990873288056635412) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 8707908158857985982556) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18143888236557) (lf 9297870667660967264284) (lf 18143888236557) (lf 18143888236557)) (node (lf 11806492703664705503264) (lf 81373255860236) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1099008067021611234) (lf 130852622024736) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3293467)) (node (node (lf 88521357631641) (lf 9298185950421209350228) (lf 88521357631641) (lf 88521357631641)) (node (lf 1925327) (lf 990868890010025996) (lf 1925327) (lf 1925327)) (node (lf 7449927727) (lf 11811815472) (lf 7449927727) (lf 7449927727)) (lf 3457381))) (node (node (node (lf 1253509) (lf 1135014319085289502) (lf 1253509) (lf 1253509)) (node (lf 1062946280693858444) (lf 1112516662047604768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882073) (lf 891790796914212878) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950943320) (lf 108857020432452) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516071190661) (lf 963886881576763476) (lf 99516071190661) (lf 99516071190661)) (node (lf 1368215) (lf 1044943977214443590) (lf 1368215) (lf 1368215)) (node (lf 9371950412022486253726) (lf 792718202718519322) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889590849)) (node (node (lf 121506572230797) (lf 9298059818845317169180) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 8559982881516640485388) (lf 581699) (lf 581699)) (node (lf 9076843046387410583718) (lf 999887084515426336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473717)) (node (node (lf 303139) (lf 806234502648332300) (lf 303139) (lf 303139)) (node (lf 7315628109) (lf 1071933684510818316) (lf 7315628109) (lf 7315628109)) (node (lf 8657952817) (lf 8191246178216592326704) (lf 8657952817) (lf 8657952817)) (lf 3375481))) (node (node (node (lf 1171471) (lf 878300895061114926) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1112518861339328548) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846135515) (lf 8781713106670514438158) (lf 16846135515) (lf 16846135515)) (node (lf 16980598971) (lf 1071986461069115460) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 1117015865977405536) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 129754385449048) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 891797394520850458) (lf 53332287299617) (lf 53332287299617)) (lf 141303956119745)) (node (node (lf 88521357615255) (lf 9298113863140357341214) (lf 88521357615255) (lf 88521357615255)) (node (lf 7896134315035445444742) (lf 90169349013516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 8191147092427720228900) (lf 16712016103) (lf 16712016103)) (lf 3342661)) (node (node (lf 125906229502117) (lf 1071955127001006092) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731087) (lf 8117234003248553295886) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 8707854091473201627184) (lf 1007733) (lf 1007733)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p25453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60435581d7003602fc1a2834b01263eee13982e48e3f0924038871f0ed21dfc1b58fb9885a38a27dbc7cd00d20d1415082e500a6024a7dace131f670e2c7144fb184560e7a7adc06707ce3d6a7d7c10b03a93e665d58f9180ce0f9c0b2803b00ed3df61158e2e812f0fac04b8e231c620fd41fb85eb1c5a38cc71a8f7d012e38c42f38e2f15620fac71183f71c66015455a83f51c5a3e440cd81991f453e467cc8f90812f0fb42f68e2480ab01a402a827d012d3eb631e86a89f570bd40724fa983220b927d3c47d0c3d3e962428f749f4708b41724fa18e1e1cfa7bac7051eea1c1a39cc7ef0e713e060348487032e3e027cfcf9f16d62d540a08bae9f3f3e7c09f814d19dd3e7e69b814719992ae655c8abb05c93e761b183cc9ebf01ac7af4ed9855a3b627c6c8c1119a1b4446447a78f4e1f3c3bd4f819f1a04ca3a6cf810e990c3e156832d061d3c0e3298f029f370ab4187430d855a0c327bec18d00d20254029850d0d6e3df426c8483089b196422647c58fca1f127ccc3eb1ec13e5e13382369f2b08841724f939ec231127c8cd3301522eaa3ebc7d70c013e3e07c833103393e3600d80948eaf019c3ab4f8b965a02a46094f8989f2127a7c3c0f91e951926324861e9f0b08141414f838cb2041422647298fba1ca239bc7371f031fb43ba4f7f80963c0279dc6591e753df60c68f52813301a404c4f7b978a027c62f4f538a1a3d4a7bcc6bd09b53dde35b85cc9eeb18d43544f738cfe0c327b8c3650c3d3dbe17e83509dfb3bf43e44f6d875230fa7b5c11b00c93da63b4871e8f471fbc3d14f678f8a1f943fd4f6180ce3d827b2c06b017a1aaa7b1c0691ec3012c04a4f5f817a121c0994f5d87ce01a47adc16500ed3d661da83b11eaf196432a84d49eab0b5430d855c8e7b1f3c39e4f538d6e136a7a8c3b70762154c2e44f4f86920d341724eaf87660ee46b2c2b1055e00aa6afcd5f09ea13fc6b24d5f9d5e13f46af4f4d97c213d45ed4f4b80ca0c0409047cd830e062c17244dd8f661f3226cc4dd077a13627a4c10108953c8632a832f1e411b0e32a86c29e8f0aac06d82f705791e563ca83ae8cd7194c3354f4580d2247a21cc6530871208e19483529037206c04288229e5b3d040348c0d00ce2da40508d208fef3cb43fb4ee98ca63ba2497c3051dd10c260118021002200641e080fd125d0aa6154830890c301ac03482cf05960672425c3150636212c3b188608ff31fe43fb4f4180ce01a47a08f43964e02ac6184f41813a02945cc4f3f88f205ec0934df3839e0d5a61fc0b7024d2e960348c3f00ce37cc5d24f3d824e1edc38b44398b0e10e279dc41b08993ce638f87690efd37ce0508df28ebb1f943ae4f37819a0ada3b3c7f90ecd37866f68de10712375279ac2070abd247e192891e9e6714d430f4f1f8ca60c0c78f491f840a0a8414046698ca6160c33448fd923e1b5447e4f318666172a481c6e512053c9e07084ae9daf192c31384410cca1e5e79687968ec70cbc76b47158e2a1d8a15bc2a7056d1afe32a867b0d7d044e79381129e5f0aac179864105793cb63fc87de9e5701ac03484cd033d3b5e03582ad1dad3ca63b787e38fca1f8a481c6cf12050b1e04282c6822b0454793c7130fd10c2e03582ad06153c7615582f30579068e3ad87e0833f067c16d81a299570cd478e4c839906051c6554f258cf61a923b8c7150ee10c2e191830a9e3b01ac03481051e393c8e06281108e631d6c398451b8a36157a3adc7f30eb53c8634186c28f871fe43e14f1f8c6a19a23e9c7d50fa51cce08482e48e271c4c3994f1d89a6069a15dc2ab05753c660338f191e3709141238ba09e33019c6c1824916f93c5e3fc8796850f19ec3604285850a0b641434f1582c6076a789c77b0e571f3c39546ab890204ca15cc2ab05711a9e35586050d4d3c46156867f06213c3e329863712693c36156830a9e17194c78549318c7e1aa22a3c6531261150632b820b0a4215721adc5410c0e151a1abc35b05960d5a770c3af00e23b843c54f0b860618e43364f0982c21de6033804100ed1dde033825907d2010c03c47658fba1de23abc3e70082059c03b466f8eee1fbc3cd42c784e20b1c3ab87e50ec90e061b0838088730c0c33744338866182421c4f078c0a18542184f0584a601e249bc2070ac124d6181866c925f03e407b84d7079200aa496c92d125e24d422989369e070c143374931860a19b2496c92b1262115c496492b88b611844954f0180d2025a77fc069012a025c032810506620c0476d4efd8fda1d3277dc2f306a93be638d8ef78f9e1e9a77ac35d0a5e0db23a9c35d07b614bc01c836c8e1f1c3c3a94ef38b2e0f32778c11b01c93bbe3be87498f661d22776c33105c93bae2c8826b046d3ba631a866a9dcf00e429681ea9dcb0c0411747818fda1e02771c74d1dc31fb438b4edd866a19ec76e47218fda1c8276fc11905c91ede3f687368e8f1f743a347b58f6e1ed2220c4170881126624c81b70a053b7632a84cd0dde1b0a76dc657040e0b9276cc32f1daf1a0c18746b38b821b5c3594ed585fa072c0904ed38caa171c768c20f0ac53b3e103855c9d9b159c28b85329d970b9c15381e90569271e2b8856b138d08a607e844a842f08a410b82e49d930b9c19d41f98a2e15320f9c1f303f200aa32fc64b0cbd24a617382ed1251) (q (ReplayFast.packedGroup 6 0xf8c5d5815702c233b465484771c260d7401b842f0e221dd43d08fe30b4a12827ecce2f044a362a7e7c7550f293e5e2978d8a8b570f8c5d5823d1c263df401d807502c216ac01b8ca89efb04ec03d8075076a004c02081331952051467645ab86ba38c41ef83e31756055c0b08ced195211dc21787110eea1e847f185ab09413d7e709835d0f2a11c423b8ced02ae04cc00980749e0b0f8c5d58f911c551c7e0218d8a87c738c41f1871f1c563c141d483ab07d63d7c1248f7d1f2e31127becf791c6609241d583e307fa38b40c28ced028e3f3c7be87f29ef30fec1ff8e2d031a31127afcf0507d61c7c7158e3107c609247af8f7907fa3f3c7f58e2c9ebf38c478283eb0e3e38ac7af8f789f87109c7144f5f9ebe38cc1f583ab07f20ff47118e2d1f023df46df4f818bd6179c71a8e2f0d6e1f542a983c70b913df638e84dd04920f8c7ed85ad1efa14a47094f5f8baa0ffc6df87e518893c1638f8e2b1c620f8c5588ab51e0a3e041248f5f1f8631140c08ced028e01c401880551fde362a7e1ce3107c61c7c71582491ebe3c145588ab51f9e051c676818302fe24ac3f94f5f9fb23c167c08fc31c621c7c715824907c631147828fe71952046c7e7813b1ebe027c6df8fe91fbb0d3c0e94f059c62163c7824fd1869e0762782c71b1dee1c5c7c08e310e3e38ac1f18f0507c611c423b8fdd19da38d47f8868b1952053c71484f71fa13fc60aa8fcc9f0338c47c08e329f2f06340c08e2d19da0fd40a38e2300ae3f3c0c08ced02e61c7438b870f0f6e049c0048f971e013fbe11087cc9fdb3f7471a4feb82763d7a7f0c42706d53f6e3458fe10a1a38d20f1c1e300553f6638f8e310e2e38ac1f18fdb028e33b42c78fd89fb70f8c2c78fda9fd314440ea4fe7829e00bc0384fe5890e1f527f1c42f06e13f86344868b1c6a0d3c35b87049fbf04644954fd589c23f527eec47108e61f547164fdb82e6002c6768fd9830a38b42398f0480171edc23b800b024d3f5e10e82ba9fab127c7e9c42b1c51002e00587109fa310ac2514fcf80e200cc7094f5f828e053c6768f5f19513f3605e81329f8f09ec7804f799ec631127b6cf6d06d51c7e7188fcf1ef21c7c7188ab1156a3f346df85eb0baa38d4719809f188a061c02a87cd1e9e3f1a7e6cf790e3e38c41f182491f9a0d3c71a85e31ef93f365588ab503b603e408d8ca9125605cc0c781831c5a33b47e4c4790fb13e062ea85cf1f993de638f8e311f9e3de47198fc90fe62ac455a81d503ae04647c04f798ba2175471a8f791b7d3f3e2878e350bc617ac7e6ce2f1f9708ac6df4fc9988a3f0e2058f629f030d144954f79869e075a7b9c58f04713db61c38f1b1c5d3d4e2c78f3d84d208e278dc55307013c163888eff86ba384a76bc18f031224aa764c237000e0232495c2151f851f76202805701291c7e0b18ca902b233b4017813b1c620f8c3ee80710e2e1edc38f8dbf12560fac7b681731ec6027c622492b827638c41f18163195200bc3ee80710e2e0564676892b188a1fbc7b18409081610147168e331c4611e42c6835f0e2124ae38f87f3813e36fa3f7c173031a1f643f6c4791c591c7e09d871e8fcb0fac04c809504f6015c71983f71c451f761248e308fb7012c77f47d9805e3cf23ebc4571dad1ace18d86b28fab101c7a947cf880e3de23dfc23f1e35198e0338f048c9f11ac49541f98c9e07e22a6c64f0a990dae1ae836a86df0d741b7437186ba0dc21b4c35d06d10db61ae836c88871944221443f8ca210fa220c6510881192e32586628cc3192c33046658c961992358c64d0d611abe32686ae86eb0d7c1ba437986be0de215ac2a705690dde1af83768f7b0c547644773855a3dca3b4c4091f011d663b987588e6b1dcc39a46018fca1802006c76900191d563b487548e971da43a547418ed21d02397c7690e5d1e363f7878c8f731f543df47258faa1c923d9c7f30fad1eae3f987bc8e871fcc3a145198f6614623cfc7cf0f3d1c363ee870c8f3b1f743ce47858fba1e12388c7ed0e211c2e3f6870a8f271fb43d546018fb218023c8c7db0c0114663dc8518875f1e441d7478f8f1e0eba3c6c78d075d1e2e3c983ae8e231e2c1d7400d8e220032386c70d00191c2e385800c833f01ac034819e9eab055c03b83b5026524be329892e9e6b195c79a4f49883e3d22143c655050d19a618186688a37195c28d46ab80d61aaa49ac653126924de32b8936826b01ac09a413180d604c209bc06b026d04e60358138870b0d841c2409380d2024a04dc069013524a6177892886230ab418846c58caa1b12360c6550d8104ce035813280f7019c03d407d80ce01f203ac06700e919b6329866c81870ac406142bd85560af22afc6570abd3b4632b8ed08ac7195c2b1455b8cae156a765c6331d953b3e32b8ece8abb195c2ae45618cae15821c1c36107050dfe1b0837e83cb0abc0f2409580d2025203cc06700f101de03380768453196411444498cb21122228c65908a1112e32c844a889f1964227405588160152308c6111ea9212e18c884a9e1f160c7874fc7823e076a3d8c7cf0f613cf60a180b71e7a01c27d3c403079911fe23f8fa68e3f058c6548e130e3e3f1671483991ef91c7e709835d005e38c41f1871e9f87089c1724fc182363ede11382150f9a3edc0e94fbf87620ef42574fbd80d2) (ReplayFast.packedGroup 6 0x1a742d84631870e0dac71484270c613d46296836c9e672eac1d3813b013e36fc709803307ba01c438e8749043a362c33cc1df0cf13bfe217836a8f2310bc6544679845607ac2968e2e89433fdc25085b08c6310b465481631c5514ce38487070cf61b1220cc32f0d061b1211cc5391e650786318859107ee09ac77587950472078420c86790a661ee43c84efd8dda1a9276fc3b1077e16d2764c09500a60b92250c68909411f962cb85b4874f00b411e83a707d21f2e01d80788f931cf41d743a797560e9c03d45ab88e6127a234c11f1dbd0f8e2238108875711cc7fc43a98f021dd21d3c24103df08746df40ed898a022e3d8878680f709146c5402d9f3238ac01683eb07520e841f18bab1c6203b4709807b188a11a40b98f79031a06047198e2d19da0fd471180571f8e022c65481ef0082088e12e807483df38c401683eb00f631142348f791c66063471683f51c46015c7e38dbf00aa2ac455a85e7044638ba045c037085e3e4c043873b0a521d947b640878b563e4a03dc02d07fa38b41fc8e2307fe38cc1f18bab01da38c40438dbf03de0974045807a83df021c6df8e3107c62eac076802d07fa38b41fc8e2307fe38cc0218077011717ac2f38e351c5e1adc7a840879c620f8c5d580ed0e3e00b41fe8e2d010e061467683ff1c66384c7cc8e2b07560e9c1d08fdb0112362c01c852f03be25fc2d6808b0f921f2c38587470eca02cc05b81ef06e232a41598423008203aa044c04304a601d2043c02d07fa38b41fc8e2307fe38cc1f18bab01da384c7cc8e2b07d60eac1d08e310e3e021c654877900820ed403a87d51c6a1a2c044897f1b16094c3f2497f8a5e077c2d68efd046d021e718802d07fa38b41fc8e2307fe38cc1f580870fcb3e046df40879f3238ac709842f018a00b41fe8e2d07fe38cc7188fdb1efa1a9c043843312fd11a63f2802c81db0f8c5d5815719da058465480b702763e64715802d07520e8407681731ebe1cec3db87290eca1e847098037085e11a2076c02d01da31143f2c7e50fba025c6df40ed87c62eac0ab8ced02c232a405b813b1f3238ac01683a90742384c01b842f01da3d7c39d87b70e521d943d0846981a20dac24f84691c511d2e006877e81db021c01640738d6e1352016c02d1c5638c41f18bab1d92311477f8e1307b60d74039818d1c5a0604676847902e6163c38f83af0f2a1e3c39e874b0eca3e4c65480411f5e03b46c54faf9dfe0f8c5d58ec9188a01cc0b9818119da06347168479005a38ac709835d1c620f6c2c783af0e7a3e4c654804100ea2ac455a82531b7e179c717822300aa1754719422384461f327c9c0b7028a049a016ce3107c62eac7648c451dfe384c039818d1c5a0604676847902e60f9c7ae875700f600b40218ca9047a362c29780b707b60d742c781df075e1e543c7873d0e961d9409381ef019e0dc277fc0731d9231140c68e2d030233b423c83e3175605cc71881651ebe38ac1ef873d0b1e3bfc1d74f5385ca3c1607f810300553b261f18bab00e605cc7828f531c620f7c2c78e1306ba1e543a08f5f0f1e1d943aa874b0f1a1c8c38f803b00ea03b46c582531b7e09a476440ed87be00e429781df1fc60dc40f78ca908460acc08d80ec8e3f08f4123871f00e93d7e09d815702c233b461f8ca89ea711dc2398ced030a38b230ac183026e0c343b986150c0a10d425a479b82ca0f9c03d407387c62eac7ec83b100e63e4a397c04100e9168e2d184a08b571cdc7f140739fb20ed4709835d1c623c141ef879b0b1e16ac0398f5f1b7e09a47d78f53046e0c1c003813519da11dc397878d19521c8c08d808d0bd607540bd8e350a1a38b2397c35d006e10bc0a2872e9f5f0f7c387878b0bd63fb2397c3df08ee02dc3ca87110e5e1e840688fd51f5d3d7e1f18bab007601d4709835d1c623c141ef879b04a6362c01c852f1ffa3f8c1b8836d1952108c1c3811b01ce3cfe00d806480e70f8c5d58e310b1e3f641da8e1306ba3c141ef879b0276055c0b0807319da32a47af8477016e10bc3a087111e7e1e8471684a10faa40063458e349fff077c11b4ffd87be1df43ba84dd0e2216b42398fdb1c593fee3ba84770e213f66718858f1c260d7478283df07c62eac01d8f0900ee32a40ab803719da11dc38887751fc614bc2948fd89ff3138c24f4ff788e211cc1e684071c593e96028802a9efb1f541a7850d0d6e3e923cec58f03be00343ca479b9c6238cc2c68f7d188a3e6471583df0fba388c1af85d10baa38d46df834f0f3a04ec7f481d703a6384c270850d021638b47148427087a0e2c3c6879b08d91e767198e310baa36fc2e88e35069e3df462287dd1c463e6471583df1fee3fa40eb81d31c261384286810b1c5a38a4213843d0716127c236879d0f493fde7198e310baa36fc2e88e35069e3df462283e317561f74711835f1f3238ac1ef858d02ae05846768ca908ee02dc3ca87110e5e1e847098fd5006e10bc0ec810b01a13fd61d880769fd311dc2398ced0ed238b27ccc3e31f313df67188e330b1a0f8c5d58f0507be17442ea8e351b7e0d3c2d58fe902763df40eb82531c2614346c5835d1c5a09bc0ef8ff388e63fbe7e782369fd338c42ea8dbf0ba238d41a78f0507be16347f481d71c261384286835d1c5a38a423984270e223fae3d0849e9fd338c478283df0b1a))) (q (ReplayFast.packedGroup 6 0x1eb43d787390f0a049c00283769f5302547d48f0083df2eac0168d33015207ba7ecc2f705793f2e7148f13885a0784789836a9f7b3fb40384fbb84fa09fc1724eeb9dd636fa7dbc19903360b927d4c3311f75107e20f844c9f0313a42d54f5f82ba02f409b4685879a04dc342830c9e3705dc23c812684f7099c13d8e3312ab164411b4925881602523f7c1951f511fb65d5802d013a34ca341c32f0d060c320f8c36103e10786216810d01a100b601681e100f60fa423747d988063c6a237c03b00ed07c62cb8fa680f707c462290031c5a1f647148119023e01ec2378e1317562ac455a822b044a08646df8d8b0f9a092c3ee8e23089e0e2c21e825b130d1f6603d846f1c262eac0f08ab1156a08ac0f88c45009601941168219007a1f343ee809303a60754711832506a6143c714838b0fd91cb631d872c8bb705ec3ec446f80f62eac0f0802d070e0e747098e231c5200cc1ee81f1188a400c71683f5087a11bc085811b1f0232a43ba877b085a1e04395879f08da0ddc27084e309da00147158e3501a20f9434e81431ebe12ca237c1f1188a012c03d81e1005a2ac455a846f045a08642c287cd1ec6024c0e981d507620efc1928ff906a511be0f88c4503c22ac455a8fb683e32eac03d809f1f9501ee5588ab51c5e01ec3f7811f1ffa38cc0f885db1b7d07c63f78e29023607c47178bab03c2384c1cc87ed1c5e1fbc714807b20062ad4558811f1c260e64085811b195210b4716821d1b1614b45d5802f07ba0db43bd879f08de38d41a781e1042a143c3e681d68fe710f42a589a48fdf01ec02581f1175607845588ab500ca00fc01e8d8b1c2632a41ee8fb71b7e092c3f7809303a6081417d822e8fdf06043f78cec8fdb384c6548e29085a38ac219814f12a901ee5d58c4500f61fca159c0e50c8e039a03dce131c5e08746c5852d17560f740198e29073201ea0f8cbab03c23f644928e2b200638b470981f1023632a4714839f0866053c21784e30fba071c4b041f19756384c01989251c560f843f68dbf1fb20e1c71781e115622ad48028ca9007a3ef46c5824b0a5a0db43be877f0e923da40f880710566051c07280bd19d93ef611082130f9a3ef2802c03303c23fa41f0814f085e0dac3ba877b0f6e3bdc24f84e103aa05cc0c08f9319d9400e0c684091ec53ff620580550f9a3d8a7fcc6fd0b6124967ec83871756384c01983dd124a046c6548e29073e10b43ee836b02e606340c087751c5a33b43db8479074d24965d58e1307ba00cc3f68dbf1fb20e1c71781e115622ad44928d8b049614b41b6877d0e92077c7734fbd8fba0e7a7dcc50f09652496025821304421f3404981d303aa0c9428783528fdb3f6471781e115622ad47e0821d124a3f640258fc71c662ad455881e11f8208746c58bab195200bc1c38e2f1c260f74296836d0eea1dec3db872b1ff23ef43f68ced021602dc0a18fb901a13fe6717850f0bae38d23f6c1e115622ad47de81d519da05cc0c687ed074d3f1e2058fc69fef0fdc2a583749fb32eac6228fd90fe53fb679c836c9fb7166c2cc861e92cb03940738647057524967098e2b1c52109c1c38bab00660f746c5852d06da1dec77b81e1195210cc0a78963075638b40318e2903c2249478789650cba11ac71a850d12c13f665d58e1307ba00cc1c38e2f043a362c296807b86da1df43a48d8b1c2600cc03d867888df1974276846e9fab10f41bb4fd388fe187c2cd83cc9f3b1e343d64f5f890233b2396c2f90cd51ca60ef8d8a8137060404d470d8912187a34fc3e50b621a5e34f869708fe3e7430f44a186561dca1d3c143187d0786016813b074e078403383e902ae05940b0803b19da38ac654877700f202dc6c58257006a36fc0ef870d1c460d840288f5f00ca042c0df87dd1c523114215826901a21cb439487490e1e1e940f58eeb046e149471983a50b1612827afc035070e0e747098e2f07b210bc7738eef06d51c360f0802d0eee362c1f4803b00f2077c12b8dbf02c232a401a815719da02dc0b28e2b074e04ec3868c4500963d7c032810b037e3d84714840b085638cc0688eeb0e1e1cb27afc70d188a3d7c0f08161195200b43bb8d8b006a059471583871c263bfe1ec8efe9ebf078401687771b160fa401d807903be095c6df81651c56055c6768477074e1df43ba870f0f6e3bac7af8e3302e63ebe2058f608f131eb4262470d86be078401687771b160fa401d807903be095c6df8161195200d40ab8ced016e0594715847700ce0e9c09d83f9008a09a4006870b0e1a1dfc3c487a90e4e1d3c77582371c660e942c58faf1c2610bc7f18f810a4a019400e84a09f5f0e1c1bb8fd301a2127c22e8e289f3310147804f81823632a4714838b1e6710b41b54631871a3d420f0cbab074e04ec7998c45009607843ee8173037e06340c08e2d19da11e4709803307ba01c43ec871919521d9401e863100c907867998c4517560e9c09d8ab1156a388c709803307ba01c438e87170e323da43a4870f0f6e1e043b281e11c66102c02a8f630f9a05cc0c681811c5a33b423c8127001208841168d8b1dce38ba0f0ce1306be0e9c016859d155e2acc2c883f70f2a3e041338237000e077c6c5821d1b7e3ecc1fb835f06d60db41bc854b03c13e060258f01012610240c08e2d08f233b27bec18b030e24aa7bcc3e51edb) (q (ReplayFast.packedGroup 6 0xfa43bb80791b1608f40ef87211f4638ba390c0391f2d14660a6800902ce38ac70983d91c460d7c55a8ab1000a06b42048f61033224ac6df8f7f04ce05cc0ad8ced08ee167404b8721047a163c3ca87410eaa1462390c59d1c262ad45588005001205340d684091ec206644958dbf1efe00b4699820505ca047411082fb1f46362c1ad852f049a249c0dc89848cf33bbc0f545539f52149e0cc80948a333b8c0934443881202521ffc0390a5e0dc2005c14d04763cf40ef8dbf0112362a002c005076a00240058ced017a05340ad81371f9a0cb462283e91c62384c1f38e2b005a34cc7148427014636fc044830d1b1618143098f070a5e15144b14175870e38a421380b900063faa005c14d000a0f9c7158477001231140ba8e13079e00b4699800b07fe0fe47198e2300a238a42138ee10f421e943db8765024e000c1b5838707323bfa005c14d000a0f9c7158477001231140ba8e1307d238c41e7802d1a66163c005826d8f423e220bac02d1a6605d41368cec800b31140a680090082384c002844319d911b6020844382b601da136c14d02b600b4699817302f23f342438e2c800b110c715800908da001471683fd1f8609b2236c14d07b21d5c7154005800a1464711426d805a34cc0ba814d0012010405180791b7e094c3c4846d1b1638c400580390a5e1dd41b84005888638ac23b802d1a6605d40a68009008201442008e29084e3b843d087a50e421edc3b28127000600141b5838707320e0471785531c660ffc005808d08da09b46df4519888638ac0168d3302ea0534004804107f2028c03c8dbf047a094c3c4846d1b1638c4005803903be14bc3a281ea88db05343c4858f1c61110e0048757029907fe0ff82ba84b3163c3c640d38d6e1722004c14d1562384c01d8009070e034c05a8fb31c4507867b083311efd06b6204819b1ec1034e622802d1a6607bc0048fc51c25021e2c78243046d00260a6803b1952384c01b802d1a66021c7118009035a1f7403b81731c5210b43938ced02be1fb47158e2d01730f6412c836a816b10140288fec8013021c71180511952384c01b835d029a00b46998aaf15660ec41e783e71c5610bc4ab84df0efa1dec395879f1dee38a408684f903c2034c24f84a308da002405c80b5075a11d4317843b08860e141bf87990a920e743d98e2f0a4e14620d6c02d1a6631140a6803b1c2606b41ed8e310f1207ba0d6cc451c2600b469981ad1dd638ac0f78ca912ae1df43a4814d007600dc33180791b1608f433c4eeb829a1cfe01d873e9dc7002411b41ad9952384c01b802d1a6633b405b8fca810f053401d8e13195200b46998087035a31143f68e2d09be38ac1f3873f82be01da26fc3d9085e255c12cc7a71f0106b6043814d0076384c0d683cf07b201dc0af8e2a835b0fe40228e131952053412c83b1076a0edc1f383e91c5638c421789570eea1dec39087811dee0de41bb8549087606b471984df02e6023413385ca89bf00b46998f811c5a135c26f84e10d6e400425141ad805a34cc0a6825907ce38ac7098ca9085e255c3bd8ef70eea1cac390877d0e1e0fa4718803703591ca61758660835b16341fc804504de02340d881ad0946034400485a9046d09660228087029a00ec7098ca9005a34cc03b815f1c5607bc4ab877d0e92053401d8079047a00dc77187890cc600247188d8b0a5e07aa043c02d1a6632a47098ced010e31140a6900907ce09647c38f6084b3053401d80791c260d74654802d1a660fac204840b1c5a38cc5d584790e7e1cf43878591075e0f6c71882590e523baa804c14d195233b405b803b1c2600b4715816b12ae11dc03b877507621edc7b08173024d3e5e3188eef1dcd3bae11e814d00761e247754087995233b405b8e13006e05340168d33008a05d40518dbf1dc60f3c1f383e91c5605ac7188477010e02247cb4ee3829a00ec1ae87890cc638c47718d8aa00f1d341b64f8782e638a4393c0b7006e0784789872707461edc0934f1b87b60daa77fc7d91c5d3b8e1ed81df0a5e00343bf836c975702dc78d4957806e3bfa3f6c409032e3d823c4c25700f11ce639c878884f73e1c03241ef814636fa0a6c02d1a662ac455a8bab0fda311413d81ef027604fc0a68ced1c5602f43558191032a24ac4ab8dbe83df1fb462281ef080a2eac0168ee31a653e267148ee1884e3e224abd009175509ee5d5802d1a6632a40a487ed188a07bc2028ee283df2eac3f68c45005a34cc5588ab503de04ec09f814d029233b47158ca9017a1aac0c881951256401a0f7cbab12ae07bc5d5802d04f634ca0f7cbab03de255e1ee8e1283df1fb4622840b1c66102471683eb1c460d7c5d581ef12ae38ac2398ee092af384c3f68c45081238b41de900b1c462ac455a900d19da05747e68191032a38a4227838b087a255c7d1839ea01b1fb4622840b1c66102471683eb06be2eac0f784791dc300c412285911dc1402e5d5802d1a66402c771ce1307ba09ee80381ef03be2eac0f780310fda31140258f01048a01c4771827aa0171fb462284091c5a32a47118bab03de00c40168d331c260f74714838b021a10b4277843d0cdf0dac337846c9f4708647d14feb88ee3c6c27487b71fd5402601680a91a65401e0548dbea00b11e47fcc3fb0e213fb61bf87db070107be0f78d8a8f5f04fc23c8177098a) (ReplayFast.packedGroup 6 0x19c0348f1918da2e6411285e5173d40e6446806f010a2ca281bc0671e32097c4394f45852a0a6c7a25035851e0a5c7a2c88d1e8a230a639c06918e6019c5ef80a11d3d40ce3b590318ff21aba0a6c035029940be3ff87710681240e33b86b091fb240c47e502d895205b2815c677097e1ac2814c63b05f219b2813c2f90c760aea812c0a100153c761e583b900ce0bd40fb82630576191432085b081c7191c0718f1c982b019c0348c1516e202846aa50238c820af2810c14516b11e3e3b2878ea03f0d841b18c7a90470bfc37a8822a03b06040ab8f5500ee006c1d88094a0370cc4032810304f6047410282e4a033040c7d1501785be0a0a80ac06502060814809c30105c940460c08fae9fe3015c01542b985ee0ae225bc0af1a9512261e984b6856702f47f884890d560acc21880e6a01f01441c0500d821613840ec500b8096089c10a87cd01251cfe1f3873e9dc30bd415c47d980ae1f6229ec0bb022e03a229bc53d0a6e187a3a2c3b50e89049e1ee803306d5000e77087a10f4a1edc3b2812700060daa804c32505054006082844a82230ba4088444181ea11027fac2eb0c953fb61948ee69f4f0d847d34feb80ae10141bf4ee785fa0d5263dc0fd08991eae3d587e098b30fe47734c2988ca189c3254c1f98b2307c61385291851316662c852d0a5e31ea62ccc5b0a5631627f4c5ed0bd237327e7c9890ae22632747c3dd07ae2b32739ce8f1ce60e2474e4a0f83be2dfa4e7ca0f139e029c4f94a0f813e02b45074a059f8628127e5c42d19893f161cd839718a92a3e5da80a1189d28165478a050142278a7e1cfc3013e02b45064fc393e2029c4e6447f8a6a11fa7dac557070931b66368ba11666029c5e94c6d98da37bc0508c3a98db02b404f8c6c9f6709446b94f999b92092c6c94f9781fe00aa7c9c0a7173d3e260568c389f0f3e1c5e883d117853e1e1ee83d71cd1023602283f901193d1e0538dc499c700dc71549c3849e09345bf47298c521ca24dec7e30fa126de32b86550b9126ce1c88393071a398a2bec57d0cd924b667185ed1a01193e496864f1366117422c89bc936726dc23189c28c9f1194327845f13653cf62c683f10e213bfe1ca8dac896f11cc1f7878c896312c41da84b68207040c07c8064825b19fc0964ee580ca08147724ef580761e22196c137065a04ca777c7930ee93bb60ac86aa9dd710f4773c04506ed3b8e23b8f929c6710ac1d547a98e821ea2718c71700e138be1b587a7093d0d2e08d803d068a0d2c4b280bb125538b61f487788c2b18540994e2b87a20daa2d1c5a306e138a603280f91255388e01d8ff51efd1e261f487889c27102c7bf4d8b80963f1a2dcc6250cbd16ce2d983b70b7134ce2438134841300ac6b2820905c933b630b860d041e3bb2654c31f0d5d15a62b481f884ff09fc0c580988f1711cc1e9878a988b0e7402887d8956b0f9c0b284ae95671c1c382863512691a8633d86ef0d412ac633b82a8955f073c1aa498580ae3e624b1c6730d5d0cf618d833c8f67115c220430f8c823d1a088c0cd022104b6096830e8f3f165c2db479d8cf61b0a3ccc47b080e0f323aac3350d8916ae27285aa8cc7010c331432d865a1dca3a2c3c70b691c7e1e384ae89f3169c1b641678082059c03e4073880e01ca1d7c3af1dee1272136c155030a3f320f7c409031a02520f5c69d0a1e12cc1e385b0829b02dc23b879c812f1dcc09c408783be07aa016c0ab0017002c0288361029a00ec002813b00ce00b46998ab1156a021c1c3809707620ed41f3837f070238ac0a58141195233b47e680bd020a00ac09b852104160cb47ca81e483bb14242594087801601441b0814d0076001409d8067005a34cc5588ab5010e384c04b83b1076a0f9c1f48e2b1c62050467680bd1f9a00ac09b81dd060e0cb40f78dbf0bce38bc1ce822d06fe0e04082855505c907be2c7800502760534044871f1b1608ec01c874d03dd07fe01c852d1dce3bbc1b64087829a00ec002813b005a34cc0ff8ca88017021c7118fb50015025e0a6803b000a04ec03b40879c460d7c0a6803b000a04ec033802d1a66012c03b807507620f3c1d983e707d23dfc7158e3104ce052c0a08fe9195233b414e80bd1b7e00ac04b81dd0b1e3f3c04341ef87b63bd2005cc4504da32a40f78d8b029a00ec002813b005a34cc3bc875700ea0f3c1da83e91c2638ac11e8e31007205042c7852f19da0db405e877d026e1c3c183800a83df001409d814d005a34cc04481ee84db053401d8005027600b469981ff829638ac1f3807682eb165c2e640098c8a07fa002c14d00ce2ac455a8009008200140ba804b0ef201d41d883b307d23dfc0f0829d04ba088410981f301760b920bac005029a0024020802d1a662ac40b3815b1c5633b427c8e2d04da384c1ec817501691c867ce84c484db13e4716814d0012059c715802d1a66388c709826d1c621ddc6c580391c52109c1c580b88a3319fc7cd426d829a00240b38e2b1c260f6427c8e2d1c460fd41af815b19da00b469984770b1e1c4413644f9829a00240b38e2b02b633b423b8005008200b46998ab1156a10240d68f611efe066428c80b5040a0e1c71482e51c26109c27c83d9093e1e9411087651b1600e41b54519956a2ac40028009029a06b42048f610332059c71580411c46384c1ec85191c62)))) (q (q (ReplayFast.packedGroup 6 0x16da11dc591047521861b083cc90af12047d34235864a0a22041c083046920de23984c4824f109c1c5812683af3cc42e4418383060d140eb415d82ba3d9226fc14b09bd1e963d28fdf00c91e96026892a8e7713bc21e83f509890dde3c0800706ed1a361d3842d0e761d940934675807a3daa2cfc42d07fd0e6e198828282bf057c71a4165860a19aa0afc15f1772028462980ad1b9a362c72e822b0bb2395a0afce211c6a167c65a803702be33e405b839b070e0f440b2813d1e2638fa0b2c3d10b3e32d40af8cf907360e1c01d81651c9211dc4ab842f028a1dec77b868d093d167e71f8e2102be33e43ab8e4908ee0e6c1c38ac9158e0f64213800b09ea167c24f813b028219d47168d4118a6396c7e08fe88b3f0d741cd83870f421e943b2836b06d200e46cb87771cb614a472b839d1c4e0fb42cf87108d1b13d471f439b873635043468c53014a38d2346c39b1a82012c00580af1b9a3f1c77a88371cb90e6e01d8ac9158e0e6c346807718a60ec40258e231ec2078480a439b9c7e3e44724800b09ea0f4c0af8cf908ee0e6c09d8161196a10ac24f87a50eca255c710439b9c7e38d401d8ac7071e0e6c7138e57016a314c11580a71b99057e0af8c5310c2055c42b486182be314c34688579a820294005415f80762b24563804b0fda407472888571ec23dfc80d838702be11bc1f3800b1c920fbc2398e2106ba11bc1f48e5b00160f3c2c787110eea1d4c7f480891b2d057e42b8f61007640740258ac715923dfc80d83871a821fb4728813b02be056c7248cb509be388242bc03b203a35041d8840b0016397442b80af1b99215e01d807904ae20de2e98e5a902304cc1de80948ec7035c015474386c63dc2359c13d175505966a08f5d02ca19d462946a186be11cc1fa871084db121c13646798cf20db2346c00b035219d471083951c7d19d66a08e2106ba002c1f980a707a2373401d8f9108de3bd404480751c920ed472d8d97047a163c0ef87530efa1dd43878711047611cc23b83071ca233e40c281348cbb071477341a384c6068c394464d817a04c20f1c36100b6078a323c3f51fa9115631586750b4a1a3215bc633056d0ce603580671f3d0c2e25e844081c3191c0708fd883f3080c2df81f885530c7481540118c5e0ada002c00500220c2c48582a907960ee42d886f906710aa618582a912150c2e00283cb077216c4008830a881b0284615430b80d63c4445a80691e8a3d041858ba506721bf437788c312260bbc18a867706821dac3fc80190d5e22342dd828486733d1447b84151b7d0c2e36386e70d9e230c489832906130bec1a942a9800a0f2c1dc85b1052f0c0c77442638c520ad20cfc2f300f7190415d40218df60bfc7744011851a00141e583b900d6019c0348021033e0044151829d118622342d88f1d1e220c5c45188b505ce0ce43b587f90032244c03d8415082623dc46986ef0872242c13186e71771098e0508c470456313432e8c52833f00141e583b90b6a00841e583c1053a22343a1808504de215c69f83090b99008600283cb077201ac03381a900220a8c46185b1037a06d447b902d106d004600283cb077216d2002c0050616230c00881af0372215c408840d08a9004614b828d04c600143b188a30616230c1738011053a1a844468857062e067c18484b91226193436b902f0d6500460338021002208041548b668d4301a414e888d0997021460742a980420044439820105510a5e0028f451e59098e18588c300ce079c131825f206e0a5c439426383ce019c350826310e50c260358069033e32ac19a8f2b11e2067447b8309182a11744084455911a0f2c1e081af037206f40da8857102223dc41b819f10c203e479584cb0242018c48985cd11e2037446985c118e61154471484b96662de40528bd28d430914002823d0616230c35081af0372215c408840d05490c2e034891f111a019c18588b510960a8c130476380d21d8c461891f0616223445a8f1d109708c4439480181b604823b1c06b00ce3c744398763037206d440888370edb036c0b4476380ce2dac1248d3c8e8701a460746a180ce091c5bc440d80d601a47c742a98492345a0e1c46b02a718a47fa4005800a23dc0a8c41500150016002806704c2087413140198b821b5c33b8ca8800b21cc03380690386215c00281cf123e40e441b400590e640d400c800505490066033806918da092478c40058386230c425885710e640d40d48069040a001448986d702a2241c00c828b0b763e6c17382ef05da228c48588110afe18ec2a34019a06a06a4008801905b60cac45a833f0ed61d9c3fc8ab11206049425c84c1106e23c40e6844f06f601920a8c9130dae0f2c1e080690a9216f42e4828b065622d433b9033067d0016461800505ce0bbc451890b0de61cb2002c87311861d8c45a884b10ae40d427081a9100201ac03383390ed61db43b38743000a20440e6883700de04945ac815102a62d845ab82a90856163c1ef85a9081a11d41d740058352230c425903506721dbc3f1810b03a600142d4890f09521a8431a863f1216238c3738c28800b04ec0338069151e00120e1c873206a06a403380690392071c0e188c3102220dc176806f1e320a941028331051616ec7cd89131dba243c2d48bb49f3701ac18d86d706821dac3fc86af0ce219dc7cd88b49e33) (q (ReplayFast.packedGroup 6 0xf440258065073e08942c085e90ba6034c49987ad0762102c03c8dfb1c0e36146f2823d0ea614bc33c8775000e3b1a3d6cd6707a20d747b08f7f0322099c20a824d1afe35ec6bb8cd1087a11e43ec82590f5924ce025803b00ca0e7c2c38585044a113c55283b1081611bc6fd8e071b0a379427f843d0a5e271449989c108ca144c25389b4954b00ec02581e11f463abc49640d38076012c03484091d0e35945538aa5078a034a6b3c3ed07de377a6b1c52f0a52360261fca85187d354e0fb8ee094c307840d08f608fb708dc00183d107061f6c7068d5307da29846b58d6309d610f41128d17007235b46b38473084e0dac3ba87810f260dd426284c302e616f47d78d709d8f1e043234a6194c23a1e20481ad00a63e8a706c383000608dc3ed83d11c1a02bc6f18e0509e608946c180391bf210f474381b3021a328c3ab8dff084e02e2743ceb11d0e19ba758c037085a19ba743cca3084e1d5c6ff4e578076012c72b815b1d5e1de2706c7db081206b402980af15423e8a6cbc97f12ae3ac26b6c03b07ce24b612e80788fb724b43ed8d2a987f10240d6805310ad276e01c8f50925b24b40578e090bb2383a496c40b015e2a841cf8f1290af088410982e489f3099c0cc423790ae2e4a000c007000213e411b4857815e2daa2e3c0f905c9050608b80bb0211000e025838300d20d842028003028200ec7bf8d65016a0e742e38dc9080a3dfc025836100d200ec6b280b5073a171c05787db8be635b22e3c5ed0bca17161338d81049b1d4c3be870f0333163c1238ffe8283276c0a085e5173e31143ed41418706000c0578b6701ff1d4c01c852f049a1df2001c40506c20f4402583831dd230fc7898f611efe0e740b98e8701fe38246fc8d2b0332328c3ab8d971bfe339421384770282000a0ccc4ff02e610141e88069006e10b408687270cde339421d81970bb20e147028e0f0b8a137c42b8dfe81ff10141b08ee91ec207840cc80fe8afb17942e98e0a81ff10147b08f7f1d0e24b46cb875706c23ba4789839d03c200fc02580690a26068416782df020a03fc08b839b070a00ac0fa80e90b8e3c1c2be89310e0217942f48e0c9b2f0d84774803f00d2365a496c4051ec205cc1b08ee91e260e7476387ed1e3217946508df70e4e24b2763c1731d8e3c662f28d289d8f17946508df71c061c9c26f892d0e7e37f2743c5ed1d0d3a762f085f31d8d3a1e0578d3c8333084c0cc4d97817a078c72b4d5f89e6357a61fcb93187e365a195c32b050506660cc8f949caf08843f74d4d873a02d261fcc3f073a00fc1b08ee9016930fe2f380af16ed15562028e568707155432b8659070e012c1c18c3f15b20e2c5744c3f8cb2195c1c3804b07060e2452980af151909361268a5096f32b5c1c68aee951704f461f4a518e92021a4edcb79015e2e823edc7db0ba62e8a3edc0af0baa2dea2aac5550fb627c4034804b007635941b08ad707162b9a3edc3890fb62a2c0578a508fb7012c03483611aca00ec4f180af13b515563ed8555070e35341c58e871e26102c74e8e9f0baa379a743c3870aaa1f6c6a6838b17952ee6204804b177135366ed8bc51d0a3c4c20585d51d0d1f6e1c483950aaa37740578d4c8fb305dc23c84c48f9311e43e486b28e43052c2178f8089d311cc27487208aab1f6c202838700ae0e042aa87d907371f741cd89849b2f02bc5bc47db8fb6101400583971b2e02bc6f047db8fb63c62795cbd107322f2a78cc3871e323c4c78ecbd1071a2f1278cc387072e0e245e38f13809600ec7b0901b1efd1f6e1c3805706fe0e0478987db17a62f442f38b989e270e1c1cb805707020dfc3ed8b77015e2e7a42bc3e710ad3c462408f5e9dd7324c2168da09dd301a4025803f1ac92e9619382a48a4f05c45d2816c80a7014c2934ec99b46137c6d24e5d848a29c272dc3b5078e16da72bc6570cb2015c1c24e51830204d2724c2451b2938fe13b818b01251cde4ab87371dc538d61228a80944328842178427143d2886510842d15f5389e4ab8f3911a538866b78d191b9b14b46dfc1df0cf12ac632b83848a83261413b87dd080a362c025822b044e1504030838106fe18440828eda8a83089c115898504ee09cc3ee840506c2362c02580691aca02d456383850cae15045584d97872e0e246a8495583be25526a0c3e51fa521ce1d8887299f3091468a4ce3848a368265ac2451b4d32ae1f78c7388f21c42629c4730b223fe22a9c4090096154a614c2b1055a04da60ac4091773065c04a46ab82b20604355801b01291c36245870c9757012c33a418d8812063404c4ba5817a04e25b0c64505752d6630286130a852b263e68ec8958f196408282e49563012c034892b00c23e5a557c63d0a8525fe2168ce28cf300e433c42b382aa0aca3edc03b0fb5244e01b8f12921f091c4bf47af87ea1eba2edc4790bb5242e1ea8f3c83d70f940f5478b87de1e2a393c13d0e4d167e1ed859e83470bac0d1490787f23baa127c24f1f6518c61798aae87c700e4318405980b20f8a481c0371fc51976193865c8617114c18541f98ace07e229ec03d0a79098e175826291ef0c7448148f188063ed22bec6390af90ffe1ed83fe91c70c74558427f881609fa469c3e11fcd230e0c28fe482cf0f9c0b348b58df224ba451c0fd1e75223632c8f488cd318dc3344873877e) (ReplayFast.packedGroup 6 0x6042408e5101260c1c1338f7281ef0004124814b04be002c54a8001094603dc3ee81871225128e13f840b07ba400c4858f63023205cc0c08a3f142e2c445198fc9143103de0058a950002097c0a5839507ba400c485810b06ee174c6f280f71c0d0dde2e98ca48297000454a800b04be09240a580ab148e00fc05a839d1e31052e1ca83dd006602ac6438d1f009600fc4bf814b0efe042c7b480710276050c66587690945097e000824900022a540058b2115ba0e541ee803300da01a4025803d200619d408d837706c215543ee8985073a3594102835b1ac61f341b682f506061dfc7b4807102760394446825f124e263c4c9437780022a540058b2115ba046c025867520060f74036839f0b0a08b42c383770816299c7b1852f04be061c4938993089e263e22f898e86ef400c6b383950ba636147038de50ea6035421e8376987f02ac6834add872a012c0558d070ea61df438785d315ba34b2590c41b163f002c00080ab152a346a20dc11b121505060a082fd8892182420d82fc963b050c8028e309227012c110803f20060d842aa8ee912252a5654a800a962308847fe4aff9d6e14b46d74add881613e627c8f00954f0fd46394a9d8baa179c7554a9b855603a254cc52f0a52369a54bcaa11f463822518c2f305c9285e54c8a311f92285a533ca6914ce3ff254ac0ad0001270602b8405070220464c2820f0735191e323901c8fb3102c3e7c1811ec50006000800a8f5300dc799411f8a1611ec3e740038096024a000c0031382000401d83950712400c08f8387203a3d743d48069009619d43ec83611aca02d23ecc3d106ba3a2c7448e9119fe32ec27285c50f4201223d4c3871ce62bfc05a47a780921ea4771411f87120e541c3803b00963ebc032811f037e11bc7578ffd016a2b723c9c4e50f17255c3d380488c8f003c009818102ae20421bac24d1afd0c8665587748447163c655404988ee10bc0a2849e8003000c4e080010092400c7c885ed04460c841f784e508e6174c6fd84270f150c862e98e068447174c700404980020f441ae90031f2201247078e051bfe15646ff8df9084e2a845518d971c56328c01c87d91b05012601d8f912006088c54a84e507de0f442fa85e10be63a7475d8b1d084e0c843ba80491a9a3a52190cb1f163a365c7158cc700721f646dc4049887a11cc3c087930d42191c1ba84c3106e164c2ca8049064215347b386ae952b178476242238bc23b02000c2230002372253fc26704991e2e1e8835d0b1e1c441d787750b4a0da2000c27f0076012c7d78187147e3e4453f85e508e60fbc709826708160f441ae858f04b21e2c38887830e1e1dd40cc895700022a546228a971e120edc75789b71f452a5e64e864719312a5654e8a9f19421f646c84a7f952e2a547d18c3e947f400c54d8a991f46179470142238bda015413f840b07a20d74025803b1f22384c7d7901104ce05cc0c38a3f194e2c441f784730bea17cc1118b2112163e8c4db8a7f0b1608fc5534b2188d2071c0e286530caa1c1c5904223809600ec7c890111f5e05cc51f805504fe2c5c68184690e6e242c66281610445337e116839e9623400c02a827f162211a4172890b1b6608b45498ec2994f015413f8b0708d20b944858db1045a2a9475f4c3f8bca37f25d0c26b160b1644553c1df1fdd28fe51f8b051d5e1cdc7848a26954b0f44549c52d047e36fa0c5c18b13c7061c7d149c193822e844f189e5000617942e98b9f1746298e1168ffc94c31bc414349c583023bb24e0c5ed176924ce07082bd0c8212c2489c06906c210144c287dd03161f34104820f121f22341c2490b8096088401f814b06c210142aa87dd04263ba40c58ac88fb70c941a9437786ee1dd23ecc03f0096046c109822102961f343ee47ad817600aa33cc58d07ee1e322accc530ee90e0e6be84271af505de21e817683bb15641c240ff88f60772001c383000619e457a8a910f5a03fc53947ad95222bd42f3822515e119e60018a870bda02bc531466f86c20e7a11bc4791f3a1f620bbc10d1d6104f605b813d1225000e001800a800f05dc39340038706000c11b87db000e17b468d45c588ee242a251c0f71a4d0bf615d853c83e70b6c80b40f789d603da0a5c065023b08941cf40d58a5e19e2069c32706a1001e01d83d1009601a405780070216174c06980d503e61d5c08e81171abe052c17e8d851bf6381c6f28e01007210f4213866e85fb102c7d780550fde29820f9c0d30ba6001c08580af07a207cc05780070bca034c06a840b1c263ebc2e280f91549035603180d483e737ec7038de5194a13fc07bc43d1d61034e2e985e9000e02bc01d83d100960d7403484090fda06b40298f7f04ce034c11280f70eae04740a582e504fa163c6c28de519ce38040ef824707da11dc7f7414b8c3a182c30d8d6514ce2a4c54a84310a8a14bc21388e481ef10247b0817300a61fb4090830505fa03dc6fd8ce70e4e329207bc4091efe099c7b081730fda0f446b680f703e61adc3818689029632342c7890e829713fc1e8897f085a1c9c3bd8ce11dee052c25141f399d21c9c65340d3873e034a07bccdf1bea1cdc64e40d5860200ec02580690f5a0ec41dd846f00f207cc06a80f702411eb6109803b009607847b081030342395c13d40d38076012c2048f7f187e3b92003c0af0076))) (q (q (ReplayFast.packedGroup 6 0x14442b58567131a3c3c4c445118e1a0a8414e82270a82012c33a8e3f20060874355895f07ba00cc1ae8069130e144404a81d3027601c438c876506da0dac2928edf1f962bfa288c187144510664e28181012a07641de8511144a04e4302867f083224d4381498790da017c08c8d65089e24ac4c38ae1161e10f457e470d9b16012c33a9003043a1aac1ee803306ba024c0c089a90e1a284c805470d83020f74019835d1b9a28545418a2f0e1a29e24d4c04b012606048018d8b1352285c8054a25861a04e2511d0030096362c0c0809113523ea450bcb0f147a2c6c3868a24942737345098a8114ee1c3451649a99476288c58c870d16192686115821d1b16290c50b80ab1b161aac10e822b135209dc5218541126e285c52e82a1044e397467182451b5629cc6ce85531256152c6d289a1087a06bc4d2810512f5297e1228a7c942f285c67c82450bb2346252ec0ab1969290e4d4827704ce08ac10e86ab07ba012c6c5800b015638842ec8a5f14ba290c495803d022f045c0324a439ac235bc68a8a9519151c6e38d89da935308744d4800b0156299a4d4c00b0156002c025809302e63c0420483eb130a08ac10e86ab07ba0d746c58227042a24dc7108a4302462a5c01e8103089e068419a89a91b9a343468987f31a2126a66a88d691ac2345423c843d0b22077c7f789a50b8626a254bc5d91ad235843468c8a948b1dd43c08ff694872a5c6e68a4514861fbc6644a9794be29743f78cce952b25543a687a88e1b164458e421b8492086a355c70d04561aaa4aec389072a2b6a386c565072e1c324adc95b0ad62572395c643086218642a1421b848a364a108c21b04220b92068c9570ef63bdc395842f0e6e02dc0248173201a0342106c2451c4d0826104820d05c9299e1228d08946740945194a51814202746ad492f925e00840ed46a58c6a1a92523c30d0ee6166c2d843c7878e12d251fc21d069528ce4af8c4e9463091460e4a19848a36d21bfc39d06fd285e1228d0e931f1a4c30f495f801602ac2f2822b01ee34ea4acc0a11831242e055890a924f0ca42e6490b8142303a13ac2751215244e1588a9a921709e417247bf92be16944ac4769855628c226ec26712a9052e37c872c81ef03dc115814b0a821372382cb79072e0e2456f44dd8e0a135a0a5c21d01ee08ac6c5803304921da426e814b0bca36da26ec249045603dc6c580330ed21372299c533156624d430286c48f2312341e6476980660f74128836d0efa173c3a480871b211c6e3a689548d1b11e4346470d8a82135a382c3970d5715042d145ad94ee29e4564459f872a0e2474844f98bd2002a26ec14b1b55128e1ee88d31e72240a225c52f0a5236da07bc0f70836178c0af441b8456409462643ad9ff6255a1bbc4650cc9094629785291b21060e78d87531dd503de115841b01ee09440c18397073208746d04183843a36b41ca8da681ef106c11584a303060e641cb8529069e0e1c10e84d71b422b9c57480510cea03dc2258119156624ac35c837681ef32f401983dd06ba14342878e991d2e0eb41fe88d3029e10bc07b444b844e0854028834f1fa22acc22583778b9e3a7a0c1c21d00660f741ae84f9023613741bb834f043a13e408d811900660f7424980a11b4e2bbc74d8cc10b3e1dfc7b48071125604ec0a181831a0113e627c85a389ae0e541c48e8c89f30e1c10e84dd00660f741ae80510cea13e41bbc50d0a1e02846d38e9b19823a9475083ad085a0ff4469814f01ef03dc1bb44f9870e014433a8227042a0d3c01983dd1566076c7e8813b089601c438c876509f2369c74d859f198113e61ca85d31d7113762978eff1531112e19a84030d6e0dfc082844b0c3a2b1a26bc4d707320e3474044d79d360e2c74144a38456106c251839707323192251cc6b072a31c2249c6530caa1c1a20dd02504920874005803307ba16741158c1f06da1df43a485e5010e309a1d6c3ff0f223a5c2cf8cbe86ef1df43ba877f09ba1c447b485ad092601c21bac70d02710c861908c650716317a190c3950712318213fc3b109ad097e3b986830e09066608d8f14829714bc3a98a510ef9042e02b837e81ef0eb438d8ef70e321d941ed85a2800300040368a9501ee042c6c187bf01ee2a5400083dd1bde052c6518df9072a25fc3bf8f69015634ac3be870f0216360c0198e2700e237fc0a18ce50096060435580930816099c4aa8e0e829703dc54a810b1b06000403687bf163e03dc54a810b1b0637e46f7839515422a8c00083dd0296102c13f805515920b3c6e68a9682972c7c07b8a951bde383c025867502960e742ec8e08829703dc54a8b1f1bde00048018e05007a046c02586751c1e0fc40858d8315422a8c1ee835d073e086411687cd01260acc1338ce508f22c12085cb1f152a03dc6fc8def072a00041ee90031216106c702810b0232328c2758eb1122610f46f140f7952a03dc6f3814b1af606641cb83891bee377462285d31bf5066602585d30ea637ec3be840b0e1e13e20a5c0f7152a379c2f282251bed03de54a80010016097c07b824915ba0e541ee80330096400c0a5840b1ec63c040c0826706ea0c844bf877d0efe1c3c7b4807102860664668432186ba323464087530b1e0c820a5cadd00960e541ee803306ee25fc713877d0efe1c3c7b480710276050c2e98e0119ce) (ReplayFast.packedGroup 6 0x8ac0b480078096001c08185411f6219d2081c1e70096001c71f90031dea14441ae8d8b044e08542a0822b0b460dbc0818b4d17aa28044ff8beb17de2d8c05b83d1201611a43e689db08f20a843ba81df03a61edc65581ff027608cc0944103800e079c1b7822b0a82400c77a851106da040a1b7c22b042a089c0258e3f03020254049829d06d63b7c43982b1017e18f4172860f0a850db62d183d11f0e0dbc5a14103845615042888ef50096001c71f90031b16168c511877b1dee040c1fd834f0a66138428785d917c62d2c0248b5e86d70efc1de83b1009638fc0c08139144a2d6433f85b08207168c1ae8bc517a22f3c5ab8591154e1dd44ed40ff93b22754172400781fe15040038ef5044e08ac1cf8102832f0d941d983c50b6e2abc2da4103807a012c04a85110206261c4c585d907d505de6c5821d172105a677a8511043a162c5c240ff8a22001c7bf827701fe014c77a89e913ce24aa07fca2d00163bd42888d8b176e362c2888ef5000e3dfc115854101fe0a8413b859f0a6613842ec8a1716962f1c5f4817717b903fe1fd89c517dd02461f2869d02d203fa003c007047a0244115821d042a089c0258069077600f46b2868d04ee2e940494091880a3bd4288822b0b4608741b5819701222e121b5c22b1b16001c11e8ef50a220f443938f8706da2f520cbc5111dea101411585a30812001c11e8d8b06d62f545e8819706db175c439869d17ad0dae2888ef5080a08ac2d18409000e08f46c5887306d61e545f7869d13890dae01c85111dea101411585a30812001c11e8edf10e614941b6877506d61a741fdc5d910c10dae1ae836a86df2f141b78bce86d70fec629836a87d7012c4fd89fd1f51001e00383eb1efe09dc02580951dea1d0401e85410a2208ac1cf821d02061fcc4c381df081e284a4c5cf7f04ee362c50089ff1255261e7bf827713e627c449547f39efe09dc4f089df12551d3601c900712a90fae77a80070e820fac025806904e609dc01e83bb1aca0874113822b053a1a321f5c22b0096024c003803d0a823bd42888d8b073e087408183eb17222f545f783d11b990fae204844f1b1624dc10e839f0a221d341f58b8d17062e2c3f98b868e9b0e7c1e88f8717962f3c3f98bc487d710241f5851106ba077c50981ff032a2fa45bb8bd1178e2f745af84f30b2208de21e823686e31d941b847418a2208ac79586b3872e0e545ee45a39e3a167e1c48397178d001e355800689bb167c5ea44d789ae0e5c2d14007843a001a1fdc5d917d10dae2ec8be2832f2dbc5a18bcf09be2f32003c5111dea001c393804b1b1613747bf809504ce0dac4c581970d650dae0b9872700720fec0cb836b0efa1c3c4d4898686d70dac3a08b47084e2d123a0c9570e810fee39387950e9a0fc41fd8bce8f2b2dec5a68be509be2faa3a6c35d0e9a2d1c5a481df0b223fca3a6c79517c216447ff874d12ad1e561ae81df0b223ffc7f7874f08e61d943a0c7a917b113762888ef5000e1c9c20484dd0d651c9e1e883d917991ace5b38b3b1712137c5c544dd9b16144477a8405081226841d2822b14461df438784dd0a223bd42048405134208ac6c581df074a0fac0258093142a05cc4c686b316922dd43938bda8d6716441ae8479200a1e543ba874114321acc59f4007843a001c516c3d100150dbe2968bcb006e10b421e8a4506dd001e77a85111b16001c5c88b850456162e2ec8b8c81233bd42888b3b16ce10142048b83171613cc0bb8ef5170d001e003848107ca3bd4288804b1b1601a40488f7f012a099c0cb822b0b1521862ee8bf08b17288c3be870f12aa3ffc5ea83a50b162182511c03906d6276c5a5842d17b90e965ef83a516f5286659c87a916e1285e5bd85d916ed0246202822b03be001c025839f142a024400980bf1e95024613b83e501220c345ac8a46942b3bd4288804b012606540c88a12934326845b74a1383fe27ec4fe892a93432d0c5e28bcf179624d62778176874b2d345f589a11791001e77a85110096001c04a8173074a2d9c5a88b3b0e4e2e1a1d2c04b012a05cc7bf82671dea144449a83a3074a0f445ab8b6f16862a2c7d08ffe926b24d47bf49a992aa26a45bd4935845624d24e2c5ef17e924d66c585111dea099c49a49a997be1c9c5a649a189fe05da4c6cb5f16c617645ab40078a223bd4204800707a2262c115898c926b24d42968bb2926b00e449a836c931b144477a800707a2077c0ff8bb293172d9c5a88b3b027a2e1a003cbcb16ae2dbc5a18007179d261e4aa8b62926b1df43878955176d1eb60a18cee8e1b15041cf45118a2215047d8468d87763b7c439863d0a86183c28e87ad05c916b65b0807b0b6502461de809102711446355806d0096362c10e822b1342400c71f86750a2208f41138215130e0a84386893500ca004c4c58419131a16b404a81d303b2086c43984a902dd16b60b980910f9a16b453a8a150d1a28ba4c6c2450a2124d649a8469131738d42ec8e5c926b0914536470d845626842888215044e08f42a0804b1c7e400c10e895f14be24d403280130e1a24ac3e68ac90212112430486190a863b7c50c49878d562684288804b0cea400c10e809302e606044c3900b048a29d450a8a2f0d1a29e24c3c24514d524d652f84690e1b091453d4511845626842a086ab1b1624dc386829d1316)) (q (ReplayFast.packedGroup 6 0x1043ab816105950dae0508a0a82d331140b442cb8c16187415582b1086203aa157c03d1de1065624382ad0562065213bc4071eed09ce03482af05620d847f8414d82b2053211dc59707ca1e6211bc11b086908ce08d89128447001c00041f182ae11ba0cac185027105de0bb80af1495060e2d7854482ef05dc50480a5149505de0038a8482b7019c01d815a82d32574567838f159505761f281f0827b0e5409e415b855e0ac41b08fa4829b120461441498a7235020a0c53908fd04a61de84b4822f0f74393410b85ee24ca049c3710e31014e1ef814c800f087402980071555024623c8739074d022e0a788d31df238ca029c0531b16001c70f405380a6001c5544053800e1504708808b022e3bd43ab814100a61504003804b0292042c094809302e6176411580908253399473583df025105260ad810b1c45045e0458141022e15040038bbb0116050408b808b028215040038d430a82001c0558e5e8283014c2a0804b1c7e24ac1138f7d0281014e20480530aa60b2c4954117822e001c5de85d904562f0a094c3f71cce39ac2c68148822f022c003811707460f5c1f08d451b3239940ef8245025233ec1eb80070096042c7318f010812399c21e84ef0f5e0e4c1158f868253012c60a815d1e22399c0b983070476398c3a887b10e75045e045803d0a82012c6c5810b0126045c2b2854b13660e7c49b8e2913320cd42e089b0822f022c025810b1e0210241fb81290b22001c08b8007029208ac119414986be351467d8e6309de08da094c04b0116042c0a48092822f0dbc733410b807a15040258277045624ac1cf81168117022c085804b1c7e05dc495410b82161764005410b8456001c0858bc3000e08ac73483d71b36022c8018169197239dc7308cfd0fba0914086c1731f91042e1158d9106be0dcc086804b011638fc801822b000e042c5e18f87197239ec73b839f0f4a004c2c88245163a33f40c0812882d3012c71f90031b160604049827308d224ac05f82a10831043611580070ba639a2048ce611a9239ec7388e771cea0d7c1fb8591087a0f7c274408b8456022c2a0803b00960e7c0b4901b0445022e0038ba7000e022c6cc80070219022e122800701162e0468580ab1b31022e0458007045602420a4c195032224aa048c5d906d5022e003810b030608ac0258d8b00d239ac5de8d45196e05240458361080a1f744c2817304ce09cc4aa87510e1e1cf43d8871d11a601c473283a107460f3c5458cfb182a120473383cd0b3215741c2843b1cc613bc262408b800e2ef46a28cb70456060c735810b1cbe0244003804b1e021024733809302e639a40a489b3071a0e8c731843d0e76022c7fb438d800e39a403887170f020e947fb4091800e39a472f8cb7177a012c13389550e9e1c3c3a387850e3a234c73285d71cde0e347fb83a51cce305404843a5887a398a1c6c573010d060e003822b0ba6060a1b7c0ab1a8d0dae5e18233815635220c1c5cf1cd104360558d0a8217040c5a080351701040e018802f1921001e10e8d8b0d56040c6ca803904561aac08180071b16396422583fa8207043408181830456042c2e78da6821b174c0c1410b821600f42e9810d0466173c57842338ea61dd41ed810b0eae0d7411385530466314c2e78ea48467173c750410d809601a46b283bb0219060e003822b030636a42ec8db4830708ac08585411b1624dc113800706b6040c3ab803d06ba012c034823303062bd47518ea90aa60f644ed85591d4d060e115818284672c545718d650a5a152c4844183800e176472941039b161444081800717e62f542f2822b17dd042e10e8d8b021608cc0c18d94846708742a0822b0466369c1c68d9c84670e241cb8d9e830708740858c8f000e042c1b5900304663e44323818306dd05de10a82270076012c71f82d705c6402c0bb8ac8830700dc1ed835d0ba6060c6d185591b490dbe6d48c951b66335c1b78db086d7042c003823306d608746d48d0f19260f6c1d28cd5027a36821d2c7ed0e7e3b221b5c5d30216001c1b5821d19290dae119810b043a0fc41e880070096345c2c883a51b6630541b543a586ba137c3e48db10e7e335a1b5cdaf1a2e04f466b42338016174c003810b0a2208745c7410b800e362c01c810b0466400c7c886470d560dac1d2852f07f71d4c3be874907d7091c04343a59d5a331c7608ec51a0a0dbe1e8879286d70dac005822b0466042c1e8836f04e600ec0258e3f000e089c14e807907623abc56485d9162d0dbe08582330c8e3e440258e3f007600e400380691c463c04049813b03820eec0c38d65044e0854805836f160e0344520436f9452289c172436d86da3aa41c68e8486db0e241cb8e9286d7174c005427b8812014a119c10b0076012c115816904461c3413d42238076012c04a817787620a7403c416980962614049839f04f5042e081810b0a22362c5ea81690a8213720b4cd8b0a22400c5f5800717e60f6c1ae804b0ea61dd453f80930302088c5b1410b8a22362c0818bd502160e545ef410b9b161444081800717e6042c2f28bee821b29fc7bf410b9b1614440038bf307b62dec5a6804b17be043427f813d1d622d8c21d8c15074a10141ce810a8207001c288822b02062f4c2e78bd08207144411580070ba617645f640078a22001c0818ef502ed04a61b580948207) (ReplayFast.packedGroup 6 0x2061ae802d1a363e446e180b90aa60fa43bb8cd91e1235cc64b803912ae1cdc05b877501021aaa05cc02d1a363e446e1800b001a02e464b836909ea37021b4c9570ef63bdc0168d1b0092336423c88c31fd102e6006802d1a363e446e1800b07e60f641ae826d19b211dc05c87750ef61c4477b8dc1084e13d4086c5a1093902e60168d1b1f22370c1368cd908ee003400583f30b1e37041ec835d084e13d41b485a5075d00b66e08dbb0172370c0168b930e7e1d5c66c8c97027a002a05cc00b1b7602ac5c9803b014a30ac05c8387071202d605a8dbc81731c9c0558b9300760294615800107d201dc09d83eb1ae600e402584fd07a602e4717825708ee305466c4071821a3362017cdc11b760e241eb802f0f521dfc7b48071044a09146b9472f829e0f5c0178389085e38ba393c4271b811c860eb879c86d30da43d48427192e1d5c6e140fb8816012c02a806507f603ec809471f800e1c760508c408e2f002c2f287168e332dac0528b288e2f386c4af8bb28afb07dc2be470f8c4a15c43304289840a0a22386c06908163bca348c3b70e3d186671680008a7312a435345358a6a3f6c34c85390b6514d62da85b70a7214d44c743a9920e0ea43a9451d8a3a0792309c6190c261232347c6050d1d148e01481e50c32184c29187908b1b186430384308a57163433045298a52345c2968d4a8a5314a42958d0a8d1f184c2a2448b8afe3cd2227c48b06fb16ec7684107911a00ac1be8107089d14862e0848b8d5e17ec3e987fc8417082c29081e481073c3418680bd0916020a0c7c189031e215a346cf6304b63b7a342cbab19be3ff2335c38b120d014e02280528b8b163c3c745b983be03561ed80d48b231f143e8458d937a17ea2bec2f500f5144634785ff0d2113ee2b885b886870c9c0e481a4867f07dc81342bf86860afc19f449f86763ca4394421b801a086c1238b7e88f317b42e98dca849f00344e1824f1725107e6e08007188d0ffe1ec87a681270f7404943e187ca144209ec3d10279022e1f0808a80930f6402443f58bda2a721e7c3d90f150c1e2f68e9c84a717b42be40d38382034a05ac273016908ce01e8232820700cc081411f831e047a0b3c39512fd049e1ec89028203040420f40d182ee2952044c36f15e5020e035868480830fd4093400d8016003470e403782f611e427580ec801b00dc12b81670446313c1e8835d1c7602246c9803909f62ed401d80d11a7a01047c88253196239143be877f09ea1c3c3c58cf5030a055c6998f5500ea0c1c059823d03be020c00640d1844602946274089893e059c1118c4f07a2029405383ff1a7a37246588f910112055c0688e450f1633d2129c16700823e4465889571c8900de0b38223189e0fcc1e8835d014a34f40208cb1006e029c5478dc900763e44722842f09ca11cc4ab8e2f0eea04ec3c08711011201d46c9823d03be164472c8253188a38944838e3a8083088c62783cf0082372227dc06d093f088c54743cf84460f3a020c07f14662ed40b080891b26010403a81df047a059c1e8822b04a707fc7294167872a38ea068c16707a20224331813b07ce391427e84fb1a7a057c0b08157069e32c40688cf482cf094c01b8cb10112059c0b08e4509fa34f21ffc0a5014e34f43468dc887e312f412b43cf814e313a1d3c01312ca07dc07242578016095c5d883a71b8a001c0508c4a874f002c12b80ad1761095e12b8c4b000e37141d385e10015095e0058f47079e0e9c00582570ba639321e7c00b074e0fc401d80a500f201d469c8e19079e0f9c1f4813b02ae05841ae8e411c9a33c465685c5085e163423b83ad0f42104424f43eb8eee088a1d3c3a71c9e002c3bb8e4d07aa163c1f58dc504a6001c0448e1918960d741f980a51a72055c0b08cf1195a0ffc3cd866a87ff002c1ca8e3687d7002c55f8abd014e02bc6258b111a710e9e727800b1b1e0e9c7268e190072088c62580a51a720fac7c883ff1c810e9e0058ef51b8a0e9c0538c4a8d57077c38543a79c32002c1e88ef51b8a0fa401d8abf157a012c7d7840b00f20fec11e81df074e392c4f180af1a71052629a81488d1b0584044468b82c21cba335c3ad1c81183e1ec8a9287ff109c71b43eb87fe1df43a4852f07d5167e345815e8027004c79f459988ee138c0bd80ec8b1704ec0ea424f849e3e622b7c3fb05050766192833103b115766e98df5085e3272049c033012601c22acc991131215bc4c9455387d207c22a5c03d056515061ec87208a670f641c584e30f15049e21e84e3024e3bbc41b45118d3a3ee227fc20b0a42157a277c23f17410ff6003841a81db0ff421e80ed18b10bf617e844e89d30bfc31b86ff0cd5137636f81a2898b36ec1258d8688ff051c51b444b9b762e9c04f8c40885710b42158e1681f703e407d80948833002c0538b92881f2ebc59f814516a90fee780833101290f7e1f2869d0f3d0e9e1cb81fe874b18e433543a382ee2b321c6c32906461a1a1b7c36f01420e3450443a180960b541698ee905060e4e1dd8f00871b001c1b780ad15090dbe1b789e686e3046c01e843112250dbe1b780a715863bd4542436f82ee0b2c554836f07d20dc40ad846f0276055c50d8a35006e0f440bb82d505a60b2416b8a0915722ab4801842f08ee0e2455e84e51c5d0dc67c8817686df2aa41118a108597))))) (q (q (q (ReplayFast.packedGroup 6 0x24ec36684971d65042e4b8893f097e25e206fc93d010a254206dc01505560f0416e8f4f0136023c71180b90131030615c804300ed026e06d816a80fb01f404d80a3014e356a04dcc6b015e305a04cc00b005a02bc085401585ee0da400a407d9a5230e40528dec8037197c3fb88f6802b020c1e0832702620bdc32680c11a66003c1e5822902420c9c0e88210801f0f04193808305ee04ec00d81d1001e1934090400f803602e40e883570dfa04ec04783cb01c20bdc06b809900ce026c1e283b701be01f4007801503b9037e070801b017207441ab86fd0276026c1db82f70796023c04c81f708f1026e17b80e101720f2c047801b03a20d5c37e80990136037c004800d02530fa42d8409b85ee038405c83cb011e006c0e883570dfa026404d80df827612bc0218074813702e40fb859d04b9026609d8f9f069602642e680df1ef200241f285b681330ec4094401b82760f04193808f079602e404180e100360d5c04d864d01323e7c25886911f7e1a742e680df801a00b42ea8cf71a7e04fc5db409987820c9c09d809b01be02e400d808f01c21d5c3bc8075076202642be8145021606ac0db897d0936260a085c02d0016029c607409b8672006e1e08327011e02e40418349023604ec08582b90036010c03b83b1076a026409a809b028b00b462480a70015026e005809b016b029c016409b97f60514603401b8276042c0708511026204d4699801b077a026c216842b029e02d4016442b805a2ca42158b41168a2d3c21384f7097910ae0af8257175a139c21584bc885b11fc5a38be117b22e6c5f38bbf165e10b427684bd84d2266a23fcc49013e00b21e0c2f701720d443b486030979023e1e580b90106038417b832507820d443b481d1038a072c32c8603057a19342a582810506023c2ac821108fe38b40008aaa8ab31a442e4454b85ee02e41928351038a14ce140892505050776038802b007e0ae20cec1c5064e068206bc2f701ae067202dc05b08060772076c51514a203b2294c00707fa2cc228acc1714a22dda288c13b0216103a271cb35014a2dea257c07501be0ae223fc9e908fe2aea24ec3b3078612ba207c40f1906053c3d644798ef20ae205cc06301711106003840d80160f1e485871886970edc1e340b98172020c070840d0c82191410e82b901b60d2c788875708820a8c2d9800d0f7e104c005444189620744115849c875f1304220434b881a087415c80db0c060aac1a584e3043a0ae406d80df081a18ec320860301060aac1d7834712550ebe77382a3065201d41d7847889c7103430182ab03a224ac1a3851488f311e40af44bd82360af224ecbb319e604fc69d447988f21b84365897288f325d43728970881b0bdc7eb43cb8caa0ca43b443c1864a195c1078768875f0c9c1a2864d1f3d0da60e588008173087405c433985ee048215dc0db1da9084626c836904ad067615e8609018502e610880e1033e02e41dc82b901b60f2425a82f716c200141e583c100d20aec30290270aca0a8415185ad0b96307c1d7819d03a20d3c36088fd02bd067603580690672067440d43af864e0d14031840c842302e417b83cb07820aec303856505560a8476d89271d9d02e617b82bb0c0602e43b48327068a0ebc11e821088771b240af421185ee0aec30382b901b6409c5b08565042216b4031840d087615b42bb89ca887726bc2b589ac881b14a42b3857312b606ac4bd43af85ee0aec303902716c20ae42b282a300c63f3c10885590ace15d44ca421180ba157c1b0820b00e102e617b82ab0576180c16c892a81070bdc191808301720aea076c0a517a1020e17b8323061a0aac04183510c1a0842041c1c5039603b419180831f9a3c32041c3bd07860ed4041437b86460c321b4c36906f625ac260897286f712fc25e896c86d324ec49c84bb128103b617b8323057a02e6302830c816b027c5fd4091812237642e98dd0812317b42ea8e6c81030dec226407181be1d8a018c6770ff209ac654402d801602045c9802d1a3600bc801840c805f002c01782251b8e00b468d8a87150a02d46158b110bb2372a017c0811726002c2068dbb005e0e1c0408b9300160f5c6b9803100e236f41ce8dc70a5a276c3be8749048a021a038c3731b7600040178081005a346c5438a85073e08b410c85850f9a1a32017c0b9005a346c33a8c9701022e4c005825707de00bc6de80b518561f747f58173030210ec66c8415012100be0408b93001610340408b9304ae002c05c802d1a3619d464b83d71ae601c401784eb1b8101c60408b93005a346c2058f630f9e0914038402f84ae002c05c802d1a3619d464b8dbb000200bc0af85dd1b9500be2ce8081172603b46e18389005a346c5438a850d8e143c34e89ab0a221fd43b882bf133e0bec1a48ffd1b9617646e38219005e1f34234858a81db11cc272872e8173012c6158081204a2e4a05ac08101422e4a040cdbb005a346c7c88dc30076020461590030c8e095c66c8dc109c602e464b83cf0a660e1c05a40b982c21862040c02d1a363e446e1800b0102095c272847301720da40068dc10bca11e46e38c451b7a03b4086859902e6325c66c811b0a950e9e0098fab074d043623984e507b210bc4ab87750ef61a8477b810c86d300b468d8f911b86154c1f48cd91e120f3c64b40818016020405cc3951b81) (q (ReplayFast.packedGroup 6 0x6c40428c1282430ad40908ecc822311640798110874f06d415f43a38b5e3eb21ccc4ab12610a46148831706810dc601e83a686d7072c7b7436985f60a8c1a8434b85e60d4219cc2ef06823ca438742b98b7e07e42c885fa806300c40a182b8822b11ac08a846b0cc90cc62e4820f0b990b5e27f855f06ca00aa164c5970b91067607c819c857b05243864165840a05920a0c14107c1050e005814303d6001c0508c0683d702b40164141828207aa15dcceb01ee003215cccc3028e321200dc6270976006a158c0f9066a3b6a0a4c47d07920ef40a442af8766005c03c42598c7e10c2126c6930d321d0a043c52d010d08a6267900082cf002c1198d87072a0abc6c684f5049a34240b3816102ae0ac464741678016001c60e83f31dea00341268d090466361c1ca835d055e363427a83d308de0ed42c78229191e059c1e7877519a61c4423982570bd2174c0c2815f0faa3652114c0b90016001c60e83f31dea003401d824d1a1208cc6c3835d055e36345368a6b023628fc0ed83a704b21e0c11485e91b22057c1ce850d1b1219ac12b42598b1e0f4c12c848908ee095c1368cd2849b093400542b1879e334a157c00b000e30747c880a51a110a2e2438132849b001c0528c1c8467002c1198bad045608a471c42438d4e167c4df423380160284056841e845317cc2f2802d04273bd400642119e863032083c0670076041a0fac3fb03410776292874c832b406c04a402f832a02b401741a5800200520cac3d709ea0e542138195015a332c5dc8014832b00cc0a384771c5d06363138457075e1e5c32541798e623cda0b4c3311ea5059619885c6829b18e40b2412385460d5a090c7b90ebd0436086804d1f450436032821908d103fe1b78acc812712942184049950a0874542822b01fe0b4c02485bb05aa2a14003828b1552186c30585430c22024c1b78a0d13e229c4577826f1d1e14b4122899d0ada1c6a049caa9150a001c2ce810d01ee05dc0498a0c821b03fc09189f081ff2aa40248a85000e087477a815b011208ac38285d3141a29c4137824c8127022407b81dc80e709146e64049955201241b78089150a3bd44f8821d14e209140ef8e8f15ce01cc577839903fd01ce00380538aca106a024c093158a048454280070c16187416b819501ee01240fa89cd0b1e0fcc0298123188a113403989d10262058c1b8407385920b4c16b82d5032a03fc1ed835d075a27dc23d850b00e617a45014053872e05a44fd4049950a03dc003821d0076056c1658f5b009228341088a71147228740298aea809301240b487048093286c16a82d305920b5c55c89570ef63bdc20a80491469024e542817901262bdc5698b1306de03dc4ff803b02b60b2c7ad8ae514562c241c4810c81272a1400381a5031a084c747822901ee0dbc5768a0d14e20914049852d0835024e0a68a1d026208cc09d8423012505362ed84a3147205345754229950a001c1b58acc831b2aa40058a851dea022430b860b00763d6c35482cb0c3606942a2815b031a1794560418d8c16187421b82d708a205a4510822904ae2ab421e818d021a287a114c9b50b4a26e2109ca85034a001c4ef89f113d627344fc836f024631140b489f5075227b20faca85159a03dc4f8417982f205dc0fa821193e2056c56b41f5842203420d2c21d150905e6068817715da0e8c0bb821103ea05e430e82d706e61144542800705a6069430d860b13e22b9c10e8ef5087a151453880890a5e2602108c177013a07d654280071419077604e80d0831b2bec21e8b02829f072404a414586de2bba09fc36f15ad04d605689e682630aac15882ae824717944fd40e19f8603840568223159904860bb800a80a70d7c1fc805282170dbc00540e1844627aa03dc5cb0d81017603d805c81bf029459340d78d0e1d0a060c3b30b6e151203dc07b149202b452b40b9807601d2047cd291bda02ac5cf407b815202ac54840718b462f0a02fc17b07fd01764ee89e5015e27ca021cb73179a02945974031968a40845ec4015815602b40508c0c80070bdc05c800305b20d4408d82130571003e0538c6e800b048c4714003800615948148003002a010c06080d7001e02e42b282f7045e017c02e806303fa07d401880050aea20fc41e802a800b20e4002802a806320b4417802a800702e401883c1064e0b7404782ab00e23d3c17b807b0006089403e40db8b8232a2038c0b9006201c4797408383a21bf41ab407182360d5a018c031008602e40fb825a8063005402180c1001e023c1e580b9010600c406d401b88c21b4400d40318a4a00b403880df129625344a2894312921b2401887f108a9037e2d9802d04860032038c02d0a4a01c412185b3001901c681382f70c760af440f882103ea017403840db802a010c060800f011e02e401682f701b6253c147894681b707f45b040c183961db2021c2bb00860f9c3ab80c08087036c17b807b00860c3c2be807481b7003c1e08327011e0f2c05c80e101b60d5c0e881cb02161cb409080df12ea11844b840df8e5a04d42308497127a25dc06f86cd097e31e40c68ebc82170d5c0e581d101c2042c090c96112ce25a4366815e82170d5c0e581d102421cb4098897512f2254c4b8810b0da2021475a818d18e904c63968131026b25cc21d896e8263125c75986dd0d9a25da090c941127e) (ReplayFast.packedGroup 6 0xca410d82fb06b1086e099812511b2032c062815f078a0ecc1b082a3050e16dc2d4822b06d90736065801106ad071e36d8920826704cc0a680cb05fe194c00880c9018a0e341aa82d306521d0c31b8179887212c2099c0cb05fe00440af80c905820a5a065c42b02be032c216842b0266053e21c88ba826710ac0a688bd018a0d9c33488c4819f07f42a140118856057c099801101971b844604011819210ac09988cd0022131445f80cb029a22f40e688090c5a06a4396889b05d205e408840cb826610ac008814d117a032446684c5117e0f0c1d98017003a0eec013882b096a126c065872d1e06071c44d80eb0aca025403b80cf17fe2d1c04f841b193d032e41588bd002e009c40480e7019611646614133802203241e183b3029e05340e784b5039e009c00b81d101ce0ecc03b83c3039204cc329801d081e210c1948823098a0a3408480491255053e06483c306c60eec1b0814f05b60ca4193890510c6136c22883f111e9053e0a7801105fe0d4a0a7c14f05460aba0a7c2a30436053a14bc6e11209086e008872d0a2d053e1e283b30b6e004417f80c90786009c813821b0d06053c0e581c102720e941e183b3002e009c14b414f81920f141d985b70022409c10d8683078612cc1c9814e852f03a4256816e8437086c43e414f8786009c09b821b081e2082092c6db02bd00460af86db0021043e09280851646050c5fb4011819210ac4648921065200441798353085623240af810f039e11ea087c42b11920324490815f107e0a5c23d81c9029e09a442e8ed9116e04946038b55010a0aec14f847e8023057c21588c91152004423d40c982be0be42534011835207240e881cf10ba205441f80f105d20324008810f0ec113a6073840e81af0f141e182dd0646035a253c6cf0d96247217cc0c502be129c276814d09ee14c427482f9122114c6365815e89ef1b2c47544ed8d961b5448044a78856057c36588ca885710ac33484ed018a057c48884f7029a23ac17cc3670a61053600b8363004e053431c83a5094e0be423e45318872236a258c8dd122a0d9c47644a786c6129c258442b8856057a265c51b099513de37184f689f313e47c642698786009c09b82690265149631f83630861148622b8809203e22fa28fc5eb009110b6216815e8a371bac36b89048a2f00a400b86690401107e375841e89f313e448286d311fd13e637486d9124113de375890089db1b8c0af44cb8daa2332262c36306c21312258c6390861128e0d784ca88fb039421a43ad8c7e0d8c21a439382be005c01380e501d607440a6847a818b057c27c80c500190b161e283bb064a249a160c32906a90ade2d28874852f0ecc00b8076850f1b6c43c4269899a3c820a7c01d0776053a11cc8e90d9e23b207fc45711dd03161c98297050e0e4c13484ed096216740af83c507660d941b080ff04723b4c2da85890afa1b9c1b1890d122e22a4375851705ce18cc47f85310f821c5415b80c5058223a431f84a5086d0b060668063102908e60af84a3087503fe251815f08760e4c276859d06c6195433d80ff04710a1e1c984a309da11f40af83c507660d8c14384f710d610ec32a867b0b6a14ec11c8a6f047e2a22143c4a30726057c143829708750a1e25183930afa226c2d788c50c6609a4258859d02be0d941b08ed30666231c143879d0a2e16ec29887bb0f86153416082c5075a0a5c46443ad89720d8c37288c1099222fc3eb88bd012718fc0494393894613b40af851b08590a4e32983c507660d9401183bb0cfe1a5c3524269894613b423e815f052613fc28d83ad072609a228dc3c50766160c2d8426984d209bc1358c2c8527128c23e8dbb05260a54441429382be1b9c14982971125144614d8882894713b423e83c507860ecc1b182fb09460d4c16e82d306520c8c34382390b6113fe1e283b30776172c2bd85b089470bec276847d09460d4a27bc3c50766160c2da44a3844a0b4c16e815f08fa0ca41ab83bb09460d941b083c50766008c34b82db002e0d8c12d80771e1200842268df3039610cc3278e1489470f141d985b50a76160c23c83b3002e128a276c4b11c350e4e00e839289cf0d941b08f35118d133e1b283611e6a2422262c4c9089112f648b857112110b661e2836507760d8416c44b182be11f42f885ef1ba112be32a867b0e85128e03c84c5174d0eb61d68882892f18dc2a1447f91261b6c44a429f878a0ecc2db829f085911f623e80170f122e9a23ec71f00150e361e283c305fe0e341aa447b88f623fc36d890088f71b84372891c88f321f43678878887710ec36b86e71241115636788968877233436788c8885b10ac46586db119110ae37386e31239107e37388fe87530bec1d443f9840e158a1f9c0170f120d5a1f3c4a701ba10ca1f0c6270cbd0f6e47088e907970d8c1b0846b08b6202c63d88de822718f429f40f381e60bc422f81130c950dfe028837e80872f345b98043015e001c5cd43c980d612040ae43c18bde057a1dec3310a361722134cdd904d2317216cc2d90abe075a1dbc55f0ac2147c35e84070b990ed68148f0b01d109564d1851b134903f62a182550a7d020607e808082cb0c040b243b18cf618d437686a2863f0c7c14a8520875f0bac3874249849235721d6c8950dbe224a087c713021d0dde313837687530c941508358856b))) (q (q (ReplayFast.packedGroup 6 0x3b4448c80d70b7a248c1998289012a1954135891d0ad60be446d8585073d0be6542801706c20e1c80c8de081af03241b283611da2246403d80d704d624742b582f91c16161446d84131be10be606b80c9040a01ec1e18017003a0eec0138299053621ec465832b03f60bec11a822f012a161406988db00ca04dc209819d15f22bdc7db40d78192081403d80d705364024465412583ee22aa06bc0c906ca0d8476889191222159c1e283b30b6201ec6ec8e0f1c1614bc1128d84819301ec1e283bb08b617341fc80c90d8e035c1358125112a24644888923052a17042b382b91c16104c2c388da824b0f141d980d704d616c41dd845b0b9a0fe403d812508d60be448d88970686245217cc07b07760f1422d85cd07f2035c13583b30b62049423582f90b82383c2d28df10826094c2c388d485f3224444785bd07e104961e283b30b6203241dd85cd003a3c0403d86ff024a129c4458891111e16f420a82f8824b0eec1e285cd120a128c44b40d788b603241dd83c50b9a0fe400e8f0100f60ecc381870101ae16c409283131236225c48a8295068716fc1f843138d8e0eec00e8f010626224444783430b7a169463f8e0f014635c2189c6730626242414a85c107e31694707431387e21fec3e285c3052a07e461e890d010a15ac42c831f03920b7e0528d2c824b032436383bb078a173444a89191222248c14a85bd0ace0ae461e80a5010a049469640d787760f1422d85cd07f20074780807b0e02035c44a891905be247206bc45b0e021b1c1dd83c50b9a0fe403d846705a60c4c06b864509921302265c0851879132614a802c8983225c449889110fe16f44b1856b0fee1ca2233c2fb08ce225c1a8834386c60d8428681c90892211c1a1888888cf0eec1e285cd003a3c0423344ad85f60d42231cc3d08c634b2233c2fb07f20a5425685bf05be30f4042846710b912b614a891b0b8230f4042885b08cf07241a84463813a2e8a16fc2950b7e15ac7058c3d0b0a02146f88413014a21440e48d2c84d7160c16f417b99ba37c46188deb02f609ac423445b8caa01ec1e2836507760d8423180110d8e116c37b86f5095a16ec2e586b5040e157c2b285810af613fc25a84c1052a222c4498885111e119c2d284fb137a17da260c0110d8e0d941b18a850bf637bc30f87d10b4a18843f188d511f22434233865e896b104c20a88d08967028c04f8b6e895b118c008845b0dee12b40a8888a89632e6404e8d20895b0fe4253426b84de09ac61844a787760074780807b0766005c14a84a311f616fc6f88c3d014202940428ba31a5a21540e0807689470a5420a8df104de30c21fcc36506c20fe2084c655003a009c1b0839f09163e8c03184cd099204221c5cdd10716379a24dc207092f16042af445b88d6116a245c3610e12161c1cf446b852a1442232c2951111118e44a829508b701ec016444d9182222c251885485630f6c158846508c623fa158c80f05622052216c44d085a23bc23588f2889b203c40a845b101903ce1e1836307760d84224844d020a136a066c0cd01e511fe102900888bf0d8c1b0810508a104e61e180270272034c09b445d924212ec47f44598c5e188c454442d88be117447f4195832a3c02215c1c500ba05921b5c3b3002e0dac03b43f18b8632a21ecc06311b90f2e1e581b9037623021e5c809037a203a1d2c56f05090e8678083fb1f090e4e6e8852f1bdd0e361b183611f050dde48888c5121a137445242f38856004446540c98022032449142df878a0ecc1b282f30c6e07ec16f407b80f60d841b285651e6a08741c6866f06ed0e362b2856d0aee15cc48b82f3099d0dde2b288d70ad6159c46c82f311a90b7e2db853e80f708ac03d42b78ee20cea07ec4130a5501ee1e283b300f616c400683bb078a0d841b28f3501fa0a742e5807b076616c415b8909111e16fc72a42b786c20d9479a83b30b4a246444a85bf1cfa0b7c331825081fb01ec1e283b30b62005c03c80fd043f087c15b887a843f16a42d3891081fb2fb40038a331cf501ee1e283b306ca0eec1b080fd0d8e10ac00880c91196248c15182a1065216dc03d8f350a7e172c30286c080f70f141dd821f0af61a3c03d436d85de127a076c0ed0a2a31ac0558b3081fb0ddc1b283611e1e08ac1b680fd0c420e7c1b083651e6a0e3426b84131cd10e3646c838d11ad0db61e283b30b6e0db21c6c28d05460a7445d888505de16fc33089bd0bf10dde115859d06db08741ad4359837604521a1c4c104ad0c062df891a85ff194c47442f98b4a3ab2179c365092d0b7e00e83bb04ce16fc7808e7d14662fba160c38b126904c60988a3e81af0ca406b42bb89c2132a158c46107950abe18082b081c30384024429f85e20dda14bc6fd0a710a1e1198dc084531074114421b86522982008c689002107361ec8e2e838f08741d0413386be19e2092c1c910bd032e1b28361091500460af813308f604940e680cb078a0ecc00882a30b6d004606580110766005c0e3812300f1071e062801d052e0eec7808a330266057c23f80c9038e032c1e2836506c2086c2b285e30bae2ccc5f980850b9621742af84cd05be0d0a10dc21b018a007414b83bb1e0228cc099815f00220f1414385d10b4a17a44868bd50b9615e45d9429781960a840e642878836212a10dc13301960044064815f038e) (ReplayFast.packedGroup 6 0x1bec37883b306ca005c00e83bb06c200442ad807b069e0d1c1b482a100f23c04076821d022a065c089407b8012057c37d86f101960d341a4836106ca00442ad815f00f6045406980ef1bda0fd475440ef860e094c70440d38012167406981450499034e1708a9f15e208bc056877713f901ee00483650c7a14fc03d854301a609340778121939e281c4f280a1152103be00e83bb01af3e1478040d3838e2812065c36106ca002437880110ab61bec1b180cb022a0bec31e853f00f6150c349805d0a6e0b4c1a840cb803a0eec03e83fb0959032615f81b5107d03060008b94812300cc7de404182e6010203dc3650a861ddc29f4011878a005c011801d0776009c1b0833105ae1722004c07b078a0eec064820501ae004400480910182079c0698325024207ec0d180cb0dea03ba0d1c0110d8e0d941b085a5121a22940d18565024b3cd408a4121819203040f380910012035c03d821f04d6048400886c7078a0eec1b085a9024a15942f385e50b9e0ef46f8412183ce0d941b08120824b219c0d1887881a703040f380910012035c00880c906ca0d84069821f04d61c0c090ced30b520044363886710ee21e42b581a281a7030400480d70192081403d83c5077607ec06980cb0212172406480d70012030406980110de60ccc17c859d040a01ec00b81090502000409084b5159a03ea090c0d709160042084c01d07760e92069c01106ca0d843818ed3022a0492060c0d30012167406b80c9040a01ec1e28365002e00741dd810904ca087c060826b06b61614301822d00ca059404a8121064a11a41a8412186ca0f142ce8265043e030430180110e0610341998468821300242ce807b0766005c49640d3801201ec542809b8bda002a048c00901220f141b2821f03fa19140604091855600242ce80c900f60ecc00b801d03ee354c19f82651e121d5c23680770136019404883250695024606b801101921c0c38483330212144a004c3c5076600342d885b701220bd4004409180f600b406b83c5076600342d8826b08b2024408580c900221c0c19982f90d8e08141b28363003a14cc7c281c9071a1ad430f86430536202444d88c9117e033445e40918122035c00880c9040a01ec1e283b306ca005c1b1801d07760bec192822f024202240db807700f20dac069835100ca02547ad8f09039e161c2c282350866354c38089b70d6a1922090c0c9040a01ec17d822f064a0f141d98017003a16c42db858500ca0dac12d40918192081403d83c50766005c04881fb00f216dc09082fb036f0bc4636412187660f1404881fb0b6e005c03c80d700220324102807b05f231b411082c28123035c00882e505f206dc1e283b30b62079c064820500f60eec04882f303ee0484065830303ae0b0c140412180220d941b087031da6045409042f98ca619543814091850a000473f8e6b0bc20242179c3b30052005c03c820118da0bd416142e5878a0ecc2d880c9040a01ec17d82e5046a0bc60008ad105850b9617d83c5076616c4064820500f60eec4db891f0587022400e83bb012a00043e68dd7096e39aa0dbc3c5076616c4064807b003a0eec0db832506d60b0c04a8c6c85870c941b580890855072610283c5003a0eec2998f85136e05920dbc225077600741e283b30b62022406481b70ca6059404a820500f60a0416c8284836f0f141d985b10112035c00880c9040a01ec00e87030caa0ccc0b2853282430ddc31580110d8e048446388c911363b343d583ae824318ac49481b7122e048445441b78c560044363866109ba1f9c45387b91d9904960f3821f03ee16941bb4115897a159c2b5890c81df172414140d786c20d9406481c91da6246403d80d7024a0a6c46582c3104624742b582fb078a0ecc031881701de0aac4558629022a03842ce85b106de1614577411585e20c9403d83b3002e01dc06987db06a2217c37b81a901e2045448040ef923a018c40b82f106c20d9476989190ad60c9417d83bb078a26dc102836305ca06dc07786b50dee187c480862106b10b0e06481250536232c19283bb078a035c4db820500f6236c20982c3002e00741dd806506d60bcc50289f1012a02a418942f3802e0074032836101f611a4259832085870eec19283c5136e0bca0e4c0c9024a0a6c465832507760f1406b89b7040a01ec1d9836506c217242af81c90af6236c2d8841305860bce5668017003a019407d836b08950b0e10280010501049606b80c9040a01ec1e283b306ca0eec1b081250b92157c0e4857b11b616c44888413072608946bc412580f60d8409288db08260e2c6ed412586c20d940648ed3123201ec54283bb078a035c4db85bb076619bc2b285850b0e16c4488891d0c4a06dc36382c311961bdc48084151bde0e4c295821f1af20bac09242c385de1c3c3ef87c30ad20b0c19c81b9035e205c0b2885e836f0ccc0af847b098a06da0e4c36506c2125a0dbc205003a009c17983a905f607440e4873281af032403d83c507660d941b08ed11232035c2de892306660a240db85b105f2024600080911bad0be603d85e10baa000473541b78776007403d80c906ca0d84768891901ae16f449183330512025432a8205002e0be42ef82990536057c43d88cb03f60bec06986f7045e21044808585036e40640328313838a034217cc3bb003a01ec064836506c2)) (q (ReplayFast.packedGroup 6 0x1bc065834902be034c01383c3064604dc194801d00420ecc00b807700360024001808300ca10e403d84a5047101ee2928017004e13a4418400380de032c1918327003a0eec1fd82db0766005c0698077003600241b181d5000601ec31f82368197034c037801d07760fec1d9801700ee103203dc027078604dc00b883110a603ac458810f123e221a037c021001201bc37e830880df0084256801b00de0544470406f80de01ec004801701a6009c1b0811b01ca04740cf406f875a0022010c021068e0d3c1b4800900421bf41a786f10766005c069807700360f0c1dd802706c2054441a88e110e201bc5b581b30356203c42a88a309aa0cb40ce40218196057c01080cd0daa1b3c47f402181960a34024800901d218fc257815f120a1b94010892081d3032c146804902be006c00488e10daa1b9447688e901c718d425740cb8766005c06980770036002400e802701c6039c47688310652086c3ce826901963f1c075840f0a161032073c00901270d8c04940e382be1b3c00480e701c61a9a073c01b0012129408940e3851a012400d8009078a0ecc1b280230776038c25282ff0d2d038e14680490766005c0698077003600241e1802701c623a441888b50526039c09b840e81c7149400440d38012005c1b1802701c604e41468123009203c4254829701a60fcc0c086311dce096407440f182720a34091804901e2038c004801b11c212ac35383f3032d048e078800900360d8c091413981e2038c004801b06c60d5c091c6fd02e22382078c0e30012048c0a2813901e20d5c378881910fa06ec14c84151a4103c6146804902f603c409c814501c60024378824d103206ec20a8a5681e3002407180f1051a01240bd819783020bec1aa4181878a0f0c1d9836500460eec16e8323064e1a5c293417b8272002400d82fb02f60d1c19486a7095623b20bdc13901c6002400d836306aa1bc40b888ec827300241b181710012006c0bd813902bd05ee00d8145101606ec091886f01e2038c00480d1082a295c5b7824d0491051627080e30012006c18780dd113e0514476817b0d8e1bec1ed88e9082a054c0cb87df0ff206020bdc8ed09c20f0c1dd865d09b6214c0d884bf1a7105163788fec824703c407181230011037606e81448247048c151836905ba0b4c126826081e300241b1817b0eae096400b83b300f2038c00d80f1082a065c1938368832f1ab427083c30776065a0bdc4e101c6006c00483c307763cbc0a2889f01e21ab40bd86c70df60f6c474841502a61f7c3fc8181032f214c26d81b1097e35620c0c12d116223dc25c84bb08be237a0bdc6d502bd03c60718009003623b4378815f07e61b941d888e881c7002400d83b3039e07040788f09028a2384071885311c20f0c1dd86ad09b612fc12b41458c7e03ba078c009039e006c07888e10956002400d852511c103c60e783bb003a070404a800900360f0c1b180e30d5a136c0b88853082a1b5425f815f179e31a41a7809f1bd5038e00d800901e20aac0718641095e23b2078c00902f607040e581a90036051436386f10df6206445680f112421cd43f581c2828b00240a2817b8396073c1b18021056205c631f84ab086105160af800900361b9420a802115ce23a4490863f095d03c64768863103218fc07780f105d23c8a09cc6d10227008447440ef86c612ac21b40d380121bf40e784a9052e0fcc0b840cb9e5e1bf400b80270c623bec0e880e680230d941b080110ab500c61b283610ce219fc18f88b711260c74227401b878a0d941dd836100361b1c01880cb0542172c1158f3481970b1418440318d8e002410d83f90062032c23f845501de108c36380310196196c1e183b3002e034c03b8df306ae072c55a8f0905620a542ae40d3877600741338f010cb60fe4004821b01a611e413085af022a096c1128e0b18fa029c75540d3851e30f45d18463022602140378231109a070441440cb8cb6002410d82a3054211e4089845504621b3c45c403180120ecc00b80cb054601e40698030822719fc1bd40d385420fe410d8113112e22442de80d282270fe410d80d301df17041804031818a21e478f85870b0600c2069cbb7043a3922066c0210011032e1fc800904360bec00e83bb0fb60d4c78083270042245c490889310ba16f414a84ca80f7007433a403190ea0d9c436401b80f600240af86fd0de20f141dd82fb0456006c32b820707f2160416285cd096a0d4417d8423002e00741dd8281012a2b240e281c112262b3424e8a208037032c004815f0df61bf421183b3002e00741dd8027044a067c00d809503de06040e281c108be0ac40748077093a00c4413883f100620cc31480cc803708940af80cb0692002437883bb078a172411582fb0aca1bf41d980170512006c03c87730272034c127887110fa219443484150cee0c7a069ca05078a0a241e183b306c60eec29a85b505c63d5c4e78585034e12d40bd401b84560d2400486f107760f142e48289001208941a4822b0aca1bec37e86f108460ecc12e825b0ee61a74784836b01e60ac42ae8465052a224c445889700362202065c00902be1bc41dd83c50b9208ac17d80cb044a086411a80d306d20b74169824d04b9034e00486fd0766005c03c805d140a0934127835110e221941938415056a2112065c01d07760e8203dc00902be) (ReplayFast.packedGroup 6 0x233400d86f91192011c1b2836300c6187c33f88af00461fec3f1869500420f8414f852080c7000c00280090dde233437c88c90d8e18f432088c511360ebc3ef87c30ff2008c4578063118e07e4250888280c7002400286ef00061b1c46686f91192190444d863d118a0ebc3ef87f9004622bc1e283bb07f212842e6404785560ab444d88af05d618a401187fb0fc61984013c5650ad6139a011c677063a0d941b080db0d5e0334441401b8006001400486ef119a0f141dd8657136e231c2de8ad500362c2c58080030012109c010c5251179006e001800500121bbc4668657118e16f432c88bf07760f144db86f91192129445e845716010016004801b0046057c34a869b0042000c00288c106ca005c1b18493082a187c5668049051a03840008f5b141a028c06840238042038c28f80888043006c0018009078a0ecc1b280230776167434e815f0042042c34b4005800a009c19b804901c5009e013800501c6006c00484ab078601240688ab5026a002a013c0050d8e000c0048047004e034449780ea804f038c002c01b000600241b2836302be1a6c34a80270c3e00142558047149a066421a4047836a06f441a40278036002434e801701c2002c7ad8176800b006c24e815f00da011c00483c30776196417182dd0ca619547ab806f004e2284470890511de23fc1738153031a1f7c42a8767025a06fc45980050341009e0af86550ca6196403680470036123c00481bd004e0bbc07f87e90f6a140c283841100f6018c467407b89760f62013c3c307763d5c32a865305ba1964013892111e6034c25d812d0a323bb452d406f8ca61964037807b07b501b603680830cb2194c3278ab6810701b400183cb0012006c34a869b07860d941b1861f009203441468ab5021d01b6023801b00121a6c00b8363004e12ac23e40478012006c34a869b00060d941b182ab0c3e196416886532046011c1e5842d00da12ac0ed8a5880db194c32c842d093a058c52c404787860ecc1878f26803700241d9801701d201e42be8009002e03a400180ed0036233432a80cb01ba011c3c480eb02be093435b82d5150a0424235404781ba12e400180ed0012005c1d980e900f201dc00d88cd0196232433d83a3118a195444d88c100da1a9c1cc86a90d8e1adc45e80830c16054c3ef87e70fd210543e18f170e4a1f4c3da85050a020f2c0d884950922213c26988bf082e1ecc21f804701ca023445d83671cc5023646288c90ae217f41c38e9f07ee04cc391878306f207e404680b081cb000c0b2846a81bb0d8c1b08449000603b400b83b301d201e400480770036233433d83a3118a032c46480dd0d4e15c446084150d52182c1cc88bd0d8e195444d88bf02721f7c3f387e91e2e1f4c389811d061616ec42785fb08d605941e581111011037600180ed1136002400b83b301d201e400d88cd01962324175867b07462314460859d082a03ac0af85710e1e044c3f382d30fa61b142dd85f6819719ec31a8efc8037000c07688c100120f0c1dd86ad019603940af869901e6135400d80dc81971ab400180ed024622bc44d88c10012005c1d980e900ee0f0c1dd86a70d8e032c3fd87e301e6135400d81390c0a037600188c10012005c1d980e900ee10540a880ef01ba3c241e58d5882a3000c46081711d3104e600486a70d8e000c1cc86a902e218d40a988c8819719dc18e86ad05521ac4065884e8247000c4608009002e0ecc0748077003a0eec33f812d094202544278883036202146078157062103b60a888a102f6057c09182e700120a6c09c88b3062a003400585e5093e23fc31a86ed0d5203b4482413982f6057c0918009000619fc09c8f7482f7002400b80e90d8e1a9c071878905362a1209cc003065e097a09bc2050211034e45480d3116d048e2ce810b0225034e1738921067a1dac3fc88f7055212e422e80d310b903b6338813881d303a4146800300120124071815f022603b47ba86710cfe048c0a888c1120a215407881af026d05c645f84531179048e07480ed051a0124071815f0006044c0048f750ce219fc0a8812282db22b40a2c36506c2036c357887f0b7616f476888a682470a3402480e302be000c38384930226230448280f1024604de0058137057d04e63de800b026f00343b585d32061048e001828d009200741dd81a907960c1407c8fa9081903b6074828d0092038c0af8003001200741dd86ed095e18f432080ed02a223fc45088f905de0ebc3ef87eb0f861dc43de88b309423c04445829103f206a41e588fb055e1132076c00901d20a3402484af0c8218f431080e302be000c24981130cf624c437688c1119222f4462889b082a15c417583af08c214ac3ef87e90b763c5c3da811d09721aec28281a90362001c076884f024612644154123851a01240b68193042d04761b183610d8a1d5416d884f08a20c2c45f40e38006002407280e301d5044e001800909260932074c003001203a40af8493021f002c01680ad014e279c5d38b29049a000207fc0dd00de054c3258627113d03c618d8315117103a600180e901d7107c46086e5119103a63638003001218d479280e58576146c46040d388be23ca066c5bb0b7a3b4446340cb8972117c00d4083856201be1ed901f00dd01ee47f845311e501be23080fe8043194c32a84f8803722fc25d88cc8007)))) (q (q (ReplayFast.packedGroup 6 0x68204ec2cd0105024e2ca878c811b00ec0258ee51c2502261cb8f508007000c7824085800605a2041c003041101ee001810680f3000c386406f800608ea036c0031dd101960018d648063000c1e6402b800600aa013c027088200c2017c0ad005e3492018c0270061018e5b680ad1a39011e00a8b69014e2c92017cb69005e348a018c1eb16d5009e6988027043a34bc01880270712059c0ef824701a900c61098026803b00746074027803a0262011c5dd0b6e1a740af402187120f3a00ec007003a05dc01180210033000c39f840b03c23ebc02a80670eee08ec0d082cf05c600641174023805a007401d81770046294c6a18d4f01f6088c1f5838707d200a468680270c1e3542011c01d00460084014c0031f5e0fa4386812f08dd008e01183eb1a5d008e6668d3708ee008a013c0031c26102c01d8faf00aa019c3e5825d0b2e26dc1168fb70a4605a2011cd2f1a12088c1c4803907d211bc69a813b003500860008d2e803b00b42f08d3e8037109c27a81cc8033000c2cb83e90e1a102c033823b003205242a781291ef21c8416440198006165c205806907ca0af434f4017800e3152008c011002e02b404f8d450002304a00bc0111a42069468e4011813a02ac0548c3104463742004c0a1185d001623984ee8007001400c85650022057c001800906ca0d842f8843b009212bc31e8124800b00440028009002e007445a843900c9006600880c5000a000c0108023118a00640a688bd06ce053a00cc0030032008c44d8021118a0044062815f000a00241e283bb0876232433d8edd05d6006c42788bd06ce22ec26288bf01ea1f5c25c86bf0d860b642c081d68047008400c8011018a057c00280090dce0a6c02480231dba12bc00d863511d222a4486885d06ce0a9c17381af0632236426288f30ca203d4013891700c6224c1998029006207a4037887880530814014801704020a7400e85328063002402484af0c6a0eec00e80051dba0254018841b008d018e10185bf058d011e48680090cf600441d9801706660a74360807910f21f942d38b8e806300240028edd0022031402484af0c6a21741dd801d012a306c683808511260ccc3ce850b0705009e1b283610935008e008815f0dae03140028003087605340bc40218022057c00180090c7a008402484af0cd210ea010c0090c7a000c1b2829b053221ac0fd81828037039c00240198012190415584af0022057c0028003029610ea008c009000a1be400880210c8200c4031801b00320bbc36380230636009c19d40318a920d942b280cf0229009e3b587f90ede1f8c00d831b00320bbc00886c70cc217fc2de86ae8047008400d801905de001400486ef0d8e0a6c01180270fd61dc41a081b50372210c1878818804f0064008800500121bbc2b5801b05de1b1c3308627012623b2011c00900360014377831701e2128444b40218032004400d800500121bbc3638021115a15ac14d87290fd61dc43de88b906da0c64431812d074e210a010c009000a0084001828d07760f1437780110a92172409b846a8043006c18d80210046006400d831b05de0044363856b093d008e00d801905de004400280090dde1b1c44c856b004605b42ff86610fd61dc41a081b5035e209c096884880470bbc3fd87ff0fc61dc433083410c4e06d40dc889f104e0f9c403402180360c6c00c80110a92001400486f90d8e19dc01180210289008e17783650f7a127c3b78565022a1d7431e854303ce098a010c2ef056e1ffa00cc0110036001400486ef0df21b1c490829b0b7a0c6c00c88a9004222dc33b90330f79008600d800500121be400c88a905ce1bbc490831b002216f414d85490d8e0d941b182ad0cfe128444982030042187c31e8115121a0ae40fc87c70ee21d641a080a504e1006600280090dde1be449080110b7a006c14d86c706ca0d8c1558641003222dc33f861f00430b741864019863619dc35787ff0ee20cec1768815061e0322008c01b000a002437786f90d8e00844908917053600442b280190062104c2c088d88033001400486f90042245c32b836506c6006445482ab0c82187a00cc00500121be4010891700360a6c37789210d8e006445b84a10042001400486f9122e1bbc1e283bb0045006618d836506c21ef433b876b0ff20064357837d1125008e2e683f8804300840118027008e018c00d800500121bbc36383c507760fe42c0857b0b76173403782ef00da18a4394852b0fc2104c3ad88d51d9621b2037c29d005901b6452889d0c4a03f2031c29b0035011e00d829b000a0024377801b0cae19041b283630556187c33f80f105de1b1c02387df0fd61fe43b883410cae19041b283630556187c33f80f10ce20d840da81b9035e018c187881901b61abc1be880480c719c44218803103a036c17b80f919da2092023c0090cae19041b283630556187c34a801b05de1b1c38786610c4e3c1c2bd88e4804f008400d82ef000a002437786c712360a6c18d836d114e009c1a0876f0fc61984313809311cd008e010801b05de001400486ef0d8e004448d829b06360db4453864100461fac3b88341004f06d40dc883b061e204a011c6c706ca1c3c33089090c4e14fc473869d0a49008600d800906ca15942b884cf0c7a150c14d821d0059006e00280090df2000c464802700061b1c00480050dde) (q (ReplayFast.packedGroup 6 0xd3c0398709034e18dc2a38fd0804b100c2cb89b7007a046c0b18227042a259400f80250176021200bc041006a0184050805d009a01ac5188c45002e3e240198397012201b2026cc49002e00cc1fe8397009a01b661180f918050186020805d014201840f5406b815a30d2030c3fd189202cc1cb8a311c4e2fea02ec71d0083010401a8c45016a2cc42f98b2680870f047c94041974e00d42018597136e16741b78c4500a2018411e804100860172020c23d0b3a0dbc622804100b9018662286b301aa2ecc5bf8a0f03fd01761e08bb2808701c42cb834f042a089c49584690b5a010c0b781db1fba13840b98baf16aa0ffc59f4043807a14f405d872b0b1a16d40f283b90055010603580710806165c4db8c4500a20854495817f017e025c5ac851d061a28940158e5b00c21a64807855706e900d600580131752004c0508c42801300247bd8dda8013002459580a7172d00260568008802700d43bb80870816004c0208373007e001c036804b00ba02f201ac00b01260dcc0438041006a0e7c0464035810e102c02583fb012a024c009805500d2010401a80db00de02dc0d0403580260dcc01380ab012602bc5ca8b7d0082023c1e883e30eea1edc1c880870096102c04a81730086031401e80e309be3b8c5ce8bb900690316009809306e60104043804b00ba102c2ce836f017b0e7c0ca40b7859e08ba049c007010f004c04c80131dea1032039c6b9068e2aca038c279068a0a92009c0130015013e286804e8027004c2cb859d06de01c420589b7162101c6038807303d501c604380130eee01c2043c02d00e708740094071814e2ca2027c4070b2e09dc35b82c9041e0764140404d848a024201ac1eb16a5004e009803507d23e4478480c2806b002c01a8041005a02b45bf80ad00e22e9c01bcaa5176500d60038013801600d407280411dea165c01b80a107ae14a406e8012802f051c6034013823600f4146804906e60e7c33a8013009e013411383b5010e0bf404980b7087a005c0398c22816f315c03980d28127269c2b5857104a900de0728ef5165201040728ef5006a165c01b8232810f101c4db82151256101c13c8092810b046c01e813103a60214062892a806f01c408d803d051a01241b985bb073e19d4009804f009a089c05e89650276058c01b8087080e26dc495827501270edc0eb408797822e2c7a68be116ba109c01c8477039900de1f6811b06be00dc483843d09d61e0c3c387a30f6202cc5af89d313ae2d6c1e984730126122441b85ef0986164c0b9817d16ca1abc7ee87fb0276021c1d540b3823600f411380bc810f10a42128600806b00d402080e51dea002c2948b290206307462083d7048a02243be8749010d01160598045183902ce0a18bfa808b09140488c40806b011402080e51dea0d7c05b80b3001602845d98a0f16fe2cfc5d380350a5a0f44044877d0eea1d2438580c703d902ce02280411dea0d7c00580a11766283c5bf8b3f174e00d41e883e30eea1dec3858ef70166032c5d785ef02be230c21785ab04ad032e1f28159019502de022804101ca3bd41af800b014203d45d98a0f16fe2e9c5aa803507a202dc3a583e2812314b41ee809081cb01040548f9101e6002c06e802d189231340728c1c8153002c0f584191651025e2d98745012d01061128040811707ac0054041845603fc02080290aa60262020c0ff00d60dcc2cb804108161f645dc804b136e02541fd819101b601940458027015e02ac5ca8b9b167a2e741c484de811703fc03580410b2e102c4db804b07f602540c8806501b62ee43ec808b1a4235e46e88b991bd2326c6f5824511a63be42a0408b81fe01ac0208597081626dc02583fb012a064403287d90116043a032c04b007a0192045c0ff0082036c08b8bb90fb203f40458b6f179e03bc1608bca81172ee405482411ab2355c644808b1aa9036e1f2848100f1010607f80fd06e6112c08480db0222041c5938c1b186a044c5fc803d023609b41598c33008230da089c3890419041e08880fd020d044622580db06e603f408480ff165a30846188c6704960c846328e2717fa00f408d826d0566010463440db86e603f40848a05024203fc0ac81410016036c0f58b26821f35140548bbc81ff03fc1b9800b004e042e057802c821308447c580af004d036e05680da81ff002c07e80ff07d23c247c880c318820fa47c88f09071231246038c4717f613d41e740ff8b3a002c1b780fd0b2e03fc2058f63136e062a083c0ad165103fe0f58b2881fb08ac07940f988ee006a07ac0a1167d03ce05a800a81e312cc258406580ca3e8a018c597006203ac33e86810b6215ec2e4401980763e44033804b00ca006205ec0bd02aa2592061c3e9018601e2077cbfd00522d0a076c13103a503a65ac80e881d712342918421005503a6309848d0c12150a073c06b017a00aa072c60f1881030e20580690096384c7b0803b08de09f4097816b2006061c291802b0842030a071cb3d1682183c59d40e19baa000461c40dd871e0e241c88e7081b717d459b40b187ca02c2038c37300e103561e883d3177d01c61c880708193166c064409388ea024a069c0071849034612d83de819f316c8018e78819b165c13b40cb89021852064c4850061031619a81748163165c7b640a3835a10247c28f7e813f3d847bf81e103e6) (ReplayFast.packedGroup 6 0x540248045086608cc27a8427137614341214045805e01141cf4049802a179472140458802014400e828d00920112026c22b0097179470d40458236058476b80ec803308ac38b4015808a006402580150e7e1d5c0268001009e31142f2807c809f009c05780a517f2301409e8c32809b042c6974015802a012e00c804500961cfc3ab804d009e0294003828d17f60a1c09e8c06809f009c62285e51a750136003804d1a5d0066022804f00aa0062009c0af002501560518098803301140278054802b011400c80450029015600a80198002006200acb6d002a02bc060404f800e01142e98c51014a34fa025c045009501360528c408097001c1e34045808600847c88716808708ac01040418bca2eca01bc04b088610240cd80d6804b17842ec8d288007015c20287dd006e041401280028067015c20287dd130a0e6c1fd819102560272018c1f3080a015c2aa806905060b341078385111a020a010c02d001617d40af80f300420024018800b200600b42f08c50804300c428680450076002c80184b901e60134019802102b60144200839d070200740214033809e30b2010c0f3005a00c480180450a1a00cc0208f910016312462384f50bda318c60080211811013607980310016400c0268c3b0bca0382027c5ed019d01362f98c4c8087010c0864047872a0e5c63840458062400c05440438d760d242bf87068067055c0f88487030a00cc14540418a1a00ec784811b02c20b2c7ac81d500ea063c12e4033820209fa018c029001200c41f485531e123e440058033005a17847234033805a00cc2f082571c3e38f467b84e5072a0f3a019c5e1196500c6016808b0052002400585e1176d00be0b0811b06e202e2015c4eb09e6348a014c02d0136003200fc39d06fe403c105807a80371c241948700802f015c202839b1022243c0f14005800a002a009c0a7183100162fa80050026002401a85dd002e0b7c61e40178bba3bd427140138bba00140048017000e004a00bc005001202ac4ac4013815634b2002c00b0bea00d4005825700363e4400b83ef0026007c0538c4106ba0f4460e80051891005e00d8f910036005c0048c5109e2029c1f48dd91c0230f42a98f0919ce017c652401b802e00242ee801a803f005c016401b803630f40568b34803702840538ba2802f3bd40058009002e17745db40178bde106a009c777001f08740544009801e08942ce8013003604fc0078777001e00fc00b801b0026002400f89ef151a02b456c401f873e03ea004c0170012006e0078777002e003c2018051003a00fc005802d015202b4057801b16d5007632c8ab0803709cc5884019803e00560238015015e037a00bc21d001f002c007804b000e102c03f80130b3a0dbc00b801b07d200a400c846f1f5e384c01880790186058413e8d91003a155405b80371f760bec26384d115660f0200ec01d015e35da00dc0170056003c009801b188a17cc6c8402b8026003c00b801b015a2e0a00dc59d06de001c6bb8b7d188a36440158d75072e006c0038a690096102c034802f1ec5006e0038d75006633446be814708ee006c6bd402b800e1f6461f40178b3a0dbc007804b000e102c034801707d200a401d801908de3ebc7098079018609f47848031006a01042aa80b7045205941178303006e23c426381e50056036432785f3015e3582020c07f015e007201ec0af006900c6709827d000e0064061840b03c200ec01483e9009601a42cb89b700ca09ec018403783ea0252017c15d045200ba00bc017001e02b401a4017802e003c5d38c45006a1acc01b4035800e00b2017c3e50b2e23c434b825b0f3d005e009800f002e00f40134017805e16741b7800f000e004c00b803507a20104056840b1ec605cc80180071bbe336c5468fc90d0a3262020c013001e00d41e8859d06de001c4f78b9714c62f1c2d18a92806b001c5dd80ad1b9d00be0078bb9008600bc00780db0b3a0dbc0208035015e31143ec8007011d00d601c83d10a5a02243bd8ef7015e001c01a80ab173500d605584fd072e15543ec804b000e102c5ce854101c600d402a8095041614743f785130606271c4e44041805e01040074043805e003c00380af01562e52020c013007b02bc00380ab172d00be00780db0fb2001c0318027188a001c0208397005e00f2020cb77015a023a01ecb730c1e2da200fc0f11f160842007c00f003e3bd404c4035807a039a012c20b0709007e007840c802f091411f8b968013004c004400f802e0fa401d846f02763e442a98ef500ce165c00f8c451f4e11c4012800b001e0f046c8400f806a00b4020800f07a20e540538a9318ed010601c80a7188e0e5400d4035805a029c62040258b2e3e9c622840300a20094241850d019a1adc0278ee5059206fc04084d8804b165c7d3840301d216c434980eb091a107402d401f8016005c77a8013005a029c62140178016007c0f5801f008600d400b83c90b3a0dbc01283fd1f8a011200fc043002e00d46228b31003e03441e0401f806a31140218b31002e0f242ce836f003e0102021c035002e01340688c450142010a026c0350b3a0dbc00b801f188a02840268bb2803f100c2cb806f023e007c02e81190312016202ec9b71255013601a8c45002e0f24020c3c10162143c34e834f00821c2416786370cd90106058850f0d3a))) (q (q (ReplayFast.packedGroup 4 0x1600280010eee01fc0074005814a0284000801b1dea004400480190002006c77a83e9002a00140088027001a0e7403f80090bc2341c6938d1d1a46057c01583d1072a0a1400f83bf04de265c28980231ef208f40ee401b80222daa00ac011001a000400480151dea00640088027080200341bf844500a20e741c08551000216741b7801d002a019c1f480c90c3e3bd422385e10bba341c68e8d2302be00e41e8839504de14d43338699047a3e8c4aa801b0e9e14243b28fe11a490056000800916f617841158b68801b004400080151dea009400640158002002450b40118002008477a8009176e010c2ec800100423bd45d9400d8002002400c4001801a000400a80290022000400a8223146500a607b8020802b00540568000802b00040558029005e0054010402f9a3a001c60840298142000600080288033029c6964015800e3102000c22b0002012c02080150446008404c40158bca00541118018802b095c2f2821d07de3e441ea82511b22390c2398015195e00bc3458387047a16e200ac35d0b8a049a000c001015e00540164001802a00042f68021004e31142e98d2c8003005402280010216012401085e700f901260108f18808b005401680af004234ba00ac21d0456001c00a85e5003331340528d3a802b0d6c02682510032) (ReplayFast.packedGroup 3 0x2bc003802100d200042ce836f001229940138b7b080a00ec1f4846f014600cc04f400d800600140008009166a3bd401080131879000e00680ad001a02bc006828d0042009c001801100d200fc0008009006e005a008c00500021ddc592400380060034008828d0042009c202805107a200042ce836f001226141fd89c1070e005401d80a3006100565bb8a9316cd004600183d1001a0a340108005182e011c5498c0a80070034056800d051a02bc0108005000216741b78009004e293c6088b6d00d2028c01d83e90022000c0198076801b003401640118eee0002007c0011dea0014594400d80023bd400285d90a51)) (q (ReplayFast.packedGroup 2 0x2004c005015600140068009000900360298002801302b40064005801200f40024009800a001c01080030003009c1ce800100122702002c005001e06a404c4005800a003c0108c0e801b00140108c0c8007000c0068011000e02ac0108001001202b4696401180020014001800918a10036001800d006a) (ReplayFast.packedGroup 0 0x580050156000c00480070042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25453 : (runProg 6 (evenMask 217) (s25453,get4 s25453 0) p25453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h56 h68 h84 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z6096,Z934,Z934⟩,⟨(R u101 Z1995 101),Z7050,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),Z7676,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z305 8),Z4376,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1195 u85 85),Z6394,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2311 101),Z7176,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),(R (R Z7769 u104 104) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4668,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z6648 u108 108),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2456,(R Z7373 u104 104),Z2456,Z2456⟩,(R Z3311 u120 120)⟩,⟨⟨Z752,Z5286,Z752,Z752⟩,⟨Z1814,(R Z6949 u98 98),Z1814,Z1814⟩,⟨(R u84 Z2683 84),Z7508,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z6210,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u121 Z2109 121),(R Z7087 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2946,(R (R (R Z7696 u30 30) u94 94) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z357 8),Z4444,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u84 Z1232 84),Z6482,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2354,Z7234,Z2354,Z2354⟩,⟨Z3205,(R Z7804 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z614 u108 108),Z4728,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1572 27),Z6708,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),(R Z7426 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩,⟨⟨Z773,Z5712,Z773,Z773⟩,⟨(R u37 Z1873 37),Z6979,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u56 Z2755 56),(R (R Z7539 u104 104) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1098 21),Z6284,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2193,(R (R (R Z7118 u30 30) u94 94) u98 98),Z2193,Z2193⟩,⟨(R u121 Z2979 121),(R (R Z7718 u30 30) u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4528,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1364 27),(R (R Z6518 u30 30) u94 94),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2401,(R Z7268 u104 104),Z2401,Z2401⟩,⟨Z3259,Z7840,Z3259,Z3259⟩⟩,⟨⟨Z675,Z5072,Z675,Z675⟩,⟨Z1631,(R Z6907 u98 98),Z1631,Z1631⟩,⟨(R Z2590 u98 98),(R (R Z7443 u30 30) u94 94),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3449⟩,⟨⟨Z806,Z5817,Z806,Z806⟩,⟨(R u101 Z1897 101),(R Z6996 u98 98),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2815 56),(R (R (R Z7636 u30 30) u94 94) u108 108),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4250,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R (R Z1145 u85 85) u94 94),Z6338,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2235,(R Z7138 u108 108),Z2235,Z2235⟩,⟨Z3074,(R Z7737 u98 98),Z3074,Z3074⟩⟩,⟨⟨Z501,Z4596,Z501,Z501⟩,⟨(R u91 Z1391 91),Z6588,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2435,Z7337,Z2435,Z2435⟩,(R u56 Z3278 56)⟩,⟨⟨Z708,Z5158,Z708,Z708⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6929,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2645,(R Z7470 u108 108),Z2645,Z2645⟩,Z3569⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6048,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1914 37),Z7022,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u56 Z2869 56),Z7656,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z973 91),(R (R Z6126 u30 30) u94 94),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1999 101),Z7065,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2933 121),Z7682,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 Z310 8),Z4392,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1199,(R Z6454 u98 98),Z1199,Z1199⟩,⟨(R u101 Z2320 101),(R Z7194 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,(R Z7776 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z560,Z4676,Z560,Z560⟩,⟨(R Z1470 u30 30),Z6666,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2464,(R (R Z7400 u30 30) u94 94),Z2464,Z2464⟩,(R Z3316 u120 120)⟩,⟨⟨Z757,Z5467,Z757,Z757⟩,⟨Z1819,Z6953,Z1819,Z1819⟩,⟨(R Z2694 u120 120),(R (R Z7513 u30 30) u94 94),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4144,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1033 84),Z6224,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z2129,Z7092,Z2129,Z2129⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7705 u30 30) u94 94) u104 104) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u8 Z367 8),Z4460,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,(R (R (R Z7240 u30 30) u94 94) u104 104),Z2371,Z2371⟩,⟨(R Z3209 u94 94),(R Z7812 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z643 u5 5),Z4988,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1586 91),(R (R Z6890 u30 30) u94 94),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2553,Z7430,Z2553,Z2553⟩,Z3415⟩,⟨⟨Z777,Z5767,Z777,Z777⟩,⟨(R u37 Z1879 37),(R (R Z6983 u30 30) u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2768 56),(R Z7543 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4204,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1105 21),Z6304,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2217 u108 108),(R (R Z7122 u30 30) u94 94),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2998,(R (R Z7722 u30 30) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z471,Z4544,Z471,Z471⟩,⟨(R u91 Z1378 91),(R (R Z6532 u30 30) u94 94),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,Z7293,Z2414,Z2414⟩,Z3265⟩,⟨⟨Z682,Z5099,Z682,Z682⟩,⟨Z1642,Z6912,Z1642,Z1642⟩,⟨Z2594,(R Z7449 u98 98),Z2594,Z2594⟩,Z3495⟩,⟨⟨Z813,Z5840,Z813,Z813⟩,⟨(R u101 Z1902 101),Z7007,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2853 u120 120),(R (R Z7640 u30 30) u94 94),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4324,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1151 21),Z6356,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2241,(R Z7147 u104 104),Z2241,Z2241⟩,⟨Z3100,(R (R Z7744 u98 98) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z509,Z4612,Z509,Z509⟩,⟨(R u27 Z1397 27),(R (R Z6604 u104 104) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,Z7342,Z2439,Z2439⟩,Z3283⟩,⟨⟨(R Z718 u94 94),Z5164,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1733,Z6934,Z1733,Z1733⟩,⟨Z2649,Z7479,Z2649,Z2649⟩,Z3613⟩,⟨⟨Z901,(R (R Z6060 u30 30) u94 94),Z901,Z901⟩,⟨(R u101 Z1941 101),Z7027,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2873 56),(R Z7661 u104 104),(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4098,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z6158,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u8 Z2029 8),(R Z7072 u98 98),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2938 121),(R (R (R Z7688 u30 30) u94 94) u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z346,Z4404,Z346,Z346⟩,⟨(R u8 Z1209 8),(R Z6464 u104 104),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2330,(R Z7205 u98 98),Z2330,Z2330⟩,⟨(R Z3184 u30 30),(R Z7780 u108 108),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z588,Z4688,Z588,Z588⟩,⟨(R (R Z1498 u85 85) u94 94),Z6680,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7404 u108 108),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3327⟩,⟨⟨Z761,Z5494,Z761,Z761⟩,⟨Z1824,Z6957,Z1824,Z1824⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7518 u30 30) u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4156,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1044 21),Z6246,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7110 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7709 u30 30) u94 94) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z4480,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6502 u30 30) u94 94) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2378,(R (R Z7245 u30 30) u94 94),Z2378,Z2378⟩,⟨Z3234,(R Z7820 u108 108),Z3234,Z3234⟩⟩,⟨⟨Z665,Z5029,Z665,Z665⟩,⟨(R u91 Z1596 91),Z6897,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2562,(R (R Z7435 u30 30) u94 94),Z2562,Z2562⟩,Z3433⟩,⟨⟨(R u8 Z786 8),Z5782,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 Z1889 101),(R (R Z6987 u30 30) u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2800 u120 120),Z7554,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4216,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z6314,Z1114,Z1114⟩,⟨Z2222,(R (R Z7126 u30 30) u94 94),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7726 u30 30) u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z481,Z4564,Z481,Z481⟩,⟨(R u91 Z1382 91),(R Z6560 u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2424,Z7308,Z2424,Z2424⟩,Z3270⟩,⟨⟨(R Z692 u30 30),Z5112,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1653 u94 94),Z6918,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2623,Z7457,Z2623,Z2623⟩,Z3522⟩,⟨⟨Z822,Z6034,Z822,Z822⟩,⟨(R u37 Z1906 37),(R Z7012 u104 104),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u56 Z2861 56),(R (R Z7644 u98 98) u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3828⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4344,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1173,(R Z6370 u104 104),Z1173,Z1173⟩,⟨Z2276,(R Z7154 u108 108),Z2276,Z2276⟩,⟨Z3105,(R (R Z7750 u98 98) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u27 Z518 27),Z4626,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R Z6616 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2443,(R (R Z7348 u30 30) u94 94),Z2443,Z2443⟩,Z3294⟩,⟨⟨(R Z723 u94 94),Z5176,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1737,(R Z6939 u108 108),Z1737,Z1737⟩,⟨(R u56 Z2658 56),Z7486,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3619⟩,⟨⟨(R Z909 u20 20),(R Z6070 u104 104),(R Z909 u20 20),(R Z909 u20 20)⟩,⟨(R u37 Z1961 37),Z7033,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2877 56),(R Z7665 u104 104),(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),Z6188,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u57 Z2070 57),Z7080,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2942 121),(R (R (R Z7692 u30 30) u94 94) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z350 u72 72),Z4424,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z6474,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2342,Z7229,Z2342,Z2342⟩,⟨Z3195,(R (R Z7798 u104 104) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z596 68),Z4704,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1559 27),Z6694,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2511,Z7409,Z2511,Z2511⟩,Z3375⟩,⟨⟨Z768,Z5546,Z768,Z768⟩,⟨Z1832,(R Z6974 u104 104),Z1832,Z1832⟩,⟨(R u101 Z2732 101),(R (R Z7523 u98 98) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4168,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z6262 u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7114,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7714 u30 30) u94 94) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u1 Z415 1),Z4512,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1354 u94 94),(R (R Z6510 u30 30) u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2382,(R Z7253 u98 98),Z2382,Z2382⟩,⟨Z3246,(R Z7828 u108 108),Z3246,Z3246⟩⟩,⟨⟨Z670,Z5065,Z670,Z670⟩,⟨(R Z1627 u30 30),Z6902,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2578,(R (R Z7439 u30 30) u94 94),Z2578,Z2578⟩,Z3443⟩,⟨⟨(R u8 Z794 8),Z5794,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 Z1893 101),(R (R Z6991 u30 30) u94 94),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2805 u120 120),Z7564,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4232,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z6324 u108 108),Z1140,Z1140⟩,⟨Z2227,(R Z7133 u98 98),Z2227,Z2227⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7730 u30 30) u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z492,Z4580,Z492,Z492⟩,⟨(R u91 Z1387 91),(R Z6572 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2431,(R (R Z7332 u30 30) u94 94),Z2431,Z2431⟩,Z3274⟩,⟨⟨Z701,Z5151,Z701,Z701⟩,⟨Z1657,(R Z6925 u108 108),Z1657,Z1657⟩,⟨Z2639,(R Z7463 u104 104),Z2639,Z2639⟩,Z3543⟩,⟨⟨(R Z828 u72 72),Z6040,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1910 37),(R Z7016 u108 108),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u56 Z2865 56),(R Z7650 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3837⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4360,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1183,Z6384,Z1183,Z1183⟩,⟨(R u37 Z2291 37),Z7162,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3124 57),(R Z7760 u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4652,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R Z6624 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2448,(R (R Z7352 u30 30) u94 94),Z2448,Z2448⟩,Z3302⟩,⟨⟨Z733,Z5192,Z733,Z733⟩,⟨Z1788,Z6943,Z1788,Z1788⟩,⟨Z2676,(R Z7504 u104 104),Z2676,Z2676⟩,Z3635⟩,⟨⟨(R u84 Z921 84),Z6082,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u37 Z1971 37),Z7041,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2881 56),(R Z7670 u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z6098,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1996 101),Z7054,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),Z7678,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z306 8),Z4380,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1196 u85 85),Z6396,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2313 101),(R (R Z7177 u30 30) u94 94),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),(R Z7772 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4670,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6654,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2458,Z7392,Z2458,Z2458⟩,(R Z3312 u120 120)⟩,⟨⟨Z753,Z5296,Z753,Z753⟩,⟨Z1815,Z6950,Z1815,Z1815⟩,⟨(R u84 Z2688 84),Z7509,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1030 84),Z6218,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2117,(R Z7088 u108 108),Z2117,Z2117⟩,⟨(R u57 Z2947 57),(R (R (R Z7697 u30 30) u94 94) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z361 8),Z4446,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u84 Z1238 84),Z6484,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2355,Z7235,Z2355,Z2355⟩,⟨(R Z3206 u94 94),(R Z7805 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z618,Z4732,Z618,Z618⟩,⟨(R u91 Z1580 91),Z6885,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2532 121),(R Z7427 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩,⟨⟨Z774,Z5762,Z774,Z774⟩,⟨(R u37 Z1875 37),Z6980,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2758,(R Z7540 u104 104),Z2758,Z2758⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4188,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1099 21),Z6294,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2196,(R (R Z7119 u30 30) u94 94),Z2196,Z2196⟩,⟨(R u121 Z2980 121),(R (R Z7719 u30 30) u94 94),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z455,Z4530,Z455,Z455⟩,⟨(R u27 Z1371 27),(R (R Z6522 u30 30) u94 94),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2403,(R Z7272 u108 108),Z2403,Z2403⟩,⟨Z3260,Z7843,Z3260,Z3260⟩⟩,⟨⟨Z676,Z5088,Z676,Z676⟩,⟨(R Z1632 u30 30),(R Z6909 u104 104),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2591 u98 98),(R Z7444 u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3452⟩,⟨⟨Z807,Z5820,Z807,Z807⟩,⟨(R u101 Z1898 101),(R Z6997 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,(R (R Z7637 u30 30) u94 94),Z2824,Z2824⟩,Z3784⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4252,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R (R Z1146 u85 85) u94 94),Z6340,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2236,Z7142,Z2236,Z2236⟩,⟨Z3075,(R (R (R Z7741 u98 98) u104 104) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z504,Z4598,Z504,Z504⟩,⟨(R u91 Z1392 91),Z6590,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2436,Z7339,Z2436,Z2436⟩,(R u56 Z3279 56)⟩,⟨⟨Z710,Z5159,Z710,Z710⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6930,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2646,(R Z7471 u108 108),Z2646,Z2646⟩,Z3570⟩,⟨⟨(R u65 Z859 65),Z6054,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1915 37),Z7023,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u56 Z2870 56),Z7657,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z977 91),(R Z6130 u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z2000 101),Z7068,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2934 121),Z7683,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z319,Z4396,Z319,Z319⟩,⟨(R Z1200 u85 85),Z6458,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2322 101),Z7198,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7777 u108 108),Z3172,Z3172⟩⟩,⟨⟨Z565,Z4682,Z565,Z565⟩,⟨(R (R Z1494 u85 85) u94 94),Z6668,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2465,(R Z7401 u98 98),Z2465,Z2465⟩,Z3317⟩,⟨⟨Z758,Z5468,Z758,Z758⟩,⟨Z1820,Z6954,Z1820,Z1820⟩,⟨Z2700,(R (R (R Z7514 u30 30) u94 94) u104 104),Z2700,Z2700⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4148,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 (R u68 Z1034 68) 84),Z6226,(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z2130,(R (R Z7107 u30 30) u94 94),Z2130,Z2130⟩,⟨(R u57 Z2951 57),(R (R (R Z7706 u30 30) u94 94) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z368 8),Z4464,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,(R (R Z7242 u30 30) u94 94),Z2374,Z2374⟩,⟨(R Z3210 u94 94),(R Z7813 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z645,Z5021,Z645,Z645⟩,⟨(R u91 Z1590 91),Z6892,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2554,Z7431,Z2554,Z2554⟩,Z3417⟩,⟨⟨(R u8 Z779 8),Z5772,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u37 Z1880 37),(R (R (R Z6984 u30 30) u94 94) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2771,(R Z7544 u104 104),Z2771,Z2771⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4206,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R (R Z6306 u30 30) u94 94),Z1107,Z1107⟩,⟨(R Z2219 u108 108),(R (R Z7123 u30 30) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7723 u30 30) u94 94),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z472,Z4548,Z472,Z472⟩,⟨(R u91 Z1379 91),(R Z6534 u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,Z7295,Z2415,Z2415⟩,(R u56 Z3266 56)⟩,⟨⟨Z684,Z5100,Z684,Z684⟩,⟨Z1649,Z6913,Z1649,Z1649⟩,⟨Z2600,(R Z7450 u98 98),Z2600,Z2600⟩,Z3496⟩,⟨⟨Z815,Z5854,Z815,Z815⟩,⟨(R u101 Z1903 101),(R (R Z7009 u104 104) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2855 u120 120),(R (R Z7641 u30 30) u94 94),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4328,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1152 21),(R (R Z6358 u30 30) u94 94),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2242,(R Z7148 u104 104),Z2242,Z2242⟩,⟨(R Z3101 u108 108),(R (R Z7745 u98 98) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z510,Z4616,Z510,Z510⟩,⟨(R u27 Z1398 27),(R Z6606 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2440,(R (R (R Z7343 u30 30) u94 94) u98 98),Z2440,Z2440⟩,(R u56 Z3284 56)⟩,⟨⟨(R Z720 u94 94),Z5165,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1734,(R (R Z6935 u30 30) u94 94),Z1734,Z1734⟩,⟨(R u56 Z2652 56),Z7480,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3614⟩,⟨⟨(R Z906 u20 20),(R Z6062 u98 98),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1958,Z7029,Z1958,Z1958⟩,⟨(R u56 Z2874 56),(R Z7662 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z6178,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u56 (R u8 Z2030 8) 56),(R Z7074 u104 104),(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7689 u30 30) u94 94) u98 98) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4412,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u56 Z1210 56),(R Z6466 u108 108),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2339,(R Z7207 u104 104),Z2339,Z2339⟩,⟨Z3186,Z7791,Z3186,Z3186⟩⟩,⟨⟨(R Z589 u4 4),Z4690,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1553,Z6682,Z1553,Z1553⟩,⟨(R (R Z2483 u104 104) u108 108),Z7406,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3337⟩,⟨⟨Z763,Z5496,Z763,Z763⟩,⟨Z1826,(R (R Z6971 u30 30) u94 94),Z1826,Z1826⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7519 u30 30) u94 94),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4160,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1051 21),Z6248,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7111 u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),(R (R (R Z7710 u30 30) u94 94) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z406,Z4488,Z406,Z406⟩,⟨Z1307,(R (R (R Z6503 u30 30) u94 94) u104 104),Z1307,Z1307⟩,⟨Z2379,(R (R Z7246 u30 30) u94 94),Z2379,Z2379⟩,⟨Z3236,(R Z7822 u108 108),Z3236,Z3236⟩⟩,⟨⟨Z666,Z5030,Z666,Z666⟩,⟨(R u91 Z1597 91),Z6898,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,(R (R (R Z7436 u30 30) u94 94) u104 104),Z2563,Z2563⟩,Z3437⟩,⟨⟨(R u8 Z788 8),Z5789,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u101 Z1890 101),(R (R Z6988 u30 30) u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2801 u120 120),Z7558,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z6316,Z1133,Z1133⟩,⟨Z2224,(R (R Z7127 u30 30) u94 94),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7727 u30 30) u94 94),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z485,Z4566,Z485,Z485⟩,⟨(R u91 Z1383 91),(R Z6562 u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2427,(R (R Z7309 u30 30) u94 94),Z2427,Z2427⟩,Z3271⟩,⟨⟨(R Z695 u30 30),Z5113,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1654 u94 94),Z6920,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2626,Z7458,Z2626,Z2626⟩,Z3524⟩,⟨⟨(R Z824 u72 72),Z6037,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1907 37),(R Z7013 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u56 Z2862 56),(R (R Z7645 u98 98) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3829⟩⟩,⟨⟨⟨Z293,Z4346,Z293,Z293⟩,⟨Z1180,(R Z6372 u104 104),Z1180,Z1180⟩,⟨(R u37 Z2278 37),(R Z7156 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R (R Z7751 u98 98) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4640,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R Z6618 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2444,(R (R Z7349 u30 30) u94 94),Z2444,Z2444⟩,Z3296⟩,⟨⟨Z724,Z5177,Z724,Z724⟩,⟨Z1765,Z6940,Z1765,Z1765⟩,⟨(R u56 Z2659 56),(R (R Z7501 u30 30) u94 94),(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3620⟩,⟨⟨(R u84 Z910 84),(R Z6072 u104 104),(R u84 Z910 84),(R u84 Z910 84)⟩,⟨(R u37 Z1962 37),Z7034,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 Z2878 56),(R Z7666 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1026 84),(R (R Z6190 u30 30) u94 94),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u121 Z2093 121),Z7083,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),(R (R (R Z7693 u30 30) u94 94) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z352,Z4428,Z352,Z352⟩,⟨(R u56 (R u8 Z1221 8) 56),Z6476,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2348,(R Z7230 u104 104),Z2348,Z2348⟩,⟨Z3196,(R (R Z7799 u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z602 68),Z4708,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1560 27),Z6696,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),(R (R Z7423 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩,⟨⟨Z770,Z5552,Z770,Z770⟩,⟨Z1835,Z6976,Z1835,Z1835⟩,⟨(R u101 Z2734 101),(R Z7527 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4172,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6278,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2170,Z7115,Z2170,Z2170⟩,⟨(R u121 Z2976 121),(R (R (R Z7715 u30 30) u94 94) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u94 94),(R (R Z6512 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2388,(R Z7258 u108 108),Z2388,Z2388⟩,⟨Z3247,(R Z7830 u108 108),Z3247,Z3247⟩⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨(R Z1628 u30 30),Z6903,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2580,(R (R Z7440 u30 30) u94 94),Z2580,Z2580⟩,Z3445⟩,⟨⟨(R u8 Z795 8),Z5796,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 Z1894 101),(R Z6992 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2806,(R (R (R Z7633 u30 30) u94 94) u98 98),Z2806,Z2806⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z6332,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2229,(R Z7134 u98 98),Z2229,Z2229⟩,⟨Z3052,(R (R Z7731 u30 30) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z497,Z4584,Z497,Z497⟩,⟨(R u91 Z1388 91),(R Z6574 u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2432,Z7334,Z2432,Z2432⟩,(R u56 Z3275 56)⟩,⟨⟨Z702,Z5152,Z702,Z702⟩,⟨(R Z1658 u94 94),Z6926,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2641,(R Z7464 u104 104),Z2641,Z2641⟩,Z3564⟩,⟨⟨(R Z829 u72 72),Z6042,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1911 37),(R Z7017 u108 108),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u56 Z2866 56),(R Z7652 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3839⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4364,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1184,Z6386,Z1184,Z1184⟩,⟨(R u101 Z2304 101),Z7167,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),(R Z7763 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4656,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z6630 u108 108),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2449,(R (R Z7354 u98 98) u104 104),Z2449,Z2449⟩,Z3303⟩,⟨⟨Z739,Z5272,Z739,Z739⟩,⟨Z1799,Z6944,Z1799,Z1799⟩,⟨(R u84 Z2677 84),(R Z7505 u108 108),(R u84 Z2677 84),(R u84 Z2677 84)⟩,Z3637⟩,⟨⟨(R u84 Z922 84),Z6086,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u37 Z1972 37),(R (R Z7042 u30 30) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2884 56),(R Z7671 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 (R u84 Z967 84) 91),Z6122,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R u101 Z1997 101),Z7056,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2931 121),Z7679,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u8 Z308 8),Z4384,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1197 u85 85),(R (R Z6450 u30 30) u94 94),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2316 101),(R Z7181 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),(R Z7773 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4672,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),Z6662,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2460,Z7395,Z2460,Z2460⟩,(R Z3314 u120 120)⟩,⟨⟨Z754,Z5458,Z754,Z754⟩,⟨Z1817,(R Z6951 u104 104),Z1817,Z1817⟩,⟨(R u84 Z2689 84),Z7510,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),Z6220,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z2118,Z7090,Z2118,Z2118⟩,⟨(R u57 Z2948 57),(R (R Z7702 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z362 8),Z4448,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6486,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2367,Z7236,Z2367,Z2367⟩,⟨(R Z3207 u94 94),(R Z7808 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z621,Z4912,Z621,Z621⟩,⟨(R u91 Z1584 91),Z6886,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2541,Z7428,Z2541,Z2541⟩,Z3395⟩,⟨⟨Z775,Z5763,Z775,Z775⟩,⟨(R u37 Z1876 37),Z6981,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u56 Z2764 56),(R Z7541 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1101 21),Z6296,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2207,(R (R (R Z7120 u30 30) u94 94) u104 104),Z2207,Z2207⟩,⟨(R u121 Z2981 121),(R (R Z7720 u30 30) u94 94),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R u27 Z1374 27),(R (R Z6526 u30 30) u94 94),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2404,Z7287,Z2404,Z2404⟩,⟨Z3263,Z7846,Z3263,Z3263⟩⟩,⟨⟨Z678,Z5090,Z678,Z678⟩,⟨Z1640,(R Z6910 u108 108),Z1640,Z1640⟩,⟨(R Z2592 u98 98),(R (R Z7445 u98 98) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3488⟩,⟨⟨Z809,Z5825,Z809,Z809⟩,⟨(R u101 Z1899 101),(R Z7001 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2845,(R (R Z7638 u30 30) u94 94),Z2845,Z2845⟩,Z3787⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4316,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1147 u94 94),Z6344,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2239,(R (R Z7145 u104 104) u108 108),Z2239,Z2239⟩,⟨Z3076,(R (R Z7742 u98 98) u104 104),Z3076,Z3076⟩⟩,⟨⟨Z506,Z4600,Z506,Z506⟩,⟨(R u91 Z1393 91),Z6594,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2437,Z7340,Z2437,Z2437⟩,(R u56 Z3281 56)⟩,⟨⟨Z712,Z5162,Z712,Z712⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6931,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,Z7474,Z2647,Z2647⟩,Z3575⟩,⟨⟨(R Z878 u85 85),Z6056,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1939 101),Z7025,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2871 56),Z7658,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4092,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z979 91),(R Z6138 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u56 (R u8 Z2021 8) 56),Z7070,(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨(R u121 Z2935 121),Z7684,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4398,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z6460,Z1201,Z1201⟩,⟨Z2325,Z7203,Z2325,Z2325⟩,⟨(R Z3180 u30 30),(R Z7778 u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z578,Z4684,Z578,Z578⟩,⟨(R (R Z1495 u85 85) u94 94),Z6674,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2471,Z7402,Z2471,Z2471⟩,Z3321⟩,⟨⟨Z759,Z5470,Z759,Z759⟩,⟨Z1821,Z6955,Z1821,Z1821⟩,⟨(R u37 Z2703 37),(R (R Z7516 u30 30) u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3663⟩⟩,⟨⟨⟨Z35,Z4150,Z35,Z35⟩,⟨(R u84 (R u68 Z1035 68) 84),Z6238,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z2132,(R Z7108 u98 98),Z2132,Z2132⟩,⟨(R u57 Z2952 57),(R (R (R Z7707 u30 30) u94 94) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u8 Z369 8),Z4468,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6498 u30 30) u94 94),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,(R (R Z7243 u30 30) u94 94),Z2376,Z2376⟩,⟨Z3211,(R Z7815 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z647,Z5022,Z647,Z647⟩,⟨(R u91 Z1591 91),(R Z6893 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2557,Z7432,Z2557,Z2557⟩,Z3418⟩,⟨⟨(R u8 Z782 8),Z5774,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u37 Z1885 37),(R (R (R Z6985 u30 30) u94 94) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2778,(R Z7548 u108 108),Z2778,Z2778⟩,Z3752⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4208,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R (R Z6308 u30 30) u94 94),Z1108,Z1108⟩,⟨(R Z2220 u108 108),(R (R Z7124 u30 30) u94 94),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7724 u30 30) u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z475,Z4552,Z475,Z475⟩,⟨(R u91 Z1380 91),(R (R Z6538 u98 98) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,(R (R Z7296 u30 30) u94 94),Z2418,Z2418⟩,Z3267⟩,⟨⟨Z686,Z5101,Z686,Z686⟩,⟨Z1651,Z6915,Z1651,Z1651⟩,⟨Z2616,(R Z7454 u108 108),Z2616,Z2616⟩,Z3517⟩,⟨⟨Z816,Z6030,Z816,Z816⟩,⟨(R u101 Z1904 101),(R Z7010 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2856 u120 120),(R (R Z7642 u30 30) u94 94),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1158,(R (R Z6360 u30 30) u94 94),Z1158,Z1158⟩,⟨Z2245,(R Z7149 u104 104),Z2245,Z2245⟩,⟨(R Z3102 u108 108),(R (R Z7746 u98 98) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z511,Z4620,Z511,Z511⟩,⟨(R u27 Z1400 27),(R Z6610 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2441,(R (R (R Z7345 u30 30) u94 94) u104 104),Z2441,Z2441⟩,Z3291⟩,⟨⟨(R Z721 u94 94),Z5171,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1735,(R Z6936 u98 98),Z1735,Z1735⟩,⟨(R u56 Z2653 56),Z7483,(R u56 Z2653 56),(R u56 Z2653 56)⟩,Z3615⟩,⟨⟨(R Z907 u20 20),Z6066,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u37 Z1959 37),Z7031,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2875 56),(R Z7663 u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),Z6180,(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R u56 (R u8 Z2031 8) 56),(R Z7075 u108 108),(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R u121 Z2940 121),(R (R (R (R Z7690 u30 30) u94 94) u98 98) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z348 u72 72),Z4416,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6470,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2340,Z7212,Z2340,Z2340⟩,⟨Z3187,Z7794,Z3187,Z3187⟩⟩,⟨⟨(R Z590 u4 4),Z4692,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u27 Z1554 27),Z6690,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7407,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3339⟩,⟨⟨Z764,Z5500,Z764,Z764⟩,⟨Z1829,(R Z6972 u98 98),Z1829,Z1829⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7520 u30 30) u94 94),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4164,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6250 u30 30) u94 94),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7112,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R (R (R Z7711 u30 30) u94 94) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z408 1),Z4490,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1329 u30 30),(R (R (R Z6504 u30 30) u94 94) u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2380,(R (R Z7247 u30 30) u94 94),Z2380,Z2380⟩,⟨Z3239,(R Z7826 u108 108),Z3239,Z3239⟩⟩,⟨⟨Z668,Z5033,Z668,Z668⟩,⟨(R u91 Z1598 91),Z6899,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2568,(R (R (R Z7437 u30 30) u94 94) u108 108),Z2568,Z2568⟩,Z3439⟩,⟨⟨(R u8 Z791 8),Z5790,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u101 Z1891 101),(R (R Z6989 u30 30) u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2802 u120 120),Z7561,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4228,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R Z6318 u104 104),Z1134,Z1134⟩,⟨Z2225,(R (R Z7130 u98 98) u108 108),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7728 u30 30) u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z486,Z4568,Z486,Z486⟩,⟨(R u91 Z1384 91),(R Z6564 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2429,(R Z7312 u104 104),Z2429,Z2429⟩,(R u56 Z3272 56)⟩,⟨⟨Z698,Z5148,Z698,Z698⟩,⟨(R Z1655 u94 94),(R (R Z6921 u30 30) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2630,(R (R Z7461 u104 104) u108 108),Z2630,Z2630⟩,Z3525⟩,⟨⟨(R Z825 u72 72),Z6038,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1908 37),(R Z7014 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u56 Z2863 56),(R Z7648 u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3830⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4348,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1181,(R Z6376 u108 108),Z1181,Z1181⟩,⟨(R u37 Z2284 37),(R Z7157 u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3112 57),(R Z7755 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4648,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6620 u104 104),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2446,(R (R Z7350 u30 30) u94 94),Z2446,Z2446⟩,Z3297⟩,⟨⟨Z726,Z5190,Z726,Z726⟩,⟨Z1786,Z6941,Z1786,Z1786⟩,⟨Z2661,(R Z7502 u98 98),Z2661,Z2661⟩,Z3632⟩,⟨⟨(R u84 Z911 84),(R Z6074 u108 108),(R u84 Z911 84),(R u84 Z911 84)⟩,⟨(R u37 Z1969 37),Z7036,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2879 56),(R Z7667 u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4124,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R u68 Z1027 68) 84),(R Z6202 u104 104),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R u121 Z2102 121),(R (R Z7084 u30 30) u94 94),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),(R (R (R Z7694 u30 30) u94 94) u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z355 8),Z4432,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u84 Z1228 84),Z6478,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2350,(R Z7231 u108 108),Z2350,Z2350⟩,⟨Z3198,(R (R Z7800 u104 104) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z605 68),Z4724,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u27 Z1566 27),Z6702,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2523 121),(R Z7424 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3378⟩,⟨⟨Z771,Z5572,Z771,Z771⟩,⟨(R u68 Z1854 68),Z6977,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z7531 u104 104),Z2753,Z2753⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4178,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1095,Z6280,Z1095,Z1095⟩,⟨Z2175,Z7116,Z2175,Z2175⟩,⟨(R u121 Z2977 121),(R (R (R Z7716 u30 30) u94 94) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4520,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1356 u94 94),(R (R Z6514 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2389,(R (R Z7265 u104 104) u108 108),Z2389,Z2389⟩,⟨Z3257,Z7836,Z3257,Z3257⟩⟩,⟨⟨Z672,Z5070,Z672,Z672⟩,⟨(R Z1629 u30 30),Z6905,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2585,(R (R Z7441 u30 30) u94 94),Z2585,Z2585⟩,Z3446⟩,⟨⟨(R u8 Z797 8),Z5799,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u101 Z1895 101),(R (R Z6993 u98 98) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2811 56),(R (R Z7634 u30 30) u94 94),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4244,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R (R Z1143 u85 85) u94 94),Z6334,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2230,(R Z7135 u98 98),Z2230,Z2230⟩,⟨Z3069,(R (R Z7732 u30 30) u94 94),Z3069,Z3069⟩⟩,⟨⟨Z498,Z4588,Z498,Z498⟩,⟨(R u91 Z1389 91),(R Z6576 u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2433,(R Z7335 u104 104),Z2433,Z2433⟩,Z3276⟩,⟨⟨Z704,Z5154,Z704,Z704⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6927,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2642,(R Z7465 u104 104),Z2642,Z2642⟩,Z3566⟩,⟨⟨Z830,Z6044,Z830,Z830⟩,⟨(R u37 Z1912 37),(R Z7018 u108 108),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u56 Z2867 56),(R Z7653 u108 108),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3854⟩⟩,⟨⟨⟨Z298,Z4368,Z298,Z298⟩,⟨Z1193,Z6388,Z1193,Z1193⟩,⟨(R u101 Z2307 101),Z7168,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3137 121),(R Z7764 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4662,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R Z6640 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,(R Z7358 u98 98),Z2450,Z2450⟩,Z3306⟩,⟨⟨Z744,Z5278,Z744,Z744⟩,⟨Z1811,Z6947,Z1811,Z1811⟩,⟨Z2681,Z7506,Z2681,Z2681⟩,Z3639⟩,⟨⟨(R u84 Z924 84),Z6088,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u37 Z1973 37),(R Z7045 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2885 56),Z7674,(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4072,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 (R u84 Z971 84) 91),Z6124,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u101 Z1998 101),(R (R Z7057 u30 30) u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2932 121),Z7680,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u8 Z309 8),Z4388,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1198 u85 85),(R (R Z6452 u30 30) u94 94),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2317 101),Z7190,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,(R Z7774 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u91 Z558 91),Z4674,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z6664,Z1447,Z1447⟩,⟨Z2461,Z7399,Z2461,Z2461⟩,(R Z3315 u120 120)⟩,⟨⟨Z755,Z5465,Z755,Z755⟩,⟨Z1818,(R Z6952 u108 108),Z1818,Z1818⟩,⟨(R u84 Z2693 84),(R (R (R Z7512 u30 30) u94 94) u98 98),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z6222,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z2128,Z7091,Z2128,Z2128⟩,⟨(R u57 Z2949 57),(R (R Z7704 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 Z363 8),Z4452,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6490,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2368,Z7237,Z2368,Z2368⟩,⟨(R Z3208 u94 94),(R Z7809 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z640 u5 5),Z4960,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1585 91),Z6889,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2544,Z7429,Z2544,Z2544⟩,Z3412⟩,⟨⟨Z776,Z5765,Z776,Z776⟩,⟨(R u37 Z1878 37),(R (R (R Z6982 u30 30) u94 94) u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 Z2766 56),(R Z7542 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4200,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1102 21),Z6302,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2214,(R (R (R Z7121 u30 30) u94 94) u108 108),Z2214,Z2214⟩,⟨(R u121 Z2982 121),(R (R Z7721 u30 30) u94 94),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z465,Z4536,Z465,Z465⟩,⟨(R u27 Z1377 27),(R (R Z6530 u30 30) u94 94),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2412,Z7290,Z2412,Z2412⟩,⟨Z3264,Z7849,Z3264,Z3264⟩⟩,⟨⟨Z680,Z5096,Z680,Z680⟩,⟨Z1641,Z6911,Z1641,Z1641⟩,⟨(R Z2593 u98 98),(R Z7448 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3491⟩,⟨⟨Z810,Z5838,Z810,Z810⟩,⟨(R u101 Z1901 101),Z7005,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,(R (R Z7639 u30 30) u94 94),Z2850,Z2850⟩,Z3792⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4320,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,Z6354,Z1148,Z1148⟩,⟨Z2240,(R Z7146 u104 104),Z2240,Z2240⟩,⟨Z3089,(R (R Z7743 u98 98) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z507,Z4604,Z507,Z507⟩,⟨(R u27 Z1395 27),(R (R Z6602 u104 104) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2438,Z7341,Z2438,Z2438⟩,(R u56 Z3282 56)⟩,⟨⟨Z715,Z5163,Z715,Z715⟩,⟨Z1726,Z6932,Z1726,Z1726⟩,⟨(R u56 Z2648 56),Z7476,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3589⟩,⟨⟨Z883,(R (R Z6058 u30 30) u94 94),Z883,Z883⟩,⟨(R u101 Z1940 101),Z7026,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2872 56),(R (R Z7660 u104 104) u108 108),(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4096,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R Z6140 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u56 (R u8 Z2027 8) 56),(R (R Z7071 u30 30) u94 94),(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨(R u121 Z2936 121),Z7685,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z345,Z4400,Z345,Z345⟩,⟨(R u8 Z1204 8),(R Z6462 u104 104),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2329,(R (R Z7204 u30 30) u94 94),Z2329,Z2329⟩,⟨(R Z3182 u30 30),(R Z7779 u108 108),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z586 u4 4),Z4686,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1496 u94 94),Z6676,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2477,(R Z7403 u104 104),Z2477,Z2477⟩,Z3326⟩,⟨⟨Z760,Z5482,Z760,Z760⟩,⟨Z1823,Z6956,Z1823,Z1823⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7517 u30 30) u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1037 84),Z6240,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z2135,Z7109,Z2135,Z2135⟩,⟨(R u57 Z2953 57),(R (R (R Z7708 u30 30) u94 94) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z373 8),Z4472,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6501 u30 30) u94 94) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2377,(R (R Z7244 u30 30) u94 94),Z2377,Z2377⟩,⟨Z3233,(R Z7818 u108 108),Z3233,Z3233⟩⟩,⟨⟨Z648,Z5026,Z648,Z648⟩,⟨(R u91 Z1592 91),Z6895,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2560,(R (R (R Z7434 u30 30) u94 94) u98 98),Z2560,Z2560⟩,Z3420⟩,⟨⟨(R u8 Z785 8),Z5776,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z6986 u30 30) u94 94),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2797,(R Z7549 u108 108),Z2797,Z2797⟩,Z3753⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4212,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1111,(R Z6312 u98 98),Z1111,Z1111⟩,⟨(R Z2221 u108 108),(R (R Z7125 u30 30) u94 94),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7725 u30 30) u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z478,Z4560,Z478,Z478⟩,⟨(R u91 Z1381 91),(R (R Z6542 u98 98) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2421,Z7303,Z2421,Z2421⟩,(R u56 Z3269 56)⟩,⟨⟨Z689,Z5109,Z689,Z689⟩,⟨Z1652,Z6916,Z1652,Z1652⟩,⟨Z2621,Z7455,Z2621,Z2621⟩,Z3521⟩,⟨⟨Z819,Z6032,Z819,Z819⟩,⟨Z1905,(R Z7011 u104 104),Z1905,Z1905⟩,⟨(R u56 Z2860 56),(R Z7643 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4336,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 Z1164 21),(R Z6362 u98 98),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2249,(R Z7152 u108 108),Z2249,Z2249⟩,⟨(R Z3103 u108 108),(R (R Z7747 u98 98) u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨(R u27 Z1401 27),(R Z6614 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2442,(R (R Z7347 u30 30) u94 94),Z2442,Z2442⟩,Z3293⟩,⟨⟨(R Z722 u94 94),Z5175,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1736,(R Z6938 u104 104),Z1736,Z1736⟩,⟨Z2655,Z7484,Z2655,Z2655⟩,Z3616⟩,⟨⟨Z908,Z6068,Z908,Z908⟩,⟨(R u37 Z1960 37),Z7032,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2876 56),(R Z7664 u104 104),(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1022 84),Z6186,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u57 Z2067 57),Z7078,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),(R (R (R Z7691 u30 30) u94 94) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z349 u72 72),Z4420,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1215 8),Z6472,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2341,(R (R Z7227 u30 30) u94 94),Z2341,Z2341⟩,⟨Z3192,(R (R Z7797 u104 104) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u68 Z593 68),Z4700,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1558 27),Z6692,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),Z7408,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3372⟩,⟨⟨Z765,Z5544,Z765,Z765⟩,⟨Z1830,Z6973,Z1830,Z1830⟩,⟨(R u101 Z2729 101),(R (R Z7521 u30 30) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4166,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6252 u30 30) u94 94),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2168 u98 98),Z7113,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2974 121),(R (R (R Z7713 u30 30) u94 94) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4504,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1330 u30 30),(R (R (R Z6508 u30 30) u94 94) u108 108),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2381,(R (R Z7249 u98 98) u104 104),Z2381,Z2381⟩,⟨Z3245,(R Z7827 u108 108),Z3245,Z3245⟩⟩,⟨⟨Z669,Z5039,Z669,Z669⟩,⟨Z1626,Z6900,Z1626,Z1626⟩,⟨Z2574,(R (R Z7438 u30 30) u94 94),Z2574,Z2574⟩,Z3441⟩,⟨⟨(R u8 Z792 8),Z5793,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 Z1892 101),(R (R Z6990 u30 30) u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2803 u120 120),Z7562,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4230,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z6320 u104 104),Z1137,Z1137⟩,⟨Z2226,(R Z7132 u98 98),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7729 u30 30) u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z488,Z4572,Z488,Z488⟩,⟨(R u91 Z1385 91),(R Z6570 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2430,Z7317,Z2430,Z2430⟩,(R u56 Z3273 56)⟩,⟨⟨Z699,Z5149,Z699,Z699⟩,⟨(R Z1656 u94 94),(R Z6924 u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2632,(R Z7462 u104 104),Z2632,Z2632⟩,Z3539⟩,⟨⟨(R Z827 u72 72),Z6039,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1909 37),(R Z7015 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u56 Z2864 56),(R Z7649 u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3835⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4352,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1182,Z6382,Z1182,Z1182⟩,⟨(R u37 Z2285 37),Z7159,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R Z7759 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4650,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R Z6622 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2447,(R (R Z7351 u30 30) u94 94),Z2447,Z2447⟩,Z3300⟩,⟨⟨Z728,Z5191,Z728,Z728⟩,⟨Z1787,Z6942,Z1787,Z1787⟩,⟨(R u56 Z2664 56),Z7503,(R u56 Z2664 56),(R u56 Z2664 56)⟩,Z3633⟩,⟨⟨(R u84 Z920 84),Z6078,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u37 Z1970 37),Z7037,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2880 56),(R Z7669 u108 108),(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1028 84),(R Z6206 u108 108),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u121 Z2106 121),(R Z7085 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),(R (R (R Z7695 u30 30) u94 94) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z356 8),Z4436,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1229,Z6480,Z1229,Z1229⟩,⟨Z2351,Z7232,Z2351,Z2351⟩,⟨Z3201,(R (R Z7801 u104 104) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u68 Z608 68),Z4726,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u27 Z1571 27),Z6704,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2525 121),Z7425,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3380⟩,⟨⟨Z772,Z5710,Z772,Z772⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6978,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2754 56),Z7535,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4180,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u21 Z1096 21),Z6282,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2191,Z7117,Z2191,Z2191⟩,⟨(R u121 Z2978 121),(R (R (R Z7717 u30 30) u94 94) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4524,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1363 27),(R (R Z6516 u30 30) u94 94),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2392,(R Z7266 u104 104),Z2392,Z2392⟩,⟨Z3258,Z7837,Z3258,Z3258⟩⟩,⟨⟨Z673,Z5071,Z673,Z673⟩,⟨(R Z1630 u30 30),(R (R Z6906 u30 30) u94 94),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2588 u98 98),(R (R Z7442 u30 30) u94 94),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3447⟩,⟨⟨Z804,Z5805,Z804,Z804⟩,⟨(R u101 Z1896 101),(R Z6995 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2813 56),(R (R (R Z7635 u30 30) u94 94) u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4248,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R Z1144 u85 85),Z6336,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2233,(R Z7137 u104 104),Z2233,Z2233⟩,⟨Z3073,(R (R Z7733 u98 98) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z499,Z4592,Z499,Z499⟩,⟨(R u91 Z1390 91),Z6586,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2434,(R Z7336 u108 108),Z2434,Z2434⟩,Z3277⟩,⟨⟨Z706,Z5155,Z706,Z706⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6928,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2644,(R Z7469 u108 108),Z2644,Z2644⟩,Z3568⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6046,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1913 37),(R Z7020 u108 108),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u56 Z2868 56),Z7655,(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3858⟩⟩,⟨⟨⟨Z300,Z4372,Z300,Z300⟩,⟨Z1194,Z6392,Z1194,Z1194⟩,⟨(R u101 Z2310 101),Z7170,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3138 121),(R Z7766 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4664,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R Z6642 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2453,(R Z7363 u108 108),Z2453,Z2453⟩,Z3309⟩,⟨⟨Z751,Z5283,Z751,Z751⟩,⟨Z1813,(R (R Z6948 u30 30) u94 94),Z1813,Z1813⟩,⟨(R u84 Z2682 84),Z7507,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3641⟩,⟨⟨Z927,Z6094,Z927,Z927⟩,⟨(R u37 Z1974 37),Z7047,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),Z7675,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25453 ok25453)
