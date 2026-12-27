import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s33738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 15369314437) (lf 9150611975841031946284) (lf 15369314437) (lf 15369314437)) (node (lf 106115691421873) (lf 1153049056546455603) (lf 106115691421873) (lf 106115691421873)) (node (lf 139654084812974) (lf 8560289133987883630618) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 900812294652502150) (lf 10469531676) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719375) (lf 9150666050922397696102) (lf 3288719375) (lf 3288719375)) (node (lf 6375989263) (lf 8560289124092278980616) (lf 6375989263) (lf 6375989263)) (node (lf 974935) (lf 127555966140476) (lf 974935) (lf 974935))) (node (node (lf 18143619768341) (lf 109963242962996) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 9530433550) (lf 103916265447573) (lf 103916265447573)) (node (lf 105784551419033653416149022) (lf 1071965570347876364) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023743041) (lf 1153052355081388124) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 52229017165851) (lf 9297933718055750565916) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 12617932860) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642341) (lf 720657308803399700) (lf 66528037642341) (lf 66528037642341)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 8855337977568157040698) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 6936615357632695353352) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192074417) (lf 87967104794656) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11678236815) (lf 95667980976156) (lf 11678236815) (lf 11678236815)) (node (lf 1071961176731410598) (lf 9127223304) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995625029) (lf 891794094777597964) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615723) (lf 14898937924) (lf 8389615723) (lf 8389615723))) (node (node (lf 828746454143238280) (lf 138551887888456) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564823) (lf 1044916484390150164) (lf 1564823) (lf 1564823)) (node (lf 1585337444088922204) (lf 1071984262045827084) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358772929)) (node (node (lf 87421577519247) (lf 9298113862040845713436) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187741) (lf 140749501890628) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108608430249) (lf 81371108769812) (lf 128108608430249) (lf 128108608430249)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289447) (lf 8855392028460266979400) (lf 128104984289447) (lf 128104984289447)) (node (lf 98530627489893313900199942) (lf 8191047997842755108872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 8560289137286418513952) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 123155906297886) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191848) (lf 135800021008396) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 118211661586583) (lf 1153006175592333324) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 122059079008326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1044933530176258074) (lf 12953526453) (lf 12953526453)) (node (lf 59930430971973) (lf 87970459942926) (lf 59930430971973) (lf 59930430971973)) (lf 3285391)) (node (node (lf 10625756950164884652056) (lf 8486403086197690269736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697948) (lf 15570108467) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315742819) (lf 1153002877058121748) (lf 7315742819) (lf 7315742819)) (lf 3178813))) (node (node (node (lf 40134925950983) (lf 3424633) (lf 40134925950983) (lf 40134925950983)) (node (lf 1342130966965370924) (lf 8855446078252865290324) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1477237857281687560) (lf 108860778528776) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7852564533) (lf 130853695766576) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309060) (lf 117659287601196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564880044) (lf 127555362160652) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68725987057749) (lf 12616957964) (lf 68725987057749) (lf 68725987057749)) (node (lf 140204578824415) (lf 17180917852) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51131384602653) (lf 8855392002071987912728) (lf 51131384602653) (lf 51131384602653)) (node (lf 67624193450011) (lf 1044923081459916832) (lf 67624193450011) (lf 67624193450011)) (node (lf 131407143297191) (lf 127552879132686) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)) (node (node (lf 1008911880453079192) (lf 7084387488397454164012) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 127555362160732) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 84668569911322) (lf 1957999) (lf 1957999)) (lf 3227975)))) (node (node (node (node (lf 155655) (lf 3195229) (lf 155655) (lf 155655)) (node (lf 1026919682631073954) (lf 9372026947921477763116) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 141300197744817) (lf 130853897093228) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856946281) (lf 9445804907121590779930) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 147337511141389) (lf 85772107743256) (lf 147337511141389) (lf 147337511141389)) (node (lf 3154436111) (lf 98415417589768) (lf 3154436111) (lf 3154436111)) (node (lf 1974497) (lf 1044909887589253128) (lf 1974497) (lf 1974497)) (node (lf 2023639) (lf 999902477678247996) (lf 2023639) (lf 2023639))) (node (node (lf 10330428900450345598996) (lf 123157785346106) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9002857885867424759956) (lf 98415821029390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862815) (lf 15570108428) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 52229017165839) (lf 6862999529118679597084) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 135802303381564) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500738601) (lf 96766955749396) (lf 66527500738601) (lf 66527500738601)) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 8855392024062220468288) (lf 1384489) (lf 1384489)) (node (lf 9445602264933327044768) (lf 8559928836122088685576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248952553) (lf 108862389141536) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 1071961176664227982) (lf 135798813589512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045589) (lf 81371108376588) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114833147) (lf 17180917828) (lf 17114833147) (lf 17114833147))) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (node (lf 2023575) (lf 135799619026964) (lf 2023575) (lf 2023575)) (node (lf 141302345490593) (lf 5903624714399380570126) (lf 141302345490593) (lf 141302345490593)) (lf 141303956119745)) (node (node (lf 122608365592731) (lf 8486529180390187106332) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021021) (lf 16577511494) (lf 139100906021021) (lf 139100906021021)) (node (lf 128108474212521) (lf 9932865556) (lf 128108474212521) (lf 128108474212521)) (lf 3326257))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 15637815465) (lf 9371954905720602493000) (lf 15637815465) (lf 15637815465)) (node (lf 127008023044231) (lf 720650714417987592) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056403) (lf 9445804910420125663264) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840616371454885892) (lf 105564391079976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524526761) (lf 12013043724) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553853078) (lf 87967104499724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754468946108) (lf 140750776959046) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 51129505521691) (lf 139654889193596) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 1071955127940530202) (lf 12953526441) (lf 12953526441)) (node (lf 15638241507) (lf 96766553096206) (lf 15638241507) (lf 15638241507)) (lf 3383707)) (node (node (lf 106113677910173) (lf 8855464068462118993960) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592315) (lf 884787) (lf 4362592315) (lf 4362592315)) (node (lf 909419) (lf 720660608948895770) (lf 909419) (lf 909419)) (lf 3375425))) (node (node (node (lf 9740205152082650513412) (lf 3539321) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288702989) (lf 9372081013107238862932) (lf 3288702989) (lf 3288702989)) (node (lf 15638012041) (lf 891787500258377736) (lf 15638012041) (lf 15638012041)) (node (lf 16712114389) (lf 1071953475720151088) (lf 16712114389) (lf 16712114389))) (node (node (lf 5838675991) (lf 131952938975276) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 130853897093132) (lf 483379) (lf 483379)) (node (lf 12839492374438441861204) (lf 108856349327372) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445881521099733975230) (lf 140752387571806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51131384569869) (lf 8855473066865280729112) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 98417028988960) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076870067985174806694) (lf 78072574083086) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223)) (node (node (lf 811043) (lf 9150449846254446313516) (lf 811043) (lf 811043)) (node (lf 17114325167) (lf 130853897093212) (lf 17114325167) (lf 17114325167)) (node (lf 62129856700463) (lf 1153006175592677402) (lf 62129856700463) (lf 62129856700463)) (lf 3408201)))) (node (node (node (node (lf 548883) (lf 3342685) (lf 548883) (lf 548883)) (node (lf 1026919682631073924) (lf 8855247898978539700270) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 141300197728441) (lf 1153057310265835630) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856913457) (lf 792721502595579936) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1215997190170861574) (lf 102264782405656) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318524477583) (lf 806229004821676040) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 1152996279988355080) (lf 6107603027) (lf 6107603027)) (node (lf 136905641238713) (lf 8560289152679581302844) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88520954929289) (lf 131954281152576) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 1112477078823108628) (lf 1564857) (lf 1564857)) (node (lf 139653010940062) (lf 122052099670028) (lf 139653010940062) (lf 139653010940062)) (lf 70926621089889)) (node (node (lf 88521357615247) (lf 7379535384781250838556) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 108859637678148) (lf 33538661785629) (lf 33538661785629)) (node (lf 62129453998121) (lf 7305757411287486660628) (lf 62129453998121) (lf 62129453998121)) (lf 3408169))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 9150593972437638709312) (lf 57727649128457) (lf 57727649128457)) (node (lf 680003) (lf 81372987424776) (lf 680003) (lf 680003)) (node (lf 1153054011731804336) (lf 122056528871456) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10134659219) (lf 125354795368476) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 1044933528968298504) (lf 35737416622121) (lf 35737416622121)) (node (lf 134154714497172) (lf 792718200033984524) (lf 134154714497172) (lf 134154714497172)) (node (lf 2072701) (lf 130849266434116) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3825639465) (lf 846775146571595802) (lf 3825639465) (lf 3825639465)) (node (lf 7181475939) (lf 81373390077966) (lf 7181475939) (lf 7181475939)) (lf 9482770506746634698944)) (node (node (lf 1318945) (lf 9372062967922403770396) (lf 1318945) (lf 1318945)) (node (lf 106115557073053) (lf 135802974470214) (lf 106115557073053) (lf 106115557073053)) (node (lf 136904835670185) (lf 130851816718356) (lf 136904835670185) (lf 136904835670185)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222793) (lf 8855473093253559795784) (lf 101716705222793) (lf 101716705222793)) (node (lf 126458200121478) (lf 8191147077034557440008) (lf 126458200121478) (lf 126458200121478)) (node (lf 1728691) (lf 96763197816880) (lf 1728691) (lf 1728691))) (node (node (lf 99516339626131) (lf 131952670539816) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 417804) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869851) (lf 891809487940616204) (lf 6241869851) (lf 6241869851)) (node (lf 70927023726687) (lf 1153030364848685126) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 33537051025421) (lf 8486258962213521129496) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622825) (lf 891811143248035872) (lf 16711622825) (lf 16711622825)) (node (lf 61029942616135) (lf 103363622961166) (lf 61029942616135) (lf 61029942616135)) (lf 3326217)) (node (node (lf 123708011454623) (lf 9150666016837537234984) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 15972810803) (lf 4228341791) (lf 4228341791)) (node (lf 59930565189677) (lf 96767358402586) (lf 59930565189677) (lf 59930565189677)) (lf 3178821))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315234829) (lf 9298240000213807661152) (lf 7315234829) (lf 7315234829)) (node (lf 745539) (lf 127552476479496) (lf 745539) (lf 745539)) (node (lf 16980549813) (lf 103361341325372) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 98967723868206) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 806232303759261710) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441811996) (lf 127550328700940) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023841401) (lf 15972810860) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 103914654638229) (lf 8486258964412544385052) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 891811144321777712) (lf 1548349) (lf 1548349)) (node (lf 57731273498697) (lf 9445777878926756741134) (lf 57731273498697) (lf 57731273498697)) (lf 3277077)) (node (node (lf 12148088995) (lf 8855337969871575646252) (lf 12148088995) (lf 12148088995)) (node (lf 35738222010401) (lf 1112516666208354398) (lf 35738222010401) (lf 35738222010401)) (node (lf 110621361578709332567834670) (lf 127553684439066) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 9297996781644673400884) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 9126903816) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084186161) (lf 8560136014899087638560) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9961593105864873598982) (lf 131951596797976) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403519221903) (lf 98415418048520) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 720657306387382284) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 1044943972181000260) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349897) (lf 116561655005256) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564851) (lf 12013699092) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 140746079043596) (lf 70925010329693) (lf 70925010329693)) (lf 116061638510497148659695712)) (node (node (lf 122606352326807) (lf 8855301932278463594524) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919622172) (lf 2023492) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108608659657) (lf 8781496937186935144468) (lf 128108608659657) (lf 128108608659657)) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3260781) (lf 1006706695) (lf 1006706695)) (node (lf 11879653543) (lf 9298239982621621616704) (lf 11879653543) (lf 11879653543)) (node (lf 11953940559313576148996) (lf 9445399573259522048008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007267) (lf 140748226822176) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 1071955126732570632) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641372183) (lf 10334978060) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926889492541) (lf 127550597431364) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86871888846994) (lf 138553498501216) (lf 86871888846994) (lf 86871888846994)) (node (lf 8120705081) (lf 16577151002) (lf 8120705081) (lf 8120705081)) (node (lf 15504007331) (lf 6936669404126758780942) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 35736342732825) (lf 8264925063722461151272) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100905971885) (lf 974940) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150634525732254580904) (lf 1153002877057990676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123400) (lf 9372026963314640552008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 8191201120230085984264) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121131061) (lf 11811913776) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822122132367603810436) (lf 102266124582956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607913) (lf 12013240332) (lf 132504104607913) (lf 132504104607913)) (node (lf 53332555817045) (lf 96764271394828) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358985951) (lf 14898937948) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33537319477269) (lf 7822284261949826400280) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638710399003) (lf 10738393120) (lf 34638710399003) (lf 34638710399003)) (node (lf 128108608643271) (lf 1152999578522910734) (lf 128108608643271) (lf 128108608643271)) (lf 3260685)) (node (node (lf 864779649745649816) (lf 8855220876281263800364) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 17180917811) (lf 12953575611) (lf 12953575611)) (node (lf 13429734148749317144620) (lf 846761398515499034) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293509))) (node (node (node (lf 756688309476966532) (lf 3441023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723149) (lf 9372081019704308629600) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 999873890375925768) (lf 6375989319) (lf 6375989319)) (node (lf 9298276040562678857908) (lf 8191246184813662093372) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671546503) (lf 131953073193006) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950966136882) (lf 98415820701710) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 69825498701855) (lf 13288128524) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808625) (lf 127550597431388) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 103364831715476) (lf 6862963500321660567580) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723839311931) (lf 1044933531652653104) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454243881) (lf 84672327663636) (lf 62129454243881) (lf 62129454243881)) (lf 3490073)) (node (node (lf 15369412771) (lf 8265105209906579554348) (lf 15369412771) (lf 15369412771)) (node (lf 35737953509409) (lf 127551335661672) (lf 35737953509409) (lf 35737953509409)) (node (lf 140203907735727) (lf 1044919782925369370) (lf 140203907735727) (lf 140203907735727)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (node (lf 12148121733) (lf 9371972904725949218860) (lf 12148121733) (lf 12148121733)) (node (lf 106115691421857) (lf 1153049059969204328) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144046262788341934) (lf 9445732849527552720922) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 900812294652502148) (lf 16107044931) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449485359) (lf 9298276037806919712880) (lf 7449485359) (lf 7449485359)) (node (lf 7449731087) (lf 999873891315466248) (lf 7449731087) (lf 7449731087)) (node (lf 2040055) (lf 12617351228) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768329) (lf 116560312827956) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622741) (lf 16577052686) (lf 12416622741) (lf 12416622741)) (node (lf 105785658228184424664121374) (lf 1153030364848504844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023611969) (lf 8781695136252470034526) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 18144022421519) (lf 7084333436405832597532) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 16577429564) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227529) (lf 87970862596116) (lf 62129454227529) (lf 62129454227529)) (lf 3293467))) (node (node (node (lf 89070240841860) (lf 3391845) (lf 89070240841860) (lf 89070240841860)) (node (lf 11745419399) (lf 9298059835337991585850) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 7305550239107557474312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248952559) (lf 87968178536480) (lf 17248952559) (lf 17248952559))) (node (node (lf 95668115988614) (lf 98966515908636) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071953480082833550) (lf 12013600776) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51132995624981) (lf 9932275724) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615707) (lf 15570108484) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278472) (lf 139651399532616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023615) (lf 1044916485397217300) (lf 2023615) (lf 2023615)) (node (lf 1585337444088922144) (lf 1153049056546455564) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141304224751857)) (node (node (lf 122606218076311) (lf 9150593952646429409308) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399665325) (lf 13288128563) (lf 103916399665325) (lf 103916399665325)) (node (lf 136905372803301) (lf 108861583835156) (lf 136905372803301) (lf 136905372803301)) (lf 3178801))) (node (node (node (lf 2617368583) (lf 3244399) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 9150539933640156676168) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 8559982879317617229832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 1044923081728786464) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 139648580960286) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126824) (lf 98417028366348) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122609976533143) (lf 846764694902669324) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224768189) (lf 127556637229126) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1112516661644951578) (lf 12416622761) (lf 12416622761)) (node (lf 64328745918533) (lf 8560009904213916385294) (lf 64328745918533) (lf 64328745918533)) (lf 3318163)) (node (node (lf 10625756967207516225564) (lf 8855337967672552390696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401632412) (lf 15570722920) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255283307) (lf 9445804903823055896596) (lf 8255283307) (lf 8255283307)) (lf 3277117))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966965354530) (lf 8855464092651374805076) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15638012103) (lf 891787499184635912) (lf 15638012103) (lf 15638012103)) (node (lf 7852433461) (lf 140749300564016) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910035) (lf 123156845821996) (lf 1677910035) (lf 1677910035)) (node (lf 1080969475564880040) (lf 135805256138764) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332555767837) (lf 103360267517964) (lf 53332555767837) (lf 53332555767837)) (node (lf 140203773386943) (lf 127558247841886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33537050976269) (lf 9298113859841822457880) (lf 33537050976269) (lf 33537050976269)) (node (lf 8254873627) (lf 1044933530578911264) (lf 8254873627) (lf 8254873627)) (node (lf 9076870068535266394278) (lf 9530343438) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244303)) (node (node (lf 1008911880453062808) (lf 9297996777246626889772) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 135805256138844) (lf 12819325087) (lf 12819325087)) (node (lf 62129856929895) (lf 999883785980379162) (lf 62129856929895) (lf 62129856929895)) (lf 3293511)))) (node (node (node (node (lf 286727) (lf 3244381) (lf 286727) (lf 286727)) (node (lf 1026915284316078212) (lf 9298276000423524368428) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 141300197744801) (lf 135805658841196) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084202605) (lf 792721499911225376) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1206988891270258692) (lf 92369177608216) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 4228243471) (lf 135798812934152) (lf 4228243471) (lf 4228243471)) (node (lf 16175079625) (lf 8781695088973470040072) (lf 16175079625) (lf 16175079625)) (node (lf 13872528070710259515448) (lf 1044938474623041596) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 109964048269376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516119) (lf 1071955127135223822) (lf 516119) (lf 516119)) (node (lf 140202699579551) (lf 884748) (lf 140202699579551) (lf 140202699579551)) (lf 70926889525345)) (node (node (lf 52228882915343) (lf 7084360458003596869660) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 1071960077420576828) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731139051561) (lf 792714904452071444) (lf 57731139051561) (lf 57731139051561)) (lf 3211553))) (node (node (node (lf 1409392645) (lf 3424615) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 9298113881832055013440) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602263833815416992) (lf 5903624711100845686792) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141303419314353) (lf 8560181050895361425440) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5570207763) (lf 116558702215196) (lf 5570207763) (lf 5570207763)) (node (lf 1450033) (lf 999897532694511624) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 1071938082556772364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980598971) (lf 122052099670084) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404224882845128286226) (lf 139652204838996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9076653869361316282518) (lf 1071955127537877012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 17248821409) (lf 6493920524759159963662) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700960)) (node (node (lf 122606218043535) (lf 9150611967044938924060) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138605) (lf 1044943977214443590) (lf 106115557138605) (lf 106115557138605)) (node (lf 136905372803273) (lf 122055723565076) (lf 136905372803273) (lf 136905372803273)) (lf 3375413))) (node (node (node (lf 10134560903) (lf 3441009) (lf 10134560903) (lf 10134560903)) (node (lf 12416524425) (lf 8486529204579442917448) (lf 12416524425) (lf 12416524425)) (node (lf 126458200129735) (lf 7305703361494888349704) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056371) (lf 103365904662576) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840616371656237060) (lf 116559507521576) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 16576446476) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376104027) (lf 1044923081459761164) (lf 6376104027) (lf 6376104027)) (node (lf 139105000128700) (lf 1044943972181180486) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15944730714125) (lf 7822122132363240767512) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 1112519960179884058) (lf 12953526425) (lf 12953526425)) (node (lf 16443580645) (lf 8191147080333092323342) (lf 16443580645) (lf 16443580645)) (lf 3178761)) (node (node (lf 123705863954589) (lf 9150611973642008690728) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592303) (lf 1466476) (lf 4362592303) (lf 4362592303)) (node (lf 1007723) (lf 8560009910810986151962) (lf 1007723) (lf 1007723)) (lf 3440961))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7315267629) (lf 9371972933313251541088) (lf 7315267629) (lf 7315267629)) (node (lf 127556839325832) (lf 9445624753240890982408) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712114357) (lf 8560289146082511536176) (lf 16712114357) (lf 16712114357))) (node (node (lf 84023517438318590189256710) (lf 136350985551916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 417827) (lf 135805658841100) (lf 417827) (lf 417827)) (node (lf 12839366271999406669852) (lf 557068) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445881518900173848766) (lf 15570141288) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521223397525) (lf 6420223628153316507676) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 1112519960582537248) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1908841) (lf 1152999578523107342) (lf 1908841) (lf 1908841)) (lf 3473683)) (node (node (lf 1368227) (lf 9298023798844391161900) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 140746079043635) (lf 17114325151) (lf 17114325151)) (node (lf 69826438291535) (lf 108861986488346) (lf 69826438291535) (lf 69826438291535)) (lf 3457353)))) (node (node (node (node (lf 548899) (lf 3162463) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 9150666020136072118318) (lf 2751782947) (lf 2751782947)) (node (lf 106115557105825) (lf 666607512983797768) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084202545) (lf 8781442900588476366880) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1216014782356905990) (lf 105563317338136) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403519221927) (lf 806232303356608520) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933395) (lf 9445804897225986129928) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185273) (lf 8781695117560772362300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88520954912905) (lf 136352327729216) (lf 88520954912905) (lf 88520954912905)) (node (lf 1515687) (lf 81368424275988) (lf 1515687) (lf 1515687)) (node (lf 1144037465621446814) (lf 127550328897548) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089857)) (node (node (lf 105014166282395) (lf 8855274910680699322396) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 557107) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500509225) (lf 103364025614356) (lf 66527500509225) (lf 66527500509225)) (lf 3457321))) (node (node (node (lf 1122437) (lf 3178861) (lf 1122437) (lf 1122437)) (node (lf 10920940896786848227366) (lf 9298167925027583557696) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 55531042054213) (lf 666607517815701512) (lf 55531042054213) (lf 55531042054213)) (node (lf 111830139851395718072385586) (lf 127554087092256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 1112516660436992008) (lf 62125695688745) (lf 62125695688745)) (node (lf 16376307860) (lf 846761396367736844) (lf 16376307860) (lf 16376307860)) (node (lf 70926889607261) (lf 140746079043652) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 87421711769747) (lf 126458870415456) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 135800021352474) (lf 8120639541) (lf 8120639541)) (node (lf 6778806307) (lf 8559955861018387841038) (lf 6778806307) (lf 6778806307)) (lf 9482770504547611443392)) (node (node (lf 35736342749209) (lf 7895981169550786134046) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472877) (lf 1071965574978715718) (lf 139101174472877) (lf 139101174472877)) (node (lf 9150666052579048063176) (lf 140747421515796) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 128105521225897) (lf 9150620998433449492552) (lf 128105521225897) (lf 128105521225897)) (node (lf 1646665) (lf 792708308456046600) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 1044931877553078320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86321931657349) (lf 136350717116456) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 1466380) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087635) (lf 11811553292) (lf 6376087635) (lf 6376087635)) (node (lf 69826438225983) (lf 8781695123058330501190) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 51129237069837) (lf 8855193843688383250456) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 1112497970349654048) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563847118798886) (lf 8560136005003482988558) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178765)) (node (node (lf 123705863938201) (lf 9298239969427482083368) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341883) (lf 15973376110) (lf 8523341883) (lf 8523341883)) (node (lf 68727060930661) (lf 792718202986954778) (lf 68727060930661) (lf 68727060930661)) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350157) (lf 9372026976508780085344) (lf 33538393350157) (lf 33538393350157)) (node (lf 876611) (lf 9127690248) (lf 876611) (lf 876611)) (node (lf 16443547861) (lf 1153024867290349628) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 105564793733166) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 1112477078420455438) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 7248314380) (lf 1826911) (lf 1826911)) (node (lf 70927023841393) (lf 17180917868) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 87971467575444) (lf 8855193845887406506012) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738222026805) (lf 12013928496) (lf 35738222026805) (lf 35738222026805)) (node (lf 57731273498665) (lf 1152999578523238414) (lf 57731273498665) (lf 57731273498665)) (lf 3227927)) (node (node (lf 15369314467) (lf 9298059827641410191404) (lf 15369314467) (lf 15369314467)) (node (lf 35738221944865) (lf 1071978769118249054) (lf 35738221944865) (lf 35738221944865)) (node (lf 110620845065368920025317422) (lf 10335649818) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 9298023803242437673012) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 999873890375270408) (lf 141300197695665) (lf 141300197695665)) (node (lf 13577380161132323209264) (lf 846764698124124192) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 96217938911367) (lf 138548666662936) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 891811141637423112) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 792714901499052044) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521933496) (lf 108858899480644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6789122479188201341064) (lf 125357748158536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466535) (lf 9933086740) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 1044957166320730124) (lf 53332690051105) (lf 53332690051105)) (lf 116061638501487749844697152)) (node (node (lf 105014166282383) (lf 8855337961075482624028) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714816837451367415836) (lf 12013240388) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 132506789404873) (lf 891794094777991188) (lf 132506789404873) (lf 132506789404873)) (lf 3244331))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 11342766217) (lf 9372026958916594040896) (lf 11342766217) (lf 11342766217)) (node (lf 11953940565910645915652) (lf 6493947543058389352456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2007251) (lf 999887084515459104) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 139648446742556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 1153057303420731400) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 84668569567244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889361469) (lf 1071984262045827140) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 102265185861787) (lf 139653010145376) (lf 102265185861787) (lf 102265185861787)) (node (lf 3825541145) (lf 98416626204698) (lf 3825541145) (lf 3825541145)) (node (lf 126459139874978) (lf 84671925010446) (lf 126459139874978) (lf 126459139874978)) (lf 3219847)) (node (node (lf 53328528777241) (lf 8486285992607378423848) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905906333) (lf 2023516) (lf 139100905906333) (lf 139100905906333)) (node (lf 9150666052579047833768) (lf 8560289130689348747284) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3959791651) (lf 9298276015816687157320) (lf 3959791651) (lf 3959791651)) (node (lf 57729259970569) (lf 8560136001704948105224) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389566565) (lf 122057602613296) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957885309074) (lf 105564659515436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 16576643084) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 68725987057755) (lf 1071953475719790604) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304358887647) (lf 15570108508) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129505521685) (lf 8855301930079440338968) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124059) (lf 16577200160) (lf 4094124059) (lf 4094124059)) (node (lf 131407277777095) (lf 108861181181966) (lf 131407277777095) (lf 131407277777095)) (lf 3293453)) (node (node (lf 1008894837821505688) (lf 6862999537914772619308) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 17181335680) (lf 12953575599) (lf 12953575599)) (node (lf 13429788193594314407980) (lf 8560136011600552755226) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342661))) (node (node (node (lf 900803497552822404) (lf 3178881) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12685025453) (lf 8855473108646722584676) (lf 12685025453) (lf 12685025453)) (node (lf 7449731143) (lf 1044909887320719368) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 8560181066288524214332) (lf 991351) (lf 991351))) (node (node (lf 14429708439) (lf 136351119769646) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337364) (lf 891811142040076302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825364451415) (lf 108857825738764) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023808609) (lf 1071984262045827164) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1302559) (lf 7084324429206577840156) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 98418102730800) (lf 33539064504365) (lf 33539064504365)) (node (lf 66527500755017) (lf 693635712649740308) (lf 66527500755017) (lf 66527500755017)) (lf 3522841)) (node (node (lf 12148121769) (lf 9371909854331165917228) (lf 12148121769) (lf 12148121769)) (node (lf 70922862469153) (lf 1071984266676387944) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203773452463) (lf 84669643849754) (lf 140203773452463) (lf 140203773452463)) (lf 3391829))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 286725) (lf 286725)) (node (lf 15369412741) (lf 9150666019036560490540) (lf 15369412741) (lf 15369412741)) (node (lf 141300197744829) (lf 1153049056546578536) (lf 141300197744829) (lf 141300197744829)) (node (lf 139654017630382) (lf 8781695098869074690074) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 147336437276676) (lf 1080947480969371672) (lf 147336437276676) (lf 147336437276676)) (node (lf 26941189316623) (lf 9372063014101892137072) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843401) (lf 8781650052977196253192) (lf 1843401) (lf 1843401)) (node (lf 2089207) (lf 130854501072956) (lf 2089207) (lf 2089207))) (node (node (lf 18143619751945) (lf 105565599039546) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058197) (lf 98415820898318) (lf 12685058197) (lf 12685058197)) (node (lf 140202833862871) (lf 753676) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889590897) (lf 9445777922907221852254) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52229017165847) (lf 7822203199355556839452) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860061) (lf 1044938479656304700) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 720657310414012436) (lf 62129454227497) (lf 62129454227497)) (lf 3326235))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 8855392020763685584954) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 78074452492296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419363505) (lf 1071944679626932256) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (node (lf 1071961176731410574) (lf 9127780360) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327672045637) (lf 81370034634764) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 884804) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302635262088) (lf 123159530176596) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1368215) (lf 1112516661242298388) (lf 1368215) (lf 1368215)) (node (lf 17248821471) (lf 140746079174668) (lf 17248821471) (lf 17248821471)) (lf 141304224751841)) (node (node (lf 105014032031887) (lf 9298167905236374257692) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 13289021510) (lf 103916399599773) (lf 103916399599773)) (node (lf 132506789388489) (lf 8560181044298291658772) (lf 132506789388489) (lf 132506789388489)) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 12416589993) (lf 9371900862525073948744) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 693629116653715464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023603) (lf 8781695102167609573408) (lf 2023603) (lf 2023603))) (node (node (lf 83417800140907063963435012) (lf 94569274638376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678124) (lf 98418102239244) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 87965493886988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 13288439878) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18143888236557) (lf 138555109113976) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 98416626335770) (lf 12416622745) (lf 12416622745)) (node (lf 13134604257418583777378) (lf 720654012952870926) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3326211)) (node (node (lf 10625756967207516209176) (lf 9150485872852442087464) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808193998979228) (lf 15570231400) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 893035) (lf 6936696432321592819738) (lf 893035) (lf 893035)) (lf 3309885))) (node (node (node (lf 9740061028098481635332) (lf 3473785) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 9298239993616737894484) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 8191246156226359771144) (lf 13490512009) (lf 13490512009)) (node (lf 16980582645) (lf 999895880608481328) (lf 16980582645) (lf 16980582645))) (node (node (lf 2080579607) (lf 125355869110316) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564863656) (lf 12013371404) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 68725987057693) (lf 1044938474622779404) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445881521099734106334) (lf 14899052638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237020685) (lf 8486529178191163850776) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 1044923082466983968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076843046387410583718) (lf 130851414065166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260687)) (node (node (lf 1335331) (lf 7379562415175108132908) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 12013371484) (lf 17114325179) (lf 17114325179)) (node (lf 62129856897071) (lf 1044919782925172762) (lf 62129856897071) (lf 62129856897071)) (lf 3342663)))) (node (node (node (node (lf 548871) (lf 3277149) (lf 548871) (lf 548871)) (node (lf 1026919682362589316) (lf 9372062976718496792620) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 106115557171377) (lf 140749501890668) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946225) (lf 96767761055776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 94568200896536) (lf 1171471) (lf 1171471)) (node (lf 7449468943) (lf 806222407751811080) (lf 7449468943) (lf 7449468943)) (node (lf 16107962568) (lf 9445777875628221857800) (lf 16107962568) (lf 16107962568)) (node (lf 13872496543863466164280) (lf 103361341521980) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88520954929301) (lf 116561118134336) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123072213014) (lf 1153019920428040206) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139653010940118) (lf 15972810764) (lf 139653010940118) (lf 139653010940118)) (lf 70926889525313)) (node (node (lf 86441664369572614550765582) (lf 7379508363183486566428) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738221912093) (lf 1112519962461585468) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642313) (lf 8560081965106489327636) (lf 66528037642313) (lf 66528037642313)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 9371900858127027437632) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 6493920521460625080328) (lf 565315) (lf 565315)) (node (lf 16175145137) (lf 9445624766435030515744) (lf 16175145137) (lf 16175145137))) (node (node (lf 1812127763) (lf 117658213859356) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 999873892053663752) (lf 26941189365801) (lf 26941189365801)) (node (lf 16376307922) (lf 1153002877057400844) (lf 16376307922) (lf 16376307922)) (node (lf 17114816699) (lf 127550328897604) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404368998033204142098) (lf 123159664394326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 1153019920830693396) (lf 1515577) (lf 1515577)) (node (lf 140752589668512) (lf 6936642382528994508814) (lf 140752589668512) (lf 140752589668512)) (lf 9482770506747171700928)) (node (node (lf 122608365592719) (lf 9150620974244193681436) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 1112516664597741638) (lf 106115557138589) (lf 106115557138589)) (node (lf 136905372803241) (lf 127553281785876) (lf 136905372803241) (lf 136905372803241)) (lf 3391797))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 15637881001) (lf 8855464086054305038408) (lf 15637881001) (lf 15637881001)) (node (lf 117661167575174) (lf 96766150443016) (lf 117661167575174) (lf 117661167575174)) (node (lf 1859795) (lf 846773494217146416) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657363) (lf 125355600674856) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 108863664209932) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 1153009474127265804) (lf 6241869907) (lf 6241869907)) (node (lf 140754468896956) (lf 108858899660870) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33537051025429) (lf 7822131139562495524888) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711688377) (lf 1153019921233346586) (lf 16711688377) (lf 16711688377)) (node (lf 134155989721314) (lf 8560081961807954444302) (lf 134155989721314) (lf 134155989721314)) (lf 3211529)) (node (node (lf 106113677910169) (lf 8855473075661373751336) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 974956) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930667) (lf 720660610022637594) (lf 68727060930667) (lf 68727060930667)) (lf 3506497))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094009357) (lf 9371981940512506298464) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 9127559176) (lf 745551) (lf 745551)) (node (lf 16980549861) (lf 12617023548) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 138550008840236) (lf 10268893331) (lf 10268893331)) (node (lf 417811) (lf 140749501890572) (lf 417811) (lf 417811)) (node (lf 12839492374438441861148) (lf 6174572556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9408965512754617893054) (lf 130857453863016) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 103914654638235) (lf 7084306414808068325404) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261234) (lf 1153057305031344160) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 62129454243941) (lf 1044913186124136462) (lf 62129454243941) (lf 62129454243941)) (lf 3490067)) (node (node (lf 1859747) (lf 9371810775139363586092) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 140749501890652) (lf 1581121) (lf 1581121)) (node (lf 69826438291503) (lf 10335518746) (lf 69826438291503) (lf 69826438291503)) (lf 3162443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 7084387492795500675124) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728433) (lf 792708304429219848) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084186217) (lf 103364830920736) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1216014783430647814) (lf 109961363914776) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 105015240155279) (lf 806241099449761800) (lf 105015240155279) (lf 105015240155279)) (node (lf 102157552558725185994768402) (lf 9529573388) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284712) (lf 13288128580) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715631349909) (lf 138551351017536) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 98416223354900) (lf 1515671) (lf 1515671)) (node (lf 139652943757470) (lf 7248510988) (lf 139652943757470) (lf 139652943757470)) (lf 70926620958785)) (node (node (lf 122606352326811) (lf 9371783744745506291740) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810909) (lf 1466436) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807456308923179341512744) (lf 846758099980615700) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522857))) (node (node (node (lf 1220741) (lf 3195245) (lf 1220741) (lf 1220741)) (node (lf 10920940896786378440712) (lf 9371954901322555981888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953940565910847266882) (lf 8559955857719852957704) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2023669) (lf 10738303008) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446959) (lf 98415418376200) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 84666958954508) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 1044957166320730180) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543145) (lf 891811142845382682) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 666610817424326670) (lf 15504023779) (lf 15504023779)) (lf 9482761497348356702400)) (node (node (lf 53328528793625) (lf 8264916051025648255006) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472861) (lf 753715) (lf 139101174472861) (lf 139101174472861)) (node (lf 9150666052579048063144) (lf 1044916484390486036) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3473779) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 9150666034429723279432) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 103363220307976) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389599349) (lf 96764271558704) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190661) (lf 95669054717996) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766697) (lf 974860) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255168603) (lf 96763197653004) (lf 8255168603) (lf 8255168603)) (node (lf 115457138711704186634616894) (lf 9445777909713082318918) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 51131384569883) (lf 7379472332187444281368) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 10737836064) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 108203214755541699262988326) (lf 9530015758) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195149)) (node (node (lf 123708011454621) (lf 7379481350381815316524) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 15972884590) (lf 4228243487) (lf 4228243487)) (node (lf 68726792429613) (lf 8560081968405024210970) (lf 68726792429613) (lf 68726792429613)) (lf 3227973))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (node (lf 59927477755949) (lf 9298276029010826690656) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 130851011411976) (lf 876635) (lf 876635)) (node (lf 16443547829) (lf 108864268189756) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671546515) (lf 109962840309806) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 806241099852414990) (lf 1466515) (lf 1466515)) (node (lf 69825498701911) (lf 130849266237452) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841377) (lf 140753461313646) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 103364831715482) (lf 9150341751067296202780) (lf 103364831715482) (lf 103364831715482)) (node (lf 35738222026797) (lf 16577331248) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642343) (lf 6936669407425293664276) (lf 66528037642343) (lf 66528037642343)) (lf 3375385)) (node (node (lf 12148121763) (lf 9371846803936382615596) (lf 12148121763) (lf 12148121763)) (node (lf 70922862567473) (lf 127550597431347) (lf 70922862567473) (lf 70922862567473)) (node (lf 110621361578709332567638062) (lf 130852219371546) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 9298059832039456702516) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 74774038544392) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419363561) (lf 891800691847757856) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10604372102) (lf 92369446043676) (lf 10604372102) (lf 10604372102)) (node (lf 131404458745999) (lf 891787500996575240) (lf 131404458745999) (lf 131404458745999)) (node (lf 117661972979858) (lf 846758097832804364) (lf 117661972979858) (lf 117661972979858)) (node (lf 1153058410315186360) (lf 1071965570347876420) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720660063086346376) (lf 126457259802696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466519) (lf 16577101844) (lf 1466519) (lf 1466519)) (node (lf 70925010329633) (lf 1071978764487606284) (lf 70925010329633) (lf 70925010329633)) (lf 141304359002361)) (node (node (lf 122606352326799) (lf 9298059818845317169180) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899516968988) (lf 16576643140) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506789404841) (lf 9932668948) (lf 132506789404841) (lf 132506789404841)) (lf 3260715))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (node (lf 15637749927) (lf 9298276011418640646208) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 84671522357256) (lf 1630279) (lf 1630279)) (node (lf 2007219) (lf 1044923081460252704) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 94568603549726) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 98415820259340) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631495) (lf 1044919782924828684) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366109) (lf 1153052355081388100) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 102265051635858) (lf 131956831289446) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120639529) (lf 135800021549082) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 53330676293657) (lf 8855301938875533361192) (lf 53330676293657) (lf 53330676293657)) (node (lf 7084401006900703232156) (lf 14899634270) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9150666052578913616040) (lf 8781695095570539806740) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 1342104577880981538) (lf 9372062992111659581512) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1477237857281687620) (lf 9127362568) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8389566517) (lf 127555160834096) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 109962706092076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8855301943827497320616) (lf 122057803939852) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725718605909) (lf 103358656905228) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304358887615) (lf 884828) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33537319477261) (lf 7822320290746845429784) (lf 33537319477261) (lf 33537319477261)) (node (lf 8254890043) (lf 98417028857888) (lf 8254890043) (lf 8254890043)) (node (lf 131407277777063) (lf 9530212366) (lf 131407277777063) (lf 131407277777063)) (lf 3326221)) (node (node (lf 8265006124671624773784) (lf 7084360466799689891884) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 17180917879) (lf 12953575583) (lf 12953575583)) (node (lf 13429788191944845590572) (lf 8781496940485470027802) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439))) (node (node (node (lf 900812293645844612) (lf 3277185) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12617908397) (lf 9150621013826612281444) (lf 12617908397) (lf 12617908397)) (node (lf 5302181903) (lf 74774039199752) (lf 5302181903) (lf 5302181903)) (node (lf 1040503) (lf 12617220156) (lf 1040503) (lf 1040503))) (node (node (lf 14429642887) (lf 139649654702126) (lf 14429642887) (lf 14429642887)) (node (lf 11363716797751741530132) (lf 9529876494) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 52232909938719) (lf 999907975236206604) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023808577) (lf 1153049056546455644) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 18144022454295) (lf 7822194192156302082076) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064504349) (lf 1071955129416925232) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500754985) (lf 9445426601454356086804) (lf 66527500754985) (lf 66527500754985)) (lf 3162395)) (node (node (lf 11611218053) (lf 9371954890327439704108) (lf 11611218053) (lf 11611218053)) (node (lf 96718788228421268288241712) (lf 1071984262649856104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139654084813030) (lf 1071941381092245530) (lf 139654084813030) (lf 139654084813030)) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3178845) (lf 548869) (lf 548869)) (node (lf 810742502202294404) (lf 9298239971626505338924) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115691323553) (lf 1153057309863182440) (lf 106115691323553) (lf 106115691323553)) (node (lf 1974385) (lf 9445777885523826507802) (lf 1974385) (lf 1974385))) (node (node (lf 147337511018500) (lf 1144037459110920259) (lf 147337511018500) (lf 147337511018500)) (node (lf 61026184060943) (lf 9372081028500401651824) (lf 61026184060943) (lf 61026184060943)) (node (lf 1974473) (lf 9445732839631948070920) (lf 1974473) (lf 1974473)) (node (lf 2023655) (lf 140750105870396) (lf 2023655) (lf 2023655))) (node (node (lf 31338296188937) (lf 109963645616186) (lf 31338296188937) (lf 31338296188937)) (node (lf 16443154581) (lf 1044933529370951694) (lf 16443154581) (lf 16443154581)) (node (lf 123710025162911) (lf 14898937868) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889590881) (lf 9445804950002544263272) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 34636831121423) (lf 8855220867485170778140) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977645) (lf 1112516663926652988) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500738633) (lf 9445453623052120358932) (lf 66527500738633) (lf 66527500738633)) (lf 3522847))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 8855337980866691924032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595480224) (lf 8190993954647226564616) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175194289) (lf 1153009474127560736) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 98415418245128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995510293) (lf 1044916484389896204) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833403) (lf 15972810820) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 98416223682580) (lf 2023591) (lf 2023591)) (node (lf 15101321377) (lf 1153052355081388044) (lf 15101321377) (lf 15101321377)) (lf 141304224751809)) (node (node (lf 122606218076303) (lf 9371954881531346681884) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021037) (lf 13288529990) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904835899593) (lf 9445624759837960749076) (lf 136904835899593) (lf 136904835899593)) (lf 3309873))) (node (node (node (lf 4764917767) (lf 3309935) (lf 4764917767) (lf 4764917767)) (node (lf 11879653513) (lf 8855446071655795523656) (lf 11879653513) (lf 11879653513)) (node (lf 127008023060679) (lf 87970057289736) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056419) (lf 9445777888822361391136) (lf 2056419) (lf 2056419))) (node (node (lf 83418980732527781374738436) (lf 95668786282536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333661736) (lf 103366105989132) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108003719927611542) (lf 10737680396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754468946164) (lf 130855172161606) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 33537319477275) (lf 139654620758136) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 135800021680154) (lf 16711622837) (lf 16711622837)) (node (lf 13134604255219359170628) (lf 792711604306575374) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3514795)) (node (node (lf 88521357631641) (lf 8486529186987256873000) (lf 88521357631641) (lf 88521357631641)) (node (lf 1564735) (lf 16577790056) (lf 1564735) (lf 1564735)) (node (lf 8255299691) (lf 87971265249306) (lf 8255299691) (lf 8255299691)) (lf 3350935))) (node (node (node (lf 9740205143286557491204) (lf 3506553) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094042157) (lf 9372026969911710318676) (lf 4094042157) (lf 4094042157)) (node (lf 128106595147913) (lf 8560181037701221892104) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712114405) (lf 1044931877553274928) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910023) (lf 126455380754476) (lf 1677910023) (lf 1677910023)) (node (lf 434227) (lf 16576774156) (lf 434227) (lf 434227)) (node (lf 68725718556701) (lf 1071960072789655564) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445881521099734106302) (lf 130856782774366) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51131384569877) (lf 8855464059666025971736) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559963) (lf 1112516662047604768) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076870068535266164902) (lf 140747018862606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293455)) (node (node (lf 319523) (lf 8855301941074556616748) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 16576774236) (lf 12819226783) (lf 12819226783)) (node (lf 69826572574767) (lf 84669643653146) (lf 69826572574767) (lf 69826572574767)) (lf 3375433)))) (node (node (node (node (lf 286739) (lf 3293533) (lf 286739) (lf 286739)) (node (lf 1026919682631024772) (lf 9372080991117006307372) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 106115557171361) (lf 1153052358504087662) (lf 106115557171361) (lf 106115557171361)) (node (lf 70926084202601) (lf 8560081971703559094304) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 43433863667727) (lf 98966247473176) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 1112467182413004808) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1071931485487726600) (lf 5839167571) (lf 5839167571)) (node (lf 141303956283625) (lf 1071960072789917756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 123158187999296) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515699) (lf 806229005626982420) (lf 1515699) (lf 1515699)) (node (lf 123160269340830) (lf 17180917772) (lf 123160269340830) (lf 123160269340830)) (lf 70926889394241)) (node (node (lf 88521357615255) (lf 7084387479601361141788) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311917) (lf 108863664209988) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 846758098370002964) (lf 66528037642281) (lf 66528037642281)) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 8855446067257749012544) (lf 31339370061833) (lf 31339370061833)) (node (lf 581699) (lf 6936642379230459625480) (lf 581699) (lf 581699)) (node (lf 17248952497) (lf 10738171936) (lf 17248952497) (lf 17248952497))) (node (node (lf 82814444134824463330082835) (lf 123155772080156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695688749) (lf 1112511162878771208) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295908500) (lf 720660604922314764) (lf 14295908500) (lf 14295908500)) (node (lf 139654890217658) (lf 7248511044) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10404369013426501156891) (lf 131955757547606) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543157) (lf 806241100657721370) (lf 4362543157) (lf 4362543157)) (node (lf 6913040483) (lf 666610814739972110) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171569856)) (node (node (lf 8191210140627843104918) (lf 9298239962830412316700) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472885) (lf 108863664521286) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506789159081) (lf 9932996628) (lf 132506789159081) (lf 132506789159081)) (lf 3424565))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 15637749897) (lf 9150611991234194735176) (lf 15637749897) (lf 15637749897)) (node (lf 126457260597382) (lf 792708307382304776) (lf 126457260597382) (lf 126457260597382)) (node (lf 1859763) (lf 11811717168) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190675) (lf 126455112319016) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783081) (lf 135802974158860) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 96761587040268) (lf 8255152219) (lf 8255152219)) (node (lf 2089087) (lf 1071965570348056646) (lf 2089087) (lf 2089087))) (node (node (lf 51129237069845) (lf 8412471985918548705304) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416524441) (lf 846775146974248992) (lf 12416524441) (lf 12416524441)) (node (lf 1892455) (lf 792711606990929934) (lf 1892455) (lf 1892455)) (lf 3227913)) (node (node (lf 123705863954585) (lf 9150620980841263448104) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 2023532) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478821) (lf 792718201376342042) (lf 68726792478821) (lf 68726792478821)) (lf 3547567))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315365933) (lf 9150666047623862812768) (lf 7315365933) (lf 7315365933)) (node (lf 876623) (lf 122054918258696) (lf 876623) (lf 876623)) (node (lf 16980549845) (lf 103360267583548) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 139649520484396) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 140754065293324) (lf 1482931) (lf 1482931)) (node (lf 12839492372788973043740) (lf 122052099473420) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105473) (lf 140753058660456) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 8412471988117571960860) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 98418102403120) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755045) (lf 8781695092272004923406) (lf 66527500755045) (lf 66527500755045)) (lf 3227925)) (node (node (lf 11611218083) (lf 8412616112101741101100) (lf 11611218083) (lf 11611218083)) (node (lf 35738356162593) (lf 140746079264860) (lf 35738356162593) (lf 35738356162593)) (node (lf 110621361578709332567834702) (lf 122056126218266) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 7379535397975390371892) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728417) (lf 846751500762972168) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722695729) (lf 846764697050382368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1216014783430770703) (lf 116558433779736) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131404458762415) (lf 1112485874110955528) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 693635708220506124) (lf 14430150867) (lf 14430150867)) (node (lf 9445854497302812360888) (lf 108857825738820) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094446217) (lf 139650862661696) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023609) (lf 9932529684) (lf 2023609) (lf 2023609)) (node (lf 1843297) (lf 130849266434060) (lf 1843297) (lf 1843297)) (lf 70926084087873)) (node (node (lf 88521357582479) (lf 8265006121918684200988) (lf 88521357582479) (lf 88521357582479)) (node (lf 95507501207548606221221916) (lf 974916) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 132506789404901) (lf 8560136008302017871892) (lf 132506789404901) (lf 132506789404901)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582280) (lf 9150666030031676768320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11953868501719538221060) (lf 666607518889443336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2056437) (lf 130852622024736) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 136349911810076) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 135798813720584) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 891797393312530444) (lf 52232641470535) (lf 52232641470535)) (node (lf 70926889492573) (lf 122053039210564) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 12013748250) (lf 4362543129) (lf 4362543129)) (node (lf 15369789603) (lf 8781316789903305113614) (lf 15369789603) (lf 15369789603)) (lf 3162371)) (node (node (lf 53330676293663) (lf 9371720695450234617886) (lf 53330676293663) (lf 53330676293663)) (node (lf 103915996946589) (lf 1466460) (lf 103915996946589) (lf 103915996946589)) (node (lf 8855486620552901755048) (lf 81371108966420) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3506547) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 9298239987019668127816) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 846751502910849032) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121131093) (lf 108863462883376) (lf 8121131093) (lf 8121131093))) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833321) (lf 2023436) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 1044931877552914444) (lf 6376087579) (lf 6376087579)) (node (lf 141304358985967) (lf 9445804931310846591046) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 18143888187405) (lf 7822194189957278826520) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 12013797408) (lf 1531963) (lf 1531963)) (node (lf 131407277777123) (lf 78072573886478) (lf 131407277777123) (lf 131407277777123)) (lf 3244301)) (node (node (lf 123708011454617) (lf 8486285994806401679404) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 16577839214) (lf 8523341855) (lf 8523341855)) (node (lf 13429788193594314408036) (lf 846761396904886298) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260741))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 9372063005305799114848) (lf 59926672416781) (lf 59926672416781)) (node (lf 1486246157188972610) (lf 140746616209416) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16443416757) (lf 891816086486958140) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429642899) (lf 126455514972206) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 846775145766289422) (lf 1482805) (lf 1482805)) (node (lf 53332690001951) (lf 140746078846988) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841345) (lf 1044957166320730204) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 103364630364308) (lf 6641602571436743295004) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738222026781) (lf 98418102599728) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129454243913) (lf 693635711039127572) (lf 62129454243913) (lf 62129454243913)) (lf 3473689)) (node (node (lf 15369347235) (lf 8855392013067104190508) (lf 15369347235) (lf 15369347235)) (node (lf 70922862567457) (lf 127555362193512) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507192058031) (lf 140747824168986) (lf 132507192058031) (lf 132507192058031)) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 9298023806540972556346) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1152996279987568648) (lf 141300197630113) (lf 141300197630113)) (node (lf 16175194345) (lf 10737975328) (lf 16175194345) (lf 16175194345))) (node (node (lf 11678113926) (lf 94568469331996) (lf 11678113926) (lf 11678113926)) (node (lf 855780697969049742) (lf 1112497968739041288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1744981) (lf 81368424022028) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 753732) (lf 8523849851) (lf 8523849851))) (node (node (lf 828750302635278484) (lf 131954818023496) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564839) (lf 135799618895892) (lf 1564839) (lf 1564839)) (node (lf 70925010313249) (lf 1153043558988234764) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537)) (node (node (lf 122608365609119) (lf 8855392004271011168284) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187757) (lf 130853897093188) (lf 106115557187757) (lf 106115557187757)) (node (lf 136904835915977) (lf 81370035027988) (lf 136904835915977) (lf 136904835915977)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3162479) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 9372062987713613070400) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848834) (lf 693629115579973640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2056439) (lf 87968178733088) (lf 2056439) (lf 2056439))) (node (node (lf 29139004497941) (lf 117658348077086) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681343016) (lf 98416625664012) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976631447) (lf 1071941381091704844) (lf 122609976631447) (lf 122609976631447)) (node (lf 68726792364093) (lf 13288308806) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 102265185853586) (lf 136355548954736) (lf 102265185853586) (lf 102265185853586)) (node (lf 8120639513) (lf 999897533902471194) (lf 8120639513) (lf 8120639513)) (node (lf 59930162520133) (lf 720654010268516366) (lf 59930162520133) (lf 59930162520133)) (lf 3252619)) (node (node (lf 10625612834976808796184) (lf 8412616109902717845544) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401697964) (lf 16577708126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7449976939) (lf 9445777882225291624468) (lf 7449976939) (lf 7449976939)) (lf 3440955))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 22541666164743) (lf 22541666164743)) (node (lf 1342130966160048162) (lf 9372081006510169096264) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1477220814650114056) (lf 74772965261320) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7852564565) (lf 11812044848) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957683957892) (lf 116559775957036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080961229026328744) (lf 135804584968204) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 51133398294557) (lf 891816085010481164) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304358756543) (lf 15972810844) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 51129505521677) (lf 8265096191712208519192) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341787) (lf 135800424202272) (lf 4228341787) (lf 4228341787)) (node (lf 128108608413863) (lf 122055320911886) (lf 128108608413863) (lf 128108608413863)) (lf 3162383)) (node (node (lf 1008911880453079196) (lf 9297969755648862617644) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 17181892736) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314358828) (lf 10335322138) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211591))) (node (node (node (lf 7379454317793297612932) (lf 3309953) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1071931485487595528) (lf 7449862223) (lf 7449862223)) (node (lf 974951) (lf 122058407919676) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (node (lf 12685090997) (lf 12013649934) (lf 12685090997) (lf 12685090997)) (node (lf 69825364418591) (lf 1044943972181000204) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023743073) (lf 140746079174748) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 18144022454287) (lf 8855211860285916020764) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 12616958003) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273269289) (lf 6936696429023057936404) (lf 57731273269289) (lf 57731273269289)) (lf 3195163)) (node (node (lf 15369347241) (lf 8486529189186280128556) (lf 15369347241) (lf 15369347241)) (node (lf 96718788228421268288241696) (lf 1112519965414375528) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957436235950) (lf 1153006175592874010) (lf 131957436235950) (lf 131957436235950)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p33738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f361a781229f9703dc26243318d0a0f9419846e98d0a1ba27e4c0b300453f1e033875f8ebe21ac3a547f78fee11da7e2c30507811a6634186989f870eac06b4f778d063dda3a7c85b0e9d1a76341869c9f831d8441ac86d10693d663418f589f7f334c7dec2711cbd21d61a98f5886cb0ba41b2487390ea21ca7ddc4d7031604b27dcc32108513ede3b087d390da1f4a7dac12d1f673c843a94fb19f6202127bbc5b11eed3ec621b8faf8eba1f1c3ed47638fc2216c3b147af90c61eba3ddc8750f753eb61f3829e9aef054c6bb421d843a15927d4c3db04360b3c14f4f418cf60ccc7d447ff8d060d4433285ad0d2d195e1f485fe867b19ec32b8f190d1a0cf43ff478f84660c347a0878e9f57152c106486782d2365a432c16719750bee17382fa8ff71a1435486e48e8f21c43fd410b8e8e042a1d7c2ef075e0d043388308867b21d442e4237867a19ec11b4793909a1e4a430c7cb10c621823a3c74710cd08de11b868d0f2621344324fa98d1a0be47d3c7ad10bd3e960a78cae9f4721b43c54fa18cda15347cfc6470d8d35d66ba81531b29200e401882d909a20b2427c6830cd60d1c34b47498e92213c3194f438a6a15923d6c8710f590cc635686e8845b0cc4173822d1e860bf23d8c7490f620c32413c875104d3e76084830d1e821dd27cdc2250bee159a7ccc68507d21ba4375864b1f2f0a4c195477982a605146c247478e8e1de27cac30504193e4e41388750f1d3e4613885c50bb53e3e43a87fe854b1aa437342a385460c7c1524f8d8ee2031a7c5c34f1f1303cc0904f8783d6089a3b8c7d70d9b21143b846c98d9a18dc364436b85e20daa78ec66f0d9510ae3418f1c824b1a1c11085390ac5047609283150239109e2158311084d3e1651a8a730e2629da7c1ca3715061bdc5424f818ce61532418c123033e0caa3a1c34b039a048a20dc41b08120caa2cac7d90b2a1d0c4184f7f906e1f5642d87d49efb0d3434e4f7b8d063dde1a8869c89670d241a781e0895f12bc31d84b29ebb18dc32484ac9e770d3c07981229e6b0d4434d4f3386a61a7278ec3530d351f7633386948a1703ec28583eb098a1924374479f810e1cfe161873b8eaa21b43d2473988b23d720f9c6170e81023e0478ef31e3a07cc77a85bf0e7231dc754873b1d92118c7bd8eef0faa182439f88370e811cee0f98ef508f63bcc754842d0b7e3c740f2801f0fba097c3cf87430fea11dc39d8d67013a3cec770479990d61e5a39dc1e51de63c740f98ef50b7e1f7412f87990e761d8423d873918ee00fc04a47dd83e63cd477a47399de607cc77a85bf1e3a023c229846908ca3bbc7648ea90c121544217847b0a821d0441988370e721cfc3ee87d50886000421c41f39de63c740f285c503e609fc12f87970e721d4c3e88f3318ee3aa40148ef31e3a3dda7bdcef3011e114c2318ea91dde3de62168541005210e2799cef3011e114c23484651dde3b24754842f0a8210e40168d0e83e73bcc2e28f1d011e079400f81f31cc63de463b84691dde3aa430b87411e6620ca7bccf79004a343a799c7391e653de60f98e631de63c7468780870ea61ce477985c51e3a079400f8f338f2e3ccc12f4f77810e343a3a0c5410bb10cb60828db283e7189c7798f1d0042007c5ef8d0f065a0c447bb82df049207cc3a04f7783fa3cb61718bd987be1802196cef31e3a2f7c196824903e607bc12287419dde1a7447588e50b0223a2196cef3003e027c6b385c51e3a023c22981e500362f645ee82e305be0fb413d8e871eee0cb420c834b1c7201e40ae8c77011200e401287530eaa1d643ad87390e761d043a18f2d0e9a1f0c41d828b0512019c0818105061a1ec43a487ab1dc21afc1ce85dd0cc20bf27bbce87084a3bcc2e28f1d011e114c0f280211dc23aa40b4842d005a02243a987570e721cfc3cb87d504c610dc1ab835b094e37dc6d9816b02793dd60b486bf01123dce2768f718eb23dbe422880c9edb011423e80929e670a047994f6b8e861e7a7b4c4391e9b3d343ea4f679e3e097a7b2c86d0f313d8e0228f61850e025278fcf1f0f313d7e35f85dc9ebb00fc0344f5b8b920a0c12f4f598cca1a627abc01f00363d5612a807c9ea70d2c2144f51897618cc4008f4f90e221427a6c73f0eae021a7a5c86b0fb93d2600f801b00f93d1e30685d89e8b17142ec4f43861a1eac7a0c8750f613cc622b8ec8811f023c6874f29848e01f2047cea9005a10b47988ef30b8a3ca40f28021003e021c3a987390f2e1fb4409825f04c609fc1ab809f1ace0a047318627091a18047708f41027e37dc1ad84d11d0e11dc13d808f11793d06367851702f6142477484810996140a79fc79710d61d4a798cf311de93cf62a08eee9e77132c2688ee9034e37da798c1e51e523bcc2e28f3504be1e5c39c87531e623aa279cc04501293cde127807c9e6b007c13f828d1e67027c6b34f319a1e3cbe01680869e5b1e5c3af80951e5711bc12f4f299e3a3bca793c7531e4b21ac3af4f2382220caa790c86b0ef93c7e43687609e3b09c46874f1b9076205c3ad481d903e207278cc48f09753c5e343821d065508060f9820100453c5611285689e273c4c5408585139d3c4e2b6857313a13c462b6857114a93c3e10e85629e1b03cc262424184a609041954f0b80ae1142784c52f0aa507f60f781fd0045) (ReplayFast.packedGroup 6 0x24a7dac27720053da6086811506553d0614c80a09e3300e404a4f1180aa028a784c0b301b1089e2ae822690ff1714140826090fb1444438c6ad07ca0db2436c2871e7121ae0c58fbb0012024a431c5bf050e17d242dc55b089d08fe11f82510655216602a809c90af00e43a98f250129215604a800b04bd1e3e012878e8b2b10b42ca483181de20c2302c63f0c09131e07984c690a700b47b4485180563ed2426c42d2085211632c8f40907f19fc7e8477982961de240fc67f1e11155633f85548aa719fc2a94437885a10da21dc42d087510d62168434887310b421c44bb8d0212ea345c6811e3119ee33d868a8d1b19ec34646d58cfa1b5221fc42f087d11162178444888710bc22147ef8ade3c4217cc2e705f10bf617382fc888310bc22047cf85e2406a3cac7cf0f291e1e3e787868ef71f3c3bd47c790c61fba3b6c8630ed900563e380148f431f1c3d047858f8e1e123b4c7c70ed11ed643687b48e8b207c3a247fd903e1ff2412c84d10491fae42687ea904721c4428481790e2208a3dec8710f79204e40b887e8f8b205c3e24495908a12523fcc84510f903ae42d80ea8e7b216c39e47e190b61f823b9c86b0ee51cde43587368feb21ac41f47f390d6204a319c8590c651fc642b86328fdf214c31947ed90aa18ca24ac7f9092911de3f984768f6f1fc423b47b58fde11da3d9c7f508ed1dce3f68476861b1edc186476d8f6a0c323b5c7b3061903ae3b980ea815f1dac05747458eda02ba00ac74500291cf639e80148e6f1cdc00a4ffd885a116c2a08029211d3ce623e8f3890eb1a0c43a421d8d0e08727e5c49b1f950a9634282a49f371a1c7cd4f438d0e3d0a285c6850a153cce3418f328fbb1a0c3ee4f7d8d063df279ac6831e693de622d8f788dcb1a14372436f85e20dba376c6850dd91b9e34286e68d371a0c34d46978d061a5a34ac6830d291bae34286ea81770bd405d430985de0c222b2c6870ac93c563438f148ad31a1c2b44f0f8d0e3c3a2b1c6870ac5159e34385669e1b1a2478644c58d121312264c68909911ffe3228ffc8e471c8c3ff4fb5829602a47da808aa1470cac08a830301ad42863e9874ca13f0a441954847902e211a7e7c5c504e23f3a84ec6d10be942460899090a137106484ac04b21294266203829705c5425e2a785b6a12b01341955091a1220362849c5bf0be91e3e7f9806706761e3a848c01d00f13e4e7c98232a11f10e4846cf7f0bb11d463e3875081070954040c081002e020a845c6bf09d93d3e01f8ff28f830c343198f4f0f651e763ce82b50f811e76236879c8423093419542098422006c104508980a60a6c04f508783420caa842c175113d095e12b832aa1070d4c39950819ed61e0a3dcc30d0f9e1ee280ec731203a1cca3bfc86d0efd3e8e01080dc90133e8c404507f8b7a16ec29a8568a0fb09f4108506b834e41aa83dcdc5198632cc0a48ce29b8b37140a2815f1bb1371670b81531b8941e6118806aa0ef1d343aac86d0ea941d6012904ca0e70fec7434e739cde1adc739507188f211f46af480d901a21143eb506f806a0372836c34903c541ae8238138a0d31afc2ed473b804a08c4043873b058d3fde0128ff6a0cf1cec16250658a7a0832831c0dd02ed3726024803100f132be21388a6828f32bc0ae814702c232ea657cdc902d205546574dc9999205446e450618d763b72302c6470aca181282fc917121e1bec489505d814217e4288505b8a3e13b282cc3f30589415e34987329057218c41547a98f8e1ea2824c01720914156098800f04c5414e24b8652a0a3092c08b8078a09f1a4c195504d84621ce2428c8510c651f0623687c0a097007c1055049803e081a823c01d0139411613f817b01411f061cc812f1e421f02821c02d0a823da2820c0ef1fa901b6488848b121501ae036800100d540fe07f81e0a07b0c84210503b8c463b223a1c0ef0e8540e63ac878d038940de78d808a8edf216c3b75035805600bc674477d8efa21ac3e8503384360a82806d0010a1e027424b900c86db0bc41b6503186a60caa804c19d1fd51e76804835b0f3a1e04097502f88160cac3498734a05b08a4106502b841a0c0c1954feb8a523faa814c6e30a21409e01981190496020a812c6390c8e1b2a811c27f2043188c80fc6db0c01407633286caa0371aac1b6479787321e5c43587c0a0331464276500988de402280bc79910654056089807a898f04541958651098d404e024809e8f8721143e1475d8f8e1d72808c0ff00cd1e36422878ca01f1e94162500d80a2131a805c689098d40261ad8260a00f012404e5005816604e2801c025010d400634486850a293ffe34486850a193ff618d864f0ac53fee31085fe9ff3092c03f45958b2a10e27fbc0850ea61d54435886d0efa1d34096800900d13fd634886529fe700940344ff1828a3f5c0548fb48f0321143c04fef8c4a18027f6c15104f202243a9886b0efa0d6c0974feb8db614427f4c6c30d8a194a7f3cfdf010d3f9613d82da9fc71afc13c81690bb63c6c044441d9076203a205c40b083a0caa7f0c2f505e6008a7efcf1b0bb53f76208832a8f3f0094118879e9fb71cd42fc872e8f4f205c3d34fb1805a3ec27eccf17089d3f5e015815701093f5603e807b069e047a7e9c19703360caa7e8c2171e113f3e015808b1e36176241dc8171075)) (q (ReplayFast.packedGroup 6 0x21865298573149d0ce638483390cf621841ff524b8d521ba280cc4cb2031481e0c584d7240e024a400c7570eaa1f544008438a49300040425225885e4892923c6db0c051e463de8790a48b0fac37652439e4e4752920c7731066176a91ec1e70432097a2a2c1e903ce1512400c03f0e9a1f7c033806908860cec40051e9807e132c8f451c5a38a40122a2c233247a151291fc19d03c1451e3109146a47b205c3c8523b80a2106a3e0c0270f8148e6012923782be021291ad0fb0e9504a67b287550b8a09c43da8089010e04a40028262a46711dc7b784e8a46305ac0ca9004a45f1a0c2da473d8e7a1d5a916c19d013948ae793911ea07f40fc0335229883e0b92913c17f0125489684385bf23d5488e01f913b804a44ea910c8350bb1487e78d8086a43b13443da521b8282078a90cc19d1e81485e0ce8510a42b00ac04352139e4a1e8a7fcc1171ff148462408189012d483e1408f250f323d8400591e0a11f10b42a08617211d48367928f6ca41709ac01c887f050248267b587670121481e3b487f69f6f00a423e84571f763edc21c5205834e4012901c0b10655480685a87b2a39b473406f4815902a14028ffc28323f147f630b8ffca3f703fc06e51f98b8a1fdc3c287a123b546c613591b0a3ef1d4403451f5835602728f9c01d01b947c60048064a3b7476c09651ef90761eca8f6c5c50ee547ae3f087b6a3d3133c266802908ae110403380e9086e10e42208443094a14bc7a851e78b8a1ed28f2c501096a11328f1c287012d47862e2826b04bd477e14091dd8b8a097a8edc00f04bd3d862418f60a3b3129c897880d221d475e35b851f09e147561468f38a3a70c9415051d18fae1f6c3668751239f031c0048066a39b127c21b46ad8d5a0f9437351cb903a1fc28e4c3ed05c5471e01c802f0f82428489751c587c604f2897c02f225d3d9e1468f66a30f062428d9186a3873dbc23b51c1a21e45f43b48810a083410403d51bf893e46f63ea8436a36f012484f823f236d46ee0bd9004a3731d7404551b7822e37228dac0fb09913d1e2df8f4680ff03fc03f42578486095a8d9c75d1fad46c62e281f2a35f135c8d6c47f0ee5468e02491a3234d427e04e909f013d46ae8af808aa3530a6c14e832aa34f012485351a5835606b419551a3813a027c08b810f213f0f9c84f51a180660124794519f8936402a887c51b221d46763a68755214912fe25f849ca33702d425e849c83f307e401151998f560be28cbc311035d46560c0919389ae04b28c8c3ed05b944ee0ab913b0f8112ee221844508f212ea857c05100a60caa843c47b215d3e4e0d290868ffb1ff43f84801842e3e4c41f4747891e12ec25587471001463e4388514a1f313440bf90f90259463608b9094a317007c10651898b8a09c41318f3f0111461e8be918583821d963c68764a30700cc03d518180b20caa8bec48122f945fe08e8888a2fb0624049517388aa45ca8bdc04508fa05fc0a2917981263c9c042517784e221328bac03900cd45ce016854122e3457c04247c1820a019a1b1c4430ec6024a1afc35f06c61f028b7c55b0b6d45b67d790baa2d71b343ac514b8cd6452a8b4c18b10a1459e8ae8f388cef035c33b80d8a2cb06748035163a11245867e99006a2bf3ebc21c515d8ec2456e3aa8086a2b309fc2a785fea2af09a42e4900322ab1d743fb515384d2400a40ac7b5102945462b1864d0989453e2408f18a29b08a4034453b83da156429d514b868e1a62070c4430ec63ce206dc0e10032036a8a4d077010d451e7a082992112066c0cb8fd3228b090420c82e2a28720a440b8544a2830644867513f806a082c01080d8a27b0f843e7513ba0ee021289cc165094e3ec2891c7531e4a448a89bc4a7018d44d67938f38a267002c22148558eb61d4c7b58f2510a944c679f8f5aa25f129c21b512da2461d843aa8088a2571d4c04551298e6a1ccc893c6a90dd94496308879e8a6b14d42b148258a8a20943f6512385023ce2890cf2b1e31447e241828d1e310c36416830ca23b3f4c04e80a100a20a54195511b813a01441955119892e131286bc48321ad445e3c08476a22b08c422d80692227428421b425b84b604c2888c4d10261443e26584ea9e470464791510d8fb6442e3ae8084a2133d2c3e850f3a1e64402883c00b0121437e01790dea20b013c03d51038db61432880c0a9029e04b287fc32b21fb03d407c8022a1f73c9404950f98f021d940494f679ece026287bc6b70c32177a87ac5cf09dd43ce3be90baa1e3156c22550ef8fa213443b950ed809e008a875c6b70c32176a874c3ed207d439e14090e50ec20252872cf650b8a0a043da801304bd438e22b8436a1b7436c12f50e1900e13aa86fc5d91efe42ea86ec2a31141436e3d087f6a1b3092417250d780723d8286ac41f03c1434e4118828a1a3160c2c28068a19f05ac80250cd8c92402a865c7530111432626587f6a18f015413f80a2a18b07ac01150c389a204ba860c41f0c4a0b8a85fc1650056022a85ec47509d93c260b58f08a177129c21d50b98db61cc285bc111047d428e01a90a2a16b211c2f950b19e421344858812ca167132c3b950b180221dca857c551088542b622190ab8be642a642387e2a14f00cc1238078a137101c84d50a5804a0212821c299013d406e12082e29fa3135c4284fbb8072) (ReplayFast.packedGroup 6 0x16fc30485d8a6df0124821536d874e44f29b5c0b3026d063e0c790cea6d30164862536781e6047a83dc14720f54d9610c85e5103d3cfe79f91dca6c70f8414f53618b5a3dea9afc727069a3d628c0c65923014d76123820aa6b7199434a535983ae0b929abc6a506c94d561f486ea8dab1bdc34fc69f0da94d4e1e083e106dd4d460a991f8a1f743ec85247ad8f5a0be212ec59f0bf904c63cc8f2104c2097423a800f02614c6e31590d88cab120c98d43398caa0ce2981c3e924953ece26893031f6602229a7d1711d511a9e35386d49bdf06246f7519d804a00e48ce80689f7b09a47de534d8a7a45c29a5c46310b54d1e3359346a68b4d1409651218ea63c943ad8f6b22414d261a38308a68f0d1c34d40e781ce4d1a3e1c7c30eb14d1e07280ad268b11b404953438c4e0b8a9a0d3411b8e054c7175341828a057c6f6533f8c8e15323bcc7791af2055c6e3533da67a35040c08d5ea67b062c0bf8e30a67709c4045512d84d244b299cc14f19714a162a08fcea0830f9c03d807d250a410408b821b06554cde36f819f0a211d8e3b19086a6233ccc7bd8080a61b4c44280508189a20d6c986908124a54cd61d88426a667057c044533185860cd4162532f82f64ada056c0ad01ca04b2964c03b25914cb601d8064a6570154011532985fe09341035213a602484c161532785020b0a822c4d106b64c340079044a4a717249294de780aa2164226817b096a14026d0ceaf1b4244046f35325892e03727fcc0331ff14c6e98d8094a647013c03e5321808a421a98fc299249948d60208183012539c691a806699e733cc1368e70a63b19dc25680d8a097005c825531b8ece211c2fa5319803e0494227531788f6110a855c47b2156110a424c7a110914c562329313809e113a988c8190ed2024a987c0ff0a2e07823c1c73f011111ce238801108e64c341ad87831ed6098a986c35b02aa04c2985c305040d4c2602a885aa60f05bc9025305847607ac103530382a604b2980c28101294bfe12382e4a59f172496752fd84524bee29e8208a5f3072c42c52f78d7e16fc7ef4555842e155297ac035060a083401082f303d6428a2aac52f0aa94bce1d986c89ff70a647fd52f1830e3eea8fec5c523f91ece13480868f031714137835b08ee1ecc3c08f6b0262003c93552ef89a20524096508b82c2146c265908aa08b3c843cc812f208a0972976c02d086d434e29785410b86434c40f51e589961fcc792851b22fa062401b91e4a5d712d494e523da47a207a221c03f08854ba6140879ea5cf09dc04352e59ef2150497052e3813a0784028805308154b863ec883b0bad4b7e0af910b89da442c408449d897a02e605c849ca5bb067442c52db9f66021296cc40d048a0b9296bd29501114606199867a80af015c8c052d590d61d4a969d0d71de14b460d3813ea59f1b442f752cd8c5a16f2965c03f08ae019a964c03d0f614b1e010801b01b93e8e01a8fa3041d12ae24784aaa58b0db409e52c3828a4992960c05508994aee1a58424a3e703cc805518b86420c440914fa7802e462a17ecfa705f9458601a80dd14a7008410649e3806247cc03c49e188fa49f2451c63d0c6a4582061c8891146030c45549dd850e0b0a4e2c66f0d8d25ee284897787d61baa1c8c38d07220e0450a438987120df44bb837312f50df61c4837706fa27724e0ca53138a15d44e049db807248d40344979815200ac95d8130871325e44ed838913c1277e96089eb13be0dcc4f152c1a58227841bf89dca5830de41c589daa57f3a94762845718e503b607880ed00453f1e01c8fc7012921ae7908f25090221aa95ecfaf011545c60169170a5771e043ac808aa57303d401152b780720242952c4f50d15288e022847d01310e561ca837d144526fe95289be9303174c4c04a538b1e15e452945918aee16342c889cea56b00b47a68436a5671a1c34285fca56300e403452af80ae113a956c03501ad4aae05880d6a22b00a488a4853885a214a2ccc5991e854aa65848f39175d480e01a80db01b20bbc90152a79ac63b946d791691be54a9695292a70b22160c4e552a7a54a27442c58a7ea54b16342c98587139126fe4df92a5149a162452a52a58b0a163c52749bf938627142c089bea1f700e487d87529fdf1b6c7f752a387360e6419782fca543069c803529f84ee18342ed529d82f6143a94dc15309a204b294cc17b03c14a5e0b29269252b3dc42755293809e1132948c04508854a3e2df860d050e17ca946c3e70541441e1358281058a1e943d18f651e4a441c8f0528b858a1e943d187551e4a021c0008090a513051413b8088a50f0f9c1f48510a50b03e4077807aa507013414f5281805a48da93fcf6f09e13f7e7ef808aa4fb0114220527b832a143a93cc6bf09dd44062689100a4ef20342775275886e49ce40684eaa36f06848db527183220272937c191200d49b608b830101ad49ae2e28262a4d300ac0b28084a4cf00fc2205265805a0212931c42d005a129c0b280850ea61d5c3ac87730faa3dbc87ad0f5087549861148ff28dcb1bac37283110c6e1a6292fc5f7044a158a92ec0231fc2087c195525b86a6048a92cc017003e083a92bc29d24ab066c050525385060982928c467009e216a927c7330e62199479a524d80aa027a430c861138a27042b789be90c321842c4857d1495))) (q (q (ReplayFast.packedGroup 6 0x44bc3b8942aa8f724444a183df0dd551e6033806928ef03fc11491608e37186428f871aa8eb12d493354738996479aa12c5c504de5092a38c155208951be3458803247951b69638206a8d717149c2527fa4fe1f5aa34c18109ae140aa33c56108a151962538e2ea8c702cc0d7471b87f61adc38d54618b8a09ac2ed545387e6514aa2fc49f22c1517624787fd0955516e017908ea8b316fc2ed54578dc21abaa2ac20d0042037aa29c28304ce0b12a28c0df0042083a8a1c52f2286154aa27c30322c151364118829107d512e1829160a3f7070405291faa8771b2c396459588f6165280bc617202d474e08b943a8b2b15442ca50b5876e08322cac5410c1a16fc21c908d0b2a1f6415690b486430c848e954498f324782a23c3dd07621082a22c64d0a99510e0f291dca8833d948ee543f85de0bcc10644b980064bba11dc5512821040617782f30c7a193c2a6820c81d7092c11d832a808f029c0238101097203aaa19c5c527bd41460b7813c835706ac8289432a87b03bc195543b86064ab282cc27520b150e67a59086a02f15042e2826b202e001484654378b7e4232a1ac4d102aa1e02a19d39f035d50c641d9420a02f46c480b91e0a85b0f8415041ab806601240d5942ca0a300cc02490511f2550462e49410a82f00cc1259416a18f0b140bd90c6a85f0084103542da0a20caaa15c149005204140549136a85309d48345047834e411c09f5427886613baa12c6b90bb5508e7e58022a84309ac7a2541b89a2506aa0fc27f249920260e2880909e117d614185f4a83b16fc3069240a83705242755419a70a201c84550e1a70a132c28d815b094e4382108c23d04213e1e2ae8f86a82f0c0c1035415906a1e92887c15b221d504e059816f2559443e253910e902b132c28d8814a51b2164946924ca8230a0c2f9540f82ba070aa06c51f07ee070aa05c04900663f82a04c04900aa11aa102c29501420f7417041f9840a07e21d7c209075e0b928a6c2ef05e6083a6e2c037229a412a0a3c1471b89501e0bc93c502e9500e0168153280650167b8808aa3eb01448fa540389a2054c27654018d0a1a240ce8514a7ff0c140b893fd88260f1288ec035223a082492c820f047209149f982f3223544761778303223a0c949fdc053213d4fe614a80a09d1f015442c8197213d3a26343868900aa11426fece8902a205a46fe4e899bba054c7474e17828205740ab8dc51d1248146ca4d7f9c2e05a40b28d7e9c2f385c0b18d84a4e7129c939912ea7ef125c25653f581163ebc21b53f3852a066c05153f189a2132c620477da25e1df488053ef9e1a194479153ed8832094c17253eb976e129c58c53e9822637229cad395225d4f9e6c1912f1c5d4f963438450a7c7057c88753e188f6499a9efc4d70ee54f761828fa3041203fc114806aa7b7082492c82d1013d46b626585c923594f663ab874f0ea63d2c23c8f4f0ae6110a9ebc03f27614f1e12293c6a7ab0bd4178813ca7a703d407792ac8f87069c04e439781161f0c1cb53d1849601e28ddc16f23754f36059816f27994f3e05993cd806a0c1406f53cb805a1eca9e4c19d014142ae2a890aaa78f0bfc10453c5816604fa9e1d3c108a1446e7e9911aa7831a2407d832aa77f0efc09a83c4a45f1a1c917509d88fe42729dec45508714e7e0878dc8a66f03bc84f52f781de047a967c3050411130607b84c0a4fb09e497b52078902481a87cc14921f143ce01790f2a1cb09ac872500d90b24032840c26721013ece0a98fb2872311fc967437d87220df28b4c4d722d125e60a5897890c7183443144c78d12131a7aac4691ea949b6013939ea3fb11f493e51398a524cda239c01308e5270613591fc8b2316444e050bb806249b23a2c42d227112561768744815f0bb405744318862125243fc26b10fd211601790ba85cf0b9c422536588d23d5a982c56d26c91b560199304879f0f3c36a529188fa4a42353c3d30d4d15562b98554a4b703cc92d53bb832a3faa41fc573107d423684684388e4b1c9443a4fcb8d123f2a9dcc2e905d6172413153b7928e245c3848948a76b104c1724f3780663cda9d9c5c927554ec622a9086a75f013c2328f28a75b452c2da53ab85d20bac1368262a7530fec16253a7849e02029d2c4cb0a014c760279014a223054c88844c181e6130498e53a38062044c784511185da0ba4888473d85da0bac016873d24c9195e32b85fca6bb00cc9ae535988d2020c316825526b21232064c2ed05ce00ac0b280c8a61700d4985516d805a45b493453a1885a3ec29cfc2ed05ce031608280c4a3b3056c8ec436782da0d9c0c98136a16f4e7c03d90b700f94e7e026804b1e4608fc040539d832a05b409c539b8a36132c94b539990221d749345015806240527b1c113214d1d8e022847d0ec63d8a794c0331e514e5e803928d20254e567d790bea7270d4c34c53918fa621029c7c0f30899033e0678022a71b00e48be4981a29616f24bfc98112fd21be26584ec8d831d2443786c0a71709dc426538988b608c48fb8f78a70f19a434a5075804a41d483b92e6a70b10bc26584790ee54e0e28486e8a7031164912537f899613ba9bec48123c94dee8978108a4fb115c93e530d8312120428d84cb26193cae1408f2b260147de8fb87daa6f318b42465377839e01ea9bac4cb23594dce22c9086a6e3) (ReplayFast.packedGroup 6 0x63c9188f5d06561ba4a9cc55d0c0554de5548aa704fe0a4c9978c3f02d6063ca9ac0b321453e5e08a810d1f2d54ce35c802d02d2022c3ac8f6f203231bc91891c918793e5e3169099154e2aa47cb832b0aba17fa617c56b2a6630bc801880110a6174c73a8463124130be62b9395185d54ce2b586b9148a400c400892108c654c68ca8da2948b30c4521d39518d929063168249213211a479b848d204e0204026804b0a4e044c0eb92b3095e0b8c7918f990c7a4fac34c8a4514821be4521547fa8fe4c2a400c02d100154be0a891c88333149c0cc552d8a4e1232a93c2712a4d54ae0898082aa531ae40b18fdea393022c3ad87c5265e0d6c13f91c90731549ea938d31272a3572a2cc60b28b1549e12e862d049236446b38d510d7200b46ae816901161d6c3ac883b0f8a3dbc80c8d5f246234eca90d4031f220d6c38b8398a86f182ca1b551982c6022a400c47d1001544e0168f4d0872539c29e8980aa03400c83b9174851f0a3c80153ad90a64ad429e849f275a4582967c27b259d53e635c81511fbd3646209950084bb5464a7c825d2a2609c46c852ff8d061a143994d91aa2e1194295862f083e00b412392ff05c609ec13f9521272a549c2a084390fa21f6c792875d011605040b481e303be044c0bd8a231b21549e13f8e812a4b4e54016816901161d5c3ea8437093e36b499793a31be1548620f862f048e0b8c13f92ff04f6545c232852b005a3b6c2a084390fb21f443ed8f6b1e4a1d74045814103be05ec51185c504c2548473b55238fb605048dc409982f60262a90c385290d53e631794f8aa3f48ac801551d9e4a447aa8dc7db0eba09c4801428f890600e43a987571e4a1d3c0498095051e019aa7cd51929f1487e016921ea9f30974a8d917704e2546420f852b29f231c27cbd0991f2d546ea8c951384e2544a0ccc19903c203cc287551988a6545e3179508aa2b16fc3048ffcaa2709744268d60aa2309ec9ff54fb84e23cba42dc62b0ab6216c95794fb0481543e241950d851a215642a808690b718ac42d550b8d7e500a12ec25d08a618aca84c52b091942ce24090b2a0e3021c3ad87531ed63c94838550788d21232838d4b701291f3e3e788710e610976138824920e218ac20f802d085a14ac24682e505c611a413d827f04ba31d46368c550b7e4e549978169186230f404592310ea64dd4637425d883e18ac295848d08d2118c016825d0db631b462a8c6118de17140b49385225554162339322a57b05a495e5443a8860832a81c53d290d540613d82e4a4fb05a493e54ff89ba1dcaa7ec25f04c2002c0f3835d00ce01a419d82330f2635742508b010fd9216e2ad885b0b764abc02c8693065653ee14b86dd0c0553e601680870ea63c943ab874f0072019c07f806904520784171817b04fe4ada147c0e507aa0a3c3c753cf88f22002997c35b02a204c48955071805a41c486cc271010d41c686c841f0c5614ac246825d0db6178422984630ad60aac01687530eae3c943a790711ab600e4124806705c603fc13f932f03c141c6016907110014366315841f279e099486c53cf8c5614ac2468453083e00b404393cf0ea61d5c01c8f250e9e3fcc033822901fe0b8c0f094f784fe05ec048425d84ba1cca9e7c62b0a5612342318d5b0c5614ac2468453005a10b46b28d5d272a34c4a7b87530fa2022c21b814102a605a424f8d3b279e3542a7bc5bf270a51f46af84d1246234ea2a5c54b0a92194a87ac02d02ca129c86f90f5217d47ee0af905aa1eb11d43ac8f6f0eae1f5487a505b8d6e416a8cad3951d7d06068ca818123f553d633e867f0bdd53ce22a8eeca9e336c471b92231d8d53be6e184a71e0153b61f681c4a9d73a2402a80311fc24102a74cefb1ef231faa09c3052825410602490132082401aa41c00b006e520aa73c02d08724bb4a2fc53d28bd53960a992bca9c7022c29e915ea907520c04f53259f964c9426252f582e24bd2a70c14b235e44aaa47c04927a200cc8b28e892816523aa6fc555079e17c2437c51b10dd53760248f36a9b70d6c09854d98b7e18243a053bd805a15049de5279894e132c93c41dd882e05b40ee54638162518aa6bc16529ab1adc7ef54d388ae3d3aa68c47927bd533e78d91b0a5b7051496d9194a99b07b401154cb867e1a32a64c2ef01b94ea630c93a88b8f171c26a8772a98f08942b35195828a4652a62c2ff06a91cfe39f92e6a987104439954c186820caaa5fc53d10a543ce26890f2a97b015422794bba49a089494654b9a35e1f42a5bc00b23b952d62df91aea967035c06d854b296302d42564ff58ca6152c7fa54af86ae1ac41e054ad8a9e480248cc4a7123152ae2e2908ca953027400e80d706820762a53c4d1094e053c27554a58606036aa51c6492943402c28a549f8d121a14289549da112495c17783412235526e12b8f230101526626b94978f6a21027fac32b04223fd42da54958d7e0554276549381d21a2aa48c39f074a078aa47d24d10b2066c7e9925d044a3f2c22853d1806604649e8548d87b6108aa45cadf15ba3f4aa44c3db0541521e21c8f7f0bb952162df9374892f125c78680d68f0f1e1c410548384fe47728f4c42d1e9647a43b95481834e143aa3fc021255951f62df847b0ee550ae2df847b0f693d4625284a11ea147460148105225e129c0ad91d08ee3)) (q (ReplayFast.packedGroup 6 0x104c7f248679302083212ec2992792495c959825d0c01177e3168469200e020c0e7848c84bb451c32586e88427097410982710bbe219c7708aa91e7a26ba554c9d308a63bbc22a8db3263a3b224e9ceef08b631da433c5df04e2084c229825d0c5a123428b852710ce4acca898ee113424d641238f29010609ec0199099003a073c0e98e87216e04e435f9403169926867988c7690cf084c229862d091a149c2ef827104ba219c4d08aa918ed26be85f8faf108926862168d671dd23bd48018483099616fc8aa48678bbe097477045df84e2084c22989a11662189c24685170a4e4acc62c86b72806177c30a8867048e3ca40409099003a01340e781d31e4604e45a04867885a32322efc21318b2114c246852704e209742ef82472622364404086c90226074c54189af13a605942c988668bbf10b4646854108b6177c6378c251066132c24091ec991b31c46b08ee30b8a46fa598c9a104e2084c62c86b7191a2cc4305861529e631d49d78ed29663084c13889a118b21adc6468453005a2cc412393af0102044c877854108aa43d46d150ef9dda36b42df94d696631adc0168c75166216fca6b8fdf02a630c49188c3c991b116c77690031e36516262ccc5918da4ebc63ccedb08aa3afa62cc45b1db5308e6118c5908aa318262ccc711847116c22b8ec2966331d46028c6e961f16fc90f85d8934309c4109845304ba18b424685170a4e09246c886c918b24264959951318f2323435b9403184600cc041952b216e074c25793eb27aa2c3c4d081631661308e2168c6f09961714a8e84332466120423c8c22991b114c6368033176e42da63cc42d08ae17149514c598426114c316848d04ba09246c886c90a4e09c40168aa9191a316463c4c8d991a400c35c89410eb2182c7b78edf21de3b9aa8ec4cb0bba20cc3b993850902308aa89c55b21e24abc2fe8657098a192437454ef8b7e53ba5a5cb4916960caaa77c6b70c1649f4a6b8d751fbd316663a802d0c1649f46028c5898f331fc2df86c918fe31e462b860b0da21ae4a9494f91fbe2a1c6198c3f028225ec802547f8c161b4484e8a67108210cc91052a39ab63afc8df8ec0a39312043b951bf8996400c2409154980b11fc60251bd8d6e5162877c1692031424613d82dc9e8b14142fe4d6b8fae1b340654c8d9aa23a1473e8e7f0902301223bc47718b73dbc2774c35806642da602c6b70b7e10b428c84cb26ea48cc419843322dd290632486c6842709c44268271042629046d693951db5300630a874093c730d49ca8c7a8f3743bc897467795662ac41954213948209741388d6b109a1e6c62d821310a630146008e870bc202f4155802d0a8614fc77e816901161d6c3ab87c50faa10dc1aec4a10d7e17147ef861b10961ebc951835d0f8d084e3cd8f4510a614f40168c5b0f36084c0a0816b01161d6c3ab883b0faa10dc24f867718e2044c1238f6313c60bbc1818f910c0e426484a8b8723922d0a33bc02d0282022c3ab87d5086e127c3a7875b10761e6c364803928f2213c7c889450e221c4c49c81d51229084e0168c5b0f3600d41098c710226091c7b19091003a0134025849f255a19dc21b82ef0fb220ec7c886072132428c434c6430959084e2a182ab005a10b401c90032a024ad43a9875701fe127c3a780db01b201a442780a506761cdc10982330f2a21a4364868d1289316e3cd82ab005a316c7438f07180230141478c8d051a549477e4c5b98b63d1635c86b71d15316e0168c5b028205ac045875b10761f14a2c8e931df654847024c5b9dda00d4016945918b620dc12391bf2121316e01685bf28b2182c41e8fdf0eba400c62d4d6b84e2097401691bd28fe150421c87d90fb620ec3ae808b1e8a3a1c0b48d6a9e8b18547a2547f948235828dec2710f3700b4209827b02e20c149fe83bd0d620d5c01a85c5290e14f4107802103ca037c131849f237a1e6a8cac3e1055145be2df860b0bad3eae2df86090bad219e4338db49ce300e47384f978d0a180a62dcc5b02d231ea784c301065530be182947e8037008400d80de948309c45204bdb85de0bc41de4a4382c605a46dc4a41aa4e097401682490c5a29045218aa917b631dc80195010ea603fc7a593ad2a26153c23192911d912f6e63b9003256a1d4ca8e94ee94870924316856b055600b42f08bdb148631dc8019501100203fc9d6855b1d91290e2f0856b1486400c42988010a7a30bc61cc46322dd30be8ca8da69487290c61c4bdb849218b484c84691e6e020402692b317b63c8a520c2490c5a3644a93825d0556290455486c9185e3c24a8f8c549e13182c7844c2f9d0a15ac35c8c752006248440084631d8d2aa6316824908d24d9401993af1e6e12348138081009a075c17182a9064641fc8a58fab0d312906124862d1b2215ac15585e10d9229045548f97185e31527cbc62d049236443648aa91e131ae44a04c2fa00620044a0891f0d6e118c73b4aa9948209243168d910d9217842b582ab005a30bc5548c552006540440080ff275a156c73a4aa9855618b41248d910bc21b245208c2f213200b435c8aa90072400ca808853256a24843ad875701fe14f424f87c50e9e4eb491794790aba167c17b8303240625140a0871307392aa635c8035148218b41249099005a54cc5538aa91f2e54dc17184191e1254bc61f4f099e12) (q (ReplayFast.packedGroup 6 0x4fcc14891a7132a09c49b7862f1552303c6088f22965718d431f8685287526563e785df042520de0b681d88f9f084c3e782992112495c92693c9106e189c2ff86010aca191c59586e8906f084c3e782991662545c86085a11ff51f3e04d8213106e1f3c92689951dea2cae2359516932b02840cd809f00a2014c9e4862d1bb6303c608914522351f3e109883704e20a4414a87cf132a107c295862f25fe301c12282c9223618f43278be90a9a4e5488e8b2a980f18bca8b841f052a0a4413f8d9108d614ac01692dd10b244a40c8899306a64d1c6fe81e3011605dc3ab87d529cd2656138883704fe084c14882950f9e026c0168c0f18223c1c649911b0a823de42e282450fb21f6c7fe94871ed61d743038261011636441c28e868f9f084c14a8291106e026c31682491b221f3c77a49938322065c5a5932f171a2e2c7e9483784e2026c109802d148620dc9e48993013e0284029819b180e3804122899501f214ac317827b25fe446c325924520393806109809b0142027c0298c0703224f24926842d13020b8c3178ed51e0a381c743847b216d301e20f8419132b300c6038fd29327084c41b93c904e2026c016842d0c5a02840c8819b1bb61bac124898105c60dac74381c918464cbc0a8835b1326179c4ca4ddb8c5a107ca84852b05c616c48944837805a09c4521809b042609fc1488295106e2aa45a1950908d614ac20f8213005a10b496e885902f606447018d911bb64cbc6fc84df1c01376e7488e8b1bb611fc26593509c0744a49278f350c6e1bb25a1c02d1806301c77e911b272a09146df8d91022a0c0c74392bd29cd2aa6109802d148616fc04d842d0c0e0b34168862f211a301c29e8aa9223a412c7828dbf013a53840c88e06948716fc2a08609211920de1098295052209243168d91106e1f3e20f95090a56118c97f87cf148644a4349911b0c961bb480e4a43852a0a440ce923f208e143c0ef84c702ed20de12482130c5a364414a829104fe09c404d802d085a3a1c5a18837265e308c0c8809d003a45042df802d1486022c3ad8f6b04c2365e1ab813e9847380c26f8dfe96874b74744846310b24b0424681971f96131497c86512146290c45444dfa35a05a489540f9883e18bc170409b842603e404d84df05324dbc5a144df8426026c22991a10426026c07c84df1687493461144df88a6308c14892dd10b20154960844f032e454204dc213005a137c9b7901304e2026c5a14bff8c1646fa26fc21301f21bbc26f82992112495c313924d279217fc30085650c8e1ba226fc02d04e2137c5a1cb430a821854a554b43842603e4377842d17f62ffc5a18f031b2e027c92680a100a63b4c0c88fd308f2381412284d713023f947494d9781f22ffc5fd8213005a09fc148829522360c546cb827b1d263bec99793951c0a36f4951c16b2a69365e10980f917fe2fec14882952236091420c85c5005a0b94303908d0a7a44749e38dbd2a523a4a5a1d2dd106d137e138821301f200b42df860b286e150404d93c9014206449c886ef042609c404d93c90142066c375809f00a6005c926802d286e150429e80f920964534122911b17e21b4423589f4813700b4a1b85410a7a182c10980f90dde10b414a931d28fe1bac04d82cd04f6137c36486b924fa2a1c3688ef6813709fc3058d97013a064404d8b430d7244749514d978dde412c92c82d1059e213c502c9e714121bf4502409b84fe16fc0c8819701362d0c88e94991b2d2d0e30585bf175a2fc45a1909d09ae50ac4205499a78e104c88e909f25460bbc17886b1077d51fe14a8291245a06742938017293e2aa412282c9229a446a98ec27f005a50dc2a0853d0c1616fc10980f9085a4b7442c8191263a4e4613d84df24fa53e46fc44df805a50dc2a08e911d1611fc26f531d90b2064474492dd0b7e447495186b1263a1ae46cb531d9d12104c9e38e8f05de0bc41df4d979d22376ca708d96a547182c2df94591fbe20cc3fa909d1b76052c70051bf88fe526484e50f5a7223de2877c859032e523a85bc4d71fcb05443c04faf8d72516279ec27b278d39e629e92ce969b548c21c40f98dde084c01680f90d6e2d34229862d0bbe2cc424685170a4e39e47448859249a4b0497c81910336065c0e8829104923f2c26282e51b22194413290a3280653bc6fa4e7998b2301463a8c8d88ae3b1a62ccc6f08ae3b025a6c0f90d6e1bbc109842d0c5a2cc41248d910d922d3462c88371dce132c7638e8508f217140b48773100e406262cc46310b212340c892f91bfa26725a6c2130c5a09246c882710dde1b2435b802d286e182c93e84df0a7a295c23d847f245e2aa42318e78906f067429393c923ea0a54288850f219a1b9a26fc6b7005a10b42df860b28b23f7c41988370ee61f5426f843684bb09ec36440f98dde084c07c84530c5a177c246852704ba2d0442c924d2582065c0e8897b04fe446412482e504ca3b7c76c85bf28fd2d0663684571d7d03e6377821301f22cc6310825c81f303e43058ede81f33b7c12482130c5a3644138802d286e14f49178aa916622d0404f82e30142005c02980f9080e1064a1f832a96831b4437786c9052a1bac54386b91cf92cc61098249005a09c4a1b853d0c5a48bc76c8aa9a45a067429393c923ea005c00f805320960a54a1f820d06560b2c1a281e09303) (ReplayFast.packedGroup 6 0x503c19593c1084a145c8818bf086bb0aac0168bfd06ba53a2580ce93170e3a4414c8c230141268617b8e7b175a3b4c0ae87cf0c4e0a6484490431daa0b8c02884091f0d24860168087256a214c2a1853f0ea61d5c3a787d5017a1ff42f48067020616fc7618bc5178212423fec02d010e1d5c3a792b5093e214c29e875b1ed6493413f94b7249a0a54148803500aa3f8482188591d12019ca3c80ff0606480c84f93c101a23c2c09280228bd300b404387570e9e4ad424f88530a7a3c1401a80bd0faa1d4c790875b1ed614fc2a1809b05562d8c5b28b6716c238642f48e2b007e51e418185c50ffa39147008299211239048d280a08ffb00b401f80671e96124407493e08bd3015442c924d02f609fc4d091dd1b9607947e4428f85960a3c7048d61007212ae89d8dac851f09c41658e09005a021c3ab874f256a127c429853d1e0a1d4c792875b0f8a0aac2558e811ac22f145e0815d00720a3c8be94791dda3b8c17b93470f9e3bbc36d85250e661cac1f686b1073912ae01680870eae1d3c95a849f10a614f4782875b0f8a20ec313862f095600e4a3c82f71d022c0477744ab9ade354c7d78d70859709c4429853d013618b4124922f095617a416587fd124253c414c9089208602841718017003e01441ee8a499f0e0832490c02d010e1d5c3ea874f0ea6214c29f8543256a54c42df8f4b005a00fc98b93e100ce44ec33f80e9162e12423fec02d010e1d5c3ea809b27cd0b2e124862d005a021c3ab87d508c6493496085bd11ba496c13d82cb112a4f9c0bc890b037222a22f4c4ab04e2214c29e862d049248bc01680870eae1d3c3ad87c5256a127c04d82ab006a3c14a1f85e70bd21ff44908ec71d0a00fc700815d28f23b9c17b830323ea1f3c84f8ef500a6106c195829505c5248642992b5005a021c3ab874f017a1d647b787d50ea63d2c3ad8f6b0a7e150c2df8921149200fc98b93e100ce19fc074849127662dfa524cf211cea3afc0ae908b208a3b046f58525034e481443e9406924300b4043875b1076248473a8faf1d91248601680870eae1d3c3a98f4b007e4c5c033854f01fe4eb2400c5d312411ff605e88530a7a18b4917802d010e1d5c3ea874f0ea63d2c95a849f0a7e150c04d85e916b22d547148e370b8a00fc24893e101d2019a2f4c2992112410c05082e3003a01443a183dd1f0e03722f3c249006a50fc316922f08c6015442c92c10b7a03ec92d944f213d12ae124862d005a09c404387531e96214c29e84ab100216dc2a785e90bce3fec01c92911685179e138862d0956200412488530a7a16dc2f4802d010e1d4c792855b0bce00e489d911f1b61179e124827110a614f431688010b6e156c2ac809b095617a42de922f055634c408e8aff020a255413d85e68bd3092413888530a7a18b440085b70a9e16f4255802d010e1d5c3a787531e964ad424f853f0a860aac05e8f050bd21ff401c9291149251e2580c15d0f9d29263a98f250eb61f14016914b223e39d45d38ba30dde057470247fd8bd2214c29e802d010e1d5c3a792b5093e3c1425582ab0ff917a601680870eae1d3c95a849f10a614f478280bd049218b440085bd0b6e12ac3a98f250eb61f1429f85430556156c2f4803928f200b48a586ef223e3a145e88bd51dbe05741ae45e98492214c29e862d100216dc2ad8559006a50fc01680870eae1d3c95a849f1e0a16f4255922f0556179e01680870eb23dbc3ab874f0ea63c843ad8f6b10764ad424f88530a7e150c2168afd160235446b285c51f5e359c3478d5d29fa422c7f18f070bce357c2f48d3b0a4a1dcc24e84d90ca61b645244801895600b404387531e4a0aac2318fe51ff600e489d911f1002368a7fdcd312446356a7f2c4630956214c29e802d010e1d5c3a787531e4a1d6c3e292b5093e14fc2a182ab017a3c143fe803928f20bdc88f88011cea2e9c5d1815d0f9e38161ae8ebe8ffb02f401680870eae1f543a7875b0f8a1d4c95a849f10a614fc2a1853d15fa356c6a88b010b8a00fc0ae806728f2040c17b84910f9e0d746ae44ab8492214c29e862d0ffa16dc0168087013612ac04387531e4a156c6a0911f1c6d1ff6016808708c612ae3a98f2501360aac6a08e29223e2002248cf4b085a11eca3e93e11c0a47a424884ab0b8e1ff27c3c2ef29813cd601692cf060a4c2c29e802108724ab43ed80ff0ea245d2783c9a106b60f540be926b0016079c3c74f0584f64f72781c84d1c13026c7194e07806a0c14967930b004207b47c080de9c0b3d2c98b867f1e9616fc23d93e123d21d1a700c02d279d37f629e8f3c9bb74f847a58752984700d404f801f00a6083418191a4982352fc9674c078136311a5a1d13b1b452cc604d8e289553014c7c349a182a226561ad926b001e04aa4c9c53d20950b7620a82dc8f9f1ae41fb839c84271b3c82f86fd0e0624da04dc21301361f3c451c4532341026e10988a3249a1f3c229809b2a2e2682451c7cf08a6084c8d088a30f9e114c04d951713a5228e10987cf08a646843e784532a2e0924109829904fe1f3c229809b005a10b4316848d1b22268429382711d0e21640c8932f184638223e7c2130f9e404c4ca82130f9e01249f9936f22ca026c016827f0522091c8d393d1200e228c0e681cf0d3609c45548d912252264c5218b429553084c04d87cf0092))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc82a4237805a05a4a0286bb203102be11b8091015e2c847758031012200b412a862d08d20d74a958ec51c6a021c76e875302be3d2c8b892910a7a425a071c5c90a6d02be11b8091005a10b415580af17ea2fe46b68c892a02400c01c87530eae4ad43a787d5256210e419d865f0a8a1cdc89080e305120a2a057c237164226041248035017a0244016842d05565404801803901fe1d4c3ab92b50e9e1f5424f92b10872539c19d865f060a151439b80a50926038c06c8777021206c40ba81270f1e02ba3bbc2ab0eee1e3e3c98233042a4482145c28b0f1d0f5607283d51f3926060488c72846f09b411b8ab28f9f4acc4ca4237846e09943e782471c0e4b3c0a0934c846f2d0c11b8091191235b44c08229233a057c77c4981930209940a08f349687092411b826501222c84967853d22e205040af8f3518f92c960a28dfa964302446b142379566024411b824704ca2c840b88b2496432c847214b258226104c9da80810916078a590c2650f9f09549b2930a846f08dc0488eea846f08dc0488b21028205c43e78c48964738fc0a98dcc964308dc124862d04ca02449da8f35189108de0488265046e3512580c17f25dd278e0d189e29567024474149e383520caa4c0ce7922e11f3e8b8919d0a7a08a496744ab805a3cd411492b0846f0c1401a8249040e07ac0b88d911302104c1de8621232902460168091046e09c4255936f2026401c14a89e30f9e150452184390fb61d740458157028a05746cc8ddd17162e348db47cf93c612ac048901304fe401c138809b005a2acc3e7815d01161d6c3ab8f6b0faa10e429e8033048e469c077811f068a510a3e7c7cf046e3a02559c9e30956024480982950522401c13887cf046e026c01680311566057404587570faa10e429e8247287e2f1c0d54ab3970e2e148d144ab84e2213404893af156609c43e78237005a2c040ae808b0eb61d4c3ab8f6b1e4a3d2c3ea8439086e2c8476185c509552c863e78d60960300b46a98e7b0b8a021c42992b50eb61d4c7b58f251e9612aa559c09b0f9e38ca558c03100fa463404049e384e23c0c3e7c2370122026c12a80330f9e18b42348f55010216ec026804b13c6099452494bf259929261a9811e93c70ebc16f82e507b6106c95d47cf84e202440198255005a1f3c31084691eaa02042dd801d009a012c08b899505de194431e943f095a14f45a680de8f9f09c4048803304aa54143168469091a3d542dd8081009a41fc39287ce8ccf452c34c866704192686233804f2305265619581f91e5925fe016915a83f30a4c0fc492185ea5322147c469234108de138809100ba0aac019824704f60a3c42688530a7a150c105820903d607b49d788c50aca239c9a38217046e23aa47ac27b005a381c967814129c517a60ab808a851f17a404d809104f60a3a2f4c091048e17a2400c16f20091ff6292848c8803100484a45bb8d0e1a0c2dd47cf90a6200448f4537805a543a0a3c033048e0ebc967930b234614dc0a3449186520c5c08f43af85de0bcc10343ad882a4c6a1aec46526450a3e12380330c5a11a47aa92d90102012c08f41f9852e0caa048d1770121051e31a854c81230a3c6388271051e29141d6828f012209c4248802d0bce022c3ab87d5087214f40fc8299028d07e6124862d245e0d720a3c28f075a024401682710922026c2f3808b0eae1f5412484390a7a18b4917875b1ed607e401a827f05220a548ee82cb03ca027495c814686bb02841ae809e875b09c40488491051e00b413d83ad15662ac463d89e302be0c1404587570faa10e421b853d093e4f1c92c8fa3266e02721d6c27b04e21244147802d0c5a092417287cf084a022c3ab87d5087214f41d783ad04111f3e12485e984e23042048c28f012231c2255c47d008a4a444f091d5246a45f4a37409184e20a3c429853d01222912212c15f02ae30ca048c27109220924316828f013600b49678c25010e1d6c3a98f6b1e4a3c847a585e718aa12ac21285b70a9e4a4404888f5051a31d461c8c608123171413f826123ba0d5c005809102f6501c4544425805a021c3ad8f6b0b8a4eac3a98f4b1e4a214c29f8543256a10b4231842504fe0a3463a8c6108fa3db494889e10ee605ec2a7867f247a123c301882910e2208ca0384cf26d630fa2f3c15d02be315a1d6c3ad12fd12ae0bf899489230a3c603442588c6309479c8c60851f45dc147435d80a60b8c1ee82ca828f092401a943f245e00b40a3832b01660c0ca668f150b6a0d4ca7395232559051e04d802d006a4b3c7f0814702ea0cac04583030eae08343ea802123990b2e01a943f003e014481541f988c64b0442c80fb0c5a12342839119249a0a540d78055049200d405985e7004607e40fb92c70e860b92147c2ab005a09c442992b5010e14f42a1853f0eb61d4c3ab8f6b0e9e1f54165828f06ba1094a418ff300ce08a4704913b02062c8c5908b251b4a17142488dbd1c02189c14c9089208636ec05082e3002e007c02881ad1491109601680870eb63dac04d924d04fe38cc8ee800b09550d7614782cb005a09c404387590f1a1d5c3ea874f0eb61f147b592b5093e214c29f85430a7a026c155842d017a3c142f487fd29063fcca3c892104520bbc17b830313423804580815d0f9e1cf41ae86270532422482180a105c601440bd83ed07ba) (ReplayFast.packedGroup 6 0xe1c1bd898e947f3d8c51f8a310e0229da51fc6ff0e2e28fa7b1c7130e221be451a4f358a323412107c035060a083a078c0ef01e20272659cce3193a053c6594f2d8de2245278ac213127516ce2d9865706a2015a785d4410ec13c1e13880e28ec711543b14f05813e0f9c04e4f03894e12bc4be4ed582a60212769c8d111920ad44634e9b84d24cca094c7850f424152003c75521b2001c0944e9380aa113a09bc2f105ea06440b581369d2318f432882ef05ea12b406f4e8d800a3d6a73dc2f305de00d4106490784d2038a480c2f305ea4caa1b9c90712020dcc4854e1b957a05fc70d4e7984d22b92722c2831c892fce1418bf280e70a0c5f4406f85e60bd4039806f004539161408b0a96bb05a45ae4e3f85e20bbc47f890506fe2452715cf2724c92d1617882f5027e2d1270dc17b05e20bd409f8abe9c3348343a94e1784ca0ebe12383ae9c133c6c2ee47cb85e60bd487647af85e60bd401890ec85f7197435287cb0f921ebc3dd82fb06ca02f409381729c0b03641a280de89bf09b426f4e0180aa4b0498c94229bf71d4c9404ddd81660da4828429182c20a426eccfe90dbd373602a87c29b97051426b92db08fe021400891549b934dd43a946df8e6a1cc434986df065536f63588fe69b7714f42eb47eb8fd61fb26d2c15b19d936667b884f09aeb1d4c86c4d6f84924b3a521ca4329b20004a1c88329adb02cc0ba4d6b828a37825c2cb850fc5354e1a58122994f069c0504ca18fbe1d5499d498193021d5a644c6b70a3e13c48d98810875b09ec1d64c57807e4dca1c8c8470721312622b9222987f129c6b5912e9867069c09c4c23834e4f12608c0b320a1302e268814920b52ff601f8bf988f64e025fac6bf1d0d2d3635c8b4c97e33de488493d6968f1adc8b74ae7a22e4402421c27f21b50a4635f84f0828f051c57341ab8b7e11ec2f9884110863d943f0913323b9051e5a381ab028e2e548d3811100924f4484f428f8f7e0d920d5c1ab028e33aa0d5cbf1048e00cc8d381472026401c9d7828f04fe0a4414a80ef171e387474c81ab0656366c1a2903502ae3a6c99d860904e23f3c3ad853d1ed6510a5f8d1a108a6091c0a38bf12026401c13f8291052a2e5470f81ab1b3a00ac0ab8ea5267609c426e4bf1828e0a3c75145e9805617a25a3c14717312b9e0a3936f1d4d228e41985d890331e1440c45dfa162201a26ec5c90eb61d4c7b58f4b04be002c84341478bbe091c0188147051e040456b85df009237249cf8117213d10d626e84348bbf4dbc4518bf100922fd49f99165028e10b48d393d10222523c809900724de177c13f829129162b045a3847f09ae172457385410c1246bc90087d10aa210e481a8ca095cf2b945738f2297eb404c13f828f028e4ebc68585bf17ea329c65085410c1211ec2a885f31082210c3e987e1087200048434bf5828e0a3c8d08247200e469c97b8d0b069600bc6848a4304ca121c1724bf1828e34325c4ccf908aa3422560cac1157e0caa1d7c033075d2d1e0248ae115c6427a4c0c7d508751e3e4d281790271051e02481471ec61e3c132814724de401c0bd90130522228c048824717e22ca45f3877d168d1e3e0a380491ec61e3a47ac14b1bb1051e4518091051e2604018824711ea09940a383af1712468a47ac247130200c414788a3012200b447a8b5501161d5c3ea84390a7a50fc5e791a2964b057c5924981851e401c45180910f1e09948d3824701de047c1a5834505ca08243178fa113020f149df817297e301249f991a700660ebc791478f914602443c74b8984da2e225d6cc0918160caa41bc191106d2e9e6ba815102d235ea5d1c6d112752e3612f843903ca41925c5d4651b052e1e0af8e16970b211c2f74b7f81de06ba5b2c13f027205b41b64b638c9a158a5b0c5070989269609f813907420e941724997932e269437b89a6964304fc0bb4a51899621424e1c171060a0ef2131c59114aa29442be89c281f302bc07c8b2116c62d82095c12b025e003c23a826296c700b404387570faa10e43a98f4b0122091c9d78ec501c64a44778856d0ae6189c4684b61964203e405780910f1e02446398091005a021c3ab87d5087214f43a792b5093e00e495890d128f216242b5934701c63bc4313893e8f8300e43e04b4d87ee0e624cac3b701b91e3e6d793951db912ae2538edc81f303e43c74239848a08e419540f9815e15ac04880f9048e12ac8b8853d259e2652255c26502822d344c040f981f22c8413284ab13292d565aa815d02d238fa5aace1b02be3a32255c091005a10b42559171010a3ec429e8757093e1d3c7828c7289570c1401a8091005a05045aa84ab0e9a1f4c21c84370a7a127ca284b559892057c63e46438c6e4cfa07cc0af164209944ca80350ad602440b8841327fe0c145a68e0717b60ef411482390d5603e46398edd016646740a98df281f3035c06f866f095a1b1c321852b01f23da41f381de969b091c70346cda25e1f5c7b786cd094e1df405494a702f64c3c0634b43809e11942264ab3864a0c4c08f4223a4ba088c195428b86260a2a4cac091130309b474140af815e1e3e048878f0f271d1476e478f812236ba060c0c1086d1dde0278465202914de26784ec892700e4719917d1dc50f5643a935f03c50a2e18882a8842b0cec01c8f19012608541ea428988da)) (q (ReplayFast.packedGroup 6 0x2e6424293110912145c5438d9d02264054040804b21360b241288f9914092a1e0b28f73217d263e10385271d423a7c265898f08f233ac752848504ee2a1c937900700924054590c17b14012a1e75282771aaa01148734a099d4a263c10384850a4e14ac7548ea119d63a7c26584791412393ca958083028e09549ac8d9d03a6073c6aa90ef04ca04e48b48dde94131adc5ca8b99085e09dca0e8ea7049e020408981191b3a458c0b2912d1aa9263e1848e9493031d549734919a01619342b24675a64242a414942c194464bac4f042938c1215442df847b0be5081e037848d08d2114c1848207028e0b046758cf91a0a342c64a8d090526132c2688d070cea32e2149c147192a011423e842d15ae2b4c13f92251a1a0a4c14b8f2323ce1d848538a2321364a6233ad231032a328c287912f096a1f447a589e08583051c07c8ea51aaa3a8c74f8e950582132c2688ea11bbe48c40ca8d9d0a1e059401584b519422782160c42f028e3554022847d172a2e6413f92251d4e0a4c14b8f230b8a09c48f390db0fee1d84002875d14464cec0bd814103b5081e037848d08d2114c184827f040e39747278e5f19a6395c72c802d277a1f447928f4b0582352451189e102f612d42878e5b0996062c27b8dd1219e29dc6c4816524e90b068b2946b1cb5081e037848d08d2114c18482070582459493793e9200e05ec33a8981123236a476e90ed1db1260675282771401246601689191b5e368c6d68d7904ee53949de4919a72a1df413b8df28ceb33ac6828cb90efa328a160c675058233ac6858d090c2e246408984af1946129c49342c184fe0b040898919931e00cc941807885a33e04339864d09590b061608b211d490b0613b82c11aaa3a546ce9135217d0b0613b9395109a36b2103c06f091a01dc10d898f053e01bc2468077131e01d40388fe108d2114c13f9007032e246410382d105822e6407542c184520b045e380ea858300b430b854108721f643ed87a70eba0b0404583ed2435246613f8ceb2256342a168c2d115ae03aa168c277040f2f3c075406f8612121c504811302224474103806f05a208a4303827f0cea24647528e4f19d6367413b81650f05246633a84af13022a1c7df8f831232328a7c1c27716431d146d74a8797122a1c13b9120950f397422a8e56930319d4114827f150e03ac1ed83e703be05045908b891f061e0c53b8e5d0a82260285acd5b08aa3582590c27f1642342c6848cd30a8242d2590d3950f06362233ace591d3e341476e8edb18f24e2a103c309223a00cc50481130232121c7a490ef00fa012410382a30c4600cc0808b21217219d41f39028964352345909095150e2dd45e7827517052c861f383e11642077a33ac049006642e41ed8674a173013485c46758c0e09fc1f3836703be050433a8c3f0a7a42d47528ea11aaa33ac6ce8ddf04ee45a285ad0b51a162e24895d0171a1142d685a8edd22da36ba85ac02d04ee022c7e7d4310eb530fe85a820a8ceb39747278e5f19a64a146c442078066121c03e80491e92447408083091412044c08c80ff0c0e0b34169935d040e14f417b86750a9a190484a83e703be050461f8ea519d63f3c6ce4c3f987e2e2404d91219d8a11547754c3f81f23414651802f187d4476243862d29ba187c15151178bf20fa437350ef8032007403e50ed9bda09dc7e84fd99e0a0a827c1c7831cbd3c36328900a9413121c040898f05a2086c504829e950f2c745cc8bcf17762b5c5e38a518a8226ba504c4870092460a500cceb1b3a3a7c7508a511bbd263e1ed83e703c10c26027931508ca1134184848d14021674543898e94034c542328309091a17dc500826521de013c226808114122a1e2fb82250d0e497c3ff864d1e464a1c786430994024c54112868708ca013c22687770a56149c24483092305281e67582711d49263e027846523050c26132811903a6263c9f78f0d07d20f8431d86490d321b1c1e1830906fa3a1c501d3b714063e0c54390ec94071be438086f31479280698a8465009e113479b8033204e01ec03e8fe102223f641ed83e707d20f8488b852b03a6149c24493111f963c340fe8201004618ec32481f10d8e0f141be8a031d0e281c5005117891a144492f910d8c9a3c32543c7130dfa2a1a876c6f90de228e2543c709150d43167708ea9094e36ca53bce4f1cb2129c6c44a09a6b20a8a501ca09141e280c506858114ed42f618e865109890b3e04081d9059e0d24a464a078df21c044f44a0193ce281c37b8a08930300b44c0808a93ff00b4886843a93df27fc4f7857b140142e6024829ea16f056c8c3421580d208548ba50b188a6024284bc75d246d421e0b39278a0e309dc1409070a0cb501c09d50558f86069c823905180a650b405050458b7e1834a1450358cd21a6a815c7551da93fee0d385109fcb14a485c4fb184ee4ccc3ad875910763dbc875847523f53ebe135828121d650549d448258a62173c35088249ef7114c9304539804a022a110c2210a7215927b1c0890eb61d6441d8f6f217a177253bca77141a213c7bd87dd25f6280a53bc7051ddd263e0eb834b26cd168e2d187dc931719fc297944c931312bc05991d310d20e2401990951312043c862832a931312bc0598f5d28264b12434c63510d10e26328863d09590df61c4837d131e26241ba898a931f) (q (ReplayFast.packedGroup 6 0x13944924f6384f21afc7b143d987b20db2494c0530139138e06a88af09c222aa06ac8b91252138c49c40cf81aa033a8aec5f90541425e84b8810a2b7056c8e050198d6e40628a8c03926194516792929d0125450e3b4938ca26b3c9c8be5133805a45748be512da7b245c22f1c5e3088544ae014915f20050386022847d01c140e691c815f2071449e21691aca243129c94b5037805a40dca6c511d88b6024211bc14f046d132642c809d00a213226f7d33d1b8e37bc69d4f678b923d9a889c28d0ce943b62688bfc8a3b147c28e8ed89393193431c84ac8b1f493c17145818af2272a224c4490b0227242b789cc8b0316242be8a7a8893163c2ba8581138d03f67e58023089203f426450e780ba048a869c02927114316094883ca1734f14400887c9ee712040af8f72a1531d4c91c486b828a21aa853d18b16fd21ae43587532585206688088192749426e054802f02963e349765061899612049314a19894e4e6a50ac29d0145126624c813c93fb3b540a992d493f70a6c7c9482b9056212a4fcc3e9224d26de28d8e7c936b1c0453c439387263a0c35b8e7c87271ae4830438387260e0c50a49b3936627e44da84ff13f926ce4fd89b309ea26da4fdc4f709f227ea1c3c375071e0e1c50c507986260c940914d9582be055c6ca4a6984da29a2521c45514852aa611e8aa89873187c61c502b885e53420e4c46529d506160e49446808f0614023501584f64b62747ce891d1d218e2418862a00f02cc8e24b5d82ba2d727e1c46929b919a633493f681ef03dc8cf435f8a86434a174c2e906bd3efe01391ce9f7b09ac87347e38b9247ac62b439198ae15441c887e292f725ec9aa80a09f5340ac3b04f9f88aa03e27ccc4a522853e0e05991c513113dce8f2930d0ea64922795c19110b13c0e02286db01c318042fe827f0a9e0382726c46326f132862408f250ee600348be4c35a112495c88d4bf5885e51f2534c27104d23932533c001000a3caa516c04f1e6d28ae8219089247528262df91ef1e8d263e32b829e930316fc94f47818c2a2502366c48323c5174622d907889d309c4a864435a22645d21e1c1db03be0d2c09043bd8a8216fc21688350fa61ed421a8faa861311a4167c6292a110b2635b8bf4846f00bc3664207840e08dc516870d14d108de37987011455081e5328a290dee299a0ecc98f040e121424485270a56145c184823715a62b5c67c8d051a16343c68386b708f2132c1648cd30c320b3c1de83c3022640540188081003a035c1a1909507b60f9c0ec43c39a0a10b42578ca3094e27dc27492330ba2202c3ea8844877b081c29582371a1e342c1648cd30c32341435b85271a0e050480c880f10765182167c2070a5608dc6878d0b0592334c30c830919f2149c68384791a0a1adc4c784850912145c1e182cf077a05c45c486c914ad0f0e6828d070996342c68786b7085a328c25385c524650ef60e993a68593081c11b898f090a0c241de93590106074c16443bd828e32546858cf915ae2b4c13f8b891a1219d4686829718690b2611b8d05040e149c68384cb061233e423c8d0b131e10b4242848905920b3c04090ef1946073c09c8d91197233840a78780846f263c10384850a4e0c246508237028e026c5048edd1dca0b24265808121de044c0e981cf02724a9a11bcca1131e081c2938517046e0ef416783c31dba3b946d784cb0b9b129c0b29295217d0f0e11b83bd059e32844c7802d040e1214293852b0a2e0c2413f83c300662f6a1e2c2ef06863f4a167c207090a044c80a80311d220b3c040801d01b20f9c06b8869068642521e1c3c31cb2398c72d8d890d6e132c54343c3878626043b043c39f320f0c0b290bf1f061d6c41d8f9e878734c479c8da2859f081c242852b0226405401881d9059e00747e143bd9942263c0168207090a149c2958517061209fc0a081d30396022c04090070eb61d4c3ac821b10763c947b783bd1ee63e647cf8f8309da05c40b586b71e050ef67628f391ac508de650898f040e149c29583bd1dba3bcc772823709963a0c1e181cb02e205b480392a68787081c2958ef31942263c76e85271dca08dc7418bcb179e12141e28113202a00c400e804d0096036485d832b1eba27141ed83e107850f161e28dae877b3284103848509120ef4040811303a6075c2e688e911b625f615e88c48b9b12bc72c8a771b1205944be43bd9942263c01682070912149c295830904363dcc1de86c90b993c0e7708e872a1637da2e6c8e925ce23b430c85cd0ea63b2477493851dc12f6e803804926ed19c647488ed0ba623921e2c1651e050ef610d8f731942263c01682070912149c2958517061219c4937900700923c140e581d105422f6c959916306860ef41e286ab06dd19c610d827f05463eb414f8fa90cae3e04338814101163e0c3ad875310763c947cc8f9f88ea132c8758ee88ce30f841e183bd049e19c47cf821c9f07022c3a987591e4a3dbc7c18f999d7e3ce46ae4f8389d613b435b90c49f03044c0b881d89ee732844c782070a4e14ac28b8e591cc6396c26586b728062a1c6e88d8924de3eb48674ca1931e0c241328fbd1413051c9ac809b140b448407c498f840e12247528ceb131e393c502826504f239b412393b4940b263c72782070a563aa47528e9f0d6e149c75084cb14123a8c30a8b9519d6) (ReplayFast.packedGroup 6 0x2dec2df856b0ffe4c545b8859d0cea0a4c4dd858b244221022d6c05b0b7216b434c856b149d1a662dc85ad00b60c6c18c8581054e1a641188071118d1a6655a85b90b5a15ac2c086070d321d9c55c89d9151216fc2ec8833107a3c943ae8f610002021a3b3c231007223ec5748e450f3d1a665858a8d14962af433bd0031e363d1a2dccaff0b021ffc2cb805b13a216044eb83190b021ffc314831b0c0e0c3c18e8699175a303c57490030eb620ec2e288a28b5b160418d8319061e0c742d685b90c522fec583867721ae1d843aa900315c116e624385b88d330a1c3d18767058916e62d6805b0b02181c31e830f12362c2c5838a8d161216fc55e8025010e1d6c41d85d90a7a1a642dc491b8b0239142d685811236275e55c8ab515123c1c54c491b8b02181c3d182c517a61d9e86b87610ece1d5441a884720062b944318aed0dee5162467c58117a51e8e01c831906360c3c18e87a50f4620d479290d7012a2eb4607846f114743ac5f445eb8c7a0c3c34c45ad80b6274429e85810c0e16b45858b0915f22c3c55e45ad8b02181c2d68ae915ca172490788a28b5b16043038a7b1812038c752459d96fa15445b840719c8a2df41468af480b70c3c18d805b04b200cc327863d05ea1674038854d03fa45322cec05b0b021674187831b04b24c541148319054e181c2d685eb03fe233c5be8af516e2154414689d6919f07fc2c08e4511a917ae30385810452016c187831b04b2167498a85ad0bd62df45b78b7b14862dc22f5c5eb15862a04a6c8a43107a2bec3d489dc8bd70c6c18c830f063a2eb45cf8bb30a82115448d45ad96f22fec58388cf1755016e2c082290c0e093c02d8ab916fa2ba4801875b0f4e3914161405b95e2181c2c0859d0b5a16bc314805b089e00dc114831b06320a9c2f548fb850e120c90945eb8632192c3738e45058623ec47b88fd0f4a17ac41a921316122c34378946080b71604127831b06320a9c18e82f500b62bc472281fd11a92bc657a8b6f01c62b12561caf9119e2e3a540cb09119e2eba2cec59d0ffd29fe83b94d294fb0eec0f14a678a7a2746019943e939f00d474848cf808a11f41439212919b50847e093008b03189c5b988cd0c46189c2c0861f0c0e233c4e78a7d0452274453f828105861e943d187551eca3c945334a7f961a2bc47d88b0494fb187c52788cc93a32bb455e8ac31c360fec88349cf939e08a452749cf919e273c56989d1161a2fb4596816514f927464e8875b25ce48540168b1493a320ec3d382c313a20a0458249d18d6e3e424e7c64b0c7a0c6418782ef05ea00c408980d7028205c4363842313a229f457689cf158d29f61408782919f2b945848c0d0502233c5b48a4f04520b0c3d287a30eaa3c9490a92a90eee2c9a527c0330201233e14083fb251605ec0bf8b44919b188c2c0861f0c0e23344678ae517ee2ad49748b08919f233c5278a89151a29eea108833107a3c943cc875d14cf299c9734a4f949e29ec55e4a4f949e2b8453dcfcf1f69293e1188a4d85025084a0a82c2919f292c46789d986360c64187831d0cee150454c48cf919e2b847da875b107617144ec4a4b960e150457c49d9919e300c8758be0919f15049748ac8919b189c30f8b7b16f22b144ec90030eae1f547bc8b6e8b03187c30385810c4e2dec5bc85c5281627647fe8b6e8b030aac30f831b061e16044668259020123362c080491fc11606019801714960c3c18d82ab0c3e096431e864f0a9a188c34b809f0bee233411885811511233646988cf0ade2332525c61f1785160655a85c5061e0c6c18e861f063219dc303864f0c7a2a642a68541005a423422985710b0217dc92649d98c4e2a524e8cb0d15ee273e1fa8e3e939b24dc49c86f11275272e0a28dfe938f313c60a8165185913e613584f8936309ac1388cce935b00b47a6843a93571bc447744e389c633b24d1c3df0dd11c7e1ef871f08511de64ba8cc51b4a327a0a1c779134632ec65281431991053e65a8ced029e327a4d4c26b1a29269e2e28fae9347268c7d28c989347056c0a48c9692eb25d46cf81571c4125d60af81651b0125c65928b22819700ac065496f88ae0242498c32727f5138e6b58e2081ab0354271492d894e37b2432c86502a6053c65648659a32052c6dc457d99464ce468240cb82ca49a48b580ca89cf15f427389aa8afb15f44b7856f12e115f62be8589135116362c6886513452476725826b1d0522fe45c88bb0de222da2c6c7070dea26c2133ce8304ce33622c0c56b0aca160227cc60d05062762272c00b21b503560a084e501a913de2c684f7118613d445f44f789ee13e449848f584da4cba460c14708d5219637889a690c30164a33420b83d6082a0a6c14d10c22e9c0b288f490c3053465944e9890616fc27447ef82ca363a2c8c23f1561163649d892d09fe23022bfc6830d0a1caa2bdc57b1ce63a0a2bdc6bb0d723aba131c57f04c616442bd8593139915fe1318591150215fc4e8458784de33720a6c587029a325c0aa8ca4829b0534432458782c62e9a2c0c57110c115de0b18d9e8ae315dc2b8858b0b0e273a2bbc5770af615fc4e54577938e164c53e45758b0215d42bb8a7b0b1a29f22bbc57b0aee29fa2baca4f149615d452645818fde24742c185871501139e4d6857312e911262248f1314fe160453e44e589ce)))) (q (q (ReplayFast.packedGroup 6 0x97e13b828120e21714002800104be3c7c98049eda026086c9cb491d84de24724f4c9e913d92a260ce900c9503086c3274a7f805a4b9a53dc1e52059299e180909e949f29bc5388709145d01be246806f2025292e368847f0aa22e1462b4a0f88ae03e2225c6890d0e112a506d0a10ba1282e9738f271ec1052e0a581651bd927ae6d481531af127a650589eb0de227a2505c6fd0dee282a4f6ca0f13da1c245064995932a03624f7c341069208324dbc4550a01196e3eb8f6f0fb220ec0b386bf09de11d42eb45018b8a09ac84743938cb61a8429886328237046c73f8e831cda33840488453013638545c18b811cfa26dc0af928109961d4c3ac8f250fe63dbc80c8e87072635440a38c55223a115c7408e751bce216c23f8e84872712049c681890a0231547b684b5168639d208dce831cda338404884530726315488e84571d0239d4316811b1c9a35444f78e850ab63d1487843939cda3384741809b1c2a02442298e7d25021d647b7875b1076057c0a38d5113de3a14313848d0a4a3a1c8fd839323ae11d421982710bb927be7368ce11e0e3a0a4eecc570fca1da488f49d984720b8a4ebc2771e8e20cc41e8f250eba3d8400092e681c7099407145038a0609fc367860093a3154449949bb95e63a245a9491b88b61d12412c65b104923f678281ae91ef00e486948cf8502405a451c0590ac2113a0d5c551050606aa424c8491eb51d7e01c92b10ebe3d82076c0ed023d215e07f80ca8fc7171413790688f4706bc1f586008ecf1154048472984d23a343d947218d7e442a34cc34f10611a5e44e88b5057a229a33ac1cd25ed19ae1a686968cbb0c1401a94548ca30f9c87f464f87ce50f21c5c65d07160be2325c66b2691191606c80dd060a05d2121c243009a012ca4d424380f601f41218f228c7b107c7f2460f80e62e522f5c105112d01ce0398bca8bcf115c05745b988ae110a258c5c908f61fda1c8c60f072101ce0398ad285b312d48a8407385b201ca08dc8592582141c2464073a7d616e4039814127aa050a039c02d023601cc5b982ef24ca1d5c3ea843b0a7a0c6216cc63d0ca212b418e821d0b720c3c09182ef05ea41ba08dcad317862dcc048821d08b62a8a039cb7300e62dcc08d827b0a7a2b4c5db8265043a0b6401684b11526179c2e28e09011512c601685c50bba20f43ae923926762d745a7411b823608745b98aa3096244745e144b1805209ec1328ac715c2171422d8541290e1afc56c411b96e6092473d821d15460c74187821d0b72046c31e865116322d5c258810527d6225a2dcc07316e516762df84830fed0ebe0a188b486330924104421d96e608742f0814700b60c6c18c8645275e091c325846920fe0aa424682e30e5217aa10ecb95043a016c1d781010c950ebe02d821d16e6194431e84ad06320c3c18e82f105de0bd49d783af048e00cc325826504f611a424680810a2e149407f811f2576037c1718141280e09fc0bd8ad3005a022c3a987591e4a1e342ce81c116a11676511859c843b2dcc2dc8bd30c9611a40ec821c8b7316e433a8ba48c972dcc1238a4e843b016c246864f0c960c642ff86010dd21c8417190bd04aa4a4c10e4675809e119485e844c8b732d5c5de8ad316e6051c57f8045172a385c899459d96e6051c57f457185e20bd496842d98d7e2e02080c4692a59016e16c810100b615c41388b7a8ae30b6402d82771cf10b66572810100b609ac56241018c5a18f4317864b00b6099417882ef0ae22b942ce82d904da040474145718c5e192c31e86c70c5a016c13282f105de167416c83bf04e215c22cec64f0c7a0bbc2a682088ae309bc56342d7804a3f9a080c6c7077d016e02d862d00b616741668571013e005c16b81008b3b193c31e854d0b3916b6217847b0fc5167602d857105de4f6a2b8c05b0ae20ebc02d82d70ae218b4527459790ae400a2b8c05b0c5a15c45fb8ea5156a2b942c0c45b01f115c602d862d1786233c2df86070ae23ff4564951f15f115c631e805b0c5a193c2a6830f0c5e1a5c2c087ff15322a242a080f908a615c416b89ee854f136c5fa407381362b4a02dcbcb00b60c642c0831b0542404c5b98607251a027c050801702f6165c2d682a7154e01cc7da875b10761e9ca10853d0b390a9e268815300b60c642c0831b0542404c2e28b730b720a9c55c45b996e6160430380251f6a3f9c3ad8fb30d6e3dac0078f5b1766303c83a862917f516b602d83190b020c6c150901316e62a245748acd15b211ec21784d1283a1f8c35b85b88b2f160402d8b7306320c6c1509013251a02842cb809f002e193c2b486070c960bc42d68ae9159a2afc141904711ee1bb456e855111fa1b442dccae10c522bb22d6c31b251a171417885ad15722a445538a931536411c74d842f1b922aaa2d6c31b251a171418c830f063a0bc47da875b0ea620ec3d394210a7a167403982831696411c5d9938517e5167617982ef205a0b0a2cbc31b06320c3c18e819d03222cfc5a48a9115822cec59a847f099610bc8ab42a7953610bc23d91fe80e3009453f808680b716042d68b7d15ea016c54a951f1589016e2c080710b0216b45be8af500b60c6c18c82a70c0e16745bc85b916e24c542cb89d08b732dec2df85b91066299c2ec45b9885e0bc417a8f2528fa288c0bd813f165e13445bb459d96fa) (ReplayFast.packedGroup 6 0x251a49fc93f0dfa250a4b9c941127e1c24488496b91463c0a1cac7310e6a1b748184385931a0e5450b838514391c5e388871714790ad615a899912e60ac44c342b592d60ad4159896c92d725ac15e8982933b293c4ce8a750e2628ca4cec70d0e161c1451849918de61c2c51a498d933a26441bf898c896f4edc25b8f2d12253d0e28584509e3f00b49fa458d8b1a22e2789c03501664da49514a15834a2852537c68927c9287e02d924d211217dc9e14a1b84264eda4efc91112261be448b429f95260a7c30043878db614a43994383947e3e1453786fd145d0dee1c389df0706286c1bd8a1e870f0fb41c389de9e0f02cc01a8f8301bd3c0e9e0805708993a360828d9a931f041401c90b680b301644c74d9787d6492a597c6bb165e0fdc0bd8d97073139ee592813e9cf313447fb4e7380722c1a47ec8fd013939160188fc89c7f0c4c2104e21981e236a69cc845101a13aa393c4a70e4d163e14b86dd0812163a596c035060a05c408692aa931314642659272904f14f41328658844f05a40a98d3883274e8c0b590cf03262622041c2551eae020c84c85bb0222046479181f9044d1dd60c48b2c8d6700aca8c44ed8a3e1acc27644bba6f61dd44138f8f107e12ea70dd1230f652f660c88bd8833f067c8144e1787f6147c0e14e099daa48dc6e34d6d88aa1d1236bc6e10dae14b24c7c98f0bfd326601a80dd1ada3262703c4af115637fe6828ceb094e328a6f3c6db0a4a14426ebc02923ee10e26ddc31f1e86195a6dbc1531879314e1348c529b4b077c0f1869f05c1367e1118a9a9b2b09ec7034d8f860a05c49564d8182be055c6d44d7f82be055c6db4d779fb2027a302c6e10c0930b62ae8c2c81c31b840704d6b89a252521b4c16d06d204ea529c01914a517d62e485f48b97133c2e54cf39cfe34b49188d38997732ec6ae4cc998ea051c6b24cc5a49e48a2661c753266532ee0a38c6c996b188414c8be1228d178e21787731e96178a394c7551eca1ca2659d1ed0fa132962e29206993b1f448974c99a94a480a64bc35717b104a60aa8128985b18949234c15834e411c983918e900704146514553820a34c210cc2190d16200c2a94c0f97e6398c1fb8e4a981b03dc09f4a4994922cd2360c3fb0d8110fe33f8681087d302635d8938980714449e0850c97f70a0c8f045cb8b961ed25fbc1051b512fce1f990728ecb1d9459742dd84f60b72153cfe7054e1d4a5f6c1531b8d089e84a822697d341ec8424835906a36ea275c4a709d511ce239943482531724268835b02520e3a5f0c6871f2d2f6e2fd89f897b305ac9b542ed8b920a0ca4b909c85d70bac1768736976731740a38d548317062c240815322f12ebe3399052975b13447f84bab805210ea25bc6f70dfa2512218c4b708612e9e022847d21f2000c8bd4b9f886602425c7c3b304f926fe1f4822284c726fc7a18262970f00ac0a5808a970b185c39d4b0782be2c1a5c0c4ab1b5d2df618a903c96f731cc5bcce35020a36ba5bbc3170646108a5b9c28716e300b48b3425784ae16f2352c31306862cd21b2c6a507920d925b7c3bb0d912da618b83230841075e0eb8f528cb300b48d542fd8cb20bf2199c315064a096217ec33305fa46025b0c1950a212d7602e846a87fb0cd41e4837907f901be037904096a706c45c349ed87d2457219fc145067d18f601492ca86171bd41854549828e27b2258c6250c790e3e21784b080df2f6c0374383871e0e0a29dc5490a752d461a98f888ceb0d2c33a471f869a1c7a554c29b155107263bb81c8969f046c725466b8cca19aa0c0c14503010bee1bf82fa8dbf4bfc36f4b4b88fa3c0a5a4c11529512d16790947086bf16fc1af4b3f8056535a165c05305952cee22c93d88e7b10b439e4b358b7641fa062c02701892cae3418b2a8b8f11fc2e34b2f82c25032596c18b1b8d141e28381ae964f209c41f4b25874a21c2591c3eb27052c4633286a90d8d2c3e1ed8bd89363054c756458799e609c42c3438b93623a920a7cac7029d0cbe197838a961b50142764b0b82a6375a584c26900e12c1e0c4917895f709a457d4b0588fa097a095c35b02552bee8918f2e95f308a47ca4af789a22fd257ac04522652bce0128fc695e309949f6475f84621d7a576d0d704ee3c9c8014adda296037233dc66d0a990cfe007800b1e423c9456e410b81d20cfc085867a95d30c547dc4ae582da065409d4ae181b652c406b4add82fe4d1256cc4a700724452566c04527612b1e0a58d771b3d2af60b2815f16212a4655e8a9102ba05840ac8ca4958b2a4c7a185fc9587129c93f884495834e642774727a4ee2112335c7270cd525f64be88e88a6b23a446282b311a904960928535041923ee24084cb1f791cfe306827711f60a1c000873e950344d47eb487388f642b234fc34f15010c2e27a88731f1e1a7c18592a4957f0fb430382bd1da52af66bf8a911932059c6644ab99936056c66a4ab5a82e00848e94a91956a36545488ce2956b35fc6614aa79cba35840a38c7095470d2c1ed864f065603cc28a49eb87ba0f6c05043cd879a1ec21fec70d057a0ff2415c0fb16c117962b685e485ab0d2416a84228bcb1794982882b0c3515f62be814b13d52a6e85780a295330d041d58422952b1a1c112832a952717f411286009443289c52b837914412a460ad81611939)) (q (ReplayFast.packedGroup 6 0x1a623e7c27115e9013631186db0a4a1cc2025c627048e11a479b93a7009a012c08b87cea037057c55c493d8c1224f23fec6290ff93cfe143859784d2165a62fcb4118bd3c2e0af84e289d3120c14684e904e200140008f0a9af70a342748271000a3cfc99943db82d21afc6cc933a85bf0b7c17283db051524b66f0892d1af521f643e93c494934ebc12380331491177e0a4817f0bbe506a787d21d0ec2489a524c4690c5a2922355c03308ce3c3a00dc6ab0d8e19bc336801aa01f11a49d34f0f88ca013c5a1931506ba3c3c03d4667848e4ebc019830908d23d549b2862d204e01343338b34918f37344634f17965a4bd2049c4810125165622a8594896312c45484a4d80ba2932095c1510255213e799884e847711ec11d431b86260c6a597c161165d1ffe019804f06ba11945a1931527a254b4261863122721ffc78b500d82d6077a6d2c52b0c5e3692606c19518193fc6a848e62847f076411f49f98e6627e439a42c18ec21f7c1604c0da4f63034288484f909e4e1c06d4fe584f2022a71fc3db1c7d1d7e014845b0ebd1a46316824900664ebc9b284691eaa4e9c246804d0a4a2cd4333869127252b260398ac89fb32e248894c0d8d5a3032787d10d1e1d3f3e234952a9f8f311c7e0ce2908ae387a524cf55010201340258a489f733064675845719f13ebe675845b18311f9699087e50ed247527d2c2691c19369620f922925fe36926cac16f1b293e5e14386cd036e0b12200c40105c91b560b786d4847f08fc1714d39894e34e255ac16f1569331612f8e5694fb097c70644b18282401c83d442b8c4a104c258838714fa1b142154a7d998a104c258852914f93316312841f0db614a46624401881a1002466c281119a50827cac06311113e46223850c9f1f111c8814b49813a005c5a44f8da18e06fa7c2cca3094e34127c1cedf0e8a36c2310c62120353e0619088fc8c3b1b6c30e85fc9eeb2d4439a4f67852a49527abc35b04de0a224dfc685137d3d4e651923119713c2e78580949ea328f470f4f4da84a338236cc6d90e613cb61468efa918f4e744634f15a9761142783c32100aa3a241508313044a11447e5822283bb14a40ee4c2b84920b72542c8331f211dfe2098a8489731d543bf84b9246d1096212816518550a2e1458222906341e441848c7833a027400e91f5208e2d944388649118d3c0e0828da2841f09e47ba401b8036083a769c27b185d32862658ca088e709bc2394d39815200bc26881491a72211487981b51f192ad61828f068dab0c1455a8801200e1b549e9832a907b18348228287107a1ea482c4e73a3da1d4c99d4e199fc611d47ba4775861a1dd2075c03301d601e26eed21f2361376613b89ac9b934c94228486184ee0c34043440388060f041f18f808d7721847e59368861b1d6c186875287eb0fd435d4d7d84e6419c0444ca58d6e3a7a62dd2e11089304e0b286b7217e2cfc3ac847518b52f6e3648ddd0d8d1c9e2a08726975f4bfc6ec41dd832a0772585c40f08060caa55fc529149f105c5274a85832a05b60b681de94eb150432c4a4f8226293a51acea710ab0a1c24185c904d21ca442a876114691fbe0bd90ce8aef1fbc2bb8e6e8fdf05a43f74a7394e639bc0a88de094e705a45854a7188aa44bc884932094471da45114a599c32022252bcca51ba1295686885dc949f05c40f14a4d9c1a31340828d88947f182493e4a3d820a3672186c7a7108e3c941864a3b9c3e4a246ef477584ee4852049c7750125233646688330016512251ac0011ec10ace03882b316e12666216899921ad28ce2a0884489371d8404b413d893604f2517c481145d28c63a9875923923dbc2e7937e945f009473943af82e60eba516d1b50991287e39a8bdb0e6528761349326853f0a7c39844979f96125c06f4a17a95e09824efc5bf1b9126d6265815f0a364b5a431c02525bd1cfe240825e87af129c32d912e861b09dc30685bf050e120c4eb873f1ec2218c43686cd266217cc10b855500820f5c18649ab845230fa4ccc7690b3925ce4b989b51465264614182690e52403a095c26d0255263604591270ea5260e8938dfa91f30574852446788ce28b246cc27f23210bb6265842d0c2611fc17646bb84e6419c79744bf8d7623621c1ca3f070612fc38a8703150912fe1c18a3f14761bec51b413b82da04ea158ced305622afc25f42b192220ac447c46f194aa29643788a5689db133c276423b8c2208ea131c56b04c51a961a386a4835709ac0d549738e1a2642482c689175d0c6e18d89048aff15fc81749478d025172322c0350c8925161358a4c92631a047a841ab8c1a06aa3cdc42d0f350d7e33f835e8af71bbc2bd4905864a24c2479c4831ecd12fe15988f2816f02dc25f464b94a6034432548d982d2442a46bc3e90141231e0ce94a0914b294c956486591d626ac476471780aa260a14fcb0f053d14d65c58e1e871b25cc1c6870d0e2625121c6c9130e0a24521c0c70b0e2d0dfe014802f005a304a109d05f04263c5438a8946855f21941574139832204e2157ccc1029635f2156c535055e234415688f8857329cc53886f7145d0abe15c82af118d0dde47688d706fe236200cc0d1003250ba1bac37506ee0e341c0890486ef23641bb88da86eb229444f8375114d261e22d912a930702747828a1e927f277c49f87130e02) (q (ReplayFast.packedGroup 6 0xac5408ea12082100e20f8ea887b717141388dba84bb06c44ba862704aa541c23490ef0102145c07f8e951d3e409c5d3817b0f1e377a03fc0fd04ba01fc1ed84031b45140e24081890a36132c281921088072bec6c443db87b610066d7809b1b050f6e6d181b1011a03e42298627005a11f40228f9f22f636a46d68d7902be09548bc90ef15e901fe12e80fd07b601fc2008ec51cae38a413b873f1d82067c7618541135e3afa200c3db0fae0f6c200847d146229fc13b87570faa4ef453e819f08063b6c77784a71c8128c672c8e0d1ada219e0cf8e5c88030f6c57d842d1cb229dc72d816522da49a42658a3080ff03f412e83db08023b147eb87591ede1d5c3b787531e4a055c0168e571d7e129c3a2916d221e3ec422985411d823b24761902f0066093c01b800900fd100612e80fd07b610043ebcafb1cbd10060ab917308021f5c57d8e5c8faf01147eb87591ede1d4c79281570c3e11a43eb84a722da475c29e902f011e00cc12788668faf2bec72c4401808a2a0457d8e5a87b7023407c84530fae0f6c7cf8b311d890f6e155821d07b63bac0418e3487b7189c959848d0a2e0aac10e802d013638bc5c58e3304aa3ca420083db169d1f5e04680f90fae3b147eb87591ede055c3138453091a145c2578ebf094e13c48b685d31f591f5e313808d01f2114c246851702ae3f5c3ac878d0ea63c9479c827f048e020417180ff29d9097607e8ca304ba12bc6828cf919a6342c7c287d71712233c68447d78c3e11a43eb8cc72a12123468785170c323eb23ebc04522b6341c1ebc4690ffa269c687425d84ba0aac10e8627194612bc6828d0b198e3e1404180751712342468785410c2a1adc1eb8a6314ca33840cc8ac484bb328c6828cf91a163e140ad825d171244bc8ec87d71a0e3dbc82091d71a1d097668582ab043a189c12a950708d2020487785c501fe145c23e8d051f0a2b5c25781b10c4e43842ef8d0719722a4c3c78d0f0a1219d4103825d05c909d613a83f30d7e0e62573c4d102fe2b9a3ffc1e523bd1b66137948681fb1b6476980fd0ffe3172720c61918251ffe6398c4d14fe1d6c41d8583989a02348d8805918e103f676986d901fa49447518d9d1c9e3a9430b802b25ce1d6c3d38033143a08a41ae40fd9da61b642c184af0ffe397c6d784ab04d203f23ffc03306ba08a492887ff14fe09dc3ad883b1f2203f42538dad0a82390207ec03306ba237c0f780fc9f2349447c847ffa4a2362472e858b8ffe39622c1ced324a21b647ea8e351dd6397c6d78fd702ae1d6c3d384ab274227fc2c1858b14393f560278b4308ca00cc9288ed30db23fe479184c31fa901fe03f80c69ff3362472e8e0d14ee055c2a089fe9f2346c476d4f2394fe1d6c41d825f236212047714ed38db230646758d0b24a2334c6848ca31f0a2942406c80d23ad29462a0802f08761f6441d91b08db31b6431393af14a23b4c2ad824908c616dc29e8c731862317413889ae9da729449d786d918e631c461887ff18b929469d78c6c8fff09c452846d9a75e3062355c7ff0d551b0e36186d89d23044c8074a4184223c5a272c5c50502139232bc47d007209c480180070ea645143ef94748b1f18ec520412b82f604aa215c5c504e23f9a20fc5c504e21adc30a8fe685c347b46ba423f804a3b547da8dce84431d4c7a587550582456494841118c4e149c246841f05c210ac2b08aa280eb0aac30786270a56545c20f858f03b24bfc11f90c1022201d4155860f0c4e14ac20f90d50b1e076411f85ff044243f22bfc6570afd363e7238058870f00a401c80690e9a1d548a942e1883e18742cf83868333149c3138fff082609ec0cc82e08107189c0414caf8c4654220cfc61f020103f6027846514de32bc45187cb01fa067c7914403861241020cfc527033d03ae089803502e22cb41828d8f1d22036c570801d10d219bc20180ea9c8f189c2318f452a2e544a041c469010510d60148171060a1974452849f01fe10d2721c1711da52d2e3118b4a9c83185c4a24591806211945a18caf01e6164202cc61f0ab601649a54e3d9c7a390c70782692796097c2e2875b0ea6120441d8f6b1e4a390487591df1c8e002c8174f8f8d6e18542eb4a55804a1afc52a8fe29b77185459f45fd9f2217f2170c2e105ca0a5c11c40fd968603f498a4ac5958a36ec9254f3388c6544a657c4652209095e31482569547188c36d85252206144480e80fb21991ebe799938701b9158631185251f1e1232258c2ab262a2d0c027925108ca1ebc343856109863fe419584b1154605d48208bf3195d2a8e37180b303522a8c43e84890c0141660ba907b114d414e14081890902132c04b90e50ec14116140920910fd139624084d709ca481a7a2c61f1e893e3e31186db0a4a3e3c2fe50418c462462260c0b302de4f5485d84c09e8b118c2ad90f11e8a1232260c031262a2d0c34385610982401c19547a58f4a0b0a81ec39f07b140c61ee82b09f5b2494244892695473eb49b1813e95271b6c5498aa2a05f149436d902129ee1442404c3fb0d6e2022551c6230a4a1b6c810895f0a22193c5519082880309ec20042518c4e11945a1844b06ba1234261850504a207e4300502d90723dbc6055027a30a3db257ac17b0f1d246636d85250a221234549910308ca17f407d89188d33504c4008d9520f2) (ReplayFast.packedGroup 6 0x1d640bd87c51e4a3d2c7b793c5012a0d5c40f80930d7e0e640db8f631c3213c42f284332521024e8178ee0810720040bd827107b1001e0038e35000e01fc7628ea5005a011423e8ee5160e3b72003c07f01c2001c70f8e311c5201142818e0d27963c9c0494007811a03846f7807f000e020c74a400788fa3db43b0875529f6001c6ef40e180fe03847188e2909021d9653e850396ae387c03a808d1f3e03e471984570096311a070c07f01c22c1474a8ec11d7e140c7d8903a87b329647b6815f0ec225fc74f40e180fe03845a7815d04f202243a987591e4a3dbc1b1818921163db475f436380ea02347508ec1177a396c7cf80f91dc6012c62c40e180ea01fc07083631d2a3b0472b86270a050d8e0af836287af09c48f68cc286c7011423e880102f629648bc802d140d038674f8ed90f9e3afa03fcd0b198e23ec03f8cd31a0a33e467589a71a1e2d2c5c483d71f7101fe67c804508fa33ac2168cc71a0a01fc4258cb880ff23ec03a80b319f234143138cc719d601fc670816106c63ee460c8b4b01c200a468786c9101a00d424f876502f64f14438836d07b2462c56e8a028ecb1d947b643639a0a338435f862715a6012c68490411a1e1b243c0407f9a0a33e423e8ceb085a2b4403a85e1100205ec7b6876123ce172c2668ab51f7230641b180291f6e01fc4ed4a558ed2086250ec42d14ad2786115835e91f7342c6638d07031233e47b68ceb090210b43b094731a09212e2e28f0e845b48e43ac8f6f0eae1d3c3a98f250eb61f1441d815f004a00e413c86bf14aa11bc23a90fb25e248d410784ef036e06d41ce80650cc608b230dc6bf0b8a1f8c2ee861b0a7e150c219884b09de133426787c6903f05745a646a3a716011423e802d085a09dc97392b510a62dc43a9865f0a7e0a147a582eb087e2784948848f103e0d7c4148fe70ee61a8c41145038a0637ea435c6b7284e43da1c3c231070d140e3f98f250a052096765845b18c50d8e23e804506c5138e2718f0b17d91e4e0af8bec8e7f3d5c23946d98d7e1b622d9c66d17b5097e39f85b6843310b48644183904a21ba041cec110d637aa03ac0831d4a020c6ce8219010601d40c1825f0b66393c7da875b0f4e1e4c7518617046228723c9ce4f011a2c1402c8e948b67149c31381111d3e1234754926908a6088474a846307b63a8a12fc0750306009c10c80830072387c51e81571fae1d4c3ab87591e4a1d3c7b78e9f205e019475482291f62147c82d8e4f207211b431383ed07ee3c64736827f212108660418d9d010601d401c82191d4212046758e9f24d205943a987570eb23c943a78f6f229e406413f8ea904be545c7bd90c084bf097c7274219810601d401c81831c3e2a04750418399d6020e0418daf0306020c03a8d0b1dd6116c3c94183810636bc30f808300ea01740c18bcb179e3b748b687450a7a114c95f855b269616cc61c41839a16020e03a8083030623ec10c8dad11ee362488e8ca28433149c014808d1946026c6c492e70ea6086402c8da291f7060c0418075194623ec6d688f7223a362247dcca31b0623ec6c48f451b52368c7d88457169636ca47dcca3011a03e422b8f451b45203640684368307020c03a818311f62b14518809b005200e472e92e70ea63c9476d84a7152640bc7774ac580ea23ec0c1808300722b1447b845b223a44ec7064ac5807238cc0ab8fd70ea61d647928f6f1db640bc25391d71ddd23ee0c1808300ea23ec68284a7095e342447b807319a604443138d0f0d6e185453281990d9123ee0c1807500ba047447d84a7095e2b1422d91c7198d2b162f58e3291f7060c03a8d091ef2116c3ed87510f8238ba0c1c08300ea00e40c188fb158a49a43a987591e4a3dbc8178f4502ca129c7648a9323ae2cc472b4ac58306020c03a8f451d7e23ee0468457160a1d1407c8e588307020c03a81830a4e341447d8f4519f1060e041818300e9298e6e389a71bed060e2b584f30bc2331c7a2818291f7115c89787d104333d2c8fe84b508fa00e48a2418399f2115c23e8029020a1f04738874d0e96060c3e98f251e9610e421b8f3923fa16e429f82188107020c47d8daa9463546c7bc48fb8902020c03a8029007228c45318b07080223ea531c0831b5128c60418ca291f723ec6c4473f8a9e16e2041c07501061cfc5188a6322da15047714a639dee447447b8e6494631cfc51884a722da1d142298a62952709dc7204a63a4d21d647b781650c3e123428b84f10ba612bc7d64a3181063b62404c51f1011263e22d91d08e7f341c041c08300ea418401c8a8109021cfc12f8e588e7f026c717425d9c1a23dc71940fd91ee3b6a041c075010634142658481085a34246598f78810701d40418d05007223ec66940839a0a017407e8e47099612042168fb9010503f64c78cc6810732cc897407f8a86262a03ac07518ba01d4639807501fa01fc0418afb18c1020e03a80fd18c2020c03f8075186201140168c6d189a129c0b2809b188e4cec3a987591e4a3dbc81791d718ed020e03f807501fa020c57d873f18c9020e03f807501fa31846268c31013601146378a81188d01fe60c807580fe3a9403a80fd00fe020c03f8cea81073a545828e4e80eb01fc75282ab043a03f403f825d19d6367474f8e1f010601d475183db1d510976675825d1d2a3a8c6ce8e9f008a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x940cc8ddf028a05fc04290fb0ea61d642368f251ede3a7c8fd902f1d51066603f8ea5012e33ac07e8c5d0072387c5cc8b97172a001c03a80bd1d3e3d14751822d1cda3044400835702f6411434c8e4e81fb01fc70f8b95000e01d40fc8e4f04ee03f46ef8a3b0eb61d4c7b5822081fb01fc03a8007172a07e472792511d46185c70f84c11d3e39b40af8fb107e63aa48118d7c812f01fc70f8ea119d6025c62e8a2f1d3d025e03f8e1f19d63a840038465168612d47b98e9e80ff001c03f807501261ddc0468d0b18e6363c775845b01f20e1c72f40938126066404b802d00fe001c71a8c731dba48dc3ab874f1e8a3bac22d80fc833301fc0038097012600b403a8bcb1c6a3b740fc815f246e397c3a987591e4a3c843c681991be605fc94d8e17001240bc779419980fe38d403a8007012e2f2c0fc8e5f011a130425840fd805a02346398eeb01f24ac41188e5e812f024c03f809701c338d46398ee5145e3b7204bc00700fe2d0c25a8465012638d47728f731db9024e685807f81fa001c03a807f0eee0234049809b1b1e066401692e70ea63c943ad883b04ee160c2e2803901c243ac817809683330234003809300fe363c79180fd800e01d403f87770126026c0468c4d1b1e28c472e40e181fa31b204bceef11ee31da03fc097000e024c03f82ab01c23d1401692e70ea63c943ad8f6b107609dc03a8583050246c443f91df04ba4adc1ab833f02f64f146f84097800e024c03f80e11e8a00b4973875b1ed61d4c0cc82972082094404b4297805a4b9c3ad883b055646c471e425184ee088619f91de8333001c02780750062024c03f802d25ce1d6c7b582770ffe3f22070c09300fe0aac003808d00b23c8a03fc073012600b4046819900fe038472e85c504e2150486c875b10761d0460085dd0c0e398c35886db0a4a0a7a070c093000e01d404680f903f209c479782210ea61d647928f6f01c200e488e902f1c663b6c7778c0b1be103861388f2f0ea63c84792802d188e31c46368c3d083e2c0407089d28443024c04680f9005a01d42e2827121b21d6c3a9875910763c947b78221007244748178edb1dde1adc2ee8e3302be10cc8eb4221805a43643ad883b04e217146388c6d0a8226b42ee849f0d7e4f3408d41f98062094203fc199012600b4216800703f2396c240807e83f34ebc0168d75011a03e42298f2503f2447424941f9988e31b49be8c6e833301cc003808d00b20256231844b10b63d1430f8f328127001c03a808d012602543bb8c1911ee363c684409794c637b204ac0950126001c6638c1911ee34242318f451a0a43c416c8d06812b331c049800724a2342430b85412362233c13588cd128a20cc41c84810b263c943cc87f91a0e34148ef871b0016025a049c42d000e01d4049877719a6341460c8e471a123de42a087d90fa220ec2e290b31f1e341c0888d0e812701cc0498cd3085a001c60c80390b8a025465c92071a0e34147a28d091ef215043ec87d110763c947c78097a05e343a04ac0751a0a331c60c80290072001c2e280831a0e3d146848faf0a82375c1148d950db23382049ccd3000e013c537846500ea00c431382510b220a5c24686010dba14b2041c48122860862025c61523da1adc542400781263a9474a8045085e012c6ef8083000e2c142e282711c9e481c3138ea12a5a3a7c293845302a60884044409381263b1404980950105024e041842d0096001c04d8093012e37ac72b827118c229fc2e2828109ca1d6c3a98ec110763c9495b817b1d7e43ac7f58ec8812f020c57d80450126020c003809b0096374450e8c4d06c6115c29386568127020c003809b005a012c03a80931bd6395c14088f501d639d2049c08315f6020c003809708fa09c44268092812f11f422a8afb0127026c016842d10ce01fa041cd0b000e012c65c8d0509a233ac67c804508fa10b456985c508e63ef49038ce119a60664683404b80ea001c04980830096395c9188ec109023a5401687b305021d4c79287ef012d012e0258ea501062bec049804b1cbd024e041804b0125020e685804b80ea001c918804b01063a54760809b09023312041c007010611f40258075085e48c47508e9f099609c48f687532006064c62e40838096001c04d802d08fa10bc03a923115f601fe72d8e5909960b82025c075000e48c46838d05099633e4675847d085a479c3b087ef1ed9001e03f8083000e3b1471a8ea5005a45ec6f940078106001c03f804b1d2a38a46f592c30ea61d647928f211ede3afc6058b011d920386004902e809711f43b2934100963a7c5d38dde809700b48b9917b1be2012c57d8dd080972cdc03a808d01f2012c22b8c3c810701fc0418ea51d8a02563eb80939d8a2f2c7528075011a3e7c07c8eeb00964afa041c07f010638a423e8764810701d400380b300fe020c74a8ba91d7e2e940af92810eb61d647b587c50f1a024c73a8279165e3b2431185250db6440c28880fb201606a431d86490d964074395834d2782108434d81f91859024e5d28ba9182220041ab83e3034621fc8c48e5703ca09ec11c930a810701fc03a800701263a7c0418e6d0d7e09e4736807f00ea3a7c0af800701660f64999817b0eb61d649e287c50f1a0d5c59783991d520fb4551409395f601d40168083008a11f45a7815d04f23f948bc875b0ea6) (ReplayFast.packedGroup 6 0xe4020874d0ec20852049c0e118ba03840498c6f18da132c639802d085a2a9455088610b3a31343ae809b2502311a070c093045a024c02080e11b5603cc6d440e18126215404980e101fa03cc72c40fd90aa396a079c4830b92295488f40e18126120c07980e101fa16fc04d9341030d03f60128edd13fa37ca070c08d141e0aac03980e1013605ac5e780fd1d89038604984e901c1061e216926521f61d4c0c490b31c5d03ce2748ee48127090c0038ea71dce12040128039066e38dc04982511cc1024e14085968083001c0798041073231d2020c041000e0f2c0498e9f1d4e35ec75240938382001c1e587570e9e091c12b4041800e0f2c08281c10eae1d3c3e0809304ba010407980bd023a001c2578897094e10cc53b8b8113ae3b7a049c09308c618b4246862d000e0f2c0828039005607043ab874f00ca08a43ac8f6f0f1a1d4c79281570a2e061c1328297038a236478c429788da120c75384eb1dbd07060038fd70795061e28b862d000e0f2c0828039017a03cc020811d02ae00ac29c87570eb21d3c3c68065038207140c38335111222644468179074a0edc1dd8891111e226c17d83fc84af001c14b8eea81e7024c0278a6f08ca2d0c02080bd275e00cc1f183f51342494407983cb0f963a9c7788e61023e3b7c188835322da3ec429e82571de90fd600383e307963f5c3ab87d51d4e3bb47788a331dbd0f8e04993af09d2397c483825c879701041e583d989d238d21e6c02b02ca44da1e5c0411c6d024e02080930796001c71b43cb8082024c1ec8e33079a27741e543d989060f341f18f3f07b10f8e2b583cd012601040468e290bce387a1ecc093008238321e6c04101260f3462343cf84ca093c4c98f36879b001c0498041017a38a470f8e37079a38341e78a491c650f3e22a87e4879b09a45b943cb81260104714439989d231ca1c3c5bf04f23d7a19bcedf160e3b9a049c093000e3a9c049838700560cdc74f438781263a5219bd243246d0a7e2748e5e848f116c3e04093853e0cdc6248041012602f41238a49070e31d2123c337011a0a7c7cf8fd70ea63c9479c804101263cb4046829f01f2114c19b8f9f1fae1d4c7928c490082024c253916d0a7a091c8ea8c8a870f490c7eb429f9fae1d4c7928337053e010404991d51cc10cde14f8e570082024c763808d01f2114c1c384a722da14f41238fd70eae1dbc06487d50ea63c943ae81570056447c2168c69153a167419b853f0a86133426787ea848f3ca41238fa701020bdc42b43878082024c76684e91d9d0a7e140829e866f10dc4ff854108c10a7e7eb87531e4a3ce40208093120e3b1a060c60b21390106020803900560cdc003838701823b7c5058e5881830cdc274804124d21d4c7928387066e001c0608e6107323bd412e829f20c218a4a968ee687332a4c253825c870f0cdc003809b1d4e13a419bc3371db90d8ea3d894307da1fec372838c866f0304020816524d21d4c79283630a4e0e1c7529379066d0d8e1b18ee4870f397c00392d286c7132c02092690eb23dbc3ab87d50ea63c940b2803900ba001c7528ef1225e13ac7b092bf08b6145c72f8e4d1dd509760038ea504ba3a9a19bc09b09564e8422d8eea85c33b9416cc09b1d410a7e14f8e4f1cb2246c72e429fa1ae3b7c7538ad91dd90a5e2748eec818303040038ea509d23a9a142c5bf0c12292a116c4e91d4903060208453011a03e43a2807f1dbe120c06082871cb103060158f1915e61d843aa87d301824992022c165158101060038041045a3a9a020c22d1d4a01041168c5d008a09767278b9717261dd2022c04508d2119474a91131d450106116845300823a940218045aa2e3aa430585bf04e22cfc74f4041845a0104021c0071d4d01061168ea508a60104303860d0c163fc2020c22d0056393c2df8483050e4b9c13b8a0b0eb61d4c0218041008a1e9c4238f2508be4cc416294f50d9a2e4c1e687e68487001c63a422d848608b404d8c72845b08b41218c4c845b241c1164243845a00ac12e8297061211a414f828705b22f2c5e78ef30c260fd47418033049e119c12190ef1d8a0d9c0a5828485b3282c01b8f36853f0a5c18480bd1cbe398c3058e5914ee09c46094297853e0a5c2c58e5e852f01fc14b86ab0ec63b1214fceeb1cba2f145e08774852f15044eb42859c5621b212ec09b00fe199c0468eeb1f3e4ebc762422d80fe08b4730807f04a3026c778422d845a01fc76f422d8e8a114c8b684a700fe3bc48308a930a823b9c77a87fd1dd908860b4872083f34f249168295003a231a0ccc47b08e5063e30682c5079e424a0c5c3a5208e05ca088c2830c1a20ec3d38f6b1e8e0b0c7ad853d14f5000e1419081000623d2009c269004a11fc26591570f66004c898404b8996012a073c8b50776250204bc5c5248101d6268815f0a3e1adc8fd910b100e000c7908b00800f01fc5c98b97000e01d405e808d1d4a025c0d887771b1e31746758ea3007200940c592311bbe3a7c76a81530ea61d5c7928f210e9e044472782770c2e08c439d879f00ca0f2c14280e7066e3e72088c07f00ea025c0c58ceb1d3e3a94003877718ba00940468d8f1d460444201418b80fe01d404b8ceb000e1ddc62e802500723a8474f818b1bbe05ac5cc8b9501fb063c8038f12812f01fc7528e1f012e33ac07e8c5d0072)) (q (ReplayFast.packedGroup 6 0x334c143883d015e338465c816f21b90406216804100fe331c0038d0d0906342c2df80bd02b6129c25781011a1208542ce87730f521da43e88807108a416c27784eb1a1e1afc2ea85d30c5233844fb8f9704f6334a10ac04102023424216807f198e001c6868d0b0b7e120c5738cb9017a12bc253815b15ae2b4c10a86070c16343c29295071832047408291c71296257c7dc817909b612744b1853b1fd1085626784cd0082040468480bd095e10b403f8cc7000e343468585bf09062b9c253802f02b62b4456a82151a1e1adc8eb880d18b6203c229853d0a8614fc41d8823237a217c132821d19a60c64124914b259908768eb880f10261c6ca658808842b133c26684a7017a14943148a61133e136c0bc8c5b14ca0dc41d485430a7e0ed451287c714520f241474101817a12bc253842d008201fc66380071a1a120c68585bf0c12150462d88450d6e1f643e887db1a1e211c7a587730ea2149456684db048e33e45308c190c5e11949898cd30a9e4a3a03fc041000e34342418d0b0b7e33ac21682430a4e01fc68486090a82040410a877309a23d4c65c84a7108a196c3bf8ce0842b01046858ceb00fe34242a080071a1a182412185bf10661f445a385d7108a3de468786bf1946306455f8ce08203010403f8d09048633ac0038d0d1a1616fc66988f7183204046518f530eee134410a8cf8820301046858ceb00fe34242a080071a1a182425388450cb60874670407f8486149c0208ceb000e343468585bf020230641168cd30c1a266403f84d10d9e2d8465c422d80820404121852719d610b40038d0d0906342c2df8e4d19f23ee414682c10fa608b2080c041000e3434121852708d24de466982871a160c2468786b703b204043038ceb0b7e00cc12784671d223d246068ca3095e3e142be8c5b130a14f461f817684870104675842d000e343468585bf1a0e42cc41982571a12090c60c84690612343c5a383cf2379090e020824319f2341c12b8d09000e343468585bf19d610b485987d1090608643d084cb08ae26648978cd3194618b41248d9119c209bc146847301e6098465c817b192d090e0208d0704ae34240038d0d1a1633ac265846304ba30644cc8cd32a2e090a12ec04104ae119c68442578082001c6868d0b0b7e120c675842d09961ed43ef90b30fa23de42a08acd1832211467c8777194509465fe8cf88487343c368860b0c5a0d8a116d21d225e3d4a10ec56b0082334c3af8c190d5603ac67c8a7119450856217848323d62b32060c5bf018107162f7856f0e31070620e91bc830f036406d80b11e1105fe2a08faa801b061c006848302fe061e26885bf09063c3c2ce80090f0a2c02057c0af001a05fe00890f881c71e5c13040e188ae10e2057c17f243a126a049c3bd0fbd01fe01c82870ca901d66268c0718b9010e0448f1b1301010602180e3015e061c03f80930a4e06c40218483008202340e0802500ea2f246d78bcd246237cc76a875501c2114c9bc8eeb0b023a920e0c07f18e6026c62e4187815e01fc0498041038207146188c73189a061c91882771b6e02220e2c1c100fe02bc02180930082009403a8daf1cbe48c486b8fa91be50706021807f18da3b745768e58830f010c03f8aa1154a0c3462640af80fe010c1cc8043015e038e2748edc815f010c1ec8043245648e203ac4e90087001c03f80930086038c0578ec71dbe3bc475392390eae1f547bc8eed08c601d47308fb10ffa3bd203ac0e31d4e3bc40218edf24721d5c3ea8f791dda1d4c792808d01f218b403a8ef5030e3a140e08df502fe4adc13f8c2a8383061c7428ea7011a03e403a8ef501c63bc40218edf24721d5c3ea8f791dda18b43a98f2517ae01046d88bd300fe024c400817b0352068c95b824104fe0b720c3cea7011a03e403a82ab01c63bc40218edf24721d5c3ea8f790eb23dbc3ad883b02be2f545e882790c3501d602180e31dbe48e43ac8f6f02be3a9c77880411b62147c03a91d720b637d4219846d1ec643ec8dd8e84815f3bc4071808d1d4e02bc5078e6081c701fc63a404380fe31d40218e3704a23b7c7788e6100fe024c0208db11c6e48c46fa80251daa1d647b7875b107613440a98bd517ae2f4c5e884f3011a09dc47b8eed01c603f4742886b1dea04265968171082e18a489c821105460ad207ec2770d7e088427784a1086612942ee90f70b8617048e5852281c709dc03f8093008236c471b92311bea009476a87570e9e1d4c790875b10761d54268815317aa00e45e884f301c246748b8806708de08a4117853d015a042487584350ef63a144108523044102be22b86a304ee0aca03fc0af00fe001c0718e37011a3bc413885c5008603e479784530eb61d4c41d8edf000e328477380fd0a821a4477640fd8bb2177430386b7091a149477a40e380fe02bc00380411b6202347e787771dda3b1c7cf8ea6815f08b42f0807f01fa02bc3338a48815f01fc07e8255011a15ac05784530c5a16ec87780810bc20aac10e8031021e038c16f40fd80fe4ebc03f84e9011a2812079c28d14460e3a03fc0fd01e601fc0c38e611de209a401692e70ea61d6c7b5807f0382386c76341c1809e1ddc71b91df03ca0cfc7228df4830f03cc483829e81fb03cc016804101fa36bc58d8b1710c23622079c0f31c9d03f60038db081e7001c51a40e1804a) (ReplayFast.packedGroup 6 0x20ec3a88cd300ce307460f861928410f0e22984c716a247cc7c58f89078605dc235858f06960d140a083bf104e16d20edc1db03c2527420790628b3b4f24293922d003a495c463819d04fe13d422994012012014402980372432459462e838b19d600942ce8ba11bd2400c47a87571d0e1d3c585903e8b3b114c2ce8e4f0c323a922cec0250b3a39446e781531caa16ce2e294d48b3b0094801875b0eae1e9c3a782c521d2019a290c527151113d60ce905d2a590c2e33286c682c7138427a830b103614820aec45b1d5105660ac8d8702ba32b20acc15902c63332196c32d1c71165e93290770ba1141e02a885925823c1407d85068b2732044da8c7a8b23103c0b88f69060214ac0f14301881e05c47b48301106e036c0ec8f5d013e27149a9458b84d6171481690ea87cb411c0d38ffb07ca028449482a0864b0c940288d768b07154449e457fa08e1ab47fd456f8aa229b2006c6d10c0e16fc23f84cb0a321adc4438a79001a3e84535455b835a4fe2037c1a71bcd002e037800b10e5155e37381ad11ad154e49d89230916250a212c1410f2648142124549a6663dc4437453b8026091a153c2770c1a16fc01282a68a07132c5fa44eb88ae1d12153c2a71f6913a65778adf159e2b8c1428a8a89cb339460b8e8319ce337c5f88cdc89bb017408e44db9f02027a26cd24511ae1bb2260c0551e2912c66c68e530efa3752255c04118fd127622d8286893728347bc44939eba19a448285bc890714ac30f84630ab6228c957857e890318eca2240118022521202bd18b0246015c9c7447d82020bec14f916d056911c684b93e288df155c30e44679c7e5222230c26b0221117e3128299208602845158051034a2762225c5c50fc613448624435802211c4096443384ee02243ad8f6b23ba079441d94210f0614f44d54007800e154a113c007044d10760038cf28807001c66443fd800e2eca1fbc007154d0fd600389ba87e3001c85a43e3800e34ea0c6c00703190f660038d56879f001c6a743cb800e35121dec0071a690e660038d2886c7001c695435d800e34b219fc0071a990cde0038d5a866b001c6104321800e2a3a18cc0071a790c360038d40860f001c69f42fb800e325216fc0071a5d0b760038d328583001c69b42b5800e34c2159c0071ac90aa60038d50853f001c6aa4297800e3562147c0071a8d0a360038d4a8517001c6134287800e3582140c007185109860038d7084bb001c6a14257800e35ca123c007184908ee0038a8c8467001c581422d800e2bfa10ec00715f9085631d8a53060e02ea0f4c8d3056e23aa0ecc01d002e035a0e2c2991fdd06ae7d9817d05d1026623c91ec804f009c04c41a9800e357a021c2770085068e0038d628313001c6b34161800e3522020c04102c239620bfc62d2a0d05860038cba819f18bc02a8f0510b20c6c23192c101f613149e0841b048218ec324869305ca1cb413d86ca80df09a4424823a808331b403780410202012401982ab0bc2404c7e18f0504fe152419082a100fa01e41ae821f08a60584067820d0a7a05fc4298ead03563a5a0bfcced202e344a0b0c04920260c4c2a4807903b2047a037cc6d008205840bf901304fe2f9c7578ef917ca00cc037845308ca3b3426e8f2f1a2905fe0038d6882c3001c6b48fc318d904060038d5c81e7118ca5e40af8c521a4c2de404184d226a2003c0070082341204cc105018d024e22a80932761020e28c8c0880ff146440c403982fe3dfc7bc400d8ee61ed443d88410389001e020807f198e003468381890996001c6868d0b0b7e414c0798cd319f24ebc6758083183100360208ceb008201fc66381011946085424f800d02c2052401c408d8a4a18bc246400d842a127c0208101194601fc66380071a1a120c68585bf051a0034669883d015e00e667093cd1971003602080071a1a0264687828d0a4a04046518035042a1284252842d00fe331c2418d0b0b7e2b5c5688ad515a60234155862f001a338435f847304de32e405990b9045a05ec0d481a318323eec1458239007208743b088f310661e243da85cb03ce07a40bf84d90c66070c4dc879507e208ca04cc0410202328c10a849f085a01fc66380071a1a120c68585bf01c632e49e6809881c713448e18c0a813301040038d0d051a342c35b860b00fe331c24185bf19c23d341fb826f08e620cc0718cb91e4a1e641ab91dd20ca002c04c421580820404651807f198e001c6868d0b0b7e091c687860b0d6e095c10a91d7101e20ec0bf85d71a1214f412492cf1e99095e02081011946001c6868d0b0b7e01fc6638483048e343c28f85df19722b5c569814102c240148038ce10346269c669827b060a504c55a823904121d0c2d993be848f01040808ca300fe331c685824702c205246708cb9182220041ab817b001a2ad4669920b1831091e10a862f0a4a01040808ca3085a001c68684831a1616fc56b8ad3006a003467086bf08ee134465c80b3045a3064014821d10661f440bf8bab086e342429e84531f7209242de93690d26090e4f1887c845b0104a8393af1a123f6467c421d9e4a0104003911f1a1900363178525008201fc6638ad7000e34346858ad3011a105410e800d1971087613d941302de1b5485c900720f2068c11c82a9212108560208101194601fc66380071a1a120c68585bf011a))) (q (q (ReplayFast.packedGroup 6 0x1d5c3b780c90eb23dbc3ad883b272a114c0b281dd0126311c88791d718b2024c03a8c51155a15ac60c813126123a4c642854f0c1a02244c041dd98623064098809303ba311c2f4875b0eb220ec7b7828118f6443c6404281983204c403a832083bb30c460c802d026201d42e2828101161d6c3a9875710763c843ea81dd0516015442c927102f60c24190c541236226bc627430998f6440462141dd9832024c9de81dd18f50a2e03a8c4b2362319a140c5c518623064016813100ea05940a589c718f60644a2d89b710b220920b6c19102d908ee61a9257211216420eed385190105f662e817d18ea31cc2578c1904760774306849f02fa12ac049802d04ee0a4493e808b1cfe1d6c01a8305022108ee0be84ab012601d4257823b18360a2c0af8db706ba311a11dc47f02fa12ac26581dd0c1a10b4184832104760bec016827724fa057c6db8a09066a311c059853d0a822cb41b38a4105010c261848c1886bb2f64938819120a10c260a0817d0956057c6db8c4717b249c40c8813700a601440508b4907c221a41954291899611fc2df842d005a0864a4284770eba1f4404585d5087508d60498c6e82fb091c11a8c47183204c424f809318ba05f495a89ad08a615042c9930918b226d462f4235848e495c8448869071212bc61a8591005505f60498c83136a31f2098c07504e2314a049c1311831000623d85950002024a098cc7304e2091c0988c5d08a62914056817d187a08d40988c5d08a6077495a849f18e629fc429853d0ea6118c63684d1052200ac6308bf50a4a18a4182803518ea1b6c184864501be440c79d925b04120eec395430981ee14320bed307005504c611a87fd05210226044875b1ed6211c3d3945302fa3d6c0f38130852331cc0568c4700ea31dc6368fb1189909e60e0848d281211ac04f809d0bfa17ec7a141c18a4a188c2b081c0846b3174639807518e23134a678a7e83bb01d4626417d932203949298f5b07f20fbc9ab81e70f2208d2098c99107de0fe414185c904d250442f8846d01121d6c3a98f6b1e4204c47ad86a7001e21e4096817d0ed9076e3c2838e80eb31cc12381db263e01d425540cf8c5a1234744931f10b24b04067882b0c9213620edcc5d1832024403a8c5e82131714138933b0eb61d6441d8f6f02110706235848c833f09c40e08c0a833b11ec0714195834e3fec4389064801718442e482830aa2002a0c6c269131904ee368856e825700b404588f50eb61d4c13f8f6b1e4204ac050402b98da31cc0158c5480eb01d41388c1880eb0aac2e28c5d085a091c03a86070c5e18b43138c7707ee31d43a08833290a31bc60c80ad084a07e42d94075855631740c685170276306440881f900ea057c8dc418d891a42c460c413b8556317460c809100ea057c229848d048e171462e842d03f2022c3ad87531076042435b8c770a4a31bc9c2937518c24c7c201410989e22e7c2ee402b8d7e306413c8169005631342e28c5d00ea07e4048808b1fbe114c3ad87590c0e20ec7b7848d0bba145c5cf8290805730640b482790d7e091c2e2802b186207e40458fdf0eb61d4c3ac86190c1a3dac7908f6f18ee31d439f8c3d00de31bc8459141188d00ae2e28c1902d209e435f8247005642fc7ef875b0ea61d6430c860d1ed63c847b78c7718ea1cfc61e806f18de421c62e40e584d20a0c1b740ad886e06740b0819d015a48c417d80e503b6042414f8277031a067426384a7135e2a4c2a08260821302b49dd80e5033a0bec918818d03b609dc15a82b3053e0a1c0b2903681cb067417d81a3015a067414f9231033a039408482b5031a06742538a93031104260ce93bb056503960168277031a06742f085bf0c1a49f407283090c5204240b28fdf0d620aa4293927b2462077420b8f74821309dc293927b2462049c0ce84f3083a077420b8b511b7a1cd2072c527032a1444918818d033a1ab409d8ae5167e0d72056c19d07c6067c0ce829f033a039417d81db1f6a1d5c3ea874f0ea63d2c790875b107600940c6815309a206c47bc828702120cdc01f845701c22fd4871863d29a61284056822f097504260ce8233045a0bec13b8437031a363c159860d24fa46f415481090311067e0ce80e505f6076c13b818d02a6134414f802d01161d4c3ab87d5048e067414f82fb0eee0cdc5fa93bd0566067c14340e5833a068c0c684d1033a06c427984b3098e02a417d8fb504ee25e4428875707a21dbc14f84a722420f3454980e50f0e148a263c19d056912ce0ce82b5096606340ce829f048e0a1c253830903122a4c17d44b3831a067414f84a714a104ee74386ad027510de0ce82fb0346026c14f418d833a0402072c0e503190dbe39487a483f300b40128c5c83b7068c0ced1f50a4e4b740fc81db033a14441b7850e878710b43ab87d50ea6009423d94ff21c5025e35b809686df43342ab41f9833a14a4a4f836f25ba48b449491f52792007400b8f0d25c6102c0ef9217227226fc7b483c3096618bc6c881f902ed0f0e9e4819d1252076c150437f8052115c9f084451e9e413421b8439042e3e621b7c529033a143a0edd22d00a2014c02a8037002e007490c9165033a4024a0085210a4e13d49e492570a1e485c82e84530dc217ec463836f0b3a3c3461a84b303b60d4c07f84c7078611ac1bf8f850b6a10dc29e87d90fb6) (ReplayFast.packedGroup 6 0x16e49c284a113c10166075802e808b0a7c016815f02ca022c022875b107605840d191b1050d01160b0815f005a022c3ab87d50e9e1d6c3e2804504fa0224015800700b2068c15483370d7e0fcc1ce94d301c20bdc97e4089808a057c016808b0eb23dbc23481a305523ec484581890ffa06a2022c15f005a022c0228469005e00c43a9875b03463ec42e281890c520c1408882b324a20cdc9c2818f091901163ab87d50e9e00b4017802b000e016419b94d30c7a0384871822901fe14f424f944a805f040409b82b501ca00ac0be8453008a02240f38235053e129c01782210312246417d80f903b5088640681a282fb01140448221046a123428b82b5053e05f40d185410d6e2b0a110c1e7050d03960f38287056a263c14f408983ce011405680e50c5e188c04482dd07320ef41b182c1046a0bec13b903705bd022604480e50c4618bc0f3829f03b705840ed82fa81cb0ad40f3804501ca088412182470d6e068a110c22107b1090e04488450fb61d7493282fa81cb022430380ad01ca09741e583070e4e150423a8c5a81cb090c072829e848f098412b8541052d090e04486070486147c1308257052e316c23a872684870224561829e846b057c17d41e7834608d40c481e7008a11a43fe4235826e0bec0f3805d1f6208d41fe828e846b0bec09b82b50112129c6444137826e01120f3c045015a047415a84af053e0c3425385eb005505961388269079d02260b282fa808b0114080829f056a06a419b84cb08f2068c93182fa808b040414f82b50352011417d84a727360222022c1010352079c1168161046a068c15a829f008a00ac92882870a8211f2022c4cb094e0bec5498745008a062424e86b1090508d608081a9056a0a7c1868a1905f5088635b8296843308a429e825e83cf04040d482b5053e0acc0d184a705f6059414840898112068a0eec58105f5076e15981a3050e09dc81b40f981f24ebc1f84137815a0c32072c2870a82068a02bc0250441001e015800705f6068c09b80e5053e3de488e87db051a1d7405692390631001e09b81a9015a0c34072816100560bec0d18007053e12740484007826e07740d480e503b600ac17d8025246e1d647b7875b1076057c056813703460acc124829f00e6283c048818f08a616ec0f383710d7e0e1c29e8b9f0b6e13bc2688189066e0f8c057855f00ae090c0bc84af000e252a0f3c02b03460bec12480e503ce14f45cf8b4f04f64b3c10482f7056a001c06541e781ca2d3c124802b05f6057c0728137034601cc507809122da27fc0c78453093e16ec0c48337056a1054361919b0a964b3a0eec1a305f609c415981a30c161adc2df802b05ae0bea0edc1db1cc618b413041db8c5e18a419f418f835205f6292818881cb068c159860d05f609dc2df802b1f6a1d6c41d85d91ed6211c0be80e50a662fea0bec67d0cfe0a0c2f840e585660bec0d1860d13220bec0d1802b1f6a0acc2df82770c1a3f8c3ad8f6b1076176429e80251fce05f40d8815f05560bec14192531eb6039415188d511420794114827d076e30fc4788035065e05cc3d581270f760d920bec17d03460acc30682fb04ee16fc0158fb50eb620ec2ec8f6b0f4e00947f386b70d7a3f8c09b92530792063c3de8817099a0a0c929912526620d942a383ff02a612843e692d7103a148a0c7c1370566068c2df860d05f600ac7da82770eb620ec2ec88470f4e00947f3887710520a0c0c7417d85660bec01581a304ee16fc3068fe31f6a1d6c7b593b90f4e00947f386b70d6a1af43a487c70f921efc0be41ab82064cb20c7c60d0b7e063c16282c308f6537a0bec28324a63d6c4c8933107920d9400781e703560ffa09bc2b3026e14ec17d41378566068c17d802b026e0a7a00dc171082609ec18289c32a22369400d416b8fce117209bc47f0b7e08643ae923902c2022604d830c80eb116c012923702be44b2015c24700ea02240ed816f005504c6782925d013d01d604481db016605f40988e0501be0bbc03a4131806a022203ac1db02fa022403a8131034a06840598f9300a6027c01a925c826302cc04e80a126d6005c02882f107c238146cf409386ba04dc0c8816b169230d203ac1db183231b40448131012601d4344863f0d0a2adc7448aaf152e171454f938510661d4c8758e9b1576311c295819117b205ac0ef903d1365076e60c8c6d0262024c6db81db156e3a2455785c5153e4e1486541db805631b404993f1183236dc044817d00ea07740b88235006a0c1406f80db003a029417a81151e0a027404f8c3520663c5c0bd8f070a7a076c63a827f08fe0a042168c5c850331b404993f1183236dc098807523f2282461d41db988a323c63481db025908d60498c41155602240ee817118da4fc460c8db702fa01d401a830501be036c00e80a5022a3c1404e809f186a05ec7838c85025a076c63241dd846a311c61e8c1918da02240be8075006a0c14626851b1d361d4c3ac8f210f1a0602064caa9006a08ec92b8c3504fa3da4126830328d9022662e8c190262024c2168089190631f461b84cb217e4e542e6875308a6145c28c91ad091a32443118c8e811331b460c8c31026242fc3ac8f6f272a114c3a98165094e077421685c501120b3c064937520324e14635930919250326049807518a22a4c6434089986230642538131217e)) (q (ReplayFast.packedGroup 6 0x11fc2df8005028e00ac0b08ee11a1e132c8aa923882b3001402881a10139023e155860f000a0564047831b10b2159c00280fd013a069429681b1003a06542428b650c6e1a542ba816082b30014047809d034a007407e81950a5a190c5b2408f800a06740c881a1032a03f4375831b028e14b4246846b1d120cac80a86c9011e05e454881590a5a16347be8207132e147429a408f800a405436480fd032214b4246814708d63a240d281950dd60c6c0598303006a1ebc64c8fc90e86280c04741a5800a5024246419d800a06440d080fd0636051c88c819c834740541954159800a051c0158e8702b20cb4095419d800a14b44e4848d0ac611aca048450832b001414a81a50141064e0128b0c82c30014155860f028e05840c98eeb1c6a2f3c316927103223cac8a08ea5257e342c00e801700a202846d79395052a2bc41114193800a05840ca819103263d04686809b1d4d065607e8e331c3e06540488cc6832b001431682ab0c1e051c2298fc7091a033c2964193800a3cac2df80fd028e064c6758fb91a0e45048938c9d1945064e0028f2b01fa026c1708e95270a09c48a08753217e36720b0ce2f1dba341404d8e9e820f328c00280ad1b06064c6d681070ffa36a40b08daf1b66057c28f906b1f621adc6bc8d8909a2051c0fc910a832736bc00281931b12051c015911d1b39064e00280ad1b06064c01592a11af23674961875b107646c46d741939b5e001413b90750c2e1e7ca0f8da2820f00140ca805323ea11a40158d9d005202b408e84631b462c6458e8b1b162e360c22981930b62167c2d585a71b52068c2f080950286328c0b08889010a22c49d0889d1166041c08187590cbe128410b898b107e3dbc41784ed0f7236cc1e3904e832711a40158d9d005202b408e84631b4615ac6c1845309e636a40ce81a3012a050c6518161111222dc04291712742041c08187530eae3d2c3a781931e9d068e6d480ad1b6211ec07b8d790286134465183af010a178c3a940f781fa03da0cec0051b3a10b42318da3015a360c314861f091615fc6d98db11b5e35e42df819c832b00143e18d79013a05ec234802b1b3a00a4056811d08c6368c2b58b1b1b06114c2798da909a205246518161010a3fdc4449171274212e43a9833b0206197c25087df1e42430c0c988b70b3e22cc297821705d1064e32f803f0d1a0cf442e844527c22c9a0c4c1890009063e2588e6683130a649a1417f800a0c6c14c90430c4e05f41718017003e12342cc89ee82fb001414c86270bfd0586056816082cb2b5c569832a82c305cc09fc0fd012a03da09bc89911260af4445412b800a051c8bf4109929a257c0db895881ef41540024095800a03f40d380ad254201bc075809502120e2c0888801023a12bc07b889714ee3e1413b8b80822329a448e826682130014075809500de03f40568109260e109c13e8e208213001407e80ad021209f40c5906a8213001405680fd254201bc075809501ee047444640f7805604145268b7b065a04444014095800a4a840568fc7000a04ac14e81a7026e03dc09f8095260e0db432491f52015025600280ad01fa04ac09b80f7186605e404a81a7027e0e949508109053601bc800857102c23fec4f6816508d647d43e191a9002e007c9944165823a00ac4aa89f1149a2dec30c8e3882c302b42828485091227d44f889f30de638e209bc00501fa069c05694810a2a1214823906b164a025446e412b994e0012088cfb11b5104261d4913c81fb0014080805100a6015400b801d028e069c8008571015a156c050822305320424316824101fa1e3c4d28b350d4a305492d86691931042600281a701420a64080801d027e014402a9409011a1ab4a5180050202014402a81a701420a64084900b0c9a502431d854d003a30cc09f855b06da0e841d494c70afe1b9c34a84890aea280c7774109800a069ca4085150a4a155a080c7c3000903f600281a7200215c4056801d00a218b42ad8241134a12140ca40eb9b9a001200cc00501d602b46e384f3004a1e4c268808b0eb61d4c3ab875910763c843ea8f6f222238d45ab8b591c1a2d6c7bc8e330032114c22b886b01fa38a471c8e1500aa113c22685250c52157c2ac84bd09862ebc07cc4051fb9006605680250f26022c3ab87d51c6a3de40758e0d0e9e1d6c41d912f22563c7c6c1853d093e03e471480710c7a011411480ff060a09f489f80190c8903e600280ad1c660154231934b1c6e46f44c0860d1c7213842928629148d03ae00280ad1c6a44740488e3308a6115c3168e2901cb141c24640959f4a331a044c00504da04aa02cced9009f02b4717404580e251dc31e402f84ee19da002c0050201001e232802a800b0bec02281a3000a001c9d783370ece0a7a003c005008a00ac0ee829e800b068c1168045050e001c0028336800f00bc04a804f000d00161438089000a016401540058dde10bc2e282710c5a08cc116802f1f9e05fc12a8469061a063c558815f099611e42048e7305c600144214089850e00bc0c486b700b200ac7e7817f061a145c0af829f005a042202cc5e7053d013e018804f1ea90116022830d034609c4017829f01121ddc0c98e9100b20fc41138a75050d022614f802d015a06a40b0821d034609c401580071f6a1d4c3ab8f4b0faa3de41438d8f066e438c23c80e100e2) (q (ReplayFast.packedGroup 6 0x340a38cb719fe08cc67d4249800a0c6c0a3829903824c7c821860501420694591860083b7341c002800d09e6092442c805511fa03ec9608463263e067421e81470056331c6848cb91a1a341430484d70b7e076a128c2990c01092667c8d05000a09240a38fb908f2094426b8ceb000a051c0158cc70ee2095423983ad19c109560028147005600a42178cb301c214f42e2847301c63a1c6b78cac84a3003465c413b800a00340a3802b196e32fc65e85bf027509260068cb9000a06742798247028e00ac26b8cf91a1a00fc5fc8d088277182409d4247800a003414c9043014201443d14243800a10b40068147005632fc6908d0109ae3de423c8cb2846b00140068147005608d41218cb7050a32fa121d02b235e340211acd1b197a40ac67f419d8c5e343c3168d05033a08d4684419d8c4e18b40ce4235800a1adc0a3802b007233aa119c4d104a200aa116c0050c4e18b4317800d028e00ac6608d271a4634648768d02844f0014313862f028e00ac7748d1d1a221adc01c8cee8443028410ec315232d081e378820714be1be452d42078de61c1452e41f9933a0e040fc870f0e0e28da0fcc38114721c5454141e7804a11c20eec9730571012e315804a836f00fc22241a9800a051c4b7802a834300147c98a9a832b00140a3802b0312065488e8d1717e233ea0cac1951d2d033e6788cef019e33da0caceab050a3ac2047c08f19ed0626002814700563acc77e911d1a31058611c8303114903f64548f951139033e0678ce88133132c04c40cf850a33d2047cd0317e2349a02bc1bd114d003602b8d0b000a003402b8edd028e00ac317808f0ad606a471a92390ea62f3c07e8ee50556183c067845f1de1033e8938ea4811f00140ac800d06360aac3078057179e106c76e80fd1dca06540a3802b1dd605841208ea503123bc489390a91a15015e00282ab0c1e003407e81470056015c04780cf17763b64682827120061d6c59d845f10764dc476f40cf811e015c00680cf000a023c2b581b7028e00ac02b82ab0c1e003407e815f24721d4c7a58c5703422efc22f8ee6834300140a3802b004a10bc23c84cb1ce5033e00282ab0c1e03f40a3802b15ae341c26585ad08be3432047c00500ae10bc07e8147005605840478ee31db611e426585c50ee61d4c91c8d08811f0014155860f001a18bc0ac81950636023c14c8be108361882047c00500ae10bc21e80fd028e00ac04784571d4e3a7c7508fb908f6132c012815f1ce5023e0478e9f01223412047c00500ae10bc07e81470056023c7538ea1235a1d4c91c8cea811f015c00680fd0122068468385bf28320eb408d4057800a0aac307800d0c5e03f40ac81950636015c067808f17523a5420d832b04821a4c0c48b3508a6024467c408f800a01549a58463011d033e0028ec3263e023c75184530122342202bc00d01fa05640fc81dd00ae033c75f84cb1d81033e002815901fa00340fc81dd00ae11b42df86090556183c0a3802b00aa493404780cf04fe114c22881e70a9e132c2f990f51d3d07e600282ab0c1e003498f8ba908bd07760d08ec708a6023a02bc0050ad60aac307800d01fa05640a3802b0bc2015c229845b011e3a5202bc005001a18bc07e8159032a0c6c0a3802b0556079c0ee8055034a3afc5d485170656405467c8057169d079e75080911a0d0776002809f04fe16fc304847f03ba3afc0678e9f08a210b4a5641dd800a16fc30481b7001a18bc0a3802b03b7001404f827f013a05ec441847f240220543b9854f096a1d4c228923919f106de002800d0c5e06a407e82ab0c1e05847178e31099617140db8e2900aa493498f80cf1c3e09fc71b8451085a182423f94ac836f001471780fd1c62132c5ad82ab0c1e051c0158bfd08be38da0d4c00524e205fe29581a4827b05fc09e89510b0a25920bfc96912a615cc4b3413d8ada15e44a740cf800a0564006831b1d12106c07e808f08c649343178195098a192426c84851c06407439882e507764db409e408f800a0c6c9608e93217a13140678b62809727e497f904e801b0aac307800501fa003414c80a10322012c3138be1263e05640ca831b06560904296817e8097001482186270a5a0692006c005028e00ac0478607001a06c40c88f2b02c2028413f804b1de63bd476485bf02771164855404b800a06c40b08f2b01fa051c015914100963b647728d0707b636aa025c04b1de20e44762404b827610bc23c82851dbe012c686413b9d7e33e41ed8da2801b0014047862d01fa056418d800d0352131424392c0801b001407e808f0c5a051c015800d1dd23bbc7798ef51dc23b242658bfc801b0014047862d0636159c07e852d001a38c47738ee31d8214744e8400d81fa14b4047862d032a1bac0068e331dda14745d1400d800a023c316831b0ace03f429681950dd6003471a8ef11d8a147409d400d81fa023c316852d032a1bac0db8ec7001a3afa0dbc00502b20c6c047805b032a051c01580fd0c5a06dc195852d0dd60a1476f85190d6e24e4364935b081a084a0dbcbc7179e2ea45df828517ad06a6002864d0ac6121c749419d800a051c0158eed1a1a4474753408f833a023c2b5819501fa1bac0b081b10a3a14b4246845303520684305893483533b945d18ef0834334340488ea6833b023c2b580fd1dd23aa47798ef5085a) (ReplayFast.packedGroup 6 0x140a3802b003e00946e5407380e63a9203fc00506360a640be862701422f848d280b480e73b74002801f055601cc0068147005601fc067831b01c648e406c875902ea37cc5e780e51ede04aca0d849f0276048c195909f0ab6007400b80551dca26547628075040a18b4775413b800a007c006807f01c603640ba814700561e4c09d862d1dd6116c6fe91708277038c006807f01b240540ba412b800a0aac03980e3001a01fc0728bcf01b205d418d851f0a363bcc772862f0ab6068a071c07f1c69036600280e301fe01fc067800d003e1e4c1558073028e00ac91c87530eb237cc5e78f211ede1344072812b114e06cc0de812d2186218ca0d80a506f2127c06c8b4f01b6005c533412b800a00346f984d1179e051c015801f063600944f5841b06563bcc206851f097e3a0a072c005003e01448fa90431dca260c77840e380fe38d4002800d003e01fc3c98147005648e4444875701e21d3c0918fcd0c7a0d4c44e8ec5116e0624775845b0b1245c2067c005001a007c3c9814700562de40b9812a80ff00141558073019e01fc20c840706362f3c88d40cf801a37ca03fc07f015a3b94002831b02fa023c0d882ab00e610b40a3802b003e00942008bcf1de2446c2c884df023501fe00280ad003e051c11b82e108a64afc0be9517258221647788ef3096a05ec23f807e81833c8421a93de815300140a3802b003e0094138933b0eb61d4c7b58f2123b5005600280a9003e00340a584d7028e00ac01f842f004a40ac3fb87530f0a005412d8b8680af22bc02b8888816b189c123404b9dd23b44a428ed68073134435b851f10c5007e6858005003e023c025862d0c5e05f4056800d028e00ac2e2803919ee349c6608d1f1a4610b4a5c8f78807302d400f817d0b8a09fc047804b0c5a02b4006803919e232f421680e28073001405a827f003e05f40a3802b01ca00e435b8d17018221043e98f7919d900e6002803902820394155801f0c1e033c74780b502fa171413f808f0096181c0a3802b02c205340bf817119ea345c655845b131100e600280e50556007c30780cf1d1e02d40be85c504fe023c0258607028e00ac09d803902fe4b9467a417f8182210441a8f3c82c33ff42ed8cf510661fd40604039800a04ec155801f0c1e033c747808f009602d416682d3015a05f431786eb001a051c015836b00720df41a3814d0d9227a20a6c26f0073337401c8ce68277001400f808f0096033c155860f1d1e02d416686b10d6e1ae467182ff27f9039600f808f009602b411340cf800a02d400f817d0b8a09fc047804b0c5a18bc05681470056033c09d842d02fe038c7bc87d90fa2211c11a8cfd05263472071cd2117fe346a05ac005003e023c025862d0c5e05f4155860f015a051c04f924d00a2039407180b504710396002924d0c5a18bc00f808f02fa0aac30780ad0636051c20c80b52235038e16d8265000a493400281470056007c047804b0c5e05f4056862d019e08b407286b701c6090ca8a8d0881cb007c047804b0c5a18bc0be80ad032a344a05ac4e915d5023e7b380048097001400f82ab0c1e0c6c0258ad72235012e00f817d015a1064025808f0a5644a434981a4811f00140a3801f015a4054025805519c23ee420c817d001a1b2437580b506d6023c6878a0322963e9c2d38372811f001400f86c900aa051c7dc817d001a00aca0484e51442039430a808e816b001402a81471f72007c0be802b04a60d44a04820702fd012e80a804b001a00d40a681771c0d012e002800d202a0dac04e8317062a007c0be82ab0c1e02b418d81470056012c29581cf039625ec24286c90d5e066412080fd029a428c0b080b50a9506660028317003e05f4056831b001a051c7008fb909ca0e140728347078a098a025c005013a027c80a801f08320c5c18a817d0556183c056831b028e12340cc819d12ee012c235419d800a007c0be809f202a106418a82ab0c1e02b418d819d00961b2400f80ad1a1e077479a8d06833b0014460848c8333001400f817d015a0c6c726819908a2158c31c8647204a136439886950706343a0ccc0051c9a123400f817d0556183c0568447098a18ec324864d09b2153480e82390d2a0e0c2248d2282ff023c691417d800a410c155860f0c4e495c65a931f015a0c6c0be82330aca191c0bf86e881cb348465e8d13033233fa071ccef1a3a00e468d401f800a067418d82ab03b647d42ad80e3159206240728fff0656007c0e2841b0d261b7c39986a9000a0c6c1d686cb204a18ec2b48ff481cb076c292801f800a038c0c4819d01ca0aac56481db0ab647d418d800d028e00ac6638ad719f232e46758d051a1e05942688c0b0052201c4058bf50faa343421c82992086188429e8017003e27ba119c25100090626002800d08c6141c72640e5800a00340a3845301ca3ee2071cd09000a08cc0ed91f501c63a2402a82ab033a2b2484f82491a1a051c0158ceb007209540c486b9202a338a12ac19d202a0b22119c00503b647d40718e8900aa0aac0ce8ac9213e0924686831b0a4a106c6848ceb000a051c01595150072099435882e506a21cd2071c00503b6051c071846b0119038e0ce81db049234342df800d046610bc23d8255199632f468980e31a4509560028233063606740ed82490ace160c6864233800a06740ed82491a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x406a178cf8d00090ba6006948885cb0034783800485c7003452642e1801a52ec00242df942a001216ec00d16ed04e609c800485b730d400242d98e2e0012169cbd900090b3647e80048597003460742c1801a2df215cc00d0665075e00681d6856b00344f642b3801a2da2155c00d20650aa60068ab88547003457442a1801a2a6214fc9eb00090a76006871e853749c400242998992001214bc92900090a560068e62852727ec0024291a9020012147c00d14ed03c60788004851b3a4c002428b92020012143cf0500090a166118004850347d4002427da60e001213dc837000909ce165800484df4694002426da5820012133d1a9000907260e4800484c70034a5e800484c33a240024185801a061212fc00d251a001212ed11b0009096e7c9800484b32d4c00242579e22001212ad24d0009094e984800484a3003499a4249a4ae0012123c859000909168448004848741ac00242419fa6001211cc00d0c61028e051800480a7014c002405180a2001211bc00d19b108d60068e108467003472f422d801a383a113c00d1cd508860068e5a841f0034667420b801a393a103c00d1c1508160068b7483bb003473441db801a33520e5c00d1b1507160068d8c838300346c441b3801a384a0d7c00d054106b60068dd2835300346e841a7801a32c20d1c29d0009067e14d8004833b0034210419b801a109a0ccc00d0851065e0068422832b00347334193801a09f20c8c00d1cad062600682588093012400240a18142001204ec09d0009027e04f800482ff069c002417d835a00120bbc191000905a60cb800482c3066c002414d801a336a0a5c00d1935051e0068cd08277003466b405580aa0012098c00d1cb104b6449890b00c62322095c00d1c5e331c71b8e3100263832092cdf71c723b845d68d0e82470034669411b801a109c5f99058819f001400680ce81fb0d4c32740e582620012071c005001a08347d381eb1aed0366002800d06260bfc7d38d76819f082c8258d76816b0014006832481530014029821b013d023e5bc808d001a29340079075011d026e1948323035d02465fb8105136a36aa047cf031c5102364018cc680ff022c70489ca80e70034706406f800a3e6c04f4039803238ba00fc00d19a6392c706800d000a00ac47c87591ede1d4c1368025001e39645a28dd11cbe0034002841f211628fc7318e5b00de398200ac00504ee49943ac878d0eb61e9c41d8753085a11fc7a3860d0086171c3b9853f0a863e3426983f30d81003e76d80151c6634240078ee3003e36b450c8ea2803f003472e80151c66342476d8eeb04ee4ccc3ac878d0ea63c840078ee3136a127c28d84cb041e3a049e68035060a06046f8400f9dd6003400280151c663b6c684815f1cba09dc7d893331dde1d6c3a985251ed63c8400d8eed07ca37c42688bf51d86493442c827f02f604b400791e0803741040e040159a1200340028ea3085a3b6c00a8e81015a3b8c2658bc717863974775827700363bb411d8dad0b9a4e5428c8453195e3bba00dc00d1cba09dc00a8e81015a3b8c265948508fe50743a986b71f6a42fc777802b1b5a14ac5274015801a00145e38169002a36b40498df101123a8a00ac00d1cba09cc0568ee30d661d647b78eeb210e3a8a006c07300720054006801f0136377a00ac00500e600e400d82ab0c1e0c6c047801f01362e6488d81151b3a00140398039011a135c00f800d02960054926885904fe05ec2e280a8802b0014039803902fa007c04d808d001a052c0a3802b004a4cec00a875300fe3a7200ac0730072007c04d808d012211fc2df80151d29024600285bf003e00340a584d7249a038c42c401b80e6007c01c809b015a006c750408d815a0b6400f407f801a10bc23c94331bbd006e002801b00720aac307831b011e01cc00f809b1732446c03f808d0c5e4052046c073003e00e404d800d158e3a7c75480050996007c0a3802b0a321adc138819280ff0014039801f0072026c00d800d158e0aac307831b011e2e6488d8419028e00ac0bb81e3090a091407e401b800a01cc00f8039013605f404782ab0c1e02b418d8147006a006c2c38b9922360c541228303011a01fc092862f0a56545c0d28dc908d5023600282ab0c1e0c6c047801f0136051c0158025001a29cc04587531732446c20c862d05c609fc0068ddf29b6046a03fc0350832091472183550fba213c32587ae8073001400f8073001a051c01c862f00fe06a40488453011a123428382471f8e37ac7638ec10b8a02d203fce9f000a003400f84e300e6051c015802501b2371c26880cf085e01fc050829901ca389203fc00501b20aac3078039001a048c712807f038a0872091c00501b2051c0158073001a007c2718dc709a2033c217802501cb11ec73940cf800a00346e38e1d019e493442c85bf01c709fc0bd80a881b30014006801f09c601cc06c8e95263e493442c827f02f6377c75384d10b7e02a206cc005028e00ac00f92390ea600e4039800d0556183c6ef84d117ea3a9c14c807f2042088201cc01f00e6003401c84e31d3e3aa4002801f028e00ac012933b001a1d647b78e1f1816377a01cc005003e00340a3802b223a00e498f81891dde38cc7768df1033e3b6a01cc005003e051c0158091035200347148ec91bd600e45a040cf800a387498f8e24816b) (ReplayFast.packedGroup 6 0x5940d1827f048a0ae46858ceb0382003c0798cf908a6052412682e0829305ec13f82450572342c67581c1001e03cc67c812304d634142168ad315ae0b6c149826f198e32e468384d1029211e48fc42e1857200fc68585c5024609ac67580291a0a0b8466391d1194600d418182c10e9a019c07f82ad19c20c3435f950285833d943e98b8c855b0ab418182b91a1633ac0e0800f1a0a048ca09835519721a4c2c58d0e855b342c682812306961044a098d0f0b1632e20b2c2b91a1633ac0e0800f0c3e09140798cf908a634140918ad315ae027c050801d00a20b04818816505c2331c8e882b1055a328c1a58f8703260ec495642e19a1617146828ceb15a602b40bb8d07197211e43cd84731946094c67042c18b4208441f586028573048c685824f001e185c6758541055209fc6828ad315ae09ac2e2901721be114c1328ca2849f00cc127826300f90aa6024809e85170aac067428581ee32e213ccd0d0246342c3068cc719c20fcc0c984f90642279a103cc3f07720eac1d1820684cb0124018809d013e062603e869f00550486306828304d60b1202ec05d024101ee02e8188805701ec015407d80fa00aa03cc07900550206040802a82330464015410f821e00aa08bc1170055092e125802a80ef01dc015424f849e00aa131c4690055044e089802a806300c40154033806600aa024c0490055060e0af818284bf05042194253862e0c62120c9c90925081e3778206823706c408d41879242061a0aac1550895062e0c58178846f057c2a442358b2e0032118c1550e7d08b60569064844f09844b5421d8e76003210bc49b001902c605980b081fb1a0c07e406f8b3601ba0e5d0d3001907260a38738838b1c7458840f3829603ca0e0c9c1001905f60be902880f7012403d407d809201f203cc04900f106f60bb8368832b09845d841478462003209dc0ad061104d61308ba8823b015422840fba5fe0e5207ac3df01d70d240cc408d96f2023413b884d1ea1024e15482fb02ae072a00fc72d14060a52006c07500aa00349a580f2801b017403a800d028e082c09e81bd01ea0564049848504da446400f828f05c604744ae401f81ea056402e8075001a051c049848504da13142409119048e098412a860f052606f401a8303003e4f347e6830c812701d4123800d04c2095430780f5052605640de819100ba051c1228055012603ac01a80b30606533400f8d531f9a0d4c1ca8a1f0cf6114418691192799007e07a81bd00ba504c00f4093837a03ac14a8075048e003413082550c1e03d41498159037a064402e814700aa0a1c01a80b306061ebc0498d530706492c0fc409380ea091c006826104aa183c07a8293060602cc01a941301ae064c0498135032903d60de820b027a01d4006819100ba051c123817b00aa0a1c12a82610c1e0b3410e90a7027603ec15c80f512d619142288485206a17ec0e0829503320e0a0e0ca1f0e560b041da8323185d06f6105813d00ea0034122824702f6015414382610c1e0a6c0b4813b006a08ec11a8f69169e0dac0c98093032a102c1bd90250cf63e8c7ae8f1c832b2d3c36483768323064412a414784aa051c0c8c5f7031f121c146414780aa04040568279090a0cda09dc13b026104f622d800e8277082c0e0877d035103ae02e84af05c604741478896801b01d402a828704aa01743078263065e0b8412f80b50556003414d80eb20f213141728481006a0b8c243813d051e04ec0e28195045a4e6c113400d80ea097c189826308a601541438255055602d4170832f048e05ec3078487028e1314172863b090200d434d84490019051e03a826304be07ac189845300aa0a1c12a82ab065e091c130820b0052017430780ad106206440a6853d08721f6c3ae818f028e27247ae8904831f2d3c0c9819d02ea0dac1ba4147841600a4182930b01b609940a0808b031e051c0ed4191815a12bc14782e3112d053601a80cf041a0c140c94075824608dc03a81b1039201d41058029085a06440988205046611e426580050352054c739408982a2022203ac191029a04c4039803f0416115c014842d2472057c3a987570eb21cf49d091711e961fcc3a78f6f09421294a69863d0676040c0de84790a3601d49c2886f087e16e429885cf0d420e4c10b898b0a8a1fc43dc86d30e6e51a424a41bd841648e43ab874f0c7a534c22b815f22e24e8424f8221045248e43ac8f6f0eb61f1407f853d02be08cc8b082f7060a2d3c13886bf07360e741ab81bd050a35ac0d44237829a07020c1d2390eb23dbc3a9807503064e12107c65f007e11e422184410ee614bc26a8946839308840568072834f25dc9aa80a0829b04c4105819109d6048a0a5c46304a5051e09d81a7046e083c0a68541028e34e40a54147841e5454521802b0392051a11ac28b015a1aec1818240840f0f048a58a1a836709bc289418f840e08d41169515036502c600e80b1059904460838daa801b00340c74093801a0442002c005001a024a064c005001a03220b6c16d00090c061808004866f141c0024335801a136c002433389b20012197c00d09820012192c55700090c8e0068b8e84f309e400240f3801a03cc0024321801a119a18dc00d1aee001218cc591000908ee11d8004861b003483e4309945a0012183cd9f0009062e0c58004847f003411f42fb801a)) (q (ReplayFast.packedGroup 6 0x19640a98b3881b300d42a080510436261c02482a902260a1c094405988a604f41678f30809f014402c800d1f6a1d4c056842d1776013c029824505363b6476f94b51bd9013e02c800d04ee037c95a849f10a614f406c8fb50eae1d3c3a980ad00b63b640718287013a0a6c12e817b1bda3f446d4824d009d038e5da80ad1db214f47a5800d005210b402a801d006e371475f806908f2499c1158443091e0d7c9ef87731bda13ec27e8177027239ec46140df81b2016422b80f31d7d036602c80d900190166024829b01ee114c13181a5005a086c2e28059035a423c6fc405980920a6c0d280410552027407b845304c6001c0ad8edf04363c7c02d816925da1f6c3ae8b8701c6171408980310362016412287d1050e05440c3902b01be39da0d2c0f704c6114c154827f0349056e07b826308a60aa413f815b034b344c80b81da82b703dc131845300920a6c016815b035a14046fc415b8362012414d809d02f603dc229826302b6044c01880790152127c143821b030f00b42e28089030e423c09841879d162f8c0b8818682b70a3c4968059043637fc0168fd10a0236d207bc049013a05ec14d81b10292056c49680f700b2135c10d88511bfd056e0a48049013a05a414d82870552016c07181190066093c54a802b00fa0a3407f869f18f22b6c84d8b3c81c7010407141498062044c01540f7809202740b482a90082016c071cedf163e046413340df80b621a4257825304b9013e7b4944e80730b0c7f9827f006e027a00cc051009e0034134803901ee006201cc095007102ee11480ff28bd02d629e9160807302b400682690071016e05a81410176016c2298b952742014202dc38900b602ec49380b50282123428b860f00a22e545db8bcb1bb249942e98d98817702ec06f804900623f8206fc0bb016a0e2402d830f05e60c7417782f5006a008c06e90e702e2074c24681a503260a1205ac9cf07120c3c18e82ef017622ac05a805d017e2c6205dd3eb172902d602480b5053615f205ac30f063a0bd41778389016a047c05d8b19017e14d49f5815b173502fe48180bf112d02ee187831d05ea0bbc1c480b5023e22ac06193eb162902d606d80df21ce00c2025c0a900f5007e05a80ad0096089402482a90066052408c8fe105360274143831b05560c9c0f5807d00f2088c08981cd038e073c05d863b0c92120434d833301c60ee41038487003e1cbc1578696844b003402880d9827a4e2c007404b815a086c079824f00960144801875301b23b7c0b1cee728d63b1a06cc00d20061d6c41d8753085a02b42df898101b252141e18ec081b3003405683090c1a24bc801875b108e1d7476c8ebf071e11fc27d85f4809702b4079824f043618a40d380d900a2012c79884571d8e3b046028ebe8097003480187570e9e248c89592b50a7a127c0258edf0e8a36c476383050089012e3ad883b1302012c77086d11db1012e2df8753085a0f0c35b804a81b302b431481a70c0e093c00680f306120dc405a81b10436114c24585ab0b3616bc2d280d9019e017402890030eb64ad47c1883b0f4e26040b19491044a154c4848933126e17b41e98339058908962708ee10e1e26420b1c6b111c623bc470886502c5063e04f831b044a063a160c501001d046601981188573377c7f68e6c82330464145415586b61afc0aa879d08e50ad6155807c8527116474a4117822e0a2e125807884e300b422b8f4f25fa038210dc05104e20a4c119414980920aa4127803306360a1c05a814905160c9c10d821f01ca120403c930b01760a6c07642ad8092045c072429384d20142142d0490b52496213cc35321cd09ce0a5800e847b01d413b90030eae1d3c7a78ec6845b39240a58e2c83df03bc87e81ef00f1086675090171dc908560ac8245065508469c58d7e80df0aa40a4803300fa001c229824f06960d4c189804904221a5c03782b50c46014400784e70a7a3e8425b934e842312bc14788aa835f001c136416586a60d1c06e4129855601e2091c03501b6035c57086730429025e0bf822c80a3014467582b90052342c682842d024607042e2800f01e633e422b803f012e187c09486191a1e1ff468384cb08f24e143db874b0fa21f840348219087104a615c8d0b19d6070400780970c3e03cc67c845700a2247a04bc2b919d6342c0e0800f01e633e422b80510246343430680971a1e18a448f40978572342c67581c1001e03cc67c8d0d08f6048c306826b1a0a10b417680971a0e1344142405199d60ae40148d0b0246114c0e0826b0b8a003c0798cf900a23434306847b0506423429e8165019e16bc2d8812906e20c140d78a1305ce28420d7c2b91a1633ac0e0800f047a343468282ab05d20f9c1f481af09a2200465c41af9a16048c306826b19d63414216941d012e1ac43968d0e82533434685812304d6341456b8ce104f204a40028cb8819f00d40a680cf03ea038a0b2c2b91a1633ac0e0800f01e633e40288d0d08f617142298d05085a328c897879b0fa232e48d680f71a0d05261898311035d014615c8d0b19d6070400780f319f200fc2e28453005234145698ad702ca09fc0d18149013a007400b8051060e084414980ad1a0e4e143e88439225e14f41398ca28527005c68585c5024609ac67582b90052341466391d119460c0c82482c103261d3480882ac8293) (q (ReplayFast.packedGroup 6 0xec40c9409f853e07540e881d703b20272047c09f0912005c047801f04163a9430c8ca51281027e00b801f1d4a005c02d86ef015a007c105808f023a069c342808104921ba40c981bd0476027c0a7861901cd027e0d385f916420282047c017003e020402d86ef011e1a0c43a8f5906a2027c188831304161b2418083bb04f6053c34b409f96de12241ea408f802e1bbc04780ad034a1224109408f8dde02b40d2893e802f02040c980bf01020dc4047809f04fa03b400680f5002e00741fd80512682037c45383b711fd037e05f800d07f6244429c875b043a1e9c16382c5045209fc00782e70142244c06f85ab0259007600c8e1e802f003430c801707f6006471140178c0e0e34140805b122a1bcc3858917121e1424242809d0142007400b89bf06a60d4409641378032389207ac08f0dde0eec1dc80f510ea036c7ae830a81eb1bbc047809f01ea084c244893e81eb0ee41dd828100b61a1435483250d8e0914371866f0cda0cac06d834f0cb903b6140805b0dde0124154809d050e062c07686850a12099424381f901ea0a92076c6ef03160aa4140805b01da12dc07ac031026e045c13340ed8dde062c01880ed143603d4501418b8062016c341819902cb098c13240f580920a1c154848b056903b601886ef07760ee407680f500b604dc2428264826f18d431f86c681eb016c37783830472098c7ff826481db199443a8ae0813f023c04f86ef0a5a084c08e866510ea452c7ac83bb074e0c5406d81d9059a126425640d58046087c18d409f811e02c4377852d034e0cc40d280f518223f141db8035013e1ba47ae80dd01e22dfc87380a102ca17e40fc409f87d6068c050408f81aa03b40c5817302b2027c07a808f001903d602482a9050e03d204fc11f09ba0c4407a82a8811f035437780ed0316069c2968173076e05040d6809f026e07e42fc861f090e064404782a8826f4d847bb848c813f1bbc0d3852d033606ec7d3809f050e17e407381370c322de407a41bb8b461f742d3848c83370914342805b03f253142fc825b014103b60d680d50dde066c29681a706620f0410181f5229607ec17f81f901da0b6430f848700f2023e04780eb112906b606a86ef077606940cdc2430286066a0d2d3031b2e02820cdc4af114e22ac14783fb0a69035625786ef01aa0eec1dc819b0a5a13cc12181110286030c45388bb0e4a1bf445b419b8dde066c147853507f6084c453890f10ea06ec449419b895e24ac48687031249035637780d50a5a047608e8917122a1bd4487411d823a2524387893a823b1bdc381893881ab062c12181431176229c37b88b8817f02043778251053e066c06782a107660d341a5811d034a02fc05892ac817f12bc377852d0b1a273406a851d0a6a02fc6c241a58dde020408e80cf069a066c1d98251048622fc0a186ef0102094406480cf0696090c14f82a10546048a08ec0cf06960a7c15080c904a206942798243023a12bc0888143018504760ec80db013e02747ae850b0a120c9488b85fb091a047408c88a5006a52cc5ae41a5819e0d2c0cd83b3053e0a84128852d13463d7406d805101aa36a471781570185066634e835306a201e207ac6ef0a5a069c98186e90bf218dc24681f904c61a52040c0f511de066446d87010dee1c0c37e88e911da238c47587230e4a122c040419981ea23bc0cc86ef019e03241a5834d010223ac37c86fb11d2122c47140f583321bbc0d288e9090e06b446d80f5019e0d2c04041ad834a23a424488e30e2a1c3c0d641a5834a236c389870d035b23ac0e288ec834b0664377829d01ea033c1a588eb01021c4424288e28103223446288dd00c602020ccc05b0dde02b400f820b033223bc3428331034e092416d924b11da15ec20783bf11b60d0c1a3870903d1066600f80ad0d9e06b447181990dfe06944748eab0c3e1b4475841ad803e02b40d688eb0dfa236c0e88299117a238427f8ea0835b06b447486ef22964d842d18208835b1bcc37c870111da23ac9af88da834b007c05685191d41062e056818a81cf2444073870f1269066647188ef0df61c0c37a88eb11b619ac476406980d201ac01f8e8c831b16fc00a41878cc646620b4c2771709058e22085c3128d056e196863d1d9105462ac828c828b051409741499c52052c71b413986520c5c8734129843e3f24559411980660a2a077c0ef21cd03de018807881d7003c22d829281c7041408840df81de09e2067c29f0331032614f80ea8113012c1a7906c80b3010477d401f803e3b7402c801f015a3b946d784cb00a2022404e829b02f637cc10d88508113015402484eb1d89016600f8bcf000a0144016801f015a016c77282331dba37cc0a98089031a3a0c11d8ef0809f114c167401f80b2014400f800f049e00347da8753009e02b402d80f3019204d47608005002637ac0b18089047639d2064c05900a2007c007824f001a3ed43ab87d504ee00b402d807121c60384114849f0a7a033c30f922f01910166028801f001e093c0068fb50ea6013c21680f300b2044404c8da280b3014400f800f049e003413b804f094e4e54549805881b30444a428db0803f0144027854101b2037c2a0802d0436007c4d78d93147e36c206fc05100b6086c4c389af02322c7416d40d98a820144027805b01b2086c4c380490292046414d845305b6) (ReplayFast.packedGroup 6 0x1d5c3a780a103621de41fc83f307de1dbc02b856b011600f4004806708a600546ce804700c100ee6ce8e9f172e00dc1058ceb04ee000401280870eae1d3c3ac80a103621de41fc83f307de1dbc02b856b011600f400480670456024c2298753002a1dac01d80618ffa3a8201dcf6f03ce146c9c280ab095202242e088228013082c115808b001200fc01d80611d2e366c5c887b11f7e03143d584a905f100f60d58069007a0192050c037147a000201ec03f007a024e5c887b102d5015e02880571d3e00dc012800f028e000402b820b07de0fcc1fc81b10ef248dc3ab874f0ede022c5cb8a3d1b3a019400492c9018a061c013408ba4da2c4a044c6b50a6d015e0078001006e015c22d8803042e34548e88ca880af00dc22d800d000206c4108808d0469013e3628678806f12bc00081b1006e013c0ac80330552005410d805d0c46022402b80930372022c44b8927023e0af41a788ca811736046ff4089802a188c2578159049e012404e82870552016c00081b107da05e4099807911be23a414782bd118a080412588e5152a239c2b6800e80f3091431180330092016c1dd81fd00f201f424280fa80af015c44f405d80920a1c18d82ab025201e202bc005095e22ac147803700920274143801500b600040d883ed0c461a5c0ff81fb03fa092c4588fcb042a4bdc32f88ad0d062224061810b116d013e0198049013a05cc0a182cd03de086c44f40378092005400081b107da1494140810102e6050c02b84af1566047c455834f051e1a5c311831a802b01440028001002a3ba401b8049013a04040bd8111000a06c40924037800a00440008295002a005c94087570ede1d3c0af802d07de0fcc1fc8111094e041401b8027056e47c201bc005052a4a043ab876f0e9e057c016926d094e26bc082802701960024053866100ca0be411587ab17ba1ec200bc0051dc10056002801100020a5400b8eff1b722fac5f78157006e3c0402085bf020a312400a8ed0806f001414a82771b7248543ad883b23623bf40a5824f18923b4200bc005052a10b450c92811b821d6c3a98277290a20ec6e1801703e64e146df814b1b4d005e00285c51b8100460028ea8800300040088005003e3aa2008c0510002004400b821b006e007c024809d02f60a6c0b88ea51d3e377c26882b8806f012414d809d02f6007c067401780020044024809d05360aa4295801f00b60fb40f18113029e005c44e8b990d3d005e000801100920a6c00f852b07da078c089809d02f6082c05682b714010046000852b00a2007c02d83ed00ba037c05081610022013c01b8229028e005c29581e3022a007c105805b015a18a416792ff05623da416d821f2252169c0a640378a56078c08a80ff00b6007c0508161004a082c0448ea51f6a1d5c3a7806500d600dc22980eb2a12089c0c740898a56078c07f8025059e114c035821b2291013e000852b07da00440f180ff00a242940458757113a1d3c044804f00d50046000801f1d4a0004056801f07da14ac02e80df00b60144050817b028205c41058269214a1d6c41d87531e4203340088de11cde135c8c9812f06f200244c080d31d610046000801f07da14ac02e80df1bbe0004056801f07da14ac02e80df00b60144050817b028205c41058269214a1d4c0668fb30012004475380d38002007c0288141214a1d5c3a7820b00ba05c413486232a12064c22988e9057a3fca066c20b1d563adc6f181551cfd0286056824703c2077c0508115021a033409d80d3137e13dc75040df82ee403202ec0010a56014400f83ed01be05dc0b681e10aee017206fc0010a56014400f83ed029e42943a98f2100ba07840bd8da10002007c02883ed0a56053c02e81e102f6007c1058277019f02b4500405d8002007c02890a50eae1d3c3a98025015a03fc02e81c7048e027401b806500ce051c22982cf2a123ae475a8ead1d32188c2658bf51d750176078808b113a0d3c02e408b80a2000400f820b1102009405683ed0452051c15b86970116188c3148ea50ea63aec75a94851d5902ae26584a3015610c2000c00100a101ce314805b0a4a130c36f40019c3e000403980df1c5e38d400c80cf04d238c42e28f2f0ea64e140a440cf8bc2033a06fc073000209a40078f2f0eae1f547bc8e348003387c028800108a6098c0168073058238d2000ce35000a01cc024809d0552016c019824f03122d9c34386350c821a0c5b683f516be153400085750c462daa06dc0051c71033e00c812a819329d400740a38192028a03dc31f062201ea064c27f04360afa05fc42d1e96009422b8c49041e438a04fd2390eae1f540f380250942060c070406d80da256c03189bc811f033c064834b01ed020e229820504c90206024809d0066016c03c81190152081412d81a880a701040ee40058436001200bc9b11bc9001604086ef002e02b400f808f000a0ec40ea86c91d423a7c0418e6c800b0014257808f002e007c5cc809f1bfe22ac00f8c9f19da016c0a781670536056466e80531615027e00b801f1d3e005c056801f000a3a846ce84cb0a322a1c35b8ea4800b023c04086ef053e0a8400b801f013e4bcc05f8005073e0b4c06d86830d0a2e745658b3302a6163206dc40f053e016c12e80a9052e073406d8f17006a19cc57040058542065c16e82d5062a0d2c0028122817f)))) (q (q (ReplayFast.packedGroup 6 0xa341368edd1de23bcc2af80030046004c772402380b6130c07c806080070144752801f04663b749e5875b1ed638d41348e830006260c9298df31dca0d5c04b402180420004119805104d2064c778800f08c60a0c14689e513aa157c17440218466000410d80511d4a400c89592b50eb614f45c087a71ed63bc47ad828303ca0afc01a8af8802b00040ca8051001a005477886110436087200ac0051de60144752845b003e00545aa897104364ad424f93cd170100560008051004a3a9400680850eb61e9c0a3801f08b645c429e8235011a086c15f827f00aa028c9d0849f01fe000401a8623028e15ac02a901f002a1aec010807b05be25b48b080d10c89008602d803528c6191406e8303034100565879463002a504c3224015833a0c4c004c3411931000600081b1001200dc00a803907da012c03483f300b6082c0188049040a008401180b100a2006c029821b00b100860108009007200c403580f700e207c406b4071801200e4010806b0552087c00081b1002a012404e803100b605d4145825a80d700c408782ac80d300545a78009006e00e4024809d00620aa400081b100d2188c0c9806b01620352035c1b109e601440bf825904d24212034c039001200541f680371d062d3c025826b032623a402bc617001d012e3148b2b00ad00e600a80370012000400683f300d201ac05481b1007201c4025807b062e0d0c1a78c991eba3a0c10d8f1d05a219c2038c22901e6086c0288e6d00e239d2035c015032501a60008037002a00341f9803900d6064c0344039801a181c3148e8300a2003c1348147001a3ed43ad87570f4e1d3c161803904fe0954075406b801a0adc15d88d080d325f40064015802a0142020c049050e01f200ac009006e0c1401a805b000206c400a80490552045c143804100d2114c032806b00fb085402e406b82be012404e817b050e00d408b824f0552086c03582810036039415580a514a614f432c8fb31bbd01ae0af8049013a0a1c10d81b101620b345bf833503de0374311849f1e3e082c4da88e91d6a185c75b406580920274127832710d2019418d406980920274143824f055200d402d818900fa21a41558065a79a006c04d405982be020c064823280830054154827f00920a1c0048035022e093c01b800100820194024809d0552086c02d8f2f0eb63dac02c8edd1bba020c426405984fe2f8c035805903ca0914328406580b606c41058b9d1d5e3ab475882150c2e188c271825f116900560328e9f000248e43ad8f6b00ca00940068009060a00d41f6806904aa03cc13f8ea5001e185c00a4069800248e43ab874f00ca00940348e950392003a034c00100ca48e45cc87530eb600340048305006a00dc1f68ea50c52016c74a84610b8a4e147538ea120421b6c2928281010d0196012800d00020024182803506e200dc02d83ed04363cbc3ad87530eae1d6479087d50f1a01cc03f815f00ca01a40338ec51d8211847bc852505023b1c007862320421b6c043d05704cd01a610d80f3048e04f4064800f02f6051c034407f80120c14006821b00e6009475f80f3027a0b0476e40739e5e1d5c3ea874f004a115c31e807121c602ec895406b8436477477c40699dba4e8424f93cd1cf237ca033c305006a146c238849f279a06046f54065836221a409a8bbb17322e0c09c845702be2c241829171045202d2030c463051a157c136815100b612f47f4807280af016c0b24047800a2f7a01bc005001200041658305006a00dc13e816f279a3ba424b821b093e011c2298051136a4ad4759404784da011a01bc00900020b2c1828037008f0144016c011000a3b84002802d052a48dc0af87571de63b243a787d522e6009c127800e806f0014004800105960c1401a8057035e09b40238463001e00dc67b81c11a49015e0048001059601841468057000d0186130800900b6111c132800900020b2c02bc305006a011c0288037843600dc3ad8005052a3bcc2308ef4808f0014000814b0436003c0a3815d008e1d340358d0f1d523bcc0dc80c8808f00143aa8d0f006f00140d8802500fd009e0128b0901c218f405d90e2802b09dc2e2842b04be285a004c037002a00040d883ed095e137401384f30a4a041c071805102ae0024084894b02fe05ca004c0010012009c0288037020e312400a852500ae18a402d83ed051e129c1f98e7d1d7e118c0a8826d051a12f4261855f175d009e0008037095e0024014801500ae18a40288027051e2e0413b80870eae1d3c01e863d007636a45dc8ed9176a3afc0ab814b031a3b7a01dc28f04ee00a404387570e9e00f431e8753085a129c01d80d8807b09dc01480870ea610b40828bf701c62c6c58b80d9013e00ee0a58da2804f00040d8802705c62de413b8090804f00040d884dd12c2009c0008edd1b5204c413b8dd90ba6055c1f9895712c6252c1dd8e7c804f00a4000928102be11c43ab811104421d3c3b780c7057a47c2004cea5000200dc00a80570c5233ac1058277004a021c05080090296118c1468e9f0abe09b43a981b10ef20fb426e8ea700861834358888500e6521475040098076082c6758277000200dc01280870eae1d3c05081b10ef20fe41f983ef0ede015c2b5808b007a002403380471b36029c062802708ba198c3d687e8808f00ec1058ceb04ee000401b8025010e) (ReplayFast.packedGroup 6 0x8431e803d060a009a010c01d000201d40018fb50eb21e343a98f21004a00bc76081e700ce00ea00ec00100ea000c7da87591ede00bc0c9801d08ae3b048458e74803b00bc0af800100ea000c7da87591ede1d4c13b8853003a08dc84585cf270a39d200ec00100ea000c7da87570faa1d3c3ad87c504ee00bc7608e7f04e21afc17b80928013000c0048051001a06c4000807504ee025400e819317d1007631480090db600a42928fff00420294288401980060024028802f001a057c00080751f6a1d647b787531e421d6c7b582770c522e6474a842f00323a8404a86db1bbe13441eb8231051239b41ab8023003a00a62ae819f0c05008e29286db004211bc314802f0d62027c277849f02fa02dc06680a32a71008631486932985007636d852508de18a4026872b28ae1014208868f01a601649fb80b700fd00660008e95085e000c028802f08f2132c1eb400d800201d400180511f6a1d4c017801d001a3a54a358ea0801b000403a80031f6a1d4c017842d003e38c404c8e28801300240008075000600bc00680511f6a1d4c00c842d08ae0082006c051000201d40018fb50ea600bc00680199d4e3a542818ea0801b000403a800304ee00bc216801f256a44ac2508021001a00640af8e368043000403a80031f6a1d4c0178ec7290a3b0200cc01f005e00fc39e800d1c6e3b9c5ea8182801b000403a80031f6a1d6c41d802f0b7e0f0c4c04009800201d4001802f09e602b4292800d052200640288fb504ee1e4c3a9801d004208ac117802900124ad4895853f00461a04000807500063ed43a980290eb23dbc3ab874f1e4200bc01f863d0e7a040ca498931100a1ad426780890f72010c0da8df506c20512014c001000600bc6ef8ea715ee3a5200ec0ad0039006605680011f82143c0bd8051000201d401780031f6a09dc0af875b0eb21e9c3c6807100c600e43068c8d1d4d0036000807509e600bc00184b5001a00a400c80511f6a09dc7538e950eb6183415387a70152018c01c4029896a000403a80030012115c0288023817e3b1a004c00100ea00bc00191d100a204447da827702be4ad4004875b0eae214c24f84a509421f143a7853d0042008c27080431d8e011417b830501263a12011c00100ea000c7da87591ede1d4c7a5852f0cfe00bc0af8029085a02a4044805f05d61fb44c5882d27c21552010c00100ea000c7da875b0f4e09dc11e860d00710026000807500063ed43a98f4b017e002200cc051000201d40018fb51d4e376c74a400d815a000403a80031f82006409b80511c3a376c7da400980023a9c7638457036d000600680030012016c0a5802100a209dc71b800101b5008602d8463015a0b3c0a5800900aa10f4001802f0196008c00f829b048e01ac010823f00c205ec2df847f0ea6054c0604023805e000c028807d01ae3ed421689de8013000c004878b0eaa3ed402840098436016c231828d0abe09b40a5802303620984017800300a23ed40af875b0f4e00e402980c50452018c13f80ff04ae05ec04d851b01c6015c314899b13e2024406383b1030a0f74004405780063ed43ad883b005e01a402b801080b700d40284057a56a13844c04023805e000c30b860d0046057c007814b1a19008e0288057029600bc001860d00463b9c28d809b02f6091a011c0030c1a052c0348fb50ea63c843ad87c51ed6118c146855f04da098401780231d0a09d41ab8097046237d202bc057000500be028800d005e00d600180dd001d00be098802f00b63afa017c21b029600d4036801f00a23b7c000c0030b7e1834231828d0abe09b43148fb5005e0b5c3ad853d0d621e9c01c8053045209fc057825701de02841f583dd00021cc201ac05b0006029c01a80850296020c05fc60d018501b602d8e970416000c67680dd1f6a3ab43ad814b0f4e0354758405b9d3e016c007801700da3b64028843d08ae02fc001806d00ea00fc7da827718924ad43a9875710a6197c7a5874f0c7a040c3a393e1088a3b7c2a7861c817f007c03680191c7501b674f801f1c5e3a7c21e807508ae000c23c803f176a01447da827718924ad43a9875710a6197c7a587d50a7e058c05f405b887a01d400180dd19da00fc0e580028083016c0204001800201b206ec00102d10016002815a81b3016c0c440d7800a08b206ac0010241034e02d81b281a3001409240cf80b603f2066c05b1805032e0028ee8818f016c12040c580020bc2061c001132102ee02d89be816b001417e40b180b6193a055c05b044502a60009038814f001414a40a580b609ba051c05b04cd028602d93c0813f016c7f4409b8002070a049c001073902460008a26811b0004489408b800223fa043c00111b502160028d1881070014780407f80b6194a03ec0051c4d01ee0028db280e300040df406b800a3af2034c0051de901860028de880b3016c195405380020b12025c001057d00e600082c6806f00147164035800a3b42010c00519ed00560028d0e8027007c06d40039dba00140008051000610f403a8ea5007e007c216802516124f2c114822b045e1d4c3ab8f4b05d61d3c3ea863d06fe438c07080ff16f212d434080e91c6a3bcc24f853d22c2027c0af821b05ee0c14772868b1d061494402839705221ee41ac8df280073b1400a8273000a00540ca80511d4a08cc0108453027a)) (q (ReplayFast.packedGroup 4 0x1440078001001a00642488bcf04ee020200cc00100260144019800d092200ac229824f17322eec55e939501922ca2006c00d002e002c00280010026004401980b3022e02ac05d86350c7e1a0c02e80650d96188c159872c802f05640054015827e002a009c00b00060a6a007c127001700041278005000200240288019001e00cc0058bcf1dba37cc1198ea501b2054c229926522e21d6c3d3821b00a61614025400b843601440028001001200cc005801f0a824d0432c845308aa04d406c400b801200140008051003a0064019820b1d3e2e646ef80d902a6134422980071d2a10bc00591f91d4e11e410c800100221494311848d04c6006a008c0150026007400480210022007c00b807b01a228640bf80ca8027004c00840218022007c06d8005000200c408b818b0022007c04780bd014e011c046804102360c1405a808a803b05ec004401984fe0012006c003050d0026001809c800b00041544003809200060008075000601447da87570032007c006874f0012001200cc0090021003600080750006014413b8009005e003416486c9032623b2006c009060a0034008800100ea000c02882770012007c0398036801b00240288305000200b2004c00900a2000401a80748013014400680190012000403a80031f6a1d5c3ea874f003a) (q (ReplayFast.packedGroup 2 0xc004800b000a0004009821b0066003c0068129019e02c433a834500ba006404380090002005400580050022004c0f68623001a12bc019800f01b2001c18480b903ee064c027809f00fe1cb436b8fda8033001400180090002004c00580510066003c09480b1068a036403b821b08a652fc106400f8026) (ReplayFast.packedGroup 1 0x2800b0012004c008801700020144019800d001e086c003828b04960d2c001805d12ea01bc0bc813300f2021a003c0050016000400980408007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33738 : (runProg 6 (evenMask 217) (s33738,get4 s33738 0) p33738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h72 h82 h85 h102 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z925 82),Z5496,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1634,Z6697,Z1634,Z1634⟩,⟨(R (R Z2856 u103 103) u117 117),Z7388,(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3979 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1151 21),Z5863,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1973 37),Z6874,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7714 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z566,(R (R Z4828 u8 8) u72 72),Z566,Z566⟩,⟨Z1345,(R (R Z6143 u44 44) u108 108),Z1345,Z1345⟩,⟨Z2404,(R Z7007 u70 70),Z2404,Z2404⟩,⟨Z3273,(R Z7842 u110 110),Z3273,Z3273⟩⟩,⟨⟨Z728,Z5100,Z728,Z728⟩,⟨Z1508,(R (R Z6506 u44 44) u108 108),Z1508,Z1508⟩,⟨Z2658,(R Z7192 u98 98),Z2658,Z2658⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z5668,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z6737,Z1653,Z1653⟩,⟨Z2892,(R (R Z7447 u98 98) u110 110),Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4754 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1196 u85 85),(R (R Z6001 u44 44) u108 108),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2122,(R Z6908 u70 70),Z2122,Z2122⟩,⟨(R u57 Z3110 57),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4866 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1388 91),Z6217,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z7032 u70 70),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3300⟩,⟨⟨Z761,Z5163,Z761,Z761⟩,⟨Z1529,(R Z6566 u98 98),Z1529,Z1529⟩,⟨Z2683,(R (R Z7254 u98 98) u118 118),Z2683,Z2683⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1022,Z5757,Z1022,Z1022⟩,⟨Z1787,Z6774,Z1787,Z1787⟩,⟨(R u121 Z2936 121),Z7479,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z472,(R (R Z4777 u8 8) u72 72),Z472,Z472⟩,⟨Z1223,(R Z6040 u70 70),Z1223,Z1223⟩,⟨Z2211,(R Z6931 u70 70),Z2211,Z2211⟩,⟨Z3181,(R (R Z7777 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z671,(R (R Z4899 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1421 91),Z6278,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2553,(R (R Z7075 u44 44) u108 108),Z2553,Z2553⟩,Z3324⟩,⟨⟨(R Z799 u8 8),Z5377,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1549,(R (R Z6637 u44 44) u108 108),Z1549,Z1549⟩,⟨(R u37 Z2706 37),(R Z7291 u118 118),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3598⟩⟩,⟨⟨⟨Z151,Z3860,Z151,Z151⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5798,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6849 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u57 Z2955 57),(R (R Z7671 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z511,(R (R Z4805 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1251 u72 72),(R Z6086 u70 70),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2341,(R (R (R Z6985 u44 44) u70 70) u108 108),Z2341,Z2341⟩,⟨Z3251,(R (R (R Z7822 u44 44) u108 108) u110 110),Z3251,Z3251⟩⟩,⟨⟨Z687,Z5025,Z687,Z687⟩,⟨Z1463,Z6333,Z1463,Z1463⟩,⟨Z2639,(R (R Z7154 u44 44) u108 108),Z2639,Z2639⟩,Z3384⟩,⟨⟨(R Z828 u72 72),Z5443,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R Z6658 u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2806,(R (R Z7356 u98 98) u110 110),Z2806,Z2806⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3743,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z931 82),Z5505,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1641,(R Z6702 u118 118),Z1641,Z1641⟩,⟨Z2860,Z7397,Z2860,Z2860⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4733 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1160 21),(R Z5954 u70 70),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u104 (R u102 Z2051 102) 104),(R Z6878 u118 118),(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7718 u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4842 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1356,(R Z6158 u118 118),Z1356,Z1356⟩,⟨Z2418,(R (R (R Z7018 u44 44) u70 70) u108 108),Z2418,Z2418⟩,Z3277⟩,⟨⟨Z733,Z5115,Z733,Z733⟩,⟨Z1512,(R Z6524 u118 118),Z1512,Z1512⟩,⟨Z2662,(R (R Z7231 u44 44) u108 108),Z2662,Z2662⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z5721,Z989,Z989⟩,⟨Z1657,Z6744,Z1657,Z1657⟩,⟨(R u104 Z2902 104),(R (R Z7454 u44 44) u108 108),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4758 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1200 u85 85),(R Z6008 u110 110),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2136,(R (R Z6914 u70 70) u118 118),Z2136,Z2136⟩,⟨(R u121 Z3132 121),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z628,(R (R Z4874 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1392 91),(R Z6224 u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2471,Z7038,Z2471,Z2471⟩,Z3309⟩,⟨⟨Z766,Z5178,Z766,Z766⟩,⟨Z1536,(R (R Z6576 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2689,(R (R (R Z7272 u44 44) u108 108) u110 110),Z2689,Z2689⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1028 82),Z5773,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1811,(R Z6790 u118 118),Z1811,Z1811⟩,⟨(R u121 Z2940 121),Z7488,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z484,(R (R Z4788 u8 8) u72 72),Z484,Z484⟩,⟨Z1228,(R (R Z6062 u70 70) u98 98),Z1228,Z1228⟩,⟨(R Z2221 u108 108),(R (R Z6940 u70 70) u110 110),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7781 u44 44) u108 108),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z675,(R (R Z4903 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1425 91),Z6286,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u82 Z2571 82),(R (R Z7111 u44 44) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3341⟩,⟨⟨Z806,Z5404,Z806,Z806⟩,⟨(R u27 Z1554 27),(R (R (R Z6641 u44 44) u108 108) u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7301 u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3864,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 Z1098 21),Z5816,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u104 Z1863 104),(R Z6853 u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2975 121),(R Z7676 u110 110),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4809 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6094 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2350 u38 38),(R (R Z6992 u70 70) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3260,(R (R Z7826 u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z691,Z5047,Z691,Z691⟩,⟨Z1483,(R Z6338 u118 118),Z1483,Z1483⟩,⟨Z2646,(R (R Z7160 u110 110) u118 118),Z2646,Z2646⟩,Z3390⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5461,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1597 91),(R Z6666 u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2816,(R Z7361 u98 98),Z2816,Z2816⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3749,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z935 82),Z5517,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1645,Z6712,Z1645,Z1645⟩,⟨Z2866,(R Z7431 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4739 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1180,Z5966,Z1180,Z1180⟩,⟨(R u57 Z2070 57),(R Z6882 u118 118),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z3093,Z7723,Z3093,Z3093⟩⟩,⟨⟨Z596,(R (R Z4855 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1379 91),Z6176,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R (R Z7022 u70 70) u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3281⟩,⟨⟨Z752,Z5128,Z752,Z752⟩,⟨Z1517,(R Z6535 u98 98),Z1517,Z1517⟩,⟨Z2666,Z7239,Z2666,Z2666⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,Z5735,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6757 u44 44) u108 108),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2907 u118 118),(R (R Z7469 u44 44) u108 108),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4762 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1206,Z6014,Z1206,Z1206⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6920 u70 70),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3158,(R (R Z7757 u98 98) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4882 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1396 27),Z6250,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u57 Z2493 57),(R (R Z7046 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3314⟩,⟨⟨Z777,Z5191,Z777,Z777⟩,⟨Z1540,(R Z6592 u118 118),Z1540,Z1540⟩,⟨Z2693,(R (R Z7276 u44 44) u108 108),Z2693,Z2693⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1032,Z5779,Z1032,Z1032⟩,⟨(R (R Z1817 u97 97) u103 103),Z6824,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u121 Z2944 121),(R (R Z7646 u98 98) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z491,(R (R Z4795 u8 8) u72 72),Z491,Z491⟩,⟨Z1234,(R (R (R Z6073 u44 44) u70 70) u108 108),Z1234,Z1234⟩,⟨(R u37 Z2285 37),(R Z6973 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3219,(R Z7786 u110 110),Z3219,Z3219⟩⟩,⟨⟨Z679,Z4947,Z679,Z679⟩,⟨(R u91 Z1429 91),Z6314,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2600,(R (R Z7121 u44 44) u108 108),Z2600,Z2600⟩,Z3359⟩,⟨⟨Z813,Z5412,Z813,Z813⟩,⟨(R u27 Z1565 27),(R (R Z6645 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2760,(R (R Z7336 u44 44) u108 108),Z2760,Z2760⟩,Z3632⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,⟨(R u21 Z1105 21),Z5848,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1882 37),(R (R Z6865 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2979 121),(R (R Z7694 u98 98) u118 118),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4813 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6110,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2355 u38 38),(R (R Z6997 u70 70) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3265,(R (R (R Z7830 u44 44) u108 108) u118 118),Z3265,Z3265⟩⟩,⟨⟨Z709,Z5083,Z709,Z709⟩,⟨Z1500,Z6458,Z1500,Z1500⟩,⟨Z2650,Z7169,Z2650,Z2650⟩,Z3417⟩,⟨⟨(R u82 Z911 82),Z5469,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1618,Z6676,Z1618,Z1618⟩,⟨Z2828,(R (R Z7379 u44 44) u108 108),Z2828,Z2828⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z5596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,(R (R (R Z6724 u44 44) u70 70) u108 108),Z1649,Z1649⟩,⟨Z2874,Z7440,Z2874,Z2874⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z4747 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1184,(R Z5990 u98 98),Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R Z6902 u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3101 u108 108),(R Z7737 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z608,(R (R Z4859 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1383 91),(R (R Z6206 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R (R Z7026 u70 70) u110 110),Z2438,Z2438⟩,Z3285⟩,⟨⟨Z757,Z5144,Z757,Z757⟩,⟨Z1524,(R (R (R Z6544 u44 44) u98 98) u108 108),Z1524,Z1524⟩,⟨Z2676,Z7246,Z2676,Z2676⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1016 82),Z5748,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1735 u38 38),Z6763,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2932 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4766 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1214,Z6022,Z1214,Z1214⟩,⟨Z2188,(R (R (R Z6925 u44 44) u70 70) u108 108),Z2188,Z2188⟩,⟨Z3173,(R (R Z7763 u98 98) u118 118),Z3173,Z3173⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4887 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u27 Z1401 27),(R (R Z6268 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2529 121),Z7057,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3318⟩,⟨⟨Z789,Z5333,Z789,Z789⟩,⟨Z1544,(R (R (R Z6631 u44 44) u108 108) u110 110),Z1544,Z1544⟩,⟨Z2697,(R Z7282 u110 110),Z2697,Z2697⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1040,Z5785,Z1040,Z1040⟩,⟨Z1828,Z6834,Z1828,Z1828⟩,⟨(R u57 Z2950 57),(R (R (R Z7667 u44 44) u108 108) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z507,(R (R Z4801 u8 8) u72 72),Z507,Z507⟩,⟨Z1245,(R (R Z6078 u70 70) u110 110),Z1245,Z1245⟩,⟨Z2330,(R (R Z6979 u70 70) u118 118),Z2330,Z2330⟩,⟨Z3240,(R (R (R Z7818 u44 44) u108 108) u110 110),Z3240,Z3240⟩⟩,⟨⟨Z683,Z5003,Z683,Z683⟩,⟨Z1450,(R (R Z6323 u44 44) u108 108),Z1450,Z1450⟩,⟨Z2623,(R Z7136 u98 98),Z2623,Z2623⟩,Z3376⟩,⟨⟨(R Z824 u72 72),Z5427,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),(R (R Z6649 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2776 u38 38),(R Z7347 u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3883,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1115,Z5852,Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R Z6869 u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2998,Z7700,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4822 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1329 u18 18),(R Z6130 u98 98),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2392,(R (R (R Z7002 u44 44) u70 70) u108 108),Z2392,Z2392⟩,⟨Z3269,(R (R Z7837 u110 110) u118 118),Z3269,Z3269⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5090,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1504,Z6478,Z1504,Z1504⟩,⟨Z2654,(R (R Z7181 u44 44) u108 108),Z2654,Z2654⟩,Z3437⟩,⟨⟨(R u82 Z918 82),Z5481,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1623,(R Z6691 u118 118),Z1623,Z1623⟩,⟨Z2841,(R Z7384 u110 110),Z2841,Z2841⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z926 82),Z5498,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1635,Z6698,Z1635,Z1635⟩,⟨(R Z2857 u103 103),Z7391,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4035 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1152 21),Z5869,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1974 37),(R Z6875 u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7715 u44 44) u108 108) u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z570,(R (R Z4829 u8 8) u72 72),Z570,Z570⟩,⟨(R u82 Z1347 82),(R (R Z6144 u44 44) u108 108),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2406,(R Z7008 u70 70),Z2406,Z2406⟩,⟨Z3274,Z7844,Z3274,Z3274⟩⟩,⟨⟨Z729,Z5104,Z729,Z729⟩,⟨Z1509,(R (R Z6508 u44 44) u108 108),Z1509,Z1509⟩,⟨Z2659,(R (R Z7195 u44 44) u108 108),Z2659,Z2659⟩,Z3447⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3776,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z979 91),Z5670,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z6739,Z1654,Z1654⟩,⟨(R u104 Z2893 104),(R (R Z7450 u98 98) u118 118),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4755 u8 8) u72 72),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1197 u85 85),(R (R Z6002 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2124,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2124,Z2124⟩,⟨(R u57 Z3111 57),(R (R (R Z7750 u44 44) u98 98) u108 108),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4867 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1389 91),Z6219,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2460 u40 40) u44 44),(R Z7033 u70 70),(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3301⟩,⟨⟨Z763,Z5175,Z763,Z763⟩,⟨Z1531,(R (R Z6573 u44 44) u108 108),Z1531,Z1531⟩,⟨Z2684,(R (R Z7258 u44 44) u108 108),Z2684,Z2684⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z5758,Z1025,Z1025⟩,⟨Z1788,Z6775,Z1788,Z1788⟩,⟨(R u121 Z2937 121),(R Z7483 u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z475,(R (R Z4783 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1224 u8 8),(R Z6042 u70 70),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2214,(R Z6935 u70 70),Z2214,Z2214⟩,⟨Z3188,(R (R Z7778 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z672,(R (R Z4900 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1422 91),Z6280,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2558,Z7078,Z2558,Z2558⟩,Z3326⟩,⟨⟨(R Z801 u8 8),Z5378,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1550,(R (R Z6638 u44 44) u108 108),Z1550,Z1550⟩,⟨(R u37 Z2708 37),Z7292,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3602⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5803,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u104 Z1850 104),(R Z6850 u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2956 57),(R (R Z7672 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4806 u8 8) u72 72),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1252 u72 72),(R Z6088 u70 70),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2342,(R (R Z6986 u70 70) u110 110),Z2342,Z2342⟩,⟨Z3257,(R (R Z7823 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z688,Z5027,Z688,Z688⟩,⟨(R u21 Z1467 21),Z6334,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2642,(R (R (R Z7155 u44 44) u108 108) u118 118),Z2642,Z2642⟩,Z3385⟩,⟨⟨(R Z829 u72 72),Z5452,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),(R Z6660 u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2807,(R Z7357 u98 98),Z2807,Z2807⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3745,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z932 82),Z5506,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1642,(R Z6704 u118 118),Z1642,Z1642⟩,⟨Z2861,(R Z7424 u98 98),Z2861,Z2861⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4735 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1162 21),(R Z5956 u70 70),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u104 Z2054 104),Z6879,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R Z3075 u44 44),(R Z7719 u110 110),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4849 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1372 27),Z6162,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2427,(R (R (R (R Z7019 u44 44) u70 70) u108 108) u118 118),Z2427,Z2427⟩,Z3278⟩,⟨⟨Z739,Z5116,Z739,Z739⟩,⟨Z1513,Z6526,Z1513,Z1513⟩,⟨Z2663,(R Z7232 u110 110),Z2663,Z2663⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3787,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,Z5723,Z995,Z995⟩,⟨Z1658,Z6749,Z1658,Z1658⟩,⟨Z2903,Z7457,Z2903,Z2903⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4759 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,Z6010,Z1201,Z1201⟩,⟨(R Z2140 u44 44),(R Z6915 u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3138 121),(R (R Z7754 u98 98) u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4875 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1393 91),Z6226,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2481 104),Z7041,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3311⟩,⟨⟨Z768,Z5180,Z768,Z768⟩,⟨Z1537,Z6586,Z1537,Z1537⟩,⟨Z2690,(R (R Z7273 u44 44) u108 108),Z2690,Z2690⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1029 82),Z5774,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6820,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u121 Z2941 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z485,(R (R Z4790 u8 8) u72 72),Z485,Z485⟩,⟨Z1229,(R (R Z6064 u70 70) u98 98),Z1229,Z1229⟩,⟨(R u37 Z2278 37),(R Z6942 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3209 u110 110) u118 118),(R Z7783 u110 110),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z676,Z4912,Z676,Z676⟩,⟨(R u91 Z1426 91),Z6288,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u82 Z2582 82),Z7113,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3351⟩,⟨⟨Z807,Z5405,Z807,Z807⟩,⟨(R u27 Z1558 27),(R (R (R Z6642 u44 44) u108 108) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7303,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3616⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3866,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 Z1099 21),Z5842,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6855,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),Z7678,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z534,(R (R Z4810 u8 8) u72 72),Z534,Z534⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6096 u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2351 u38 38),(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3262,(R (R (R Z7827 u44 44) u108 108) u118 118),Z3262,Z3262⟩⟩,⟨⟨Z698,Z5074,Z698,Z698⟩,⟨(R Z1494 u85 85),Z6344,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2647,(R Z7162 u110 110),Z2647,Z2647⟩,Z3407⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5462,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1598 91),(R Z6669 u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2823,(R (R Z7363 u44 44) u108 108),Z2823,Z2823⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z938 27),Z5581,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1646,(R Z6714 u70 70),Z1646,Z1646⟩,⟨Z2868,Z7432,Z2868,Z2868⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4740 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1181,Z5970,Z1181,Z1181⟩,⟨(R u57 Z2074 57),Z6883,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z3096,Z7728,Z3096,Z3096⟩⟩,⟨⟨Z602,(R (R Z4856 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1380 91),(R Z6193 u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2433 u103 103),(R (R Z7023 u70 70) u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3282⟩,⟨⟨Z753,Z5134,Z753,Z753⟩,⟨Z1518,(R (R (R Z6541 u44 44) u98 98) u108 108),Z1518,Z1518⟩,⟨Z2667,(R (R Z7241 u44 44) u108 108),Z2667,Z2667⟩,Z3512⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3810,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1011 u18 18),Z5736,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1726,(R Z6758 u110 110),Z1726,Z1726⟩,⟨(R u57 Z2929 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4763 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1208,Z6016,Z1208,Z1208⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R Z6921 u70 70),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨Z3161,(R (R Z7758 u98 98) u110 110),Z3161,Z3161⟩⟩,⟨⟨Z645,(R (R Z4884 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1398 27),(R Z6256 u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2497 57),Z7049,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3315⟩,⟨⟨Z783,Z5214,Z783,Z783⟩,⟨Z1541,Z6594,Z1541,Z1541⟩,⟨Z2694,(R (R Z7277 u44 44) u108 108),Z2694,Z2694⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1033,Z5780,Z1033,Z1033⟩,⟨Z1818,(R Z6826 u118 118),Z1818,Z1818⟩,⟨(R u121 Z2945 121),(R Z7648 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z496,(R (R Z4796 u8 8) u72 72),Z496,Z496⟩,⟨Z1236,(R (R (R Z6074 u44 44) u70 70) u108 108),Z1236,Z1236⟩,⟨(R u37 Z2287 37),(R (R (R Z6975 u44 44) u70 70) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3231,Z7792,Z3231,Z3231⟩⟩,⟨⟨Z680,Z4948,Z680,Z680⟩,⟨(R u91 Z1430 91),Z6316,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2616,Z7124,Z2616,Z2616⟩,Z3372⟩,⟨⟨Z816,Z5413,Z816,Z816⟩,⟨(R u27 Z1566 27),(R (R Z6646 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2764,(R Z7337 u110 110),Z2764,Z2764⟩,Z3633⟩⟩,⟨⟨⟨Z181,Z3880,Z181,Z181⟩,⟨Z1109,Z5849,Z1109,Z1109⟩,⟨(R u37 Z1883 37),(R (R (R Z6866 u44 44) u108 108) u118 118),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2980 121),(R Z7696 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4815 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6112,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2382,(R (R (R Z6998 u70 70) u98 98) u118 118),Z2382,Z2382⟩,⟨Z3266,(R (R (R Z7831 u44 44) u108 108) u118 118),Z3266,Z3266⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5084,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1501,(R (R Z6466 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2651,(R Z7171 u118 118),Z2651,Z2651⟩,Z3425⟩,⟨⟨(R u82 Z913 82),Z5471,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1620,Z6682,Z1620,Z1620⟩,⟨Z2829,(R (R (R Z7380 u44 44) u108 108) u118 118),Z2829,Z2829⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z5606,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,(R Z6726 u70 70),Z1650,Z1650⟩,⟨(R Z2884 u40 40),(R Z7441 u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z343,(R (R Z4749 u8 8) u72 72),Z343,Z343⟩,⟨Z1193,Z5994,Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R Z6905 u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3102 u108 108),(R (R Z7738 u98 98) u118 118),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z612,(R (R Z4862 u8 8) u72 72),Z612,Z612⟩,⟨(R u91 Z1384 91),(R (R Z6207 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,(R Z7027 u70 70),Z2439,Z2439⟩,Z3290⟩,⟨⟨Z758,Z5153,Z758,Z758⟩,⟨Z1525,(R (R Z6546 u98 98) u110 110),Z1525,Z1525⟩,⟨Z2679,(R Z7248 u98 98),Z2679,Z2679⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z1018 82),Z5749,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1737 u38 38),Z6767,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2933 121),(R Z7474 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z455,(R (R Z4767 u8 8) u72 72),Z455,Z455⟩,⟨Z1216,Z6028,Z1216,Z1216⟩,⟨(R Z2193 u44 44),(R (R Z6926 u70 70) u110 110),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3174,(R Z7764 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4888 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1402 27),(R Z6270 u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7061 u44 44) u108 108),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3320⟩,⟨⟨Z790,Z5335,Z790,Z790⟩,⟨Z1546,(R (R (R Z6632 u44 44) u108 108) u110 110),Z1546,Z1546⟩,⟨Z2698,Z7283,Z2698,Z2698⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R u21 Z1047 21),Z5786,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1834,Z6835,Z1834,Z1834⟩,⟨(R u57 Z2951 57),(R (R Z7668 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z508,(R (R Z4802 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1248 u72 72),(R (R Z6080 u70 70) u110 110),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2332,(R Z6980 u70 70),Z2332,Z2332⟩,⟨Z3245,(R (R (R Z7819 u44 44) u108 108) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z684,Z5008,Z684,Z684⟩,⟨(R u21 Z1455 21),(R (R Z6324 u44 44) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2626,(R (R Z7138 u44 44) u108 108),Z2626,Z2626⟩,Z3378⟩,⟨⟨(R Z825 u72 72),Z5431,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),(R (R Z6650 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2777 u38 38),Z7349,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3641⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3887,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u82 Z1132 82),Z5853,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1970 37),(R Z6870 u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7701,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4823 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1330,Z6134,Z1330,Z1330⟩,⟨Z2394,(R (R Z7003 u70 70) u110 110),Z2394,Z2394⟩,⟨Z3270,(R Z7838 u110 110),Z3270,Z3270⟩⟩,⟨⟨Z724,Z5091,Z724,Z724⟩,⟨Z1505,(R Z6482 u118 118),Z1505,Z1505⟩,⟨Z2655,(R Z7182 u110 110),Z2655,Z2655⟩,Z3439⟩,⟨⟨(R u82 Z920 82),Z5487,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1626,Z6694,Z1626,Z1626⟩,⟨Z2850,(R (R Z7385 u110 110) u118 118),Z2850,Z2850⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z929 82),Z5503,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1636,Z6699,Z1636,Z1636⟩,⟨(R (R Z2858 u103 103) u117 117),Z7393,(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4107,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1154,Z5870,Z1154,Z1154⟩,⟨(R u104 (R u102 Z2048 102) 104),Z6876,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7716 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z576,(R (R Z4838 u8 8) u72 72),Z576,Z576⟩,⟨(R u82 Z1350 82),(R Z6146 u110 110),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2414,(R (R (R (R Z7016 u44 44) u70 70) u108 108) u110 110),Z2414,Z2414⟩,⟨Z3275,Z7845,Z3275,Z3275⟩⟩,⟨⟨Z731,Z5106,Z731,Z731⟩,⟨Z1510,Z6518,Z1510,Z1510⟩,⟨Z2660,(R Z7196 u110 110),Z2660,Z2660⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z5676,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,(R (R Z6741 u44 44) u108 108),Z1655,Z1655⟩,⟨Z2894,(R Z7451 u98 98),Z2894,Z2894⟩⟩,⟨⟨Z406,(R (R Z4756 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1198 u85 85),(R (R Z6003 u44 44) u108 108),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2134,(R (R Z6911 u70 70) u110 110),Z2134,Z2134⟩,⟨(R u57 Z3112 57),(R (R (R (R Z7751 u44 44) u98 98) u108 108) u118 118),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4869 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1390 91),Z6220,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2469 104),(R (R Z7035 u70 70) u118 118),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3302⟩,⟨⟨Z764,Z5176,Z764,Z764⟩,⟨Z1534,(R (R Z6574 u44 44) u108 108),Z1534,Z1534⟩,⟨Z2685,Z7261,Z2685,Z2685⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1026 82),Z5760,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1789,(R Z6776 u118 118),Z1789,Z1789⟩,⟨(R u121 Z2938 121),Z7484,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z480,(R (R Z4784 u8 8) u72 72),Z480,Z480⟩,⟨(R Z1225 u8 8),(R Z6054 u70 70),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2219 u108 108),(R (R Z6936 u70 70) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3197,(R (R (R Z7779 u44 44) u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z673,(R (R Z4901 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1423 91),(R Z6282 u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2563 u18 18),(R Z7079 u118 118),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3327⟩,⟨⟨(R Z803 u8 8),Z5379,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1552,(R (R Z6639 u44 44) u108 108),Z1552,Z1552⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7296,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3603⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3862,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1095,Z5812,Z1095,Z1095⟩,⟨(R u104 Z1851 104),Z6851,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2973 121),(R Z7673 u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4807 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u72 72),(R (R Z6090 u70 70) u118 118),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2345,(R Z6988 u70 70),Z2345,Z2345⟩,⟨Z3258,(R (R (R Z7824 u44 44) u108 108) u118 118),Z3258,Z3258⟩⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨Z1470,Z6335,Z1470,Z1470⟩,⟨Z2644,(R (R Z7156 u44 44) u108 108),Z2644,Z2644⟩,Z3386⟩,⟨⟨Z830,Z5454,Z830,Z830⟩,⟨(R u91 Z1592 91),(R (R Z6662 u110 110) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2813,(R Z7358 u98 98),Z2813,Z2813⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3746,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z933 82),Z5507,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1643,(R Z6706 u118 118),Z1643,Z1643⟩,⟨Z2863,(R (R Z7427 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z300,(R (R Z4736 u8 8) u72 72),Z300,Z300⟩,⟨(R u21 Z1164 21),Z5958,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),Z6880,(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,⟨(R Z3076 u44 44),(R (R Z7720 u110 110) u118 118),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z592,(R (R Z4850 u8 8) u72 72),Z592,Z592⟩,⟨(R u27 Z1377 27),Z6166,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R (R Z7020 u44 44) u70 70) u108 108),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3279⟩,⟨⟨Z749,Z5117,Z749,Z749⟩,⟨Z1514,Z6528,Z1514,Z1514⟩,⟨Z2664,Z7234,Z2664,Z2664⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z5724,Z999,Z999⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6752,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u104 Z2904 104),Z7460,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4760 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1202,Z6011,Z1202,Z1202⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6916 u70 70),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3144 121),(R (R Z7755 u98 98) u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4876 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1394,Z6230,Z1394,Z1394⟩,⟨(R (R Z2484 u108 108) u110 110),Z7042,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3312⟩,⟨⟨Z770,Z5184,Z770,Z770⟩,⟨Z1538,Z6588,Z1538,Z1538⟩,⟨Z2691,(R (R Z7274 u44 44) u108 108),Z2691,Z2691⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1030 82),Z5775,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6822 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u121 Z2942 121),(R Z7640 u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z486,(R (R Z4793 u8 8) u72 72),Z486,Z486⟩,⟨Z1231,(R Z6066 u70 70),Z1231,Z1231⟩,⟨(R u37 Z2281 37),(R Z6945 u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7784 u110 110) u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z677,Z4928,Z677,Z677⟩,⟨(R u91 Z1427 91),Z6290,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2588 u98 98) u118 118),Z7114,(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3352⟩,⟨⟨Z809,Z5408,Z809,Z809⟩,⟨(R u27 Z1559 27),(R (R (R Z6643 u44 44) u108 108) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2755,(R Z7304 u118 118),Z2755,Z2755⟩,Z3618⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3868,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1103 21),Z5846,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1879 37),(R (R (R Z6863 u44 44) u108 108) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2977 121),(R (R (R Z7690 u44 44) u98 98) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4811 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6098 u70 70),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2353 u38 38),(R (R (R Z6995 u70 70) u98 98) u110 110),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3263,(R (R Z7828 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z700,Z5077,Z700,Z700⟩,⟨(R Z1495 u85 85),Z6348,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2648,(R Z7167 u118 118),Z2648,Z2648⟩,Z3408⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5463,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1606,(R Z6670 u110 110),Z1606,Z1606⟩,⟨Z2824,(R (R (R Z7377 u44 44) u108 108) u110 110),Z2824,Z2824⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),Z5587,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1647,(R Z6719 u70 70),Z1647,Z1647⟩,⟨Z2870,(R (R Z7437 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4741 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1182,Z5982,Z1182,Z1182⟩,⟨Z2086,(R (R (R Z6894 u44 44) u70 70) u108 108),Z2086,Z2086⟩,⟨(R Z3099 u108 108),(R (R (R Z7734 u44 44) u98 98) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z603,(R (R Z4857 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1381 91),(R Z6194 u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R (R Z7024 u70 70) u110 110) u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3283⟩,⟨⟨Z754,Z5137,Z754,Z754⟩,⟨Z1519,(R (R (R Z6542 u44 44) u98 98) u108 108),Z1519,Z1519⟩,⟨Z2670,(R Z7242 u110 110),Z2670,Z2670⟩,Z3515⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3811,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1013 u18 18),Z5737,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1733 u38 38),Z6760,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2930 121),(R (R (R Z7471 u44 44) u108 108) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4764 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1210,(R Z6018 u118 118),Z1210,Z1210⟩,⟨Z2170,(R (R Z6922 u70 70) u98 98),Z2170,Z2170⟩,⟨Z3166,(R Z7759 u98 98),Z3166,Z3166⟩⟩,⟨⟨Z647,(R (R Z4885 u8 8) u72 72),Z647,Z647⟩,⟨(R u27 Z1399 27),Z6258,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),(R Z7050 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3316⟩,⟨⟨Z784,Z5215,Z784,Z784⟩,⟨Z1542,(R (R (R Z6629 u44 44) u108 108) u110 110),Z1542,Z1542⟩,⟨Z2695,(R Z7279 u110 110),Z2695,Z2695⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3839,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,Z5783,Z1034,Z1034⟩,⟨Z1821,(R (R Z6832 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u57 Z2947 57),(R (R Z7649 u98 98) u118 118),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,(R (R Z4799 u8 8) u72 72),Z499,Z499⟩,⟨Z1238,(R (R (R Z6075 u44 44) u70 70) u108 108),Z1238,Z1238⟩,⟨(R u37 Z2290 37),(R (R Z6976 u70 70) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3234,Z7793,Z3234,Z3234⟩⟩,⟨⟨Z681,Z4956,Z681,Z681⟩,⟨Z1446,(R (R Z6321 u44 44) u108 108),Z1446,Z1446⟩,⟨Z2618,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2618,Z2618⟩,Z3373⟩,⟨⟨Z819,Z5421,Z819,Z819⟩,⟨(R u27 Z1570 27),(R (R Z6647 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2771,Z7339,Z2771,Z2771⟩,Z3635⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,⟨Z1110,Z5850,Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R (R Z6867 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2981 121),(R (R Z7698 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4816 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6122,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2388,(R (R Z6999 u70 70) u98 98),Z2388,Z2388⟩,⟨Z3267,(R (R Z7832 u44 44) u108 108),Z3267,Z3267⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5085,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1502,(R (R Z6468 u44 44) u108 108),Z1502,Z1502⟩,⟨Z2652,Z7177,Z2652,Z2652⟩,Z3432⟩,⟨⟨(R u82 Z914 82),Z5472,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1621,(R Z6689 u118 118),Z1621,Z1621⟩,⟨Z2830,(R (R Z7381 u44 44) u108 108),Z2830,Z2830⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z5615,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,(R (R Z6728 u70 70) u118 118),Z1651,Z1651⟩,⟨Z2890,(R Z7444 u98 98),Z2890,Z2890⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4752 u8 8) u72 72),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1194,Z5995,Z1194,Z1194⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z6906 u70 70),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R Z3103 u108 108),(R Z7739 u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4863 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1385 91),(R (R Z6208 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2445,(R Z7029 u70 70),Z2445,Z2445⟩,Z3291⟩,⟨⟨Z759,Z5155,Z759,Z759⟩,⟨Z1526,(R (R Z6548 u98 98) u110 110),Z1526,Z1526⟩,⟨Z2680,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2680,Z2680⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1019 82),Z5750,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1765,(R (R Z6772 u44 44) u108 108),Z1765,Z1765⟩,⟨(R u121 Z2934 121),(R Z7475 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z459,(R (R Z4769 u8 8) u72 72),Z459,Z459⟩,⟨Z1219,(R Z6030 u70 70),Z1219,Z1219⟩,⟨Z2207,(R Z6928 u70 70),Z2207,Z2207⟩,⟨Z3175,(R Z7768 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4894 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1403 27),(R Z6272 u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2541,Z7070,Z2541,Z2541⟩,Z3321⟩,⟨⟨Z796,Z5369,Z796,Z796⟩,⟨Z1547,(R (R Z6634 u44 44) u108 108),Z1547,Z1547⟩,⟨Z2699,Z7288,Z2699,Z2699⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5787,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z6841 u44 44) u98 98) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z2953 57),(R (R Z7669 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,(R (R Z4803 u8 8) u72 72),Z509,Z509⟩,⟨Z1249,(R Z6082 u70 70),Z1249,Z1249⟩,⟨Z2335,(R (R Z6982 u70 70) u98 98),Z2335,Z2335⟩,⟨Z3246,(R (R (R (R Z7820 u44 44) u108 108) u110 110) u118 118),Z3246,Z3246⟩⟩,⟨⟨Z685,Z5012,Z685,Z685⟩,⟨(R u21 Z1456 21),(R Z6326 u110 110),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2627,(R (R (R Z7152 u44 44) u108 108) u110 110),Z2627,Z2627⟩,Z3380⟩,⟨⟨Z826,Z5432,Z826,Z826⟩,⟨(R u91 Z1585 91),(R (R Z6651 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2778 u38 38),Z7351,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3890,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5854,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z1971 37),(R (R Z6871 u110 110) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7712 u44 44) u108 108) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4825 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1331 u18 18),(R (R Z6141 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2395,(R Z7004 u70 70),Z2395,Z2395⟩,⟨Z3271,(R Z7839 u110 110),Z3271,Z3271⟩⟩,⟨⟨Z725,Z5093,Z725,Z725⟩,⟨Z1506,Z6486,Z1506,Z1506⟩,⟨Z2656,Z7187,Z2656,Z2656⟩,Z3441⟩,⟨⟨(R u82 Z921 82),Z5493,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1628,Z6695,Z1628,Z1628⟩,⟨(R (R Z2853 u103 103) u117 117),(R Z7386 u110 110),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3742,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z930 82),Z5504,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1640,Z6700,Z1640,Z1640⟩,⟨Z2859,Z7394,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4671,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1158,Z5871,Z1158,Z1158⟩,⟨(R u104 (R u102 Z2049 102) 104),Z6877,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7717 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z582,(R (R Z4839 u8 8) u72 72),Z582,Z582⟩,⟨(R u82 Z1353 82),Z6154,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2415,(R (R (R Z7017 u44 44) u70 70) u108 108),Z2415,Z2415⟩,⟨Z3276,Z7851,Z3276,Z3276⟩⟩,⟨⟨Z732,Z5111,Z732,Z732⟩,⟨Z1511,Z6520,Z1511,Z1511⟩,⟨Z2661,Z7201,Z2661,Z2661⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z5713,Z985,Z985⟩,⟨Z1656,Z6743,Z1656,Z1656⟩,⟨(R u104 Z2895 104),(R Z7452 u98 98),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4757 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,(R Z6006 u110 110),Z1199,Z1199⟩,⟨Z2135,(R Z6913 u70 70),Z2135,Z2135⟩,⟨(R u57 Z3118 57),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z618,(R (R Z4872 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1391 91),(R Z6222 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2470 104),(R Z7036 u70 70),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3303⟩,⟨⟨Z765,Z5177,Z765,Z765⟩,⟨Z1535,(R (R Z6575 u44 44) u108 108),Z1535,Z1535⟩,⟨Z2687,Z7264,Z2687,Z2687⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1027 82),Z5770,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1799,(R (R Z6786 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u121 Z2939 121),Z7485,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z481,(R (R Z4785 u8 8) u72 72),Z481,Z481⟩,⟨(R Z1227 u8 8),(R Z6058 u70 70),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2220 u108 108),(R (R (R Z6939 u44 44) u70 70) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7780 u44 44) u108 108),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z674,(R (R Z4902 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1424 91),(R Z6284 u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2565 u18 18),(R Z7108 u98 98),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3337⟩,⟨⟨Z804,Z5403,Z804,Z804⟩,⟨Z1553,(R (R Z6640 u44 44) u108 108),Z1553,Z1553⟩,⟨(R u37 Z2714 37),(R (R Z7300 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3863,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 Z1097 21),Z5813,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1854,Z6852,Z1854,Z1854⟩,⟨(R u121 Z2974 121),(R Z7674 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4808 u8 8) u72 72),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6092 u70 70) u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2348,(R Z6990 u70 70),Z2348,Z2348⟩,⟨Z3259,(R (R Z7825 u44 44) u108 108),Z3259,Z3259⟩⟩,⟨⟨Z690,Z5043,Z690,Z690⟩,⟨Z1476,Z6336,Z1476,Z1476⟩,⟨Z2645,(R (R Z7157 u44 44) u108 108),Z2645,Z2645⟩,Z3388⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5460,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1596 91),(R (R Z6664 u110 110) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2815,(R (R Z7359 u98 98) u118 118),Z2815,Z2815⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3747,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z934 82),Z5508,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1644,Z6710,Z1644,Z1644⟩,⟨Z2864,Z7430,Z2864,Z2864⟩⟩,⟨⟨Z320,(R (R Z4738 u8 8) u72 72),Z320,Z320⟩,⟨Z1167,Z5960,Z1167,Z1167⟩,⟨(R u57 Z2067 57),(R Z6881 u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3089,(R Z7721 u110 110),Z3089,Z3089⟩⟩,⟨⟨Z593,(R (R Z4852 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1378 91),Z6170,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R (R Z7021 u44 44) u70 70) u108 108),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3280⟩,⟨⟨Z751,Z5127,Z751,Z751⟩,⟨Z1515,(R Z6534 u98 98),Z1515,Z1515⟩,⟨Z2665,(R Z7238 u98 98),Z2665,Z2665⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z5734,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6753,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u104 Z2905 104),(R (R (R Z7468 u44 44) u108 108) u110 110),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z429,(R (R Z4761 u8 8) u72 72),Z429,Z429⟩,⟨Z1205,Z6012,Z1205,Z1205⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),(R Z6917 u70 70),(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R (R Z7756 u98 98) u110 110) u118 118),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4879 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1395 27),Z6246,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2490 57),(R Z7043 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3313⟩,⟨⟨Z773,Z5188,Z773,Z773⟩,⟨Z1539,(R Z6590 u118 118),Z1539,Z1539⟩,⟨Z2692,(R (R (R Z7275 u44 44) u108 108) u118 118),Z2692,Z2692⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1031 82),Z5776,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6823 u110 110),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u121 Z2943 121),(R (R (R Z7645 u44 44) u98 98) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z488,(R (R Z4794 u8 8) u72 72),Z488,Z488⟩,⟨Z1232,(R Z6068 u70 70),Z1232,Z1232⟩,⟨(R u37 Z2284 37),(R (R Z6972 u70 70) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3211,(R Z7785 u110 110),Z3211,Z3211⟩⟩,⟨⟨Z678,Z4946,Z678,Z678⟩,⟨(R u91 Z1428 91),Z6306,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2594,(R Z7115 u118 118),Z2594,Z2594⟩,Z3353⟩,⟨⟨Z810,Z5409,Z810,Z810⟩,⟨(R u27 Z1560 27),(R (R (R Z6644 u44 44) u108 108) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2758,(R Z7333 u98 98),Z2758,Z2758⟩,Z3620⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨(R u21 Z1104 21),Z5847,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1880 37),(R (R Z6864 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2978 121),(R (R Z7691 u98 98) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4812 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6100 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2354 u38 38),(R (R Z6996 u70 70) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3264,(R (R Z7829 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨Z703,Z5082,Z703,Z703⟩,⟨(R Z1499 u85 85),(R Z6454 u98 98),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2649,Z7168,Z2649,Z2649⟩,Z3415⟩,⟨⟨(R u82 Z910 82),Z5467,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1614,(R Z6671 u110 110),Z1614,Z1614⟩,⟨Z2827,(R (R Z7378 u44 44) u108 108),Z2827,Z2827⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z5588,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1648,(R Z6720 u70 70),Z1648,Z1648⟩,⟨Z2872,(R Z7438 u110 110),Z2872,Z2872⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4742 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1183,Z5984,Z1183,Z1183⟩,⟨(R u121 Z2093 121),(R Z6901 u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3100,(R (R Z7735 u98 98) u110 110),Z3100,Z3100⟩⟩,⟨⟨Z605,(R (R Z4858 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1382 91),(R (R Z6205 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2435,(R (R Z7025 u70 70) u110 110),Z2435,Z2435⟩,Z3284⟩,⟨⟨Z755,Z5141,Z755,Z755⟩,⟨Z1521,(R (R (R Z6543 u44 44) u98 98) u108 108),Z1521,Z1521⟩,⟨Z2674,Z7244,Z2674,Z2674⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z1014,Z5747,Z1014,Z1014⟩,⟨(R Z1734 u38 38),(R Z6761 u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4765 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,(R Z6020 u118 118),Z1212,Z1212⟩,⟨Z2181,(R Z6923 u70 70),Z2181,Z2181⟩,⟨Z3172,(R (R Z7760 u98 98) u118 118),Z3172,Z3172⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4886 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),(R (R Z6266 u44 44) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2523 121),Z7051,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3317⟩,⟨⟨Z787,Z5221,Z787,Z787⟩,⟨Z1543,(R (R (R Z6630 u44 44) u108 108) u110 110),Z1543,Z1543⟩,⟨Z2696,(R (R Z7280 u110 110) u118 118),Z2696,Z2696⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3840,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z5784,Z1035,Z1035⟩,⟨Z1822,(R Z6833 u110 110),Z1822,Z1822⟩,⟨(R u57 Z2949 57),(R (R Z7653 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z506,(R (R Z4800 u8 8) u72 72),Z506,Z506⟩,⟨Z1240,(R (R (R Z6076 u44 44) u70 70) u108 108),Z1240,Z1240⟩,⟨(R u37 Z2291 37),(R Z6978 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3239,Z7796,Z3239,Z3239⟩⟩,⟨⟨Z682,Z4957,Z682,Z682⟩,⟨Z1447,(R (R Z6322 u44 44) u108 108),Z1447,Z1447⟩,⟨Z2621,(R (R Z7134 u98 98) u118 118),Z2621,Z2621⟩,Z3375⟩,⟨⟨Z822,Z5426,Z822,Z822⟩,⟨(R u27 Z1572 27),(R (R Z6648 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2774 u38 38),(R Z7343 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3637⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,⟨Z1111,Z5851,Z1111,Z1111⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6868 u44 44) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2982 121),(R Z7699 u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4821 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z6126,Z1307,Z1307⟩,⟨Z2389,(R (R Z7000 u70 70) u98 98),Z2389,Z2389⟩,⟨Z3268,(R Z7833 u110 110),Z3268,Z3268⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5089,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1503,(R Z6470 u110 110),Z1503,Z1503⟩,⟨Z2653,(R Z7178 u98 98),Z2653,Z2653⟩,Z3436⟩,⟨⟨(R u82 Z916 82),Z5477,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1622,(R Z6690 u118 118),Z1622,Z1622⟩,⟨Z2839,(R (R Z7382 u44 44) u108 108),Z2839,Z2839⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z5661,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z6730 u70 70),Z1652,Z1652⟩,⟨(R u104 Z2891 104),(R (R (R Z7446 u44 44) u98 98) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z4753 u8 8) u72 72),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1195 u85 85),Z5996,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2117,(R (R Z6907 u70 70) u98 98),Z2117,Z2117⟩,⟨(R u57 Z3106 57),(R (R (R (R Z7748 u44 44) u98 98) u108 108) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4864 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1387 91),(R Z6212 u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2451,(R Z7030 u70 70),Z2451,Z2451⟩,Z3297⟩,⟨⟨Z760,Z5161,Z760,Z760⟩,⟨Z1528,(R Z6562 u98 98),Z1528,Z1528⟩,⟨Z2681,(R (R Z7251 u98 98) u110 110),Z2681,Z2681⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,Z5751,Z1021,Z1021⟩,⟨Z1786,(R Z6773 u110 110),Z1786,Z1786⟩,⟨(R u121 Z2935 121),(R (R Z7476 u110 110) u118 118),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z471,(R (R Z4776 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1222 u8 8),(R Z6038 u70 70),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2209,(R Z6930 u70 70),Z2209,Z2209⟩,⟨Z3178,(R (R (R Z7776 u44 44) u108 108) u110 110),Z3178,Z3178⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4898 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1404 27),Z6274,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2547,(R Z7072 u98 98),Z2547,Z2547⟩,Z3322⟩,⟨⟨(R Z798 u8 8),Z5376,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1548,(R (R Z6636 u44 44) u108 108),Z1548,Z1548⟩,⟨(R u37 Z2703 37),Z7289,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3593⟩⟩,⟨⟨⟨Z149,Z3859,Z149,Z149⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5788,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6842 u98 98) u110 110),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u57 Z2954 57),(R (R (R Z7670 u44 44) u108 108) u118 118),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z510,(R (R Z4804 u8 8) u72 72),Z510,Z510⟩,⟨(R Z1250 u72 72),(R Z6084 u70 70),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2336,(R Z6983 u70 70),Z2336,Z2336⟩,⟨Z3247,(R (R (R Z7821 u44 44) u108 108) u110 110),Z3247,Z3247⟩⟩,⟨⟨Z686,Z5022,Z686,Z686⟩,⟨(R u21 Z1461 21),(R Z6328 u110 110),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2630,(R (R Z7153 u44 44) u108 108),Z2630,Z2630⟩,Z3382⟩,⟨⟨(R Z827 u72 72),Z5441,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),(R (R Z6652 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2779 u38 38),(R (R (R Z7355 u44 44) u98 98) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨Z191,Z3891,Z191,Z191⟩,⟨Z1148,Z5857,Z1148,Z1148⟩,⟨(R u37 Z1972 37),(R Z6872 u110 110),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7713 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z565,(R (R Z4827 u8 8) u72 72),Z565,Z565⟩,⟨(R u82 Z1344 82),(R (R Z6142 u44 44) u108 108),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2401,(R Z7005 u70 70),Z2401,Z2401⟩,⟨Z3272,(R (R Z7841 u110 110) u118 118),Z3272,Z3272⟩⟩,⟨⟨Z726,Z5098,Z726,Z726⟩,⟨Z1507,(R (R Z6505 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2657,Z7191,Z2657,Z2657⟩,Z3443⟩,⟨⟨(R u82 Z922 82),Z5494,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1629,Z6696,Z1629,Z1629⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z7387 u110 110),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33738 ok33738)
