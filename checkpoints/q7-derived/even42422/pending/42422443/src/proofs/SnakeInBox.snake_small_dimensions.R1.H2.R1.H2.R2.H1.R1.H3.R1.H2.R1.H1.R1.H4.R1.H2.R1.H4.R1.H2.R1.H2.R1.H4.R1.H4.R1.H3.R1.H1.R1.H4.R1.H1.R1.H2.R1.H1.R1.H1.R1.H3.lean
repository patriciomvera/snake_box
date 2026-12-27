import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 11611185293) (lf 1026930677746794568) (lf 11611185293) (lf 11611185293)) (node (lf 7449862223) (lf 127554355527716) (lf 7449862223) (lf 7449862223)) (node (lf 200119438647402) (lf 1071977664975962192) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 927828394254614662) (lf 3383707) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515699) (lf 9371954905720602493000) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 6936642381429482881036) (lf 16711868569) (lf 16711868569)) (lf 16712114357)) (node (node (lf 981886983952621706) (lf 900827139937992756) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 139101174472877) (lf 1112496869495832588) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025097375) (lf 8781650056275731136526) (lf 123710025097375) (lf 123710025097375)) (lf 9445872513900345131228)) (node (node (lf 6510092321) (lf 7379454321087469649950) (lf 6510092321) (lf 6510092321)) (node (lf 125907840344261) (lf 129751768203276) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229124) (lf 8117414157129253093408) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789))) (node (node (node (lf 1335431) (lf 3293535) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 1035951071141085280) (lf 16040583343) (lf 16040583343)) (node (lf 14698602707) (lf 12617121852) (lf 14698602707) (lf 14698602707)) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 107213927727134) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 9372063007504822370404) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867118911640) (lf 7231844329804901122060) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 13872528070710259515496)) (node (node (lf 4093911053) (lf 954870336271843392) (lf 4093911053) (lf 4093911053)) (node (lf 8523341871) (lf 891811142845382682) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 9445453623052120358932) (lf 70925010313297) (lf 70925010313297)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 1116987276863143976) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093634) (lf 130851414065166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608413863) (lf 882795692287361060) (lf 128108608413863) (lf 128108608413863)) (lf 3440943))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 9150422825756193669166) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 120959567364166) (lf 16443482325) (lf 16443482325)) (lf 958563)) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 9150449853405299277976) (lf 11006271524) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14967070875) (lf 8560136003903971360780) (lf 14967070875) (lf 14967070875)) (lf 16980599019)) (node (node (lf 105014166282395) (lf 1144024265844047944) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664705601568) (lf 882808893070671932) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1859683) (lf 8191345242015231868948) (lf 1859683) (lf 1859683)) (lf 141304359002305)) (node (node (lf 8412526040113757855876) (lf 9298185926231953539112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 87971265249306) (lf 745539) (lf 745539)) (node (lf 66527500738601) (lf 1071978764487606314) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 103915996881045) (lf 8412616123096857378880) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248573974) (lf 140752253354076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1728691)) (node (node (lf 1261038684137005076) (lf 136350985707640) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4094124085) (lf 2023504) (lf 4094124085) (lf 4094124085)) (node (lf 1135030266232520916) (lf 8781695091172493295628) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792889672658288700)) (node (node (lf 8191210140627843104910) (lf 1117015865977405536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602264933595545760) (lf 135805658841168) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 107598678058756990325784612) (lf 882790194729222170) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3514795)) (node (node (lf 10920940896786378440740) (lf 864793394579767354) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925259) (lf 107762877497376) (lf 1925259) (lf 1925259)) (node (lf 16712016041) (lf 1044942872669454404) (lf 16712016041) (lf 16712016041)) (lf 3162439)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 15906218125) (lf 1144024268058640456) (lf 15906218125) (lf 15906218125)) (node (lf 16040714439) (lf 12616957994) (lf 16040714439) (lf 16040714439)) (node (lf 16980484331) (lf 1062977062656868432) (lf 16980484331) (lf 16980484331))) (node (node (lf 2214715405) (lf 136352529055755) (lf 2214715405) (lf 2214715405)) (node (lf 2023609) (lf 9371972920119112007752) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 8707529812508821061644) (lf 16711852233) (lf 16711852233)) (lf 16443547861)) (node (node (lf 2214813709) (lf 1026927929504596020) (lf 2214813709) (lf 2214813709)) (node (lf 1135012671898730676) (lf 1112516660705427468) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9371954918371161194702) (lf 7231817312605183361044) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872510601273245884)) (node (node (lf 123708011454617) (lf 1008900885134966814) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412634141899923931268) (lf 84671925010446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 8117450185926272122912) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326245))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 1035953270164340836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 129754989428796) (lf 51132995510293) (lf 51132995510293)) (lf 16040911055)) (node (node (lf 5704687637) (lf 954870333990141982) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 9396215820) (lf 8120705081) (lf 8120705081)) (node (lf 6376087635) (lf 8191075021639542636556) (lf 6376087635) (lf 6376087635)) (lf 13872528070710259417144)) (node (node (lf 6241296397) (lf 1035935129564659776) (lf 6241296397) (lf 6241296397)) (node (lf 17114341567) (lf 98417028759584) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695200) (lf 7231970434992514236436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023841345)) (node (node (lf 10773348927599102173188) (lf 8412499016312405999656) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466157489704943750) (lf 90169885884436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1062939679261327396) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 1466515) (lf 9371846805035894243374) (lf 1466515) (lf 1466515)) (node (lf 16443416725) (lf 130855172161606) (lf 16443416725) (lf 16443416725)) (lf 2056437)) (node (node (lf 10671562903) (lf 1116999921246863400) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 1466410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 8117450174931155845132) (lf 1810525) (lf 1810525)) (lf 17114816731)) (node (node (lf 105014166282383) (lf 1026937276360065108) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 1112516663926652988) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 6936696432321592819738) (lf 15504007331) (lf 15504007331)) (lf 141304224751809)) (node (node (lf 6912598055) (lf 9372080988917983051816) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 107762474844186) (lf 1679555) (lf 1679555)) (node (lf 13282128667113555558440) (lf 8560172059089269456956) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3350935))) (node (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 6936804533563976614036) (lf 9298167925027583557696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038103) (lf 140752387571806) (lf 14967038103) (lf 14967038103)) (lf 8121131109)) (node (node (lf 101715631349909) (lf 139651064365182) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311925) (lf 16577708126) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 7231862345302922264590) (lf 1826911) (lf 1826911)) (lf 139105067180253)) (node (node (lf 2214846489) (lf 1117018065000661092) (lf 2214846489) (lf 2214846489)) (node (lf 680003) (lf 81373255860236) (lf 680003) (lf 680003)) (node (lf 130307497681093) (lf 8117459189826991996954) (lf 130307497681093) (lf 130307497681093)) (lf 3211535)) (node (node (lf 1333122668064743460) (lf 1035930180420157498) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 13758931085) (lf 122056528871456) (lf 13758931085) (lf 13758931085)) (node (lf 7449976939) (lf 8560280149878373056580) (lf 7449976939) (lf 7449976939)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884109) (lf 1035944474071318612) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714383) (lf 14764703786) (lf 16040714383) (lf 16040714383)) (node (lf 15906676909) (lf 9445795942803289505896) (lf 15906676909) (lf 15906676909))) (node (node (lf 149538950348814) (lf 900827138058944536) (lf 149538950348814) (lf 149538950348814)) (node (lf 1564839) (lf 9298276015816687157320) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 7231817308207136849932) (lf 15101141145) (lf 15101141145)) (lf 1040503)) (node (node (lf 4093861909) (lf 878307492936286266) (lf 4093861909) (lf 4093861909)) (node (lf 4362592315) (lf 882803943187972116) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 8707556838504631844884) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634747966)) (node (node (lf 123158188531870) (lf 783720904437121064) (lf 123158188531870) (lf 123158188531870)) (node (lf 56630687899719) (lf 103363622961166) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273482279) (lf 8117459193125526880288) (lf 57731273482279) (lf 57731273482279)) (lf 3506473))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581231) (lf 1117019162968784998) (lf 1581231) (lf 1581231)) (node (lf 12544308438262509764628) (lf 13153992772) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 9372022478413690945710)) (node (node (lf 117110136316053) (lf 1144021518340046878) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526453) (lf 12013699092) (lf 12953526453) (lf 12953526453)) (node (lf 8255135771) (lf 6936714439023520940044) (lf 8255135771) (lf 8255135771)) (lf 9445854497302812360888)) (node (node (lf 10478164998020239933452) (lf 954873085252239432) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12819226783) (lf 1112518861070893088) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 882786896194338836) (lf 17248821471) (lf 17248821471)) (lf 70926889590881)) (node (node (lf 125906229469349) (lf 9150485872852442087464) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 108861583835156) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 9445795905419894161444) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 9371846808334429126708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 15570108496) (lf 134704470204565) (lf 134704470204565)) (lf 2056439)) (node (node (lf 14429708439) (lf 107214464712756) (lf 14429708439) (lf 14429708439)) (node (lf 855787295844221082) (lf 13154803780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749)) (lf 9372081034554964132026)) (node (node (lf 122606218076311) (lf 1144030866671910996) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557171361) (lf 108863664291910) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930162520133) (lf 8117288053041151606810) (lf 59930162520133) (lf 59930162520133)) (lf 17249018081)) (node (node (lf 15503515811) (lf 1135002775152721966) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 122056126218266) (lf 1695939) (lf 1695939)) (node (lf 16712016103) (lf 8707854098070271393852) (lf 16712016103) (lf 16712016103)) (lf 3506497))) (node (node (node (lf 94567463469188) (lf 3219847) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857884217955877012) (lf 9150539933640156676168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150857) (lf 130857722298476) (lf 14430150857) (lf 14430150857)) (lf 8389566549)) (node (node (lf 828750302635278484) (lf 1008913530592428078) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115557187765) (lf 15973376110) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451415) (lf 78070694625294) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719037)) (node (node (lf 4362346521) (lf 1135033563021803622) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 9395585036) (lf 1728707) (lf 1728707)) (node (lf 130307766132933) (lf 8707854079378573721626) (lf 130307766132933) (lf 130307766132933)) (lf 3408153)) (node (node (lf 15637749925) (lf 900825490133680192) (lf 15637749925) (lf 15637749925)) (node (lf 1062970472097415308) (lf 140748226822176) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726115) (lf 990900775847329862) (lf 15906726115) (lf 15906726115)) (lf 3293515)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 1008923975818674262) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513262256791076936) (lf 15972810794) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 1116999920173121560) (lf 14161191059) (lf 14161191059)) (node (lf 2023591) (lf 9150621006130030886998) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 8559982881516640485388) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2089207)) (node (node (lf 6241624091) (lf 1116999922454822970) (lf 6241624091) (lf 6241624091)) (node (lf 4228341807) (lf 1112511163684077588) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329693) (lf 7305631310497920057364) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106334)) (node (node (lf 2885984291) (lf 963864889532268584) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 120955809267726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118569510) (lf 8781641058972081029152) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244331))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 105564794618024) (lf 1144050656337707128) (lf 105564794618024) (lf 105564794618024)) (node (lf 121510330785989) (lf 129755526299716) (lf 121510330785989) (lf 121510330785989)) (lf 1941737)) (node (node (lf 954862087250813074) (lf 878307491728326696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 10737836064) (lf 12953526425) (lf 12953526425)) (node (lf 16846135515) (lf 882782497342308364) (lf 16846135515) (lf 16846135515)) (lf 8389615675)) (node (node (lf 86440483642843358226989070) (lf 1035937874786959432) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 70922862567457) (lf 98417297195044) (lf 70922862567457) (lf 70922862567457)) (node (lf 15101304993) (lf 990873288056635412) (lf 15101304993) (lf 15101304993)) (lf 14167680482238421270592)) (node (node (lf 8412526040113757855906) (lf 9298167911833444024360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012103) (lf 127553281785876) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 122052099571754) (lf 66527500755017) (lf 66527500755017)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3424627) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 9371810782835944980538) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 122060555403356) (lf 52232641372183) (lf 52232641372183)) (lf 2056403)) (node (node (lf 1261025489527685140) (lf 116561320181844) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548349) (lf 16577511494) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 9445723834631716569100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926889492573)) (node (node (lf 122608365592719) (lf 1135024766928781398) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953526433) (lf 1044943977214443590) (lf 12953526433) (lf 12953526433)) (node (lf 57731139018789) (lf 8117414153830718210074) (lf 57731139018789) (lf 57731139018789)) (lf 3227907)) (node (node (lf 8486285992611741450374) (lf 954862088592457780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 140747824168986) (lf 1794243) (lf 1794243)) (node (lf 15638241481) (lf 8560181070686570725444) (lf 15638241481) (lf 15638241481)) (lf 3195205))) (node (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 516135) (lf 8412724213885960978504) (lf 516135) (lf 516135)) (node (lf 16711950551) (lf 6936615359831718608908) (lf 16711950551) (lf 16711950551)) (lf 7852433461)) (node (node (lf 85232590957989897410068490) (lf 1135014320159031342) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100906021045) (lf 1112477078286237708) (lf 139100906021045) (lf 139100906021045)) (node (lf 105785658228184424664121374) (lf 8117450176030667472910) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527069)) (node (node (lf 6510092321) (lf 1144052856904466556) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910847266882) (lf 9395896332) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 134706081079493) (lf 738678305187987488) (lf 134706081079493) (lf 134706081079493)) (lf 3522841)) (node (node (lf 10994736874783047434250) (lf 1144019870012129344) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465167) (lf 108862657576996) (lf 5436465167) (lf 5436465167)) (node (lf 1126030764565946594) (lf 8560280150977884684358) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 15906218149) (lf 1035937877001551944) (lf 15906218149) (lf 15906218149)) (node (lf 6375989263) (lf 129753378816036) (lf 6375989263) (lf 6375989263)) (node (lf 1639378441399517284) (lf 1153042459476590672) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 927837190347636870) (lf 3441023) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1564857) (lf 8486529204579442917448) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 7231790286609372577804) (lf 15101239497) (lf 15101239497)) (lf 16980549861)) (node (node (lf 981886983751221386) (lf 954870335466537012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139100905971885) (lf 1112510063635562508) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862815) (lf 8707908115977032499214) (lf 140202833862815) (lf 140202833862815)) (lf 9445872513900345131196)) (node (node (lf 106113677910169) (lf 900814494077878302) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377215173) (lf 130851279847436) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229092) (lf 8560136014899087638560) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 1117015864433901664) (lf 16040452239) (lf 16040452239)) (node (lf 14430134419) (lf 120958896275516) (lf 14430134419) (lf 14430134419)) (lf 13503584176538449985582)) (node (node (lf 3556974613) (lf 878300893987373086) (lf 3556974613) (lf 3556974613)) (node (lf 8120639541) (lf 9372081021903331885156) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (lf 113643749955258445950943288)) (node (node (lf 6241394701) (lf 963877535526600768) (lf 6241394701) (lf 6241394701)) (node (lf 12953575611) (lf 1044933530176258074) (lf 12953575611) (lf 12953575611)) (node (lf 53332555735073) (lf 738671708118220820) (lf 53332555735073) (lf 53332555735073)) (lf 2105473)) (node (node (lf 55528894308389) (lf 1135001675372658728) (lf 55528894308389) (lf 55528894308389)) (node (lf 7896134315035445444742) (lf 140747018862606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 990882084149657636) (lf 131407143526599) (lf 131407143526599)) (lf 3457327))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 1482931) (lf 8412580084404233699374) (lf 1482931) (lf 1482931)) (node (lf 14832803989) (lf 122059079008326) (lf 14832803989) (lf 14832803989)) (lf 811091)) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 12013830180) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 8781496932788888633356) (lf 14698569883) (lf 14698569883)) (lf 16980599003)) (node (node (lf 122606352326811) (lf 1144024269602144328) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705568800) (lf 891816092325429308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6913040483) (lf 8560280123490093989908) (lf 6913040483) (lf 6913040483)) (lf 17249067257)) (node (node (lf 1368103) (lf 9371972902526925963304) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 90170288537626) (lf 876635) (lf 876635)) (node (lf 57731139051561) (lf 1153051255569743914) (lf 57731139051561) (lf 57731139051561)) (lf 3506491))) (node (node (node (lf 122891) (lf 3408249) (lf 122891) (lf 122891)) (node (lf 134702859460773) (lf 8486403099391829803072) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038163) (lf 127558247841886) (lf 14967038163) (lf 14967038163)) (lf 9224480056518695862450)) (node (node (lf 88520954929301) (lf 136352529481848) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860085) (lf 14765416540) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 8117261024846317568014) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 114852565098911132447113276)) (node (node (lf 8191210140627843072142) (lf 1135030264486920288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1597507) (lf 1044956071842349148) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 8117450182627737239578) (lf 130307766132963) (lf 130307766132963)) (lf 3547567)) (node (node (lf 1333122667058085924) (lf 900822191598796858) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 8634058124478226382986) (lf 108862389141536) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15638012073) (lf 1062957271447371844) (lf 15638012073) (lf 15638012073)) (lf 3211591)))) (node (node (node (node (lf 286727) (lf 3408215) (lf 286727) (lf 286727)) (node (lf 103915460010125) (lf 963886880033259604) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893165199) (lf 13153894442) (lf 13893165199) (lf 13893165199)) (node (lf 139104127639781) (lf 1153051255569743952) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5435940877) (lf 878294296514854936) (lf 5435940877) (lf 5435940877)) (node (lf 1564851) (lf 9150620998433449492552) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 9445399575458545303564) (lf 14295834777) (lf 14295834777)) (lf 16443547829)) (node (node (lf 4093911067) (lf 1116999922052169780) (lf 4093911067) (lf 4093911067)) (node (lf 1135012671898730668) (lf 1112511163281424398) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 8265145767599913156766) (lf 7305604288900155785236) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 2089087)) (node (node (lf 105563922088088) (lf 1026915283644481566) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412670170696942895236) (lf 87970459942926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 8191237162221244547104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375401))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 12953444525) (lf 1117018063457157220) (lf 12953444525) (lf 12953444525)) (node (lf 64327135043605) (lf 130854501072956) (lf 64327135043605) (lf 64327135043605)) (lf 16040911023)) (node (node (lf 99516071190675) (lf 1026927928028200990) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825541145) (lf 16577036300) (lf 3825541145) (lf 3825541145)) (node (lf 8255168603) (lf 8560009903114404757516) (lf 8255168603) (lf 8255168603)) (lf 17249018089)) (node (node (lf 6241624085) (lf 1116999922857476160) (lf 6241624085) (lf 6241624085)) (node (lf 12819325103) (lf 1112510064977739808) (lf 12819325103) (lf 12819325103)) (node (lf 12987084341976316379168) (lf 7305757411287486660628) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70927023808609)) (node (node (lf 99517413499043) (lf 8265042157312772997160) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 9932455956) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1153011673150914596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473717))) (node (node (node (lf 882795696851353733) (lf 3260783) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1482805) (lf 9150611976940543574062) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 140750776959046) (lf 134705007206597) (lf 134705007206597)) (lf 2007267)) (node (node (lf 10671546515) (lf 1135014319756378152) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559963) (lf 2023466) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 8191237151226128269324) (lf 68725987057755) (lf 68725987057755)) (lf 17114816699)) (node (node (lf 122606352326799) (lf 1035944475614822484) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575585) (lf 891820490371940420) (lf 12953575585) (lf 12953575585)) (node (lf 8634112179769926238370) (lf 7231844337501482516506) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 17249050849)) (node (node (lf 11342766243) (lf 900815594529030190) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 108861986488346) (lf 1794253) (lf 1794253)) (node (lf 15638257893) (lf 9445615774628938547260) (lf 15638257893) (lf 15638257893)) (lf 3375425))) (node (node (node (lf 1171595) (lf 3506553) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759972) (lf 8486529200181396406336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 129757942218856) (lf 14430036119) (lf 14430036119)) (lf 8121131093)) (node (node (lf 10805780629) (lf 878307492130979886) (lf 10805780629) (lf 10805780629)) (node (lf 8389140541) (lf 15570722920) (lf 8389140541) (lf 8389140541)) (node (lf 69825498701911) (lf 738668409583337486) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221)) (node (node (lf 270367) (lf 1135032463510175844) (lf 270367) (lf 270367)) (node (lf 811075) (lf 84671790792716) (lf 811075) (lf 811075)) (node (lf 130307497681061) (lf 1044919782925271066) (lf 130307497681061) (lf 130307497681061)) (lf 3326223)) (node (node (lf 11342766245) (lf 1116994973712973882) (lf 11342766245) (lf 11342766245)) (node (lf 15906611405) (lf 127554087092256) (lf 15906611405) (lf 15906611405)) (node (lf 7315742763) (lf 8707854102468317904964) (lf 7315742763) (lf 7315742763)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 1117009267364134996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770998018190) (lf 14898937898) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980484269) (lf 9445804950002544263272) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 954870333587488792) (lf 1812111379) (lf 1812111379)) (node (lf 1564823) (lf 9372062992111659581512) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 693631313797922828) (lf 16711950489) (lf 16711950489)) (lf 974951)) (node (node (lf 6241345557) (lf 900827140340645946) (lf 6241345557) (lf 6241345557)) (node (lf 4362592303) (lf 1112496870032703508) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 9445426601454356086804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634616894)) (node (node (lf 1008911880453079192) (lf 837764099965665320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 98531217821735768226848834) (lf 107761669537806) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 61029942616135) (lf 999887084515360800) (lf 61029942616135) (lf 61029942616135)) (lf 3522857))) (node (node (node (lf 1089541) (lf 3539303) (lf 1089541) (lf 1089541)) (node (lf 1417385) (lf 1135033561478299750) (lf 1417385) (lf 1417385)) (node (lf 14832804051) (lf 120959433146436) (lf 14832804051) (lf 14832804051)) (lf 1958125)) (node (node (lf 117110136283269) (lf 107213927809064) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622761) (lf 16577101844) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 7231862344203410636812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056315)) (node (node (lf 1302559) (lf 963880284506996808) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 846775147242684452) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 8117450179329202356244) (lf 15101321377) (lf 15101321377)) (lf 70926889590849)) (node (node (lf 125906229502117) (lf 9298059825442386935848) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 9932767252) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 107757508788266) (lf 66527500755045) (lf 66527500755045)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 8486529193584326639668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 15838576720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023651)) (node (node (lf 14429642887) (lf 107214867365946) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065261234) (lf 16577495108) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321749) (lf 1071933684510752780) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 105014032031887) (lf 1008923977362178134) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559201) (lf 135802974240838) (lf 12953559201) (lf 12953559201)) (node (lf 55531981545509) (lf 8560009910810986151962) (lf 55531981545509) (lf 55531981545509)) (lf 17249018049)) (node (node (lf 11745419399) (lf 1144009974407479342) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 127553684439066) (lf 1794255) (lf 1794255)) (node (lf 15638257865) (lf 8781641074365243818044) (lf 15638257865) (lf 15638257865)) (lf 3522881))) (node (node (node (lf 112159649513604) (lf 3375485) (lf 112159649513604) (lf 112159649513604)) (node (lf 516153) (lf 9298113886230101524552) (lf 516153) (lf 516153)) (node (lf 16711868629) (lf 140753327095916) (lf 16711868629) (lf 16711868629)) (lf 8389566517)) (node (node (lf 1269787) (lf 1026927929101942830) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 16577839214) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 1071934784022069262) (lf 69825364418591) (lf 69825364418591)) (lf 141304224653533)) (node (node (lf 6509830169) (lf 1144040762276560998) (lf 6509830169) (lf 6509830169)) (node (lf 1859779) (lf 103363488743436) (lf 1859779) (lf 1859779)) (node (lf 130307766132901) (lf 8781641055673546145818) (lf 130307766132901) (lf 130307766132901)) (lf 3424537)) (node (node (lf 128105521160357) (lf 1035933478955040832) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436465223) (lf 11006197796) (lf 5436465223) (lf 5436465223)) (node (lf 16846266603) (lf 999907975236288582) (lf 16846266603) (lf 16846266603)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 1117010366875762774) (lf 11745419407) (lf 11745419407)) (node (lf 5839167571) (lf 17180917802) (lf 5839167571) (lf 5839167571)) (lf 1957999)) (node (node (lf 10403111059) (lf 1135014318682636312) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 9298185957018279116896) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227672) (lf 9445426597056309575692) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2023655)) (node (node (lf 2214764557) (lf 1135014320964337722) (lf 2214764557) (lf 2214764557)) (node (lf 4228341791) (lf 806234503587856410) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051105) (lf 720657309608706068) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106302)) (node (node (lf 11208532131) (lf 1008900885806055464) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 122055320911886) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608643271) (lf 90165322530852) (lf 128108608643271) (lf 128108608643271)) (lf 3260715))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 1144052855360962684) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 130855037943876) (lf 121510330785941) (lf 121510330785941)) (lf 2105581)) (node (node (lf 7822230218758660702340) (lf 900812293779554344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711688377) (lf 12013797408) (lf 16711688377) (lf 16711688377)) (node (lf 14832853147) (lf 1152998479011069964) (lf 14832853147) (lf 14832853147)) (lf 8523833435)) (node (node (lf 86441664369572614550798358) (lf 1035937878545055816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806208975238779568160) (lf 135800692539428) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345474209) (lf 999880487445594132) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002361)) (node (node (lf 8412490009117514285188) (lf 9371954888128416448552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 129752305074196) (lf 15638012101) (lf 15638012101)) (node (lf 66527500754985) (lf 129749620490282) (lf 66527500754985) (lf 66527500754985)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3506547) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 8486403096093294919738) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 127558113624156) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2056371)) (node (node (lf 10330428900450345598996) (lf 123158389948512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 655411) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 8707863078881247084556) (lf 139103322218709) (lf 139103322218709)) (lf 70926889492541)) (node (node (lf 7010483411371519295630) (lf 1144031966183538774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17248559289) (lf 127555362160720) (lf 17248559289) (lf 17248559289)) (node (lf 64328745918533) (lf 8560136011600552755226) (lf 64328745918533) (lf 64328745918533)) (lf 3293443)) (node (node (lf 1384489) (lf 1026919682630516788) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 90170691190816) (lf 1925315) (lf 1925315)) (node (lf 15638241449) (lf 8707755023276515573828) (lf 15638241449) (lf 15638241449)) (lf 3227973))) (node (node (node (lf 3154370575) (lf 3506557) (lf 3154370575) (lf 3154370575)) (node (lf 516119) (lf 8486511190180933402696) (lf 516119) (lf 516119)) (node (lf 15101255833) (lf 7231763265011608305676) (lf 15101255833) (lf 15101255833)) (lf 16980582645)) (node (node (lf 102815008776339) (lf 1144009971319988270) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021037) (lf 806234502648332300) (lf 139100906021037) (lf 139100906021037)) (node (lf 105785658228184424395685918) (lf 8560172033800502018062) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 139104664527037)) (node (node (lf 4362346521) (lf 1026915283241828376) (lf 4362346521) (lf 4362346521)) (node (lf 11953868501719538221060) (lf 120955675049996) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134706081079461) (lf 8707601881097975398432) (lf 134706081079461) (lf 134706081079461)) (lf 3326235)) (node (node (lf 10994736881380318601226) (lf 954873083708735560) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6375989319) (lf 11006509092) (lf 6375989319) (lf 6375989319)) (node (lf 1941613) (lf 8781650087062056714310) (lf 1941613) (lf 1941613)) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 548869) (lf 548869)) (node (lf 12684992653) (lf 1117002670294368328) (lf 12684992653) (lf 12684992653)) (node (lf 7449731087) (lf 130852890460196) (lf 7449731087) (lf 7449731087)) (node (lf 200119438647396) (lf 1062971565098647632) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 927837191354310794) (lf 3473791) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1515687) (lf 9150611991234194735176) (lf 1515687) (lf 1515687)) (node (lf 16711950549) (lf 8117234002149041668108) (lf 16711950549) (lf 16711950549)) (lf 16980549845)) (node (node (lf 8043618172539877081226) (lf 963877534721294388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787683500) (lf 1112511163147206668) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 140202699612319) (lf 5903651739295679725588) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513899808129212)) (node (node (lf 123705863954585) (lf 954857689606422558) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 140746884644876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8707908163813707907236) (lf 8781496943784004911136) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 1135030262943416416) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 122058407919676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13503584176538181550126)) (node (node (lf 5704458261) (lf 878307491057238046) (lf 5704458261) (lf 5704458261)) (node (lf 4362543145) (lf 9395658764) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 720652911562194956) (lf 6376104027) (lf 6376104027)) (lf 13872528070710259515448)) (node (node (lf 6241624097) (lf 1008913531800387648) (lf 6241624097) (lf 6241624097)) (node (lf 12953575599) (lf 1112492472791433248) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313249) (lf 8117306064141126238228) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841401)) (node (node (lf 10773348921001831055364) (lf 1144008874627416104) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 84672327663636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 999889283538616356) (lf 131407143297191) (lf 131407143297191)) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 1532083) (lf 8412616113201252728878) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 127556637229126) (lf 16443416773) (lf 16443416773)) (lf 111830139851395718072385586)) (node (node (lf 5838675991) (lf 1035920282600914984) (lf 5838675991) (lf 5838675991)) (node (lf 33539064422427) (lf 11006828580) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846119067) (lf 7305793435686459179020) (lf 16846119067) (lf 16846119067)) (lf 16980598971)) (node (node (lf 88521357582479) (lf 963886881576763476) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806492703664571351072) (lf 990895284127760444) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 15504023779) (lf 8707854076080038838292) (lf 15504023779) (lf 15504023779)) (lf 17249067233)) (node (node (lf 3154452519) (lf 9150620980841263448104) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 10335109146) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 66527500509225) (lf 7305793462074738245692) (lf 66527500509225) (lf 66527500509225)) (lf 3522875))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 134702859460757) (lf 9150485886046581620800) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134471) (lf 129757271130206) (lf 14430134471) (lf 14430134471)) (lf 2007157)) (node (node (lf 10268893333) (lf 138551552737404) (lf 10268893333) (lf 10268893333)) (node (lf 8389107771) (lf 16577691740) (lf 8389107771) (lf 8389107771)) (node (lf 1135028616763703500) (lf 9445426598155821203470) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224768221)) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 1044957171353976926) (lf 565315) (lf 565315)) (node (lf 128108474425541) (lf 8560172040397571784730) (lf 128108474425541) (lf 128108474425541)) (lf 3383707)) (node (node (lf 10920940896786378440740) (lf 954865387127341114) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14832738501) (lf 10738073632) (lf 14832738501) (lf 14832738501)) (node (lf 9150634525732254580904) (lf 1071964470836330564) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227975)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 1008922876307046484) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040845519) (lf 13288128554) (lf 16040845519) (lf 16040845519)) (node (lf 16980484325) (lf 1153052355081388112) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088335) (lf 878300893584719896) (lf 5436088335) (lf 5436088335)) (node (lf 1466535) (lf 9298194951023394340936) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 5903651734897633214476) (lf 16711852185) (lf 16711852185)) (lf 16443416757)) (node (node (lf 6241394715) (lf 1135014320561684532) (lf 6241394715) (lf 6241394715)) (node (lf 1135011022429913260) (lf 806234503185203220) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9371954918371161194654) (lf 8117261028144852451348) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023726687)) (node (node (lf 123156108132504) (lf 1116987276192055326) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670172895966150788) (lf 90169483231246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455)) (lf 3424553))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 1433773) (lf 1135032461966671972) (lf 1433773) (lf 1433773)) (node (lf 12544308438262509879364) (lf 140750105870396) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114718383)) (node (node (lf 117110136283283) (lf 1116999920575774750) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639529) (lf 12013649934) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 8781370831999322030092) (lf 6376087579) (lf 6376087579)) (lf 17249018041)) (node (node (lf 6241624077) (lf 1135014321366990912) (lf 6241624077) (lf 6241624077)) (node (lf 12819325087) (lf 1112511164489383968) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 8117414150532183326740) (lf 15101321437) (lf 15101321437)) (lf 70927023808577)) (node (node (lf 125906229436579) (lf 8412616109902717845544) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 103364025614356) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 9445723847825856102436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506485))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 8412553066105004310580) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510330671253) (lf 14764703824) (lf 121510330671253) (lf 121510330671253)) (lf 2007251)) (node (node (lf 14429642899) (lf 1144021519011135528) (lf 14429642899) (lf 14429642899)) (node (lf 138001528627387) (lf 12617932860) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321755) (lf 8560172032700990390284) (lf 6510321755) (lf 6510321755)) (lf 16846250171)) (node (node (lf 122608365609119) (lf 1117009268907638868) (lf 122608365609119) (lf 122608365609119)) (node (lf 17248559295) (lf 1044942877702815812) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 17249050817)) (node (node (lf 11342766215) (lf 1026916384095633454) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 10335420442) (lf 1925325) (lf 1925325)) (node (lf 136904835916005) (lf 8560181066288524214332) (lf 136904835916005) (lf 136904835916005)) (lf 3408193))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 9002857885867424759956) (lf 9298185939426093072448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 130857453863016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061)) (node (node (lf 12416393365) (lf 900827139535339566) (lf 12416393365) (lf 12416393365)) (node (lf 8389107765) (lf 16577790056) (lf 8389107765) (lf 8389107765)) (node (lf 53332690001951) (lf 8560027918612425900046) (lf 53332690001951) (lf 53332690001951)) (lf 139105067049149)) (node (node (lf 4362346527) (lf 1144039662764933220) (lf 4362346527) (lf 4362346527)) (node (lf 1614019) (lf 87970325725196) (lf 1614019) (lf 1614019)) (node (lf 125909316706469) (lf 1071941381092147226) (lf 125909316706469) (lf 125909316706469)) (lf 3440913)) (node (node (lf 15637749927) (lf 1135009372222488634) (lf 15637749927) (lf 15637749927)) (node (lf 14832738445) (lf 129753110380576) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 8560289157077627813956) (lf 8255299691) (lf 8255299691)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1135023665873649748) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 15570108458) (lf 5436465225) (lf 5436465225)) (lf 139104127590605)) (node (node (lf 10134659219) (lf 1008913529116033048) (lf 10134659219) (lf 10134659219)) (node (lf 2023615) (lf 9372081006510169096264) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 8117261023746805940236) (lf 16711753881) (lf 16711753881)) (lf 974935)) (node (node (lf 4093861901) (lf 954870335869190202) (lf 4093861901) (lf 4093861901)) (node (lf 4362592287) (lf 990873288056397844) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 6936696429023057936404) (lf 1843297) (lf 1843297)) (lf 115457138711701987074490430)) (node (node (lf 123158188531864) (lf 900814494748966952) (lf 123158188531864) (lf 123158188531864)) (node (lf 98530627489893313900199942) (lf 108861181181966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1062937480238071840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 1581229) (lf 1144040760733057126) (lf 1581229) (lf 1581229)) (node (lf 14295916741) (lf 122058944790596) (lf 14295916741) (lf 14295916741)) (lf 1958121)) (node (node (lf 810731505810817156) (lf 878297596123529256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622745) (lf 12013748250) (lf 12416622745) (lf 12416622745)) (node (lf 14967087323) (lf 8707601870102859120652) (lf 14967087323) (lf 14967087323)) (lf 8523849851)) (node (node (lf 52229017165851) (lf 1008916280780783688) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 882803944261713956) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 8560172037099036901396) (lf 141302345490593) (lf 141302345490593)) (lf 70926889394241)) (node (node (lf 125906229436549) (lf 9371846801737359360040) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 120956211920916) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 1153029265336860714) (lf 57731273498697) (lf 57731273498697)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3359091) (lf 10134610055) (lf 10134610055)) (node (lf 93091568007182266614972436) (lf 9298185932829023305780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 15972810832) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 7895918115861830975622) (lf 107215270019136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029082) (lf 13288128563) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402717) (lf 8191345237617185357836) (lf 8389402717) (lf 8389402717)) (lf 70926889607277)) (node (node (lf 122606218076303) (lf 1026938375871692886) (lf 122606218076303) (lf 122606218076303)) (node (lf 17248559293) (lf 990900781685899334) (lf 17248559293) (lf 17248559293)) (node (lf 59930430971973) (lf 738675006653104154) (lf 59930430971973) (lf 59930430971973)) (lf 17248821441)) (node (node (lf 15503581351) (lf 837768498280611892) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 129752707727386) (lf 1925327) (lf 1925327)) (node (lf 15638257833) (lf 891820483728162884) (lf 15638257833) (lf 15638257833)) (lf 3547567))) (node (node (node (lf 918828891447050372) (lf 3391869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 466983) (lf 9371900862525073948744) (lf 466983) (lf 466983)) (node (lf 14430150809) (lf 140753461313646) (lf 14430150809) (lf 14430150809)) (lf 7852564565)) (node (node (lf 3959676955) (lf 1035935128356700206) (lf 3959676955) (lf 3959676955)) (node (lf 139101174472891) (lf 17181335680) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664186958) (lf 7305793436785970806798) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224653501)) (node (node (lf 532513) (lf 1135043458626453624) (lf 532513) (lf 532513)) (node (lf 1613893) (lf 107761535320076) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 6936714450018637217824) (lf 134705812644037) (lf 134705812644037)) (lf 3473689)) (node (node (lf 15637881001) (lf 1116998272247857216) (lf 15637881001) (lf 15637881001)) (node (lf 6376005711) (lf 103365099356196) (lf 6376005711) (lf 6376005711)) (node (lf 16040943843) (lf 1062958370958999622) (lf 16040943843) (lf 16040943843)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3211615) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 1144031964640034902) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 107764756545596) (lf 6107603027) (lf 6107603027)) (lf 69826438291503)) (node (node (lf 14161240211) (lf 1144021517937393688) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 9150621013826612281444) (lf 4362543157) (lf 4362543157)) (node (lf 1117010369560772760) (lf 720652909012058124) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2023639)) (node (node (lf 4093911061) (lf 1144021520219095098) (lf 4093911061) (lf 4093911061)) (node (lf 8523341883) (lf 882803943590625306) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 8117288049742616723476) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230)) (node (node (lf 15235063971) (lf 1026915284315570216) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520135) (lf 127552879132686) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608643239) (lf 7231970443788607258660) (lf 128108608643239) (lf 128108608643239)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 434227) (lf 8412526041208705155118) (lf 434227) (lf 434227)) (node (lf 117112149942421) (lf 140750642741316) (lf 117112149942421) (lf 117112149942421)) (lf 2105577)) (node (node (lf 954862087049461892) (lf 900827139132686376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416524441) (lf 10738393120) (lf 12416524441) (lf 12416524441)) (node (lf 14967070931) (lf 7231970430594467725324) (lf 14967070931) (lf 14967070931)) (lf 8523833403)) (node (node (lf 88521357615255) (lf 1117002671837872200) (lf 88521357615255) (lf 88521357615255)) (node (lf 11806492703664705601592) (lf 103366105989162) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821409) (lf 1062930883168305172) (lf 17248821409) (lf 17248821409)) (lf 17249067261)) (node (node (lf 8412526037914533249156) (lf 8486529186987256873000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325892) (lf 130851816718356) (lf 127556839325892) (lf 127556839325892)) (node (lf 57731273269289) (lf 140746078945322) (lf 57731273269289) (lf 57731273269289)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3539315) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 9371846811632964010042) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 129757136912476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1859795)) (node (node (lf 1261038683667218452) (lf 125357413204068) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575931) (lf 1466448) (lf 4362575931) (lf 4362575931)) (node (lf 9298167940976811344076) (lf 8781650055176219508748) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889361469)) (node (node (lf 8191075032088930599054) (lf 1026943873429831776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197695649) (lf 135805256138832) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162274341) (lf 8707709964190497603610) (lf 59930162274341) (lf 59930162274341)) (lf 3318163)) (node (node (lf 57728185999397) (lf 1035926881885274164) (lf 57728185999397) (lf 57728185999397)) (node (lf 1925339) (lf 10737762336) (lf 1925339) (lf 1925339)) (node (lf 136904835899561) (lf 990899676335702084) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 81605370723245044522893318) (lf 3539325) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 319511) (lf 9150593976835685220424) (lf 319511) (lf 319511)) (node (lf 16711868617) (lf 5682263784414951669772) (lf 16711868617) (lf 16711868617)) (lf 16712114405)) (node (node (lf 837756402512576650) (lf 878304193998700596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557138605) (lf 1112479277309526028) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862871) (lf 8707745986390446866446) (lf 140202833862871) (lf 140202833862871)) (lf 139104664395965)) (node (node (lf 6509830169) (lf 9371846792941266337816) (lf 6509830169) (lf 6509830169)) (node (lf 11953940559313576148996) (lf 122055186694156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307497435301) (lf 87966299275296) (lf 130307497435301) (lf 130307497435301)) (lf 3490077)) (node (node (lf 10994736881380117200906) (lf 963880282963492936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731143) (lf 120957285662756) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399517284) (lf 8707908146763358076998) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342673))))) (node (node (node (node (node (lf 90119) (lf 3539285) (lf 90119) (lf 90119)) (node (lf 15906349229) (lf 1135017068803883080) (lf 15906349229) (lf 15906349229)) (node (lf 14966972615) (lf 140748495257636) (lf 14966972615) (lf 14966972615)) (node (lf 15906726117) (lf 1071978764487606352) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574514024582) (lf 3309953) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515671) (lf 9298185943824139583560) (lf 1515671) (lf 1515671)) (node (lf 15101239449) (lf 8559955859918876213260) (lf 15101239449) (lf 15101239449)) (lf 16980549813)) (node (node (lf 2214813717) (lf 1008913530995081268) (lf 2214813717) (lf 2214813717)) (node (lf 9298023808194401697964) (lf 1044933529236733964) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579551) (lf 6936669407425293664276) (lf 140202699579551) (lf 140202699579551)) (lf 9335178535360133824700)) (node (node (lf 123708011454623) (lf 963864888861179934) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 81373390077966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003056068993060733092) (lf 882793493264105504) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309861))) (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 131404458745999) (lf 1144037462198173792) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 127555966140476) (lf 1744981) (lf 1744981)) (lf 17114718439)) (node (node (lf 46732801155093) (lf 900827138461597726) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 12013633548) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 8117288045344570212364) (lf 6241869851) (lf 6241869851)) (lf 13872496543863466164280)) (node (node (lf 4093812749) (lf 1026927930309902400) (lf 4093812749) (lf 4093812749)) (node (lf 12953575583) (lf 1112496870838009888) (lf 12953575583) (lf 12953575583)) (node (lf 70925010214945) (lf 81369229508628) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841377)) (node (node (lf 10773348927598900822020) (lf 7379481348182792060968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 87970862596116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 1044925280483409956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 8486403089496225153070) (lf 1466531) (lf 1466531)) (node (lf 14295802005) (lf 129755660517446) (lf 14295802005) (lf 14295802005)) (lf 2023669)) (node (node (lf 5838725143) (lf 1035935127954047016) (lf 5838725143) (lf 5838725143)) (node (lf 67623924883483) (lf 16577232932) (lf 67623924883483) (lf 67623924883483)) (node (lf 9224371956933029675162) (lf 882782498147827724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816747)) (node (node (lf 122606352326807) (lf 1008922877850550356) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575613) (lf 1112510066856788028) (lf 12953575613) (lf 12953575613)) (node (lf 15772475619) (lf 9445723839029763080212) (lf 15772475619) (lf 15772475619)) (lf 17249050873)) (node (node (lf 6912548903) (lf 9298275998224501112872) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 103364428267546) (lf 1695949) (lf 1695949)) (node (lf 13282196222757368004680) (lf 8117450201319434911804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3326269))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 134702322458773) (lf 9371846814931498893376) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 130856782774366) (lf 14967038151) (lf 14967038151)) (lf 8389599349)) (node (node (lf 10805780631) (lf 139649520484419) (lf 10805780631) (lf 10805780631)) (node (lf 4362575925) (lf 14899634270) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 6936696425724523053070) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304224768189)) (node (node (lf 1318945) (lf 1035953271707844708) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 78074720927756) (lf 581699) (lf 581699)) (node (lf 128108474425509) (lf 891797393983979546) (lf 128108474425509) (lf 128108474425509)) (lf 3162383)) (node (node (lf 1333122668064743462) (lf 1026922981165400122) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 15906480325) (lf 120957017227296) (lf 15906480325) (lf 15906480325)) (node (lf 1925227) (lf 1153029265336959044) (lf 1925227) (lf 1925227)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 1026937274816561236) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972559) (lf 655402) (lf 14966972559) (lf 14966972559)) (node (lf 15906676941) (lf 9445795936206219739228) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088333) (lf 878307490654584856) (lf 5436088333) (lf 5436088333)) (node (lf 1466519) (lf 9371981927318366765128) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 6936669403027247153164) (lf 16711950537) (lf 16711950537)) (lf 991351)) (node (node (lf 1812111373) (lf 1144021519816441908) (lf 1812111373) (lf 1812111373)) (node (lf 1135012671898681516) (lf 1112479277846396948) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9371954918371161129118) (lf 8559982885914686996500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023595583)) (node (node (lf 1008911880453079192) (lf 1144008873956327454) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 9529802766) (lf 1630279) (lf 1630279)) (node (lf 57731273482311) (lf 8707745996286051516448) (lf 57731273482311) (lf 57731273482311)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 1433769) (lf 1144039661221429348) (lf 1433769) (lf 1433769)) (node (lf 12544308438262509879316) (lf 108864805060676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 131407411994799)) (node (node (lf 99516071190661) (lf 1135014319085289502) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639513) (lf 16577052686) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 9445453618654073847820) (lf 6107586587) (lf 6107586587)) (lf 16712016057)) (node (node (lf 10478164998020239933460) (lf 1144021520621748288) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 17114325179) (lf 1112516662047604768) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 8560136008302017871892) (lf 123710025212065) (lf 123710025212065)) (lf 70927023611969)) (node (node (lf 99517413531813) (lf 8486403086197690269736) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 107762072190996) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870067985174806694) (lf 9445777891021384646692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3309935) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 8486403092794760036404) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 14898937936) (lf 134705007206549) (lf 134705007206549)) (lf 2007219)) (node (node (lf 10671546503) (lf 107214062059566) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393243) (lf 16577429564) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869909) (lf 8781532961585907662860) (lf 6241869909) (lf 6241869909)) (lf 16846119099)) (node (node (lf 87421577519247) (lf 1135023667417153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953559225) (lf 1112516664463523908) (lf 12953559225) (lf 12953559225)) (node (lf 57731139264581) (lf 720660608143589402) (lf 57731139264581) (lf 57731139264581)) (lf 141304224555201)) (node (node (lf 15503532199) (lf 1116988376643207214) (lf 15503532199) (lf 15503532199)) (node (lf 1679499) (lf 120956614574106) (lf 1679499) (lf 1679499)) (node (lf 128108608659657) (lf 8560280145480326545468) (lf 128108608659657) (lf 128108608659657)) (lf 3440961))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 9002839869819446395028) (lf 9371972915721065496640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255893) (lf 140753058660456) (lf 15101255893) (lf 15101255893)) (lf 8389566565)) (node (node (lf 12416458905) (lf 954870335063883822) (lf 12416458905) (lf 12416458905)) (node (lf 11658900736126696767540) (lf 15839158380) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 69825498701855) (lf 8707601871202370748430) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719069)) (node (node (lf 4362346527) (lf 1117019164512288870) (lf 4362346527) (lf 4362346527)) (node (lf 1630403) (lf 90169349013516) (lf 1630403) (lf 1630403)) (node (lf 134706081112293) (lf 8191345245313766752282) (lf 134706081112293) (lf 134706081112293)) (lf 3375385)) (node (node (lf 12416524453) (lf 1144016571477246010) (lf 12416524453) (lf 12416524453)) (node (lf 15906480269) (lf 130852622024736) (lf 15906480269) (lf 15906480269)) (node (lf 7449960491) (lf 9445777908613570691140) (lf 7449960491) (lf 7449960491)) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 1204357) (lf 1204357)) (node (lf 61026049810447) (lf 1144030865128407124) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 15838576682) (lf 6510223433) (lf 6510223433)) (lf 139104127590573)) (node (node (lf 10403094675) (lf 1026927927625547800) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 8486529211176512684116) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 8191048000041778364428) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2040055)) (node (node (lf 6241345549) (lf 1008913531397734458) (lf 6241345549) (lf 6241345549)) (node (lf 8523358271) (lf 990873289868673044) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 7231844334202947633172) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887647)) (node (node (lf 1335331) (lf 954857690277511208) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9530114062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 8560280130087163756576) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3195179))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 1581225) (lf 1135043457082949752) (lf 1581225) (lf 1581225)) (node (lf 14295916693) (lf 127556503011396) (lf 14295916693) (lf 14295916693)) (lf 2105583)) (node (node (lf 954846693886673028) (lf 878300894658461736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711622837) (lf 16577151002) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 9445471633052583362572) (lf 14832853203) (lf 14832853203)) (lf 8389615723)) (node (node (lf 52228882915343) (lf 1026930679290298440) (lf 52228882915343) (lf 52228882915343)) (node (lf 1581121) (lf 891811143516471332) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 8117459186528457113620) (lf 17248821469) (lf 17248821469)) (lf 70926620958785)) (node (node (lf 6641602578041397330052) (lf 8412724196293774934056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 122055723565076) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498665) (lf 1153030364848504874) (lf 57731273498665) (lf 57731273498665)) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025196665124454420) (lf 9371972909123995729972) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641470535) (lf 17180917840) (lf 52232641470535) (lf 52232641470535)) (lf 2056419)) (node (node (lf 10330428900450345598996) (lf 109964250415176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 13289021510) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 8560280119092047478796) (lf 8389369941) (lf 8389369941)) (lf 70926889558109)) (node (node (lf 122606218043535) (lf 1117010368419266646) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728417) (lf 1112511167039520838) (lf 141300197728417) (lf 141300197728417)) (node (lf 59930430971941) (lf 7231970438291049119770) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171569856)) (node (node (lf 15503515783) (lf 864790096044884020) (lf 15503515783) (lf 15503515783)) (node (lf 1695883) (lf 130852219371546) (lf 1695883) (lf 1695883)) (node (lf 16712016101) (lf 8117459212916736180292) (lf 16712016101) (lf 16712016101)) (lf 3178821))) (node (node (node (lf 112161729912970) (lf 3416479) (lf 112161729912970) (lf 112161729912970)) (node (lf 466967) (lf 8486466154184659615816) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 639588115719241740) (lf 15101255881) (lf 15101255881)) (lf 7852564533)) (node (node (lf 6107389979) (lf 1116999921649516590) (lf 6107389979) (lf 6107389979)) (node (lf 103916399665325) (lf 17181892736) (lf 103916399665325) (lf 103916399665325)) (node (lf 105784551419033653416149022) (lf 882783597659455502) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224522429)) (node (node (lf 794657) (lf 1144050657881211000) (lf 794657) (lf 794657)) (node (lf 55531042054213) (lf 108861046964236) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474179749) (lf 7231862355198526914592) (lf 128108474179749) (lf 128108474179749)) (lf 3490073)) (node (node (lf 1044936279962468516) (lf 1135012670757371968) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449747535) (lf 107763145932836) (lf 7449747535) (lf 7449747535)) (node (lf 16846282987) (lf 1071965570347958342) (lf 16846282987) (lf 16846282987)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 12819226767) (lf 1026943871886327904) (lf 12819226767) (lf 12819226767)) (node (lf 6107619411) (lf 108864268189756) (lf 6107619411) (lf 6107619411)) (lf 13503584176538450182222)) (node (node (lf 7748434236364146507923) (lf 878294296917508126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 9298276031209849946212) (lf 3825639465) (lf 3825639465)) (node (lf 1117015867253129368) (lf 6936696424625011425292) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2039929)) (node (node (lf 6241394709) (lf 900827140743299136) (lf 6241394709) (lf 6241394709)) (node (lf 4228243487) (lf 1112496870435356698) (lf 4228243487) (lf 4228243487)) (node (lf 53332689952801) (lf 8560009907512451268628) (lf 53332689952801) (lf 53332689952801)) (lf 9445881518900173848766)) (node (node (lf 1017911383462019235) (lf 1035922483570327592) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023044231) (lf 129751902421006) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777095) (lf 8117414159328276348964) (lf 131407277777095) (lf 131407277777095)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 483379) (lf 8412553062806469427246) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 13288210502) (lf 14832804037) (lf 14832804037)) (lf 140753462198504)) (node (node (lf 954862087250813060) (lf 954870334661230632) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711622825) (lf 16577200160) (lf 16711622825) (lf 16711622825)) (node (lf 16846151899) (lf 8117414146134136815628) (lf 16846151899) (lf 16846151899)) (lf 17114833147)) (node (node (lf 88521357615247) (lf 1135017070347386952) (lf 88521357615247) (lf 88521357615247)) (node (lf 96718788228421268288241696) (lf 5369126954) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 1071938082557263892) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304359002337)) (node (node (lf 8412526040113556504708) (lf 9150611973642008690728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 140747421515796) (lf 876623) (lf 876623)) (node (lf 66527500738633) (lf 1153042459476590634) (lf 66527500738633) (lf 66527500738633)) (lf 3391803))) (node (node (node (lf 891803995751956615) (lf 3252619) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 134702591025301) (lf 8486529196882861523002) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419007622332438) (lf 130856648556636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1859763)) (node (node (lf 1261038684137005078) (lf 126456924831846) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 68723839311931) (lf 974928) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329612) (lf 8707908114877520871436) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 68726792364093)) (node (node (lf 8191210140627843104918) (lf 1035951072684589152) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17248559265) (lf 130853897093200) (lf 17248559265) (lf 17248559265)) (node (lf 107598678076773038304280612) (lf 8781496940485470027802) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3416479)) (node (node (lf 1333096278779019300) (lf 1135006073687605300) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794187) (lf 103364830920736) (lf 1794187) (lf 1794187)) (node (lf 16712016073) (lf 999906875724660804) (lf 16712016073) (lf 16712016073)) (lf 3293509))) (node (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123072213014) (lf 9298167929425630068808) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 5903624713299868942348) (lf 14430052505) (lf 14430052505)) (lf 16712114389)) (node (node (lf 981871590588432522) (lf 878307492533633076) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139101174472885) (lf 1112492471449255948) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025162911) (lf 8781532962685419290638) (lf 123710025162911) (lf 123710025162911)) (lf 139104127525053)) (node (node (lf 53330676293657) (lf 774711505487986718) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 127552744914956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134705543946405) (lf 7231970441589584003104) (lf 134705543946405) (lf 134705543946405)) (lf 3490079)) (node (node (lf 12684992677) (lf 1008916279237279816) (lf 12684992677) (lf 12684992677)) (node (lf 5302181903) (lf 122056797306916) (lf 5302181903) (lf 5302181903)) (node (lf 200118431989860) (lf 1044956066809086032) (lf 200118431989860) (lf 200118431989860)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p29364 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d1c14d4f3986e20f8a79bc36d00920e226e5cdc70db2372a78dc06d1e350b5612282d490332494497872b12551f7640c884d0fb93c7679c80fe9adf35bc66a8119192d35be08a812d1add272609f8f1c8d931b2413549c78dbe18024dcc9c713721cac4e447959e6e1e5279fc54d0379323664681210216049464a4c8d9e7e04b408c8c8c9e7f329c08a8d5085a709141694ed78a5a3b5a42bc8570c893cf601f809701793cee01081ba9e73007c040477f90521dfa71ec0691c79324e0858c92907720ec43887f688730f941b684dd089610e479a4f3790de1f5a406c86710193cd61f18f338bee17d4331408580d6021277fc4b51dfd3cc60de8df784ba0a6a6f9cdfb1bee10046f94dfb87ee0fd46fd4f13805a0f8a29ac5351e25391e1f28e469e5f1b141694f2d87c63cae1b986629e5321c441d86008353092c0d44f27889a02da792ce3510713c8e21f84de902f21c440b4f218d0a1c0a78fc06d1e3b025c7284f1b812e130407f4f198d3a1a642894f1787960f1c78ac69d0d321422749c28d0cbe16a2356c6990d5a3a4a41bc83706f93c4e38b850e8de31b9c37886629e231ab424f4f0f888e02da786c1ff04713c2e0758447012e011c05b4f098492091c0184f07808e0f9422683869e0b05140a4829a9d1f071c70a484190462102288c0490715143628883d30a191c761ea83dd0a150b4634c832f1d1d09ae34c871c8357091417b826d04d60b4402281ab012e00c2781c3df079e110c2724f018a72138a77fc52f09c51fce3f983c49dfb1f643fb4efb90e220ea77cc7cd04a53bde33f8ed4859308fc07a82c8910308fc16447cb8f9621fe440887e8fb321c43ec4ef58fc220e2779c81b10de1fd23d4c8670f513bc605382528f7b22043de4eef96ea022c5c94eed822e3422775cccd19f6022c6f04ee98baa073a773c1171781073e0e785aa9dcb009400a8ee381d602da770c361052603c276fcd1719060424684445f818e106c22f4edd8d3213f438e829308d9215642a82528bbb1a5c2ee86b09cff1a5c73f4edb8866198a737c68f054639ba76cc0eb01693b5e22184de9da71a5c15f867b1da53a9e3418ea69dab1a5c15f8ed38bc21ac2768c0b109bd3ae6347866b1c3e1a9c404ceb910113aee75d81ba9c4b09fc712878a9d9f1a1c1374ecd95d60a6a765c12b19291ebe1e78029002a11d423f83868ec71d8c3d74253847a094a38cc6990d7e1c62764c5130a7d200643b88009d8f328c65083ad19493b165bd811316d53b0e0948ec1821e2f3a75fceaf01b93af612182ff05621a1c1364ebb8c1a1c123d8c27f0d4e1ec475cc88110c13aae156868f1d551e3e429878e9d6f091436582d69d6b184c3824eb38f9e219643388649d6301ec5c54eaf8ec221aa138c24304e13a6603682451d313ab611a81949d57079c3538ea98f1e214c4344ea78c1a1c0a737c6a704a21e9c4314161811e39ba0aec15d05260582752c11319193a8e5f58b9d01122dfa750c6830c1a160432b87009a0f341c08b8d2c8fa71d8c3e94e9f979e2dec0848be69d3b022c5d94e9b821e2ed23b9c8670ee53a6619182d09063214c4184e978d2e1a0415b86b090ab3a5406d47658eca21543224e958f4e1dc2749c28505061c6c32b85a89d2315142d54e4b84fe392c19d47cd8f9a1e9e43b87a69d1f1b2c38e4e8d8eca1ec413f475f8f4e1d7c3e6833a9d171f3c3c6c8670f1920b6440882c9d13068c2e18c009d0f2ee45d78e85875e2ec2741c0db1d0309fc712876e9c5338a470f4e7f8cf61ac273ecc311cf730fc1d78c509a0b048c6824e7997de023c5c14e778cb60a6a73ac2ab03ce037c739c78f10a61dd2738c68b04dd39be0458b8a9cdb0eb456b4777822e042468e47618ec21dda735cbfb075a2fda734c2450d321b2c3314e67848609aa137c24304dd39965be808b1735398e1c88c2e9cc317ac3004e5f9102202272ec6bf0e35396e0458b949cb32de45ba83ad16ed395e29c8e5581d60652729c19b03b1394625d80fe8e1309141698651053509a612182688e0b1c2432487049c9f09141684e4d86260d0c13f8e4b9c4a1f2a2c5c69b03a215242d445858b0a192c2c54e4985060a440fb4e47889a137a722c04300e5390e34485809c3701a470d435b86b60d3414d4e4188ce0e8a41bc7df0b921d763ae8836841f01a410783ef008201d271fc83d0fb7217c3ed44618d2a118271ec3ed1c3700fc03947a18086386a10cc21904fe1e8443387b4874b0dbc1d24e3b80d2010c52cc3e900e922161898319064229623d1c20100e91c5634883210e2a086444288530f4538e60e785ac9c6f01ac04148c58b721714462493983aa15142d448bb917616ec49c41f980ce07e271ac86f0f2938ce2aa85fe9c630ac41b04e2f909a2062716c3650aba0df2715c3650aba00f41be479d8eba1e723c3c03d06ca0df40d387df10461e1a3cbc8710f2d388e71187969c531914405887710ad1f8643787e09c4f17ac2ff4e2591021ec239fc3350d7e1cfa3b3c86f0ecd388e43887688f0b217c3c24e218aae17fa413c829104d387e20d845c8a53134c0bb85288e7f1a64281873f0e39387634d81cf05350b5619786cb05a9386e1f483889c3307542d741ed83ea07b414d4a998d261a5454c4a4186220c4c5204e17853a0b6c19e4e158a861652350c68f0d41) (ReplayFast.packedGroup 6 0x20143f74ff788361174217880110153fd619786cb05a53fce0238ff187ce111c1c34fef8b9618c27f6c7bb10213fae0228e669fd3017414d4fe788c610927f2c3eb0df2113c2724fbf9f7e198a438c40910e13f8e28c84d880231e740084fe187de3f7e10480769fbb16841d34fdb816a1a3405b4fd9888602e27ebc53b09c5231620888c49fab0ff42c983929fa717cc2f886629fa302d405b868d1ccd3f3e0a180fe9edf17bc0cc8f6e8353109c1bb81a901713f366a786630be60f8a7e5c5ef0f6d3f262f787e89f8f1fa440e4fc586da0f9c1f14fc38a723eea7e0c045016d3c3e0238f0e9e6f0f9c79b4fbf813210927dec02b03753cde2be8f369ea73d4c13640bf849602e605f801701713eee02c840b10de38dc10d8f0506b23ec607781948af70fac2bd856b1f613ee61f385690af20e0c6a784e50c160f8a7dbc4c30cc53ce637c86e91a9e3ce43314fb5827e37ea7d9c045037600ac05b456f87d615bc2b18fb19a9e138c26f86e91db53ebe19588289f5b102c71b4fab875e3e9a7d4c00b072d3e9e2ac837c9f4b10a41bd4fa385661a341364fa1841238ea7cfc0490afa0e327cec32f0d961c827cdc5450b513e667828081010a015410f829a9f2f020402a829a9f2b111c1c64f938c72161a222c40f0a1d10d621a84450cc53e46020820100e13e3e2ae81990c063c940fc4f7780763dda7c6c7170a113e2e42080109f1315741b280650bd606643f987eb0f121f6c0d380a906fd3e1e06580cf00613e160a081031e0320a47804e2380fa388c0fc4f8387da01da7c0c03f00e13dfe0cc81f88b3f167c1d04f7d8fae129c3db4f7b88ce0e827bcc0b70d1606cc15a8e669ee73dcc0fc4f778bfe38fc7474f759e4a17fa7b9c79f0fe539161f48e449ee30ee41d24f6f842e07e27b6c3d30d9e021410f82d29ed3066c0184f67887a198a797c04707193c762b6857f0cc514d626085349d1f10a41bf4e6f808a3da2720c84f0c41220e3d988829c3f164c1cb4e17872e188470ac84f0fcd37ee04b80fe994b0f94023844d071923161118e3681d3038c074829a9177088c2088084910f102c02c808690ef025c05b4875805602d2438c59f074921be2058059010120de1b2883690cf19b473746ad8d5e1ab229ac40d0a69117e34a845e90bf1a4c7474777821e1dda42ec4071c811e8e03487a290b7231445d41fd80ce07f242cc6931c29165e34985968b331a4c2cc45958d2616521bdc36506f507ee03381fa86ff0d941bf437986ca0de21bec36506f9116e34a845a88bb1a5422e48578d2a387a352c68f0d491aa634786a88d471a3c35146a78d1e1a9a389c6910e251c46348871087330d9c1cc40f980ca03e21c9c36707250e5e1b3839684af08f412b4251847a094212ac23d04a901f6031807c872b0d9c1ca48538622385a414c2451e5d1f563ea8ca49007103c78e47d587e637ea3e2c7d50f891e4e3ea87928ef31f543bc47ed90ce1fb23d9c8670f651f2643388028f8f1f243e3479f8f921e7a3c4c7c90f111dee3e4877a8ed71f243b547e990e21fa23c1c8710f05203e414880e900b20a4402477d90521df2415c8531055211643b8856906b21dc43a47bf90ee1efa411c823110d1d6642f87589037217c41a47e590be1f923dbc86f0f6d204e43788448fe321bc40d464590ba19123f7c85b0c891fb642c86448967204c25943c58fde0f123f5c7ed07891fa63f583c48f731fc41e247b78fd20f1213fc7b904fd1ed63db827e8f671ed413f475b8f6609fa008c75b00211d663ac80109dd301cc1e580fe94b301a452c41cf8d36073a72ec69b1dd1177634c8e5c857f0afc2ee451186da1442748c69b1d2139460368e5092731a6c49c4e398d3638e2080c06d020103f603680fc820701b4081410580da04121d4c36f07510e861b783a080ff01ac03f408780d6021a16bc24505ad1c8634c87208e371a6438d40ff80da03fa212c371084901de034807680e301a403846b18d2e1ac21c3c36d070d1c7e34c871e813f092404f426d848609b22d5c69b0b55386634d8e188b5f1a6c2d745a78d36169a2d4c69b0b5116b634d85ac874f0dbc1d343a386de0e8a2a5c3730a950e161b68384871b0db41c6438b86da0e2a1c4c36d0711067e123819e810301ac040407580d201d2039c06900e511b634e846c9d270db47b342258822089232ac6551d253c1e1b68f069da71d1c7694a998d1e2a623d0c36d0f413dae31184f9109b212c40fc84d103d3da614d80e904ba02d27b3c04907ca112c2bf838c9ecb14e47914d4f8972353a7b1c36f076a3c1a791c3e51e45272603589c8810701ac29c8e5701d6110c1ac818d1e0a015c10d80831ec30f1c1e984de9ebf086c7294f5d80d604fc7288191003e026c1a5835900fe3d6e10d829a909f208c4274f598aca15d43314f5787ca0db421f838c9eab1c343114f53808a06ea7a8c06907da01ca7a7c5e90c453d367038b729e97164c2e34f4986fa3d1e71f85fe9e8b0f94722c0691c89381e0458c2083830db41f2843f00920e1a0dcc1c1003206e2112c06b00ae08940414df3829e0a6a6a7c4b70cc532966f983fb07fa381a649cca50242324a652cca5022a353a3ddc27f0faa1eea78ec06b0982055478e4f439a92327c7a0cc8f021a32fa6a4cd490212048c6ac4d499b02045c6a44b45968a)) (q (ReplayFast.packedGroup 6 0x19c421840d981c209dc06c4fe985461a927eec05d1fb9016e02d8fe89fd702e404b8681056e3fac05b50f787d20e1a87ac70d0c3d43ce43686a6a1e312d42038508a1df010c1c650ed83c243ae75486a6a1d316fc35350e7883610ba872d08904a9438e2e08eaaa1c3016420583a28b3f10242cf42b985720d82789cf1302053b8615c8ee0a1af0f941c64d0387ca0e1267ec6ff0dfa1602677c66b0d4933b626d86850e0133a628183350e3d27b64f68ce919da155467749ed93da15642ae8d0293db33f42ab8cfa93c31a3c15780c30f65277e78e89d780920e324eac2450486435a174c2e913ee277c16d89ec85d30ba44f082e313ad0ba616f82e913a940fe033903ea1bf03240b250cd8162433210cc1c90431437622680470179436e57583b315a1432e8658c30a1b31bdc27050d786ae1bdc18450d58aaa0ecc1be50d38d3a1a5c24d50d1819a00c2867c69b0d3218c2866c68d04dd1d8e2208d4e8c8b1d8c3224e4d838a39321ffc04f07fe01f2865c3b3076230ba67bcddf026e33da864c03b06f540c63369030a18f1ef443950c5808a02d259ac5550aae2cd2861c017002603521cdc46d07361282860c5e907ee1eda85fc05910b940d625283f50fd1139e033903489c313841e584e6a17b12ec03984e3002e421e081908701fd42ee38684f8a173081403b50b78f3a07ea85ac01700e542ce29e8357032942c61f78e1a9f0b3e1407f50af84b602d2856c5eb03f93a2e1528e8aa0470fbc81150ab836e06ec2eb8e96a15319a435050a783aa16a2852c5c51d55428e26081009d17079c361ce8b06851b0636086c307c53fc602383b51fe1428630785d9213f0e042c0509d8b66216284dc013004206fa113c2270292021284cc36d07ca0f8a84bc66d0d4d425635e8880a12719c426b86e09f5b01647d647118d6a1c42848c73d066618b42ee4a858c4e1c7a4d8c0a701b526b654289b1135e16cc4d64a85950a17042dd8a82950b2a2c2db8a84a0df1afc135506d896a10341f14e07809241ba3d1c517083102fe1d580bf06ea0ef46048e070f4630227a4cbdf011a2e423d1cf49006600f43d18bf49e93422c5fa906d06ca17ac2ae8f48a0f7148420c50718a6e41c2703c3ab06ea0ef460f8b731c0e41b631c8c289c0f019c61083f30bd641641b2906d1846381c3eb87b70946129c2528129178e309483a8bac9c0f00dc1b2837b1f4a2eb47038b9120f61ee442084d70c0141b65668acf06ca14e48488443175a381c087906ca12314e4846508f8da61372265c4cb0bf9423626f84e709461b4c3db88390c01422e02087a2a1131e3c3d55025a04a37ea843c32d105142160a58192a10712ec26f507387ba137a05fd073017d420601f80748be717cc2f88f6788a23d9a83fc4bb020541f607780e705353e362068f8ca0f7129c2528bc720f341346125077878a38bc26c5075828637ea7e7c4c11f9d41ce1dd8c1ca0d7103c0a58080a0d3052c0c850678286064282dc35f03291ff63b587fc8f131edc3fa40bf817e39141de41a58bd6155c2ff81a50f071e2442140bf877a0eac61080bf0026011c5b98bad183e3024613878320b3023c5ef478381162e444629069185502fe61383bd20b641641d58b731842023c6108447071a15345ef8c1f18523024075857d17ea00d40cc808b172218cc61585ef20ce1e0c05f81a6a0b7416c83550718de61372837c57d1ead41ae6139059077a0eac5b98c1f18122f7c8358c28a0db2e447ae8bc6834b06640d2506b98422eb40458b9120d218cc615506986ce01842f790671f9204a42518f651845419e2c983f30fc61fdc4238e1f1faa1064310861f009a0854275807f02963092832c4190fca1fe2831c8c500ae417282cc3bd0756308482c8447071a1534831808f16e5418e2238c27183e418c5ef801f1dc5418e1f9905717be2e4460480eb118a17ac61585ff0b2620e441e88410fc2206c3fd8fd50b8e106422a869f0a2a126a82cd05b20b141860a588baa0bf04fc72844458296111282ec8bb04463c141ac81ef0471416e5b9808f184141665b98bdf175a043c0948bc720aa308a82bc08b16e5415625d8f649e6b0dbc79a5053807a1e54716502f86ca40ba828c4c102c5400e80183e2a09f1b042fc504d82aa3c6a52cc04314b140de34590369c8339043dc504b842a07ea824cfc709ed411e22383bb070d411622380ba9f930ff47e450439eb641060ab8080a07f17ac2ff903d90821ee281dc4bf07c540e601e855d06fd3de62f587b69e7b11ac1d14ed7896a3b5a52cc0971e7a3de452c50378366399a81ac5eb0fd14076223901c9e6b102479a50338bd607e2818c2a30d4540be2aa8f48a05b1e541be502b877221c2814c36f07722172813c6cb065e1c6a812c32d02053e9601d8fa4a047082403a50218ad215e4331501f887e40761da8386a03715dc0de501980860fa43d150178a5a137280ac5e90bfd3cb63748fd31e59404e3418582a02317ac719500f88021eda7adc0811eb638da806c2b504d9402e19a8630a01310ec7e9500782ae056414d4f5b86623d6a802c0970205400e08186cd05a510d61c383890aca10d2800c1ad00613ffe29b84dc9ffb17bc0fc4ffb80920f2c26284c31e3a0e3270fc3fd1c3d37ce0a98df29ff3025c6fd84e50963040c0a98828895f12bc258842f0fdf) (ReplayFast.packedGroup 6 0x3c7c04b80bd029e054c6fb5223875a2b626b9c40b1ae54766207815523b20412910d011181d210e3c186028f8f18043e38842a43f01047a8420b8082082c03850d98a6e436290ed0c10fe9486e1f684b509bd1efe12c81b689ef0fb48cc4135826a12b427b475b8f7e1d6a90cc0972189412625d81008a37129428d9048a3d701948f552178aba17fa90ac32d01f6057a909ce7b07660eb46225211902620e2907c76309be1bf46a7476389c61d8c270520d87662faa6a8cc0f07663052682c4bb20091dde3bb8d05023604a46a84d058eee34146865001836a40027dec0171f79482e1218247037d35260378c8d1a91410602a9040a4130984903c353061d481602292050372426c0df81eb03de48041238f96a40b090c12e8f999f320a5c6e9c0571eb5360602c886f028a3d6a6b9c69b0d3a01641d44d5f827e040268ecd1d022a04b46b94d1d9abe045c6e9460987d6182430c4d159a3a04b40948d149a3b36040938d1c9b0b36140968d98a40704540938ba49e0304fc25d8e510202007c7809201843e052403f51ff894e12945e851fd87ee0fcc62451fb8a2e148463451f987e60fd462151f7974e365e0948be682af2fc42908be681cb0eb45f140d580aa055c234809501ca035268fcd970252347a8fac69b07513ff60cc8ffc9f9b0fac7e651f398b242fc62051f187ee1062258c097096237ea8f7cbb3020e2f328f6c3f523d712b43db51e99766475c5e651e7875631441d790bf187d47960dc909b045e38da807c4a50bde403a8e5c1ef2395478e124824502054786040814f1eb5477e4148102a3bb103c0aa8080a3b704fc72891d9803e02028ebc097008a098405e4fb7898a3eda8eac3cb23a70f7430c4e6f82823da47374fc181d63f028e8c40f029602128e7c01b005e06da8e6d07d0315472e12c81b887ab0f1c1ea8618a3931a2c7334f979e0a3e5a8e3c69d01a20a6a8e2c70d144d470e3fd8418a3830fac37f8efea37f204c3fa4f5588023d528dec3b3232d46ee8ca837ca37309840dc4e4d854a393221ac3bb0869459638c9164a1eb100487a4a5994b243ba7e4c0671f9146de1fb907aa1d319a48744fab807a3eaa747c03b1d1d219e11e8866a2d70c9c8b5513f863a44fa884c5b7221142e629d90d8a12f0fb485c5047808e411a84ac2a3212d3f9e18e9094844f104411344bd897a3f9a76bc3ed1dad4076023901c8a6b050c29a485f8b6e217a7a3cf4706f946d61f69080a29b0bfc8a650f7808643da877c3e921dd433615a90cc857f19f415f51b3908e188a8d8c5ef03f93d4e7a981b8848317bc12051af875e387a120c23f048207f28d6c4bb09c546ae36984e4a35320e430151a7894a13da8d2cef309f1468e28c90baa15f03b485751a18d16160242ec36f10b9467e0a0834b0321467625a852f09bd44560229114a33712e48105017896a405a8ccc4bb09c9465e1fb8fab232b3bf420c51938596050407e5191898203fa8c7c7d9108d463643287c0a3170eb4715518981fe0f4c04051878f0a1e628c2c4011c81460e1f584dea30302ac018459f88ce0ee42cf517f80b240aa6fbcf691bed45f602c90289e570dc4795517b802e006c7288153200545e61b384a507f61eda8bbc50304d53e560238f94a0eb130483a51758ae2440a7cfc3e71f3d407e1f2901ea2e7010c21f90f6a2e3119c24c516f894a403a8b6c3b11c3d45ae0c182b89f5f0bec7d75169812e03f27b4c36f00ba3da28b3c129024e308a8b2c71f05a20ca418551638d721b828b0c67704a5457e03680691e8732347a1515d8d1a02c4806515b8cd2170415686a2a2b3110c1365157818a037a8aac0d102c9454e24680b4a2a3031406d514f8ce6094a8a6c2b11fd31a1c7334f8b8bd606647c585fe8f9719b47f447118f961c428a5c6b911014526199871ea28f0cac16b514586761f3412851438a5e063a8a0c6f709c53c9e00a80251e4d44fe35e8712a27b0acc34581b104dd1b0e15286c303c144ee15b826ca2730adc3408e66a26f20ec3004f8f8bde085c7c74ee983321e1a3f5c7db0fd5213609f8ee900e6007c1e380808c4b189442684f4a26b0984862513388ce1422898c6fd0cc544be02c803083e709640f981b6a25b11ac2d2829aa2530104894512b87b618c2894c20b00e942fe1b790be90a3102c02c886f074604cc22a84f684d30ad413441f98bde0664310885103f1444602c87fb2222213c1e1861e9ef7101c7bd512788ce43c2892c04f1c3d448e1118fac8f131e2420c5121802601c2532c72f14c93cee0098f3aa23f00842c583a490a31e7c428511d8a8a169a88dc353032944663ce81fca22f0814038413d813604f407f511584c206da889c357061d43d62f790f49ed7020471b8133042a3daa888c40b0ff61fd442787f109f213d40998455010e0ea410a858d0c49443e1fb8fa51dfa41ea886c08d173d077e15581dea21708fc18d87baa213071c2a185969e2701b426282cf1e25003e00790ac9c5b00f471687df0f3a21042ae81990bd61e1c856860304960b0c369830ca20f0fbc1088076a20b20ec2ff5103877610fc6815101843e086c83e8f05032518261f583dd0c1213923eec7dd09b143fe83e8192a1fb1f7c42085fca1f7172c49c50f9827e21ba838c14b10dd26c61b783b510b910c61f5907084ef0a844d840e189a2))) (q (q (ReplayFast.packedGroup 6 0x3dc7f581ff06a6315c0f88b970bd246e479d8bb30252313429c8c0f042e4b0c3b488471eaa0644627813320520ffc61f40f7a5b2074c1d6800b075638cc01b806106ca33ac80a8839107a43043ed837f0116109c2678b95155e2ab495a8b9901ee14e42b384e119e22e4495780450b9933ae0e983ad001638cc1b2854d19d6022c95a4ceb811603de0f88061172a2abc5568ba301ee492c41c90c1094633ac5c8812d022a4abc5cc8e6f171133ae2f4835303fe46e411c8fbd170e085496240f797462ab455786db0db22e445cc81ff0a724b2c5cd91650a3a4712005d2c918aa4b24719836525aa002c2f48c0f172e3dd47b7400b8bd201846758dab1b36101410b85ff10721d9c71a88130f6e40cc0fd8f5500160b0c07b8da500fa355409990a2a5ab4b242ae8bfaa5934b640e983ab006e01841b292d70aba405441c883d21821e143ed837f0116109c2678b8f25aa2e640cc83531cae069c0548b869fd730849648127022a14e45d98bcd01d6110c7f552d981162e8296acb9117320454957853925aa2e2296bc08b17194b560758feb9fd61282969c5890bc94b462538bc28b9b03ac29c8443252e3d84250801f0b9a0e92965c5392052101c23384b500424b2c285c14d0a154b2e00981f300b5404636c85e900c20d9428c84a522de41dc41c837719e533c637686fd1a9e198c21984651ec2109400f83a283a700dc965855506fa1f7c42081d3011648820e9d2cb006e15541be87df1082074c8088cf0a5974b2c0e992cca59f2ee40948c5a9efb3df47d24ecd95da3b32966c08b18a14b2e0e98b9ca4cf1b642fe52638aba155460052378bf618fa678c5ff0bd633c2679c5e90bf9006601580190179074e0e98cf3006e022c31a92369f6703ac2219267253921d62528c2483a707c46798e330116315c0e992cb03fe21d4045926283a7022c31a81f10a723ecc610835303fe446c11c8191042a04cc1988add15c2315494a907d03a6303c9618769108e0ffc7aa8c3f2052313a961cefb0f2e18040fd86d305860c2a7d9c03701163154961922701d6395c221854d046a3eca965c08b18424b260968c4ca587049c5d95263976604a462651df802e477a679ccf3006e2e342ae92c31e8d48e62ae92391c5533ce931863503e238cc01b8ba319e63d1c2a692af17220d4c0ff91cb04723ef40dc821504862e845578b8702522e6429c819503224ae4198829b03aa4b1436984e1258f123424585e4a58b180408788391712204c7e78f551735498e0f880eb0c6a01147198037174633cc7a392630a9a46e45c85263806e1b6c08a860124c62e22961c5eb171d4b060458bfaa46f2fec91b8c54a4c721dc931883ca57f085411c52bd897639be09e8e6ea37307fc8dc4e6f808a01b425d8dfb012e39ba959c7f71df6492a719d2b30c7a0d7c62892950aaa14f401b8e33107a4afc3ed92bd18994afe41e87db1d1e39545d952bd86fe109c72b84e1257a2eca896c05b074644b41d252bd8dee049c61052b9a572065295dc05b10b94ae6064819099e717a42f58cf2a41307fc90452b381164aca95bc42721714ad61d98b9c899717a48f884cb21814ace31e9011a5661f7c4208b9d20222e3a959c03721aa2e7243ac045222a09840758874a56304cc1ff52af824e2e1a956c467080e142a931c7db24c54aae2ae86029db7110476d52a980b20e8a953c6910d26187a90cc26124314a9619b818aa54716342f252a18bd238ca1cdc4430a6e0e6a92cc09524b14a7e2c68f70a53b14e422184e0a5370ff42f4881324c2128c9248c4f22de4a146268bcd0a7204fc8ed8101078e138c0c8929986460bd44145249881e052c299924923a1357e25d8d5ea52f03ac22180b6a52b17ac60750c387f647aa6d3c373033a00c22f6c55d0aaa369a255c5ed09561eda234c46921854a4e4279280a52317a48c2528f84b20b02940c3f725014a3629c84e0a5170ac414d528988aa125a943c6af093d461603284ad2309462612d80b8a16f42dc3ef484da3122132942c40123d54a0e2f48e40a50317a4310527f988645fc631527d826621ba8c4c013002e04fc8c4527b8d3a1a642864fcb9f961f5a7bcc0671ef149e62c985c8a4ef20ac2af4f7188163dc23d1c3f50f451d063a085dca4eb17ac5b85273a1aa1f7c420901116e149c68ca8fa4a4df4574136926d8d0e1382935c35104b6065424180b8a4d31a5c24f52679fd202e2932d0fd06f9498e213837aa4c317a41fe87b6a4bf17a41fe87e8a4af14dc2714437886e495a92ec045029d496e2d283a8a49b16349265259812e057a92bc0990979495609984f8895f2c5c58a84af1a19494e0ce854aa01f019c807446388c63e32924d2490a1d48f6032923ca4a3145c5f4524f80b2493623383a88fdf106c3f790e6a49717a430052498e16085431152478a9a0de2922c0bd005606fa8f6c06523d9490e28a8418a0a7414c915524182aa21ba09ac065095a3f1c09a523f8aaa489a91ec4a72181487690e8418a47717a491a52398fbe210430252378aba489a91ac03d246715747a352318486091c0de522f807a3e9a714c0511c510e5e2078e3687270e5c1c9861f000e014486086bb09e238a2916c5e923d548563f08e1e8197032c90a522b8bd63dfa914cdf31e3d489e2f48f46a44b0fd428f84189bef098405c414f80d6) (ReplayFast.packedGroup 6 0xb023ffc1490bf61c8c31f44ab8292002c01b85e907ee40bc7d98aeb15da316c29c80831eba2ee40878bd28483002c11191d11f5a47e445d813f029200dc12081ff095617ac81787d597a6045461344ab806e305460990d507ff3bf46754241844a09042f5902f15d62bb482e4241844a2b2c12042c1806e17ec1ba858524c60df450087df0fb608d442087f914c2181439a841884832b2482e41a98db6492a0a4c1a90292064e31a8c54829306a40c983ab0b62002c1d6824107fe0fd43ea840b22fe35cc4378fad255212ac578813f0292086c8e381f117ae41f41ac86af022a0b0412c8c2a8fab0eb431a8c488957002c030836522fe21bc7d68c19180a04fc10a85eb03322f5c2568f72848314cc12043ffa4fe319a0d4c1930756002c25581f107fe1f540d48c4d15ba2b846788fea8fab064c25583ff00161ffc62743ff8bd2186c391800b075a0fdc1ff84e903521c3428e87d510724054925854d0db628d46208c1f0a7207fc8b28a26946b102c6b9886f1f5a01647b5813f0292086c2568ab5178e3e5c254c1ff23950ffe00583ad07ee07c42f483ab006e01841b284a923e61b64094924b107220f440990c10fb6128c267924906fe0ffc5db854d237112ae2f48193001601841b284ab0ffe313c0d48b390aba17fc41c8813250a3d5410a8fad25362d4c5a88d671b8237c23ffcadd0fbb474410f8533029649ec8358057081e2cea255c5e900160eb425581a90faa20e480a855d17f22b1c5618fc317f91f561d6836510264a147aa82151f5a488c6208ad71b822f2a255c3f7075a17a41d5800b00c20d9425491f30db2492c41c883d102643043ed84a3099e492481c8bfe89530eb4005853904822b9c5748fbb188509061d6906b22fa103c8e8904100ae488c56b821f053641f43ea41938326090425586d9025212a428c84a5022e1f7421387ff0c6a35b469f80971f811ffe252836507ea1e8c3fb84e70c6a3062254c00b032607c425482410c6a319a255c2410326002c25587ff0c6a2d7a3ffc7ff03fe18d476747ff806e0fd428e84190fee1f641be854d03e2002c79d81b9118a090c7678af318be0d4c75091cb0a724402255c00b032607c42548241006e35542f58da31e8d12a60a5853323a22d8411581908483064c0f8800b006e489c2a68d9b048204a40968fb307ee10047948c208483002c0c981f1006e489c2a68d9b0aa2156c2f4861b0e4601841b28daf0e1a10047008a3503fe308436d8127249620e441e8e35102612ac3db87db254e12a41bd842f0ffe1d941208b3e946b07c40d085b11e76480438f8a09134a174c2ef8a351472071c719c2ad21d93806200870d0bd207c4005836519d61fdc3fd87f51df6213c942924b0c461b6c10a8ea1159a308c5e38acf1b8314e47ae4daf8016064c0f88037244e368e2a68d9b18b22ba45738539010638cc1a981ff1d42472c8804d9ba0d6052c29991d116c2004c02b927b043e08ac91890fe9aab18d46e04cf18a720d4c750911b01de44025b0d06b029614cc20791d10026008402b927b043e06dc1218b3ba0fa3e5c3eac3592109064e0c986d92472002c0c98daf1aa9064e31a8193167633c400587d5180a38ac3ed87f918ce33ac5afce0116be2d8429c80831eba34fc0878d6c9aab18d46024b3b8016052c8e888bb042a30648298c04832733c4005803706ca186c2f481930faa489c2ae8bff167233ac5638bfd15861fd429c8f5d250a2f0a59ccda316722cec29c80831eba348c0878d548327002c01b906b029614cc20791d100ae49ec10f92270aba064c1ac8ac31f2d064e0c98ac320f933c6005917f19e230642f58d9a8fbb00dc3ee837a9f671b6401b806106ca17a49258839107a1edc3ed84cf06f53ca68dc8d3a9e1b15749324daf8db200dc03083650bd2489c925855d1072210408b916f0ff62ffc8db88031aa933c66d78cf09d9f0fd46758c2b18321fdc36d85eb1e513a861a98f0c9cdf04546104e33984a049c5db4daf801608b47d64d9b806e3d1c2ae8c0499e300dc913855d0bd21c8c005907110de3eb40a482150e3e2ffc3868f551412211c11885df1df627e451c8733249533ae28e84188ecf155463745cd8aba15546d745a382864ab2201c73714d90ffe09681a9184907ee1858ecf0609074e20187b68353100480840f78db2492a005c3ff001606a40e983ab1c6600dc1ba80f71cf6303c2f58ae115ba31442e68555244220e441e8e350fb60dfc21381fb1842049c0968bb31cae31320fdcadd15c207ec0f585a3189a04a408b91e88b4717342048539251a446c0c88cf120fa168c2fa8221201507ee0ff85cd081208e410a821d044218ac0fd907d074a0b0c0ca8f3b061614e475045cd88120d2c1ac912c83530ffc7198c5707fe06a46108127025a17345d98c4d06b2395a0d4c0f707fe31445fd85ed0bf60dd42c281d31c6606a481c87df108248820d4cc51006e109c3b38605107a1e140d48bb30152069c0cc8c0e8353109c07580b903523a5c2e28a2b06062a7a3b3c6d30db24a3462645cd9842049c0968bb31f6631321ffc0f701164ad40e940f78c6a002e07b8c55001638cc91b400b83a6002c07b8b970bd20eac71981f118ae3fac1a981ff07fe15342ff82391072172c10a876710263d5462785331ef606449588c3e87ff002c71981d30756)) (q (ReplayFast.packedGroup 6 0x12ec8bd4fa990922ecc2ae85e91f523ddc6264fa9a12e047461048499766046c5bc41e1855a07823f2c5e907fa188442388490f2e1f947d49032832f3bec3cb9015032e40ca876cfd31ad542ee2a68ca4a16f1c348d2508580c20d9c2ab92611072405282ec5eb0aae441420c505187a60412820cfd509d6187a816c7fb248540461d89278a017155c50048d191a2068c46e4feb833246c27e1c24d034d37d67e18e09075e37d27e1c3ad076637f27e0c40f20813efe01e902d1ff933761fb83f519b93cfe660810b195528a6514899d0b7628aa6acc10f1ab1343609f818a9a0f341c08a812d1a19065e0cb8f3e9f67110c2184ee9834617044334b5d849a3ba2597cb2f011e2d727c6c6ff23591bb637691309ed71a5c34d86470ca64b4a6a6c2f50205346668c811b0212342a68ccd4d021e346273bc6511ced2e8e130830496732e8c59c8ba6887710ec04c80b69ba309846e84d559aaa048c0848bce9ca3480c5e3810f175937460228e509ae31bfc94e4d5d9aba04540968d709abb357408b8dd09e8f07ac7de4f31a0a2040a794c1eb1d413b3e219842483d707bc0f5829a9cdf050416590489ca30df41bd854d084e491259ccba3167137c61428e509b8337049668df09ca30a0c1144da38772368a700d1fb18b21474630414981160522374c3eb1fca13943748fbe9be32e746e0c6391aa136be3bc80da9b4714cc8b84d6787ba1392680c3f71a0135460a78d671aa1366e17c80bc9adb15cc8dc4d6b8dfe0fac30c4d678116314a6aacee717cd35460a78b9e99cf1014256813721750886047808b19cd087610e82209a7f090c12381b68443088414d4ba3823604845d64b618246046c5da4b5b83de0d3c11c4b53808a48c401080551e6117b6121928a829f00dc0a78b530bda31425a9c14f001600dc5a9902f011e17ac5ee4b53811e2faa4f8c5311f19159e0ff8fbd1ca1053e0a7800b17ca27c45fd85671677046c5d9456783e22b7457080a1024204240918c21179a31348f491b91a0a10ec2278567059e198a4f8ce2b0fbe1e74084812302362f346268bb31a0a0b0c6078767833242b21ffc12118410a5e0848bcc837307fc88a414f811e18d400583ff006e2fbc913854d0aba2f6c59d814f23ee2e9c59c81f115762afc0ff84a90ece3ef40dc8f3b04720a5c1488e530b3a098c178807f16a6353c081815e829f002c5f783ff006e053c913854d0aba2f6c0f88be307e646e45ef812d17ce27c478f8b3f822a2f024f8cbdf167e27c25a9c40f200e075c71b4b3f8db604549258bc1108205543fd8ceb17d12cee00583ff006e489c2a6855d17b607c410d8b3b174e2ce43b3cabf03fe12a47de8f3b0ece02041e9810f01fe2f0259dc21b03e22aec55f91b917be04b408a8be7178248a404b825d01da43120a7c08f07fe0164462800b1ae600dc5f785e910de3eb410a821b17ba2cec7a38bdb0a9a07c40a78ba70ece12a459cc12717bd27c631e8bf08ecf2aec6f9810f1781053e2f480371e8e15340058b3b17b62aec6b9804523722f7c096811517ce2f040a78d05084e0b0c85b837a87ff1d9c1ff49cb811e2fc23eac08b17451d9e005816087ff002c160cb97029302245f2400b80160b047d683ff2426002c1608fad07fe052431e84ab98ae0eb462542c18956002c11183ff02920b022adcc6f075e312a160c3ab058239ec2058d7300b20e9432a8c570a7a3eea255c63d00160ffc0a48c1b0bd6088c10a8c5707560d941d68c4b18ea102c838886f00b20e94634813f0b1a46145ec43ff87fe18dc2558149183617ac3b344ab8c6a0ffe01b83ff095630642f5902f18d912ae1ff81490c7a31d21ffcb39001612ac7d68037247e17a40a4816706ea34fc1de835f07fe1f5416c81ff1d4227c44e58e3906260d045018f470f9e18742ad886514121d0c50282a90d451f560058037247e1f5409f8085078e0f4c7808fb5259d1f5601b923f0fa92ce62558b3903e23a8431e800b029230b459f813f010a01fc1e9801f1f6a2d82255c14916b634fc1af800b07fe068410d85e902ce00dc1ba822d045e3d1c2a685551e7641ac25585ad077a280c4ca89f1038e1b0c188831713c63e7450444ab80160ffc2f48037081635cc4378b53240a04fc255811517a534fe2f48767806e1d9c7a34b5b967218f45ad4cf1a3b60f1c7804b5b83e217a40a4800b006e08b47a3854d1f7a2d6c8dc8b61977e04a40878c6120be2f625adc00b02922d6c616905f025a31825afcab5022a2b325adcb3f18592d4e6b9840b03fe3d1c2a691e52396090c6c04b3f822a2f6259cc5e9006e48cc59c4b3b9c561e547fe4b39829228d631e8c068fff0c5c36144ab9ab6043c69743ff806e0906931922682930ffc12081490e46002c2fd8e7b1f5a088c31f43ff829209043ff800b04463eb48e888bb02660ffc01b84ab0bdb155494a8f46895722ec09f822516ba2d6c6b5905d03fe39ba1ffc375077a00dc2f6837d0fbe1f5c42087f10bf60dd42c285ed14023d1c3028235077e0f0c2f58a610e521cd427c8db884830524005824105830eb41d983ab06ea0d9486d8c451aa21f74205886f1f5a01641d285eb18c604fc10a82230b1a2f4c8c28c6c84830b0412084ab0292002c01b8af118da1f7481790d518ce0efc1ff42c18292002c1ba87ff04463eb48e883bd23f2) (ReplayFast.packedGroup 6 0x8146358c17185215645ae441d87fa30045628ac117522fcc6018b3b0762107420c85270c76301a530c007106e159c2b88ecf1cfa3d7c53083b1209630dc7cfc2051c75298600388370ace15c473e8ecf1ebe0ff45308c0b182238ec10290431811298600388370ace15c473e8ecf07fa0e3c72285fb077a161461b8a6120153d7e7af83ab076245cc61b4f5f9ebe39146054f5f87da0ff41c78e4500ee29862fd83bd0b0a30dc2ab905d030208d45304ecf9f3e39f61d68ecf1cfa3d7a2b8c007211e15c47d08e3b21ef18e461c4fa184123d5e7228c3896772fdc7d08c028ae3423c7ab8837075a0ff459d8571211e18e462e508f8ae2159c41b80071d9e423c7228baea11f001c2b38571106e3b3c82582051c76047c619504b9c8a220e4418c1ca087148c36f92b308313e7e7228bf69d9f0eb47678f5fa4762ea2767c3ad07fa2cec91d8bfc8ae320dc00390971d9e0eb42b883ad1c8a047460e4f578c722eea767c0070ace3b3c5d48f570ae315c45d74f5787da48ec7ef8bba9d9f3b3c003909707da01dc104811d18513b3e003909707da159c41b83fd06ce39f47228c0b183a3b3c3fb8efb1f9206a492584a3187a1b4c92b4ecf8832149c762c63d187939f684b923b023a2fd2714c3ad076230da6cbc2c31c6a412a6b5c5270a46318259dc52324e1220e0928c32906f159c41b80068eb306640338758906f391414b471387761e822b8c43f077643da14bc29717f5159e7c88006850b0e3c73e4007800e0a145bc4551813a3b3a215c2b524dd0e4e0248f56850b2cec003c3fd000e0eb4142839316da2da45528aa916fe00ec2c9842b170217a42aa90d5106e1f7c3eb87db1082213c3ae87e10ff233cc30f86210b8e46bc912872506421ad438981c5055a0144441442b875a2dfc5548aa516e2107490191f0883b17bc2c9803b075a0ff41b387f70ff61fd43ec8fc9109e1f841bd837d083a187c8d78fd50856153c35d84f11c510e4e1428007075a15c41fe8b6d16d200ec6b5863917020e4c2a6837d0fb61fe46cb439380762aa455281f1075a0ff41b38b711d8a1fdc3fd87f51df61f64273884f06f60df420e842b0aa20e4c2c6863d170a159c0d48b728acf07fc79d8f5f0acd3b161fe8d978832149c8c24567954e2aac8d284a91be6159a1c9c7e10bd20ff41b383929ad72da45bd910f23092a362079042850b001c1ba8571071e365c1de808f006e0eb40a7838f0c362fb45f5859317ba17bc76282850b5b2fac2c983ad07fa0e3c30d854d223a0df43ef87db0c76183442787f917e22a3430f872723e10a161018beb0c762fc45458a031c7216b42d3858b050a192c7a94a8b84061bfc6b583d50be247942d38e9715162a344d68733046e298a762cba7029e2fb45f3910f22f5365e00383ad011e466a003c5711b2e423c8e58b7516d22dfc7cf8b8107622da400391f1244a14542918b7d16f6144e25a8f22800f17a42c983fd06ce1fdc3fd87f5109e1f8430f8e1f1faa1c2c003845524be128c2788b7d081e1424289852d02aa3b127cfcf9f087e47128e5d08f1b2e15c45ba8b6922624712847cd9716d940b61f28e930092435c2a6856d0bfa353c8474d97811e15c45f08ba723962fb46cb8beb02522f9c74983e507622aec55f83fd087e275c2a6856d1a9e4054420902d09bd365e5d391311b2d472e5d38f9f087e365a898c577220515c6898857106ea0a5c2b891cb23d247dc90283ad23e548161d6803d16fe465c901c52723f718ec5c251f7a39615c41d6863923e748ec5c051e996da472e0478571075a053c01e8bed174e472c5f591970a2a2ce408791f717823e361f58f8ca3970eb48cdc14f0c722fb22b8c57122632fec5ed808f16dd44068db883b01ed423625b919a8ae344c48808571211a2e9c6cb8b6ca11b42340478b7b0a4618e45bf8593076246c68f887f70ff61fd442787e11faa11545b883fd06ce17bc7e4900f0c3e128c2538b7d0e162dac20781550a2515c68989101211a0f9c2b88b6d16d210fc8e586ff2361472e5b48b6d023a2dca2b8d131220242341f383fd06ce023c21f857117d60ec459c86ff2332405c5e08be9095a472c3fb8fc917b9472e675917b8c762fc2846d08d22f62db45b491c5823e2dea8c2c63d170945ee04791f6a11b42345b68b6917020ff41f2811d16e610fc8d8917b230946c68cc91a5820e2daa8c2c6d30dee492c5c288410a4e470a8bdc43f154e2aac1f283ab0762340c1c38b7f0a9a15d42b28017202a353c41c8e35020e2dac08182c31fd62dc2846d17f087e01841f283fd06ce17a4846852d0a6e45ec1b385e907ca01841fe908d0a2a046c0878be917e22f0438691990da6492c41c88410fe2204c3fd8f550c3e106410a8391075613ec1c38133002601fa8bfc08f17d945ee0478ba68ae30f9c1dd857107092cee59d8be4a26330c45f09105811e2dd214bc297226244128b8c2c31fd51d6604982c50eb21e647f551319fc2314a896d0ff16f144166188297071e186c5f28c5316f204846108207220a18e41de8c510ab2164c500911d140544161c786391cf544064248be4852f0a5c5fd4fa9858a3faa14bcc311f522f9414b803f1c7a445c610812518990a5e5bc829721ff048c6264297981e0a5c2ae85e91a0a0b0c7ba8fea9f5330c45f28fa917f540ce1f6806b1ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c49c85830522221c341919902bd0d56291851f19a90a16024901e83bb077427142578a8e16a20eec46f09c90396003884901ca44140ee8b6917720ecc0a741dd82ae00ec1fb85e9081601640478b7f076643543ef87db109e1fe47d69225042a2df4926862081cb212400380e502af023c5bb40e587ee17a402c808f01ca3eb410a81570ff6213c94f862082af48948be8b7c81cb016420583f70bd20eac95483a508aa16348be8b7d0a3e21bc7d68133042a1884425881f09f61c348c24053823e3322028c4650aa1001e1b380070002014471e803f222e408c5f28bdd17ce2f7c5f686df072e492a028c001000e0e3c30d806b17ca2db455f8abb01ca2fac0ab805100a62f6c0ee8bed07ce2cec1038f9517ce44741d8859314060e0c3068a1109ae28ca0eec3b107fa42142ab84a3202a21043fd84190a2a13347918be680a7055c000800708ba00041c7800715762afc02881570f062f9c30d804701ca07fc71c826103422f945f585fb05b20ec42c980a10c362774880863f088e0d5450889f30cf20a7412b87cd068901460ab800101ca2db40038bdf050a2f6c2be8be517d60ec455c8abb157a2afc1fe84c9089a32942a6805117da15a42bc841d1a9e2fa42188bf119d61fd43f086e880a30ec42c983fd0bd2421480a8839107a1f84409881b1c3e3f54940861f202204540298051083e13c419086bb03ba12ca142c2850afb04b45f3445d8afa2fb2142cbe517d60ec42c9806115722aec55e8abf07fa0d9c6528e071d2615342b68bed1a9e17a45308839107a1f8440990c11036387c7ea92810c3e107c27890110b8e014c028832108ba0ab47f6415780022f940728beb0762164c5b68007071e2f841de8037050a2fb42d68bdb232e3eac2ac85150fbe1f5c3ae87e10b8e3f5431d869f08aa055c22184968b5b00041c78be516da2f841428bed000e03941de85c9040e00dc5f583b10b262aec55f861b008a098471c8bdd0bde18ec2d68bf10952426c5458a8d02ae14fc53d45c9806e2fac1d88593071e186c5ef85c917b6465c7d585590a2a1f7c3eb875d0fc2171c7ea869f08aa125c096844317cd17260228ece81cb00045b68be5000e0e3c0728be10df22f9c5ee838f01ca2f8431c8bed06ce2d742a69015072f20e491e900f178241345f440e581ca466a142c0e5029d00061428e4500010a5e91e87f480030a14003803f2046445c71e8297072e1c4c71483fd06ce1724619800118b50e5e01f9023222e38f41cb87139852049462e4397807e445c71e83fd06ce0e5c1d68882872f00fc88b83970b93148c20c87f5247a410c6048bc7201e41e21cbc03f222e38f4611863d1ad6318420c883b03510a5e1428f91052d0a160038285072e0eac2e483b10e26023c5bf471386ce023c7838b7b1fe62e042f48b5d0a9a17fc41c923d16d6413473e8b708b930eac5bc8f0721fd0e5e14280070b921c4c047839694c317a43f3c44d194a0f942a691ab0bf90e5e5bf8593072e3ee45bd439796fe32942a6844d0b262a9c5558397170215a42bc841d1a9e2df47d98b8514c21f9c374cfd508aa1ba2530c84f21ea2dc21cbc59307fa17a480a883910821f8440987fb1c3e1884912804d042a0e5c5be4713811e0ff437c8b7b0a4610643fb8e7b16e11726142800716f21c4c87f8c5115b62b7456f8ae100d61324652854d0b92314c59d83fe8b93164c03083fd06ce17a42ff8839107a1f8440992611036387c7ea861f0c42171c2e4805300a2107c19086bb09e20ab408484b38f7612ca389cb7921fe1c4c142cd6d14c238a41424a619ada29847af808f16fe2dec2c98fb98a4646c27afca61225935b61c78d6d1cb2023c1c78d6d1cb2298487f4e7da01e2df273dc5ef00ce0d9c7e49035094e2df48268b6a9adb29846b6808f16f618e45c09101230935b60038b79189a0a5c618814f03e2314c6b6812d184129860038e7b14c238a473e91051c520e3c1de808f16de2dfc7d5803d0b2615648cb87df0fae14543ae87e10b8e3f54221869f251139f60038a611cf6023c022838f077a2dd45bf8593071e186c0008ecf1701000691f92a10002485441c4a61800e39ec31c8a61011e2e02530c38f14c23d7c0478b7524762dba530ce7d0886298273ece7d183a2dcc7d0c3ad029d39f61c78e7d1ebf023c72c4e7d811e39f4796c10b16d539f68268b7d244a1fdc77d81a9230939ee003838f0c362de414b8c31008a39f473d83bd18a2053c2c98c531d9f080c5018e399c7244742c581ba9cfb110c0908a6118411076035840f08392d76023844707760e2a530c04503fe07c41308a6096770f9c1b686ff1e0e11346528fb915830f4c272457d8afa0f9c7ca4a61817a00ac88a483783e215dc8dc478384c23c1c2268ca507ca02e42b68491241d1c4e00386f987763c1a2b8c03f222d107625a852d1e2a1072293c19b1ea5107625a83eb088610dc80b86f91e59001e003841d0a4e3f845f645678c722faa293c41d0ace20dc0038bdb17ba066429382051c762f841d6923a8a4f2f6c5d3803917be0934293854d0aae15745f5871317c1149e80a8783034d10762b38837000e15c4530841d0a4e39145604ac5a06a1fdc3d14ac19fc230e2293c3ad007a2b045dd8bb9232e149c31d8bbe958300f41d68ac102ee465a560cac118d60fbc03b4ac18412) (ReplayFast.packedGroup 6 0x448c60f4cb5879a41ca310c2170c4132ce6c185571ae932ae2ab8bf4991f30e4643cc370aae2fda263c65d0cae131a301c5eb0332180c79281fc95770abc8a84a27807a3c3250ec6490cae162250cc0c90a06057a4c4c9891af615646c749898aaa155c6bb4297855219b414b479b9c5e1e6a2fbc1d10a92067a285c1a31801131672782d3012e131455d443788ce101c0758533086e0ee48148da31ef6127c224859b0d5e198c02d84bf0a15168e29984c10b4510d61e5836d207610d21f7c3cd0bed08461f782112101261e0e281e68b9b0acc7f443459c2217346f74341856e4562139c34504e60d02279c74312f513be4c68a3909e6286a19ec33d1d6640c2276c4ed143226242798a2689db13b44c384eb131d13b627684ef143915a61b685691f992d7e091811b1a590d7629e835c86571cb4195487587d621d22bed0970af900060b3800096770d9c86146bb9ae61aea594c3671f912bbe297921a90270aec4094783812e4092020c20f0081154633c8782898712dc2a8405189860142571c0591ee12b7e0098f5095b712cc5944abd80ce3e2a55dc06d20052ae601d8f88951b019c7b9462588021892545c40122211b1e36383e294f720744284a6d882208941138f9686bb0d747d84a6986ce49822fbc5f7086929862a69102949b17a481e901493b718ac87d49d98c1a404a310d1251c2a164c2f483fd0c4125ee31683330e350cc619890de86571c943958a6883f70a0c1a4832b03f5220e662804f18f518be3178c390aae32ca317c5550ab232d21a8c3510329095e31781d504ad1176262845c906f20dc8cc48758de63f5a429ce570b8e453494e48498a8a0e9241dc1d10a9216aa41bc0971b363412410c0c3221643ca409c7530bae1ac23e6c251211207923c1c2a1014e09523aec04504c206fa389ccbf1902044c64745f18be2152a37cce3706620202374c6e91a3e32aa374c6e919ae046c6a146e9823e048c64346bb88163602066c423019a027a2bec4bb07da14e47a884e3233e477a1cbc04903e20e5a186c30d011615f455646ad87a238da2bec30d09662bbc2be84fb16bd187e55a810f1561172602c840b0749171e0758fd8861b2a9c1868ad1096616b42e485c715dd17262d6864f0cc2114c5778ab1220e083c1218ac3159a2b8c104824d085227622e3d10703822ac45668111156916b601f85ac861b0c342e385c88c2f0fa470d45c995de2a9c55883e71c35171e18684b3048609245778ab121ba2b8c2be812d15990c362e38aef0b9207041868b5e8b9304a457145c79c8a2a9a2d6c24304923b622bec24504860d4c1038304861b081c186454780762ac2123c06b048e09241b7912e8a370914121820506a60c1227dc245049204fc07e430d848a090c37f830c89e3185c2c444b389e212cc7f08aee89e32aec0478aa6896717ec2598ac30083197c3278247048608040209019073616040df44b3959217ec32f864f034212cc56885890aba13c45669097040a15c412189db0c9e0a04330828f01e22ac4229897b014e283a278cad10aba197c32785fb0342162455d82450486049457181c11c7a2ad455882c5049a2932259cabb1c76010c1028acd1ea20494571441f80d20db40218f0887370804020839a883b0eb46a843ff833200e47e1439b83e234fa1cbc2470486406a1aace6d15a10ac626091d8852f0b6c77c8852838312ec8f14135816e0ad405e40ed821235a2001c003072e0396003815680070e5c0728059026a000c0e089b116fe2dd41b283b301da2dec826852316d60a5c8f840ed954e01642058d730c36119c2968443075243c454680ed0d5a126a0e0c08f072d000e09a839701ca186c04781c11ae617a45ba8aa716fa2dfc1b28555076648943fb87f50fb24a1471590d506f22dac5b78003084e497481a8b7a84bf21d46114197986a0ecc6314135872e039409a83b71e0e023c0cb924116f609760868b6a832f03941cb8135011e016420583b7074a16842cd8f0706de01ac0238f091ae60fdc1aa8b7d16f612940868b6b012e00c47d691e110a208545b8819f03ea09740cb881c826b016481480e5072e023c5ba8b7d06ca04d45bd83b908160fdc2f492a908aa21bc0998b7100ce146a09acb7d0a3e0fdc2f48b7506ca2df45538059081635cc2fd8f710772110c2cd85a1255211542358465026a2dac682922924ba03b43578b6f01720e6c2ae825b04be0ac45c2841f16e50e5e0038c3f01ca01645bc839707fe186c259841d0383011c02c840b06de01ac22383b5071607041d2441d808e0164205836f00d60edc37c83a5189a166c2d0810d179a025c20e80308967313c1ff840b0bd217ec618814f07564aa422a84f1189a12cc221861b21b218fa278c3650802018493e851a896701642058c31029e0eac1d285a10b364aa41b28c4f08020ffc2f48455189e2b746b9846508861bb4270851508f604d405c8bcd04b648a21cbc397136230c21cbc05920520e5a22ec097059e040a20fc5890cc60ce436d86c514d9107641b819e872f479c0a741c1a23e3e6c49c80310522496444340e5800e21240ab80e500b226c40e04383813a3c720e0c84901ca016420583b5074a16341fb808f16fa147c0e08b7b094a3eb44288215252620820e0c40b076a4aa42358059074a17ec30d83e5087e070468185450b96)) (q (ReplayFast.packedGroup 6 0x3cec06582310b62090c078849106960d7c83e847f1f2203f4215819b1ca606ec02483bd0c5e169438d462f8a1a266c4c041cd8156369c0e6836f0b550fc611880cb046a27ac15a80cb073a009c11a8a2b0d1609b40558f910b6245744708a13139e238c80083f1092218bc51184d30c1e1c5402b89a70306056e508815a934f45a44c680f500f6338a38ac68b04da183c2f68e77168a2c0c519835f1d4d183e193834b22d23d0a1f8c8e3046e268447082b50d1609b42d880cb140a16f4518869b0a8a13147cd85ed0c660c9c1a5858122d23c1c7a143818c1e0e041f8462f89c23d843a68ea70c1a1b0432b909e8a4f03ac1364027846e08d4293915d0a9a0e7401390ef0092435c06589d707963ef40818f42804f08d4293839d004e01146bb40278c5e12441ce854d0376066c3178527004e032c38a916b05720a5419483250a9a3cec03f8fbd1b4e06ec8ae82431f2203f44d58f4324da269a4d5c3ab0b62162c23f86330a1a26b427689aa935b14346a884ed184a04846c549ab9996155466d49a78b623d0c7b08cb51a9e137c1f586310c7d267e64e808d18ed1c56293839d22ba090c1ad874d1f2219362708b028c5f08d438a8a050b822652293c54d22ba0ad40c4834b03060d7c11a8527046203ac1368ebd0856191c32686490c961c5424b85ed0c5e26b24cec887131231f408c8c84931304447654887824e341a293c39d0696153415a88870c92149c73b488788fe221c1188183073a032c1e581011f220d7c1a5854d1e76060c0c480cb056a03ac1368ebd0856191c2f6819b1ca606ec0248988910f0e747c8835f03060d2c0c4854d0196457415a89d7046a08c479d8fbd01fa03ac1368ebd0856191c32686490c9617b47298715110e11fc4c4c5b1077a169438d850d131217044ce8c2d184230944dc851d0e4a26ea4cec50d133713b46b749899466260628684ed1849221e31784968e2b170c2df89a08c5f070c31785a50e361c542e089ab13661cc426a8c608e2b29c453e8a911526134c3938c608c5f16c42d3846d0c36189c2748a050b8226ac4d98981134e26d4398807b0e290f7e31789ac804f15341ce8015004e08d40dd439da2ba45341ce83cf04d20f7c27280eb22bd0e7615a8e670c8e032c4cd839d0bd918be31785b50b8616fc4e2462f8c5e16e42de89be8c5f26f42e28a9c873b0ad42d881f704d202ac19380fd06960c9415a8e670c9602bc8a69139239216c48ae899f0b5616a4443836f015e08d431980710bee07341ce838b0c5e28ac4ce85c5140118be2d8862f131202244f6499f869608d40388a29133e32ac61486091a923d046b6499b856a399c3258269015602bc8a691392392032c8ae82911336072c262823500e228a411a8a21133f28cc2d985c1133d28ce51b82e513d5288607585b105721d5431d84e11852155c6598d9f024632c2508cf3101f913160e884c4933708dc0178023133608c40ec499b86de0a442d885a70c6e03ac15c40cb856a0c8c0658d811ccd20a626b84d5128d1c265ce808b16fd13160eb81cc81c3484c61b40cb86463a6415a82430e12363c15c84c510523fd416986510c92195c73b81eb04622cb4011805703ae032c31b80e10c7a3e4475148258dbe1ee2294cdff19ae37e420e8de881c3457429884e109d20ad413680a10e4616c43a982350c763e447a9858106ea03844cf89a5133626444cb84d302ee18746cc40e19b0a28cc5108a110a5203843e488249b0b13842dd8a231472273c50984d302ee18746c28ca6968f2d1c6d185bd0b7628126d1ca030b8a28c25a3c9a1133e16e44ca4b2d84623a6415a832305a639dc6c784c51c9e03ec324826d015e3da4121865103d60ae438481d9165708d431e8637223a3d4a592c1e11d521a82262c2b506460b4c7278649098a09b2581cb2515f22c0c0928afe964b2c945a3812116552c96091812d16492c2e5968b0501122c2a6c7c0eb1b1d13166fd83d307b20f2c2624d9b80ae086c03f4d8f856a0c8c1368d818c920b4a6bdc05700fd35de15a80f081970c8c384818302c6032c02b8031008a03c2384c19b0e1107360579180839707340e54d6d81d6327a6b5cfa50fb61fe43d14d698a3a1e2269fc4432339347e83e92868f73347c60e43798f721e243db88410fae17f426883789a3f308468f8d3f029e2dca69fc3b10766371268fcdc91b9a3e8466041af835e17320e5c1cb006133562f591188f430d9480743ef87de17d67f08c2887df30242f585fb00d6308466a8d69183e0d9c6b58d1f183a128c1b683e90086406405f8389070e2fd434487a11a7e08546b68007185610441f783e30bea160a6b6cf4523a2097a1f7c36d00d62b3c566841107de0f8a3d0c7991c6a1f6c41c87a09ad3308466a8c090bd601642058fad042a35b460e83651a3e35a41d5885d184a097c2569033178d35a660490531ad135b602c88c518563eb410a8cd5181217ac80c8d3f17ea38d40fc88390b1a17fc2e48557076e309a6b5cc090bd630841d68f91246a2fd268fcd1f0f6e1f5c41c87e90fee2b346108d6b183e1e845fa908b20320fb460e8c23075a1e243d18523184a1f745ef47a1983e3f846148c21231630741f480bf0f4215342ff4d6b9a3e1ee43ce8c091f5a08547bf8d699f222fd269fd0191efe2fd268fc067181133561fb83f31856) (ReplayFast.packedGroup 6 0x9c17f82fd02b606240c183490a1e17b434e84ed15d1056e15a80f1016202bc2c5802705fa08441e7888705fe47541ea83470c7208dc2f6815b0d3a1a6c32383df09220ef478a8d7302c613b45854647965e2c221e7c027056a0d4c1e7826101e10f3e15a802706a60f3c23fc0af01e10f3e01382fd219a090c15a82ff07aa1824883863902b60d4c11b83cf0b9a162c07884c51d460f7c1de847f00ba0ea2304c2991ba50f861f081170226322a1f0ccd9021e351a1e7c3cf07c218622e6c3c907b618622c5c3e70719143e1ea822123a6143a164c31b05911526172916288570f44895439f87ce3cba1cec1c503c90b061568cee85730f1c5604269979e2dec08a8c2284430f1c1e5850e83af15242c583b90b5d03f60c1832702bd017e0c1805e81970174204925a804f075c01380cb056a090c11a822105720b041ce826904da1c5438986e90c8e1a2c1a581eb01f90e7615c80cb015645a4682810303060f2c1cf42c1846a194a15cc2350ca60884013839d031203ac2158526844308d40eb80cb0b9a176431e916b0ca603f4304871301d608d432980cb0b9a075c2ec863d22d603f43048713194a18e411883ab22ba0ae419482c109c23d843438703010a12e4287847f135a08842768c97021632a23d7c121022a352a389c491085503f68b480fd1f7a09a2329cf9100e202bc13446098c7a075c31a8639075618243298c2d197e30a461091011985194e5bd860f82322daa304cd5d1a3a18240968115179d18261d58c2d18464404610419b833606ea303c3c907b2137a2e6c23503ae032c8ae82b5048607c42e682691cce1244057864709c201c430781ec8a4f26742938d0702523562293c99d0e250e7e15a80f101960ad412180ab1c36183c58180bf0bd90b0624881d6852307147194267838a0784156866b21d5075e13382b503ae09b40658e671f22009c14882c1073e45ac8b4839c873f08c431b863b073e04845f542c1846218f431c863522d645a47c8839f0a4e05860b082c08a4f3e441cf8fad1926023c73c83d7800e2f8a1cfc35b1f5a0e7c1eb8e7900062e021ebc35b18a6000c669439f995a001c651435b96ce2de40468b6c85230ad40eb852684cf075c15a8e671f2208c4013829104ce0d2c0c18c270c7215dc6108c2920ae0d6c57f8c791af617b21adc00b1839099e14882b503ae399c7c8802704ce15dc6134267846208847d6835b22d618f431d826686b708844378085082230ac0038c1e85230ad40eb82350462399c7c88237004e090c7a98f3b03360a441ad85ed22d60d2c03f822085231a5c34d85e51691099e3dc8c2883af191c3458267052202bc11a80710156032c15a82430c1e17b40eb80bfa2d2040c0c180bf00bd075e323868b04ce0a44057823500e2075a148c237046208d401380cb22ba0ad412182690e2a14447c88f3b1f7a03f403f80f1069641f4729899d073e0a446e0871285230e7c14885a11a5e33040948dce85230a44610439f9b8e32f40948d2885230eb460f4267856a0e7c345915d1a061a04343864b046e08c411a80270196099c6828e3d0c1213840c4875505720a441ce86350bca0f5c2d78fad0c0e2dcc5e3810917bd181e0b08b6f133e181c314cca102163242303cb8517062e045b386db1f1d0fc61e68d6687af324c610439f885606240784221984208845b9439d873a3cfc64c439d873a356c0908d52873b04540848d82870335946e4811519990d361a68dcb18510d3636e86db1bd507361f183731075009e2d8802702b71d4c74b40bf87a6374a02fc32702b5009e8ae80270d16017c0e680bf070245ac1ce8f91056a09b4065834c8703138475386570972428426f434da2d2075e0758f42817f07341ce8027035a1a2c11b85b1056a18ec05f854516560ed42c040bf873a009c3458f91039a017c8ae874d09c20e0431d835f069a0ad411882370b62032c12180bf0b020ef4329805b1ca617b205fc2b50d1609b48ae84e11f2202ac12183b5017e32345818ffb0205073611a8237168e017c15a80270d1609b41ce81b5035a16c48ae854503ae0f5c14885a90b5607343198629073e0e8a1ebc39d22ba16c402f80270d360ad4345826d015606d40d682370bda1514075849705722cac31d8f69073f1ebc2c041d783ae16ac1cf849680bf0e74013868b056a09b405581b5019608c41f882370b62457412181890eaa0ae48b5829505220ca41eb849108f6238430385450ad6216c31f84090822017a303c6070b0123861c38f07078e0f2c76446078c0e183431985a910760f4c42dc0850742017a41dc4250da2198a1ebc75503120ae41948291052a0ad4345826d01560e740da85b10196090c248847b07ae369c80083d907b63cac368864d86da18be306858087af16c41eb885b07463a42013c0cb073a08c411a83f1046e009c8ae82431e7618bc05781bb1f22066c4438a2f0c9a12442d883df1076162c204847b0745193611a8a1f13ce1cac11a864d22d601fc8b489cd131603d403d8ce48c9b0d7c1ad874d0c99221e34c83290bd918be11a839d046e3ef406583f1004e0ad41368ebd0c921c5431783df01e206241a5835f1f2203f421588e1110e2604313871a910f30b44438989191526063958731154523864db85c514f11c560c18d768c5f0ad413686490c8e08d41ce82371f7a))) (q (q (ReplayFast.packedGroup 6 0x21943a387cb146110b632a8403876a1722186c5b70a1503c60788adc84832b440a78aa681e30f7c32f864f09660c3420180f10b5a010407e842d0c7a436c5688547048110b625980410b5a146c568830d085a1574561442d861a17ec327865b0e06090c5618acd15ea2ac436d824d14a90c76024831d0466482a201ce4501e10fc6027916c87bf02ac57843cd8bd201841228b5914d245e42538b6505622c8a1adc54d051a0a2c140828f1d9a155c2aa8ac315a20c7602492308573498c59a8b4c82b716e44b440ab8c6e02aa057c30d15b902ae56e86350cbe196c146828b05020a3c25980af01e2418420888c51176088c1358059027e16ac31885e715ea2a9c7668ae715ae47e455a80610a3a0d9c1d880aa81e32ab40458aa6815f18d418685fb09660a0432786b10cbe196c146828b051e010428d81f70b061c0c0578acd155a2bd47668ac915860fe436d8557145a270454f82350b8a100c82e40af8cb612cc32f828d0516418420888c5044609ac00980590b5618c41e68072815712b43c440898a0e0cd4068826b0cb211b202fc31f01863a32013c02705fe0bf404482b502b603c41a380af00e202ac058831d05e2090c05f805f0bda0ae45724349a31a1a9a18ec08906910a661b8836d0792138c229413b9b7a36dc65d8db51f42370a09cc6d11e55022611b808881fb3e4c2c44089890e0f7c01382fd05fe02244d18a37142a19ac2488a070462171475581c513a102261ef802705fa11fc1ad89a1011211ec50d408987be009c17e82b50eaa0bc44f586b9027228e4348823f09ae062404482d9027608c44e781c5063a3f9c07980fd01e214b42b88d5505310c7620d86710d161f043e2878d0f921fb443e90e7085a150437180a106ea17ec7388581034216c40f1413b88aa28e418e84ef131a03d416480c70f861dfc0b5813a82730b6423d84ed1436263411880c701ea0c6c1648139139d0d6e23f8671004e0bf4178835b13260fc44f788870386429424889e287e3009c24382ff05b21c9435a850e86b711fc33884d70eaa009c17e82f105b20ad435c852b0a92269439283f1212621cc3de887f06b5152616c847b09da26644bf8231018e03d418d82c9132204e63e1816b00f61dfc09c452b8d7208fc347867109ae009c17e82d9055a14ac18d82c90f821f14432887d0a921c942b0858b110e11ec0e187b3018e12444fe458b804e0bf42488a088ac30ab42e286a68a571ae433884d7090e009c17e82ff05b20ad42c5859d0a5615822cec2ad0f821f143c6887d0a921c9411889d3092228242e289868b171d5401382fd056a221c27681c3214a12444c1456183120b644c7823113a60c6444080f301fa03c429685711d3d14ae35c87250a1f143c849447f8eaa062424383df004e0bf417882ff05b2265c50989e5055a1ae42b08a170e4a14ac23f8fe7021a045c0898caf0ae2348223fc47f0f811586243802705e20bf44f2823f07be284c347875505b20ad4443847b09da070c505898506360b24063875a8a57121c01382f105fa27941ef8a130cce0bfc2a4850f90f211fe432847e87e3264c1f8897e89db0ca40c4850304d603f422e80f088ff0ab424886a50d5219ac33385c514e50d6e7f3913f01e613a407e40ed9b2203b466840bf82c20d6a029c0bf1942014c64142c18eee0b0464a8c85020e329a1efc0890d16204a108cc911992044c6414089811202c410840e181c2484c8654089842202bc01382fd00e2022414c42c185823a9463f42c1823e043463e415b86a6009a05fc0bf1a66046c6c440bf824604a468b4089817e062415a80f102b602fc0c4802701560bc41a382c114223b9c04483cf822e2e22160c027068e02ac17882b50486017c2f68123157d056e05f818902b6009c17882b504860b0405583df15ca0d1c02f85ec858302fc0c48d76817f009c17e82ff05720f3c05f82f1058228045168a0f13ce28ac50f87310ce205dc20b85490a56209c43d42c1804e0bf417f82b9079e02fc17882d9056a090c23f89ff13c627ec5038a050d7219d439886e110f221cc43287bd0d420b0416485b3132a260c50183271c3911fe01382fd05fe0ae41e780bf02b60bc415a84ed0a1e0ddc1a9847f1b12023c6ee450f8572283450a89e514261cc433790a910ca21e42a444ed8b7e170c11b89a088ff11fc1c544c590d2218c41588010ac2190c21643f18d720b248638548879f1a5c013821101d60d1c055802705e20ad412185ed00be0582108c027056a084214cc02706a60ad407880ab068e0bc4121835b00be2aac2f640bf804e0bfc24883cf05fa0ae202fc299017e017c6cd43cf804e0d4c1e7802705fa01c41a3835302b60bc415a824301e202ac57285ed017e017c6cd8b7b07bf2f9c0448b9880bf017c0af840f0c110f3e15a847e85730f3c15c8a24879f135c26a8a0c8573134c50a41cd9b1a046c69a415b84860ad4013834903120bfc243849101e202ac1308ca5092611ec29b8f030a5a0bc411b826507e2056c1a381cd0bca3dac54285ed098a16741ec883a839b009c17f82fd0692062424382b9056a124407882f11a0a46d4249852d01fa090c055847b0a6e3c0c11b834704ca0fc41e782991b363a8c1ef84c5150a0f241ec81cc879f17b434d83df0c8d0d2601382ff056a1384058821186a603c20adc3cf110e) (ReplayFast.packedGroup 6 0xe1c1d58357073f0264771435780d60d5c2078411081647fc5e88bd717961e8c3fb8b2917890d5e55b8579156a3f4c8108fc50d9e0d4c185414b80d62adc55a814b07aa47541ab8bc91f8a17cc1cf4357829600dc55a92090c7618cc903863917862f645eb825b17a6148435d83b3232e2f2a0a5cab500c21bd45ec852106ae0d4c3198bd707ee2f142f7839f17920d94075818b0172052c12d91ff0d761e241d68bca86af2f1437a86d30c662f5c2f78bd907ee0d4c213852100c203ac0ca818b19d2052c8ff8bd120ee1c34473419d81062f3c0968bc7033a12dc5d28bd500162f241a98ab7156a022c5c480eb088e411c0c58f0f01720f1c0a2801f04b63d6a0cec4b7174a020c5e7812d178e2f545e98541033a0d5c5e18bd5156e2ad41a9800b03fe48245e480199746006436284510e010d5e03085570c0a20e471a808b17122f142f5922b042a47447d68bd122f22f2a0cecbd300c206745e185570c0a20e40458b89178a38d491582150c6e47447d68bd723fe29a45e5419d83fe0984889835717461b1455b8ab500162f2400c843d0de23c740ce875c8a83020c5e7812d178e12dc5d286d917b21b4c5e985410aae48245e145418a8220e441e8e350f0a0d5c9048bc3006a2f142f5819903fa069c161824b061115062ff85eb1789020e55b8ab5096e2e940458083171112de050811b021e2f047618e51179a12dc2ce86d30dfe2f145ea800b17922adc55a80611cc220e40458b890c6a15045eb8bcb06ce49842518f648b3b18e45ea800b0b062f222c5c08b1711160e21f928c896f043c0508e511d86046c5e084b70dfe47045e88353040e0c3c185863b0c663a5c1688bd917ae1c3428544b797a62f3425b8bd48adf14ec8a044b7956e2ad429c800b17920f947b2843f096a12dc25c928d21722f444ef86d317b20fd45e185570c0a21043fd808b19d62e241d88fbb1795152e4238f5486a33e5c83e83508a931d8c90784330dd90e8634e869b0741151e84691d48a830f941b6863500d6102c1db82870b9243841f1859b209e0772225c00b18510f767ac9102850f0f9425b84b91eb20e1422583d307ba353c2cd82870a9514ae1f586ff0ade1d8c271859b07a617c4143c02107490a0e143828302c5094e05482528a37032419a8e1c8a23182c30a83e28a1f143c4fb872513e9143e3968729146d142e51d89f90e6628e2283c04707ca113441b44fb8792006c03a44ef897e08342e644ed841a1d7225fc6eb0df63caa22cc4a50db23f8a21cc68704d910b63608f20883f19a487143e9a0be04fc00f807e87bf12942009076879b0ecc817439b894a074a1bcc36506f10e5e28b84a50f110d6e1168e3686ab0fbc7a443479e4a4052166cf330d0610e204ac6b9059100661308047003202f43ae91150132025478e81eb068e0b34182433d8aee0eec288431d87ba3f94804415f8df2057a183c05d0b4a0e92174c5eb138d026e04d8f4683a7018c0e942b985761ac214bc66b08362112147c2b70d023d4c89c428d8aa23a5413b428b897e1422124c6812275091e34082b704dd091633486a681a7034c86840dd818a0372120c677034643940f2423b80ce17bc1fe87f2842717a420287f2840306642ae85eb1c56289c3c387df05c63352078c3ad1ad502be2c69280815714c48994043830e0202020c0af07be03c4055804115ba010c2598243049213ec100804701d64112021c4b3083e146c4268617008601341b383ef15862ac45648ab500721d62021c0430a3621347a2824716862c8408c8b548403187c5534041815603c41ef804104022b440038213075a2b72109c00b24762bec28d884d0b5a2ccc58d8111161908065a88b4b166e0d5491d404181e2010431e824504863eb4118822d060a17ec32d864f048a090c38182e9159902ae020839b072e0f7c078842d15a2002c553404195ba09041b685fb015618fc39180f1008208b47d68233046a195403583df096647445758ad704260804024831d1e12153402690151dea45b2109c28b15ae164c330828f08da12cc0b3823b048a090c1098a63135e29dc5238a4f14b607fc34a8e4d05b61164612428b87622b5a109c5fb0c9e197c2c1835b15ae164c54142018bf603c40208235045a3eb4055863f048212cc32d828b23a21c84100823307be0eac29e821313aa0a343ab869f06b6405441c883d10362b5c7a58b07079a2d8a146c2d9096614f42fd864f0cbe160c32d828b015603c4020822d23a21c843918233046a19541ef8747032a122c1ad824504860a5c15c89a91486292c51f8a3d053e0c4414642b9848a090c44282b8852f09141218a9d14a6297c5358a9701520a5a15cc61d13862a8452b8a6f053e0a362dd833c8403197c32d864f040a08041f480431e8a160c1c4838d0e0e122429e8756848317ec05580f1008208b47d6865507be197c32d864f0516160456e8355077a12cc12091d104021c8415c8a891506187452240418bf60f7c055865b0c9e0a341408245048618fc1838add21b6090425980410a363e0c1af81f705721c1c11c82e9042a2ccc59e8fbf1681090686d8240885b000c56d4307851a0a2c140828f1d9a02ac0788add085a0c1a23fc54d20290c1e2fd80ab0c7e12cc1af81670e4619541ef824504862b5c2c989e913ba27cc18882db053a0d0c56687cf060e)) (q (ReplayFast.packedGroup 6 0x1ca44b2432f865e3ada370c6e112ea1cdc4b14245855e091237dc39112451bc64bb872912e91bae09d86e10e661ca467489768dd304ec496892b0e4a1cc44978ce912491b8e39889248dc31ccc39a89608d632264399888e8d5b0db461b46a980461ab2352c0e1123d1a8631385a6839f0dcc1b78929039e22e233bc37306de259c0e788c28cc30ef449f46598d321afc7954643925616cc493415b8c86056c49b46438b6a19622dec5bd077a24da13dc27b11d517ce31c86430c1a17cc32186110c7218cc32a86608c3f187c46546618c220dbc1b985a70036408c323860586da181232ac37306da00bc00d90ab0cfa161a321c36f0c720dcc31985a70276195432189670cc208d411986131252231c30589710b861cd449d848f12bd198631c836f06e618cc2d386550c86237a32fc3bd127519561b6801b20461816666836d1bc20dbc302835b0ca70ef407088d68c0b0db430246438c6618e41ed83c90caa194c30c823306b6197c32185bd1185194e31c86130ca5197e1b6836f0b6a16dc32dc3bd117919662d9893c8cab006c811465391ba0db41b785b50b6616dc1de893d1da622f2327c02f00363a5c15f81b685030a0432786b08c870db41b786430ca6164c6ea808b19e9194e1b68de5011633fa305c60b12e1190e1b6836f198a32e4667864318f5191e47188df0b7622ca321c8830bde085c2c9839c8c3f22e439988c88c1725bc39989288c0b022c67d45f382760db41b782bf046e0ef4070855b923e24f4399893e89570db45fb4345920e1cbc487413b86da30f42558c730c720d145c285f306de156c25586050276182c7088dc10c66001c709460b86de156c2558605068a04ec1b9860b0c66169c49d85930c023832305c6011c1517ce1b7836d077912ae2f9860b06de12ac0a7461587920dcc1b886ed233118161b78c4a86b7008c1e8835a8c03272c5c243458036408c1e4836d00360dbc03a908b040a30b461e8c07095631cc1008c1a85bf235416f88e482770db461e83c906da006c1b78601027618547a891172116408c3828c2d0c0a0ef41b68585127e24dc36f83450ab236c230acb850276180430a8c6f06de0dcc2d3836d077a24ec625859318e9185662b8023118a1f52302ce0f1b5a08046df413b8792181409d85b10c0237045c2413b8b6218040b383c906e60db4017801b00460f441b7906b0df238dc462871f042a086c2d78639045a08bc1188075027618540dd85d9128622f449d891f038e0c5c745461598e6002c8298cb68c172e14304c3c90c0b006c039460186da0dbc2558c3c8be70db461e45f18d0616022e7c91105ca24b21c2c3e5087e0ed41c245cd8286428a2b9c57316fd16b61fa8cea84fb3b0c7768d32848309f41208121024a047464245ab96f616960458b988b3b004c00b8465084a0f4c1d145978e920ae224bc697092d0ff62c382030b010e7e1b287f2873b0ff470b433f8d7e19ec39d87028567094c0b6875e84fb34541208c7f0256329a13dc8f90e6623da12ac73d0bb909061208b5f073e32fa120cd15193d035e15086770346170c12a82410f5a09f43b080d684f319ac353427381860c5474641f78542028c33982ed10a90796403877901b1077e06c8e7303bd072e3a98ed482f330041018e088167031413b40ad9526299c1398a51015a21a43c780b3141205e40e582eb1529072e15a82d9206e2a2415481af1fd226d40d082dd0b820e720bcca0904e6294405982b5152602b443687d310d21e3c5338a810e6e0aa40e581af060626d481b8fe902f22a240d0833f0b8209e40f241cb94122a4c1398a51015a218c41a8a6715021cdc54a87570cce30b417b8a5d09aa458a059ca8114ce25f40bf8a9304e62944056886d0fa621ac3b0873705520d0c13d80de815b299c54087370552250c4a08cef14ea1a9435486690b622a242cb89b5227a0acc0d880ad0166072c0fb459785521a943348a890cce2a5435485b10b762a3c2a289d903662822139ca931502299c39b87cb1526299c54082e70e6e21b43e9817904e5162e1fb921c8ac7031414642518cee09420d7c303035d157e1898342873b0e7452e8faf1491150633e88128a230a942a181c7034619dc12887a50f5620b4415878f10be165c2af839d0bd20ff47a792110c01143e0e385bd03c9142e21f84e0825f452c097877d0f8512fe1c88c4089731a5413f880f08c104c609784b70261127e05480a51119114676f84b708a2328224cc67703461f32228c1071921017e34981c900bd10f6061910a8843425475780da81c7038c01343e78d36075414d439f823e04946404387807a17ac81743578a1e142a106c4991dee127a0cec69d24d1020e0418bcc82970834876409989721b0427240838106023c5e0408381062f3c0968bc7033a081c25b8ba501062f3c0968bc7033a162c04c8357029618e45e480370a9a2f4c1d9837d070e0e7c1329206873f48242c343878fbe1e742b58bc306a618cc1858bd722e22f1204cc357179200dc0a5854d156e2ad437d86eb0dea2f6404c86630ac62f4c1d9837d0fb61fe48db863317ad026655b8ab5097e1bec035865d01320e1c5e5840b00b2144421083a30752173c2c380eb22690e1e37a8bd90a422f242a683f3075a46ea1abc14b156e2ad402383570dd6408421e839e86af052c1f38047088e) (ReplayFast.packedGroup 6 0x185437181b30d8a0be467680bd1036253448580a905ce1f241798d288dc704ec02182d50c2a17cc00d802d125624bc392892d0d8a0be467688ff017a0b8438282fb11a918563ae881885ab010c09d837306e239a416882d50c2a1b8449586e3125918562f983d907920db400d802d05f21a1405e84df0e0a0bec03a82111f9e014a16ac271065d06be021813b035e0b54495892d0e4a1cc4497892504e20cbc02182d5027606bc496892b0e622494392892f04e217cc1b68c390db21b5436d84c5114a18d437444c592220f641e4836d01ea0b246b187c309ca1df4098816908a3121c44742d58792006c039813b035e1b840d982710be204ec0d786e1036609c4021862904ca0b54185863519d208b4370862900460f44043845101d602fa228c18b017d0b5609d81af0dc206cc13882d50c6a33a216ac36d05aa1ccc48c81e911590b561b6891b03d222ba132c37306e20b541328e6884e30f6401681030c2a03fa0d9c6f10e661cb44bc41af8b6217cc09d83d906da00b43e6862b04861a1c17c81030cb212ac0d7875d0c1211420d7c2430d0e196402185f302760f2400d892f0e5624943d78075035e0c0c45c870504e20ab426484db034206cc490892704f219ac26247af808604ec12186870cb224bc3958925005a0f642f982f9020618a61b68450895717cc17c8043027612ac3828303106e1cb446a44ab84861a1c32c802d07b2040c00d87d3125e2444395892509b602dc255830311a912ae49283c91c360db441d84ab0f5e18a2255c36d030a12ac452483b86da355c65e80f5021222940c28d7e8fa7090c3438659005a0f6408183c906da006c396875d123a136c16e80b7056a20dc6ab81e91cce1f4c458483784861a1c32c830311d118ae00d802d0c5620ae05e84430cd91cee34c86bf00823caa336c01b005a02f434280430be604ec38085410d7e1d7439d89248c57010c2f9836d06e2206c47f82a30cda0b8438282d9212a218c3d382530c562482170c13b008601041e4836d00360b84497872b124a136c49080a905e634a429c8d17024201cc64142e18d7e1a641ec83c906e60db41b8802d0dda3cac342892109be02a439f8d2901fe0b8416a8910903704ec1b9836d06e21cb440d868508a6136c3ae86990d7e010476d481b903620aa41ac3d9005a209c0818fcf05a120ae1e4836d00361ee42f9836d0e0a0f641e4801b005a040c16582fb00ea014c7e7906f11d1209e1b683c900361ee240dc13b07b20f241b684df1036209c694833905ce0b7468b890f11fa14bc168482787b20db401688130e7e03fc16a882703d223f4054891483d30b740f44827914602a4454481b86e60dc417988130d321d5a409c9510152243a179c37306da0dc458982f28f9b010c09d837306da006c1b8802d12561ecc3e684db129a201c48580bd05ce02a45898b111035201e09d804312561ecc26d894d0be60f641b9836d06e200b412182f90206246416e8807102622640528b1310371bb469448138d0e090c1e4837306da0dc415a900d04de1bb48948b1f1626043c5804807803600b440380b685f31a1c36282f90e05201e15a86870f660f641e4836d005a040c48c82dd0f96399c6ab80f5115a1f4e0c28d7f2116042465e47cd8276010c49587b30be60db41b887050f9a1a1422987cb0a811f362f987050f921b143e287cb8606238a3e2c01b005a02f43e247c98be61c1400d802d0e021a1c05e87c505f6238a3e2c36d07b20f2400d802d02061ee603982108f670f641e4836d003600b43ae89610d321afc0208f2b0d0a1a1c26f80bd129a242c269877f815234ca3bbc37306da4682323c37306da191a3aec75d12ca1cb44b0475d8e6e1cbc4bb475b91821cdc464475991821cbc466475780821bb23aac72f12391d262ed85848e771cac497472186da0dbc6ed86d91bad1c561c8847912a91aa667488ae8d43008c1e880811c6e18b467446478cfa175c2c0416f82de3ac2255c0f5010632421c0c0c3064b029c210429987b219fc14c42f396221bb2131c485016d095617f8e308087010c0e6c02307a208c471b8609017d010e11a81cd008617842eb802f003642ac1a9828f116623442554043846a04ec13186a900860c9447188db0e56095431688e884c708d40e6813b06da08c431a834b11c6233c12a88db030e228403d8b9284ab1cac39888e904aa23920e6c38106a617cc17983810c1208d411b8263039a238c45985c111b9185628182d0839b0db40e68ccc8be30db42a08451842214e42284541803600b405a848701790bce15d8e7f070215041b682b90cfe0f241ec84e50c1200b4179810300363a5c05e82108a833a5c15c867d005e006c0df88dd0be60db464743818be604ec1b6802f003630e411b823511660e0474b82bb0a8239fc85588d111ca1b6c6ce438186da0f2400d823500ea08c401183d11c6e3bac11b88e30c8e0e04474844f86e60dbc35043818be608dc11a83c9003601d41b688b302760f641b9802d0e4a239484383810b8217c446e427d919624fc4b58e891219098e1b9836d005e006c2c2858104c606da108c27d042107361b68d8d169a2d3c0e68109024635946f4845d0c2a113c795404380460f44021462b8d0a114a13ac37306de18ac70c41e981ea355a0f1c1e904ea078a389c70712f21cbc4b147078e6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad469b8d2d1a860c241d782d5091e0b7634b804302760dcc1b887131cd219f44ae85550ab235142778d2485ab0bac09d8735126a24044988493053a453c23c88910f5a24cc0b8876101650ad6021836f1052135c08b8951091e09c44988d0b075e343a14cc1af00a60dbc14c882909ae045c4a885d10bbe09c423c894b1262342c1c889448533115c5da426f88ae1a5c09d83db07920f4412186811d2e091c1248f2b1e2609bc5da86970db2045c68885d709dd09be1e482d504921a5c1218e970b62091c09d8c850db232242b984ee835f0f6c1e483d1035e090c137869708ae014c340824905aa3cac78984b7053220a45bd429987920b541ed83d104921a5c12186811e563c4c25b836d06de124c2478299014a3964498429986da0dbc72c889084df04ec399833700861b840d98271096e07a4108894d014a1ac4137868b12d20ddc248855a84df0ad40d9833706e60dc4734900d04de07fc185421186da0dc4346845283d304ec370833707b20f241b6801b06de139429c8487090622642ad817100e63b1a0d7c13b0e6a06bc02980750926241c0548946835f1ccc19b86e11216028c05486b1090e253203ac49f1206028c4494053890a0a62021c13b06da17cc02181af00a601d40f4821108ae098c61c82dd12f21b64699848510250b762f981af0276084416e864700ea1ca418b890d12d60a7417382e1113605c4051875f22c10b860d7813b00a60844021849304c50b760d7821103d2115c03a80430be604ec1b6892d11fe30e436c8d33014602a4447848d1241098e389892f125a1c9c4924211842206bc34b837306e21d5c0d7867b03d217cc1ec83c906da006c01687030d8a040c0398263096e32f40888c9084c734a46848115190508460d7867b03d217cc1ed83c906da006c1e887050e023c4c3dc41e980ea06bc00d802d069901d60d780430be604ec1ec83c906da006c01681e905f2040c16e8705060601d4108883704c6235439788da84c7006c016849304c50b760f481af0d02090c34b83d907920dcc00d8371005a1bb41248341016e124c26f41e9835e014c09d83d907920b74170870705e607a2170c13b00a60b740d78e970ba2177c1b6836f12f224fc4b8872f12c611e4731895883d317cc1b6813b00a60b7461c83db07b206bc34b82430d023cac36882eb0e0e372c16781e885bb06bc34b82430d023cac02980430be604ec1ed83d907920db41e8892f125a1c9c49281e9090a30e478984e50db6372a029c1af008617cc09d83d907920dcc1b68371005a0dbc16e8053125a0b843408e971cd2040c48881e9124a138c26a87211ac603d42ef85d1114a247c49480890df50b860d7801b005a0b841a6d15301790b8602182dd00a623fc49681af0be604ec1b9836d06e2115c1a683091cd219fc49084d70efd0b760d7867b0e75014e0d785f307b20f241b6801b005a0b74170848d09ca02f4029801b05ba00b40d782e1091a02f41e483d909ca0db4486894f015234cc269896304e2209a170c2e1035e0b7400d802d016a115c2f9836d00a7014c61c445787b20f2427182f3890a1392029c2eb05ba010c1b68dcb106a0c3c102805285c30b7400d802d016a010c1e4836d113624340b880a305ce34a468b830905a23f3c77f882685bb06bc2f9813b07b20f241b9836d00360dc4016836f0d023a5c734810303d2138c2e885df05c2182410880b708e60b744ac893f1cc625c2170c3d90792138c0d785f302760db41b7848d09020b744ac894f127e258c4b8839109a6375a16ec7350e42254c49a839112bd0b561239129049107a60d783c9003600b42498485016e091c12491290c5106be02185f302760f641b6802d035e0b5408181e908ae0b8448c823f06220b7417986e112ea30e422786090db2182c349862901421a840ba812f01ea22b419a8ce90a06437c0b2862d0d62030413d82a70392392a179c45705aa0b8448c82dd03d200b41ec810302760db43d982f30e7e22b407a8b1d0cb21b8c34386f085c3115c0f484ab05c2206c12184c58d0e1962255c45702761ccc0f4802d07b20b5408181af008617cc370844f0c12182c25585b312d61ddc2f844ab835e1ab222bc1e9005a0f6416a8103035e010c2f9813b06e60db41b7892b12221a3c11f84ab125a173c61c844f0cce1b5436c87310c16249426288a50dd20cd404485030c3618b4491826b04f619240e48581124e190c2a188591bb237b44178457108912ae021892b03d206bc02086590d061a1c493862b0b8216cc0e742e1803600b4255882a83d300b41ec82d50206010c09d836d03d224ac4978725125a18243ae82e10cda0842170c04303d21d7447f892b027624bc392892d0c2a006c01684db017a0b823aec13b008607a4304892b125e1c9449684ab0f5d07a609d80430c2a00b41ec82d5020606bc2f9836d004606cc3ae872d123a01043e287c903d222c429685390c7e23140ae47c986e60db41b886ed19fa1a6c5a7896d0b6625ca3e2c7c50cda206a3e2c02d07b20b54081836d0c1212ac108475d827606cc021861505aa246416e804105e61b8c3e586f186da0dc43e286850a82114a371c37306da006c1b8802d100e136c376890b017a25340548b1285e717cc1b6801b005a1c1440384db121602f44a680a91a510b5602185f302760db400d802d05aa) (ReplayFast.packedGroup 6 0x4ec0bf8725125604ec39281b3846a238a0bfc053125a08d4472413987b60f6414a8323027104be385813b07b20f2400d83d1005a04bc0bf8495091e177c244889b08fa258c74b894f09ba2564284890d017613ac06280a70542215c6a088110a4a36ba0bfc1f7025e25ac385804307b20f441b7893f06ee09bc4a782490ba211cc4b1897112b214242758391188504be0fb8041025e1c2c09d872702fe257424281c3092607dc484848f126e12144a4801b005a0dbc44b80bb014e06cc2e889670e2a2ec20d9c4851292225c053893706da0dbc743417f8d6a04ec393869100860f641e4801b005a19bc0d98495091e177c244889508fa3a5c4a384dd12a6241c05d841b014e05fc4148d42836704ec393812f0e161a441ec83d106de06cc1088249128e123433f8473112a0ae40e589530a12174446080c512be0aac1c881c722122b5462188330e1e1eea124c12f090a08d446c4211926a121449841b3836604ba0e1c69707b60f6400d802d09261a0479586d105e202dc12441b380860ddc11a88d682ff08f42ac854f0c8a1542097c70b00a6010c09d8263090a2484043c1f7091e249c1bb891e80a7010c09d833700a61c2c39482630366123c24281f7127e253c1bb896a80a70cdc09d805312f205fc4ba808712d604bc2d885b3089e182a097c05312f204ec0bf833712ea0aa4043896b0cd2070c097882d10c21a9a0e1c05312f204ec0bf86e1066e25d4154808712d6070c2ad847712b219a43478ce9204e22bc48d8315047e031c05887b0838725d4021813b0b7e0ddc4a790e910c221b44168e5f025e33a445790271236070c237895883871a3c063910b036304ec1b9836f038616bc30581c9072209ec23084e9229104be30d862d0c4e09ec30581c910b1021e043813b066e05fc029897904f2182c3708975055208440d8861f04ee156c199862d12f61c7c67486cb09d213f4457891b12b20c5411f8391018e12e2043c13b066e05fc029897904f2182c3708975055208440d8861f04ee156c2e2802307a209ec0f3827d0c3633a44578087025d09f63c9886d0f1620b42ca86410d4d04be021836f00f604ba13cc5cb089d09de0e381c50c1609d413d41b182760dcc1b78e5d0c1606c40e4822f04f506c64ba813b0ab60dcc1b78e5d0c1616e413b82790362253a13cc5b90cd61a9c430882d1cbe11ec4ac83910b32117c30d86a884ef25d409d855b06e60dbc72e860b0b721a3c44d81b1129e09e4436849d06de13f404482d1115e10f448d41b18bb60dcc1b683710d12390c73485870c22246c0d081b105be219c486421186da0dbc2ec83bc82ff07dc029896b008605fc4b1848f127e0ddc242894e82ff014c4bc826512e225ac021837306e209dc2f085df119624fc1bb894f091a19fc44d8e6902fe084448d427780a625e413289710d263a5c486823d053a09bc49f8489129e09f476a847d092a19244ac889b09e603140bf88f904ee0c4c0e48e8084fb24344b5802f0036232c0de830c84df3a5c4b58043005e006c1d58377129e19fc76a81bd04f909962e8844e8423071c3498311047e123444d82a708e625640628e8122ad08364a1896d06ee25420fbc1f7057e175c32a41f78c22191a0b8c8ab06ee22a20b6cbe3075a2f920aec37306de24ec72e88bc825f2e541d68b9681db02c4313862d0c16072413d40b1838604ec1b9836f0b5e182c0e481c704f608bc30f40958d420572029c13b0e6a1ccc19b801b005a0bac02980a101da07dc37081b304e202c405a8899016e09941538171123208fc1888095115a0cd4375846f0a062a1431689570c162a6413d80c503923a0a04ac0c3012a1f043b980da816304ec39a80ed03ee1b840d9827101420bac39981e9115a05b409783150162242c14e875f229d04be0b680a105d6006c01680bd129a099426b8919062203d409741f783ee12342498495056a24d20fbc0a102760dcc00d8371005a3f6c05b8485091211cc3898895041a254c73485d1054e05c44608695018a245c4af81c701b608fc1888e8081db006c01680ed03ee3a5c8a941f781da0284175813b0e660cdc1b983710dc206cc227860b0d261124243846f1cd222644ab8919054e05c4062823f0622036c3b787bd1d1a02540e488ad04f618b437541e9866a061450c41af866a45da076c13b0e660cdc1ec83c9003600b427280bd016e3a5c37081b3129a09c422784d70c160f2400d836f092211ec075855b12ae0e4403980ec80a704ec39a8733066e010c1ec83c906c60dbc0d780530dc206cc444827103d213944a6826f09ae19c42278b151a6e2c5c6a1860b075e163c2ad8d3908ee0fcc25789570f121adc3f741e982761b840d982710e660cdc021836f03ee07a429c84870906346444c855b02e20eb468d41f7842211bc485848712ae22640b880c503ed09be09d86e1036609c439983d9079213944a684d70c120b04642826f0c723512137c00b0085014e0d78299050216c4137845700a60bac09d85d10bc2175c16a86d90dae135c481894b117e252414e914f0a86068c93b87aa85ab0f2400d807319090ad602189470bae0ddc4ae4281835e09bc029804306de0a0424782d51d0a2ee2140c28104de115c02982eb02761cd419b88291a5a350c16e8308853306bc137845700a60bac09d8735066e010c1b782990502)) (q (ReplayFast.packedGroup 6 0x23e404a8971062606042db86c281fb04bc4ba837306da19f407e81d907fa160431d864e83b304bc2eb897481fb04bc4ba867d06e60db407e412f9196079c09781d911f20714391837306da0dbc31b863b0c7a44742c0858512e219940d081e18b762c920ecc12f03ce0db4017801b0c7608b431e8777036e1612097c053125a08c4029892d025e25e4194869903ce232c156868f06e60db4017802311f202ec0e290270e36246c324823f063203f411a82790342473c0ec89710bda16ec0608e2503c1079e465896b03ce23e40e2841e83cf232c0f381c704ea25c20f3c96b11961704124872322b621a43c782ad03cd09260298231125908ee01e91bc82730ca409c42198e8a1a820f4c2bd0a35079633590e683af0ecc1c341d18cf2094a0e5c3670475070e3468340838316fc12241b18cd615820d7c1d103ad063e01f887682ff19ec2cb417388120c1a0b5c3290e810226369808880af015c5a9400382ce000a0b4c1c1257904c61b3925e820b03ac93540ed83823d7205dc0890175031e6a88b8081770db41b7863501c21982058c1c72149028e46888b28113022405881cc812b07140e388f4811304bc029804306e60dc4497809511fe02240fb826501ae249c494888f0542028c1bb85b5124219fc7348ed5122222e417181c70931028e02980890146249406b888f012a0f641e4891f091213740be80ba814702240298087890a248404380428113014c04a88ff0ce608f4097892f02760dc41b7892b0e620a8c49280c705a2244417180a312460224236847b114a11bc149888f12421c7c5428ef10c5a182c3d2805f04f5028e09d8053016204bc497809511fe19cc49582a30e62249406382d112220b8c076855b0d72028c08286e903d218b431380f304f6182c18c85b906922202082c0a300a624ac09d80b1025e24bc04a88ff0ce60a8c3988925018e0b4448882e301da156c02188a5090e24841bb892704f2182c1c885b908be202435340a38276014c058812f125e025447f867312560a8c3988925018e0b4448882e301da156c021888f020a248429f88ff06de110c18480a31a560eb4610410588aa109c24e40ed88ee14fc49184c90922120c4478921014e3bc487388050f59031e029813b12561cc4492809511fe0a8c339823d025e24bc27484fd0a06248c45280c7020a244435c82e301da223c098855b02d6215c0b4416b80a624ac151880b0f4e3bc40b4c483124104c6029892b047a0a8c0828911018e1a3c09d81311022203c885886b04ee42542d885b9039d04c6029892b018e1a3c097892f008611841c883af1252208431381b0820b031c029892b0d1e04ec097892f06e60dc43658e69204e25ec30d862704f6182c18f81c90f6a09fc418880f213a215c4938689124103b6029812f125e04ec4958731124a13f44918503114a031c274809511fe0a8c347823d090e248442b8eb9101620442d882972216113c2c8860a812b04bc029892f0d3204ec1b98371048604144958731124a04c47958e690d6624442e78173124602542748503114a03b416480c702d21f04447880d090e215c490409580a604bc49780b1020a24ac09d8731124a09c40b58095114905ae1b88373025e014c49781311cd20414495813302d603b20b9c37106e604bc029892f026239a4082892b02761cc4492836f011211ec45280ed02d2223a098c05301620414495866702761cc4492812f125e010c1ec83c90c921a3434581af1242139449388a509ae0ddc2ad84770a7e248c2748491018e3fdc052888e820b014c74b85df123e014c058804307b20f240fb80d7124e223c1bb8921090a249427184d502e62f9a058c12f00a60f641e4836f02ce02c4082892f02622494132892901ae063c27184d5011202ec4918e970bbe12fc48f40d783ee249c021848d12420ddc24a891e817723fc0fb89270086006c016888f01ae248405d84d106ee029c48f85df08fa350c49185590ac5035e0fb892706da0dc433f848908a63b5448f80a101ae22e2098c10500a602c424289210ce211e4491816709ae124c490841b111e02940f2842e820b02c41ec83c9020a12142728353005a006c0c480b7079201cc1ec818701fe149a082c35301620aec097802f003607dc11a8237037613ec08283d90792006c01684e31fa204c47fa88e882630f6401681030a4d041605881f706a600bc11a8237051e13ec0c180b107b20f2400d802d01fe0634271848d017a149a058c02307a204ec0bf873101620414040835306960f64016823509f603fc7278131030b3d345c8413185ca234a082c187046a236a058c13b02fe1cc4347812f00a60dcc1b68023125e24940c2888f055e04c4488823f01621ba419a8503035e186c31686270c6a18cc462827102ca192413d860b0b02030418c81c9124e1ed4418909c8163014c0bf813b0e6224940c2888f0262244411f82af025e24bc3478167114a030c18d81c301620c6c061823f055e1a3c13f87610209070e30d862d0c4e09ec305807b043104c60978053026224ba0c2c13b02fe1cc40298925025e24bc0b3818504e20cbc07641318a660b42082c2af01bd03b601683d9020a014c45289110d7204ec39889250b9e0b2407a87c10f861df409884d71242114418d823f025e014c497813b01da27820bfc053036624aa097c12f00a6) (ReplayFast.packedGroup 6 0x1964063813b0c2a07dc07e812f0b6218e42e8870505b204e418188e903761cbc123805300820dcc1b880270046031c09d80a30cc61b141ec80e30cb2185409786390e0a40142ef836d06de035c48f911b1aaa396209cc02702721cbc49488ff038e0a7c24c4139804e014c369892f12e61444487412f804e04ec1b6836f03c20ef4070872f128503f6493872f12d9031e02080530cb20dcc1b6836f0c6e18ec31e87470b0202ee2d380bb01fa079a05dc36f06e618dc31e85a706da031c05d81c7077a038449d40c786b604ba05dc63d0c761c8c013836d06de3a8c0b381e1077a0384063894303421ffa011c041004e014c0be8659004622e43ac8138804701040298659004e0dcc1b6802307a20dbc1178ed31cba38dc30a813b0c7618f42c0842b06da0dbc1de80e10176250c0ae88ed1dd6370430e8ce082fb009c0be88b9046623520bec0530cf605f43ad8139827618f409c417d81c6014c33d823302fa04ec39b88e282fb08cc31e812e81c7009c492817500a6060c48380890cca1a0c33d895d02fa23040d180e282fb08cc46d40e392c217040be822d11b502260138925053a0104029837306e219644b2831701c6198c362891705b60cec3e787a9030e022409d86151da607dc460895d034609420c3c61311b5060e020802700a61a1c32c81830c7618e409d8e970c29060e0298687004e249404487050606236a044c0410cb2259418b837306da0dbc39186370c7a1d1c2c085a712c22574044895e81c724941b9836d0d361a5c051895f12c204ec154863b0c7a0d0c2c087cf12ba2194071408985520224071417f86e60db40e640c38d3e030a071c6690b661a8a061c02700a61cec30a40a38d2e1a6430a4075924613ac497402780a61d340298041004e1a1432c823511d201d41e88023046238dc11b82350086014c09d83c9003601cc017872b036607dc0bf90ab0c72453405180bd817e2dbc0058c0280eb08d446d805306da00bc00d8371046a08dc01384db0d0a114c2a082ff1d764532013c23511b2014c03a8ebd084e006c01680b7004e038c149874d04a901d60c3842700a60f641e4801b005a01cc30380bd00ea0b046a6824080eb030c00d8427005a02f40c38607079201cc1ec8075030603fc1a985268187014c00d8427005a02f406181db005e006c11a81b704562ea20c4c08b170d061e2138053003600b40c48ebd030e02dc14980268313006c061842700a600b405e8263031208d411582528313014c3a781891dc1098e00d8427005a02f41e4807300a6030c0ed83d906e600bc1b882f50602040c0db822b04a606241608263096e010457e86ec84c70dcc1b88b0d161e1bb2129c01b084e00b405e81db005e006c0db8075175108ae0ed802f003606dc1b9836d01461a0c0e6c60d0b11061e75e874f003600b412a8189016d05ae0d0837306da242c0d1896911c61a0c27840c3846e014c1b983710186233434c86bf02d6010431381870cc6231c41686830cf61a1c43088c3119222dc2d99094830f186c35f869906e60dc402090910c4e198c45a88c70d0619ec0e488c3213a2322061c13904561c8c0298253118209244648427003600b42d881cd02ce06240c3888b016e227c15780a501863af421088b68493010c0fb848f0492230a129c72300861cac46481f702fe230c2ef824986ee22f2115c0530e9a04ea0f3c9690b76259a0f0c36d06de0ef435241df8aba2fb20ecc89302f624820bec961052223c20adc2af054e24aa05dc15b0cee24ec2df896e812b02540bd817d12490256447818111290226759834280a7025411b80530c7a0254119812e80a7014c044892c812b02ec044863d012905e60bd80c51ce9037e062817b01bd025604a813986da0dbc070865a812b02ec044863b025e0db404a81a10b0a02ec04483c900360dbc1ad80e1077a24dc07e8073018f0db41b783bd0b0a038449b80c724c630da097c36d06de194a04ac3c9025e422c05d808906e60db41b7863b012a1ddc72191cf03fe0d6c09c80c7104a05e46648ddd011633e20bcc36d06de03846a88b7a818f0db41b78c391bea031a09cc3d907923ffa04ac13906de0dcc05d80890c6e169c0978723005e006c0dd822d012a05e44b389690cce07820bcc36f06e602ec04486370b4e04bc017801b037608b404a813906da19bc07e80e1077a38cc49e413986de0dcc05d80890c6e169c31d83c9025e422c1ec836d005e006c3a887530e86191c0dd81ff06b608b4271813901fa1814294882502f2337c20e8dfc82730224391895d124e25b44b388f303020a94190855f0c3a1c42097c0bb01120dcc1b6836f180203f431b863b0b4e16142de896681fb16dc2e1837306da0dbc31b85a70cbd02ee1b9836f119603f44b5813903b204bc60085b712e2169c31b80ba825f076409c80fd12d604bc4ba869711960f6c1ec837306e2068c472890d04861a0489c8e970cc60bdc3a186d083b304e407e896b025e25d446586ab00a624b40ec81a311ca243417e913883b304bc4ba85df02720db41b7893f1cd62fe209cc0fd025e25d4465802f003606840de81bb24620adc34081ff04da076405086ab00a624b4115813906c223e40b380eb038a077c44d41d9825e25d401780fd003606f40dd81a112d6232c74b872306e60dbc31b87510ea608b42d38963125a))) (q (q (ReplayFast.packedGroup 6 0x9144b6408986da0dbc72c802d062e0224620812d06750226011813b00860eb4627870d0325021e0168023014604ea02fc17b02d900be0168023010e04ea014c427005a008c021813b003600bc02f849308f600a4044820d0e5a24f41bb8968811300bc029801b00be124c01680410e7e19643328687011224f4453890105520c5417382b28113006c10c805321221cfc2138023008600bc02f849308f600a4016836d06de0ddc0b888f300eb05bc29987190c6a0382014c04100a61a0c32c80290112250a014c0530d0600a42e585db02fe0684016802302760dbc3968957127a23244b7841b054a143c1c886350f16312472f870d08b5017e017802d004604ec00d807508f2029402f8095010f2264396889c80bf109c0168023008604ec02f8087041a0ddc396893c814b008c00d805306e20dbc35f8edc812b00b402080230276014c3418659012a028e49e872d12850256029869d00820dcc1b886830cc61b1401485cb0bb616c40bf81a1005a0a9c011813b00360dbc04486910e5a23244b7891902f6143c0e3823f0f1639d413980c1115a13fc236408980a61a0c01485cb0bb6010432c8977119a25cc33580b0810f00b415384270082008c021813b0036014c1b6836f12d224dc0bd872d01c208342d8873f0cb222ac1c0808680eb00bc213802d0082008c021801b00a60dcc1b6837106de127434b867b1da607dc331865904921acc362820d054a1a4402f817b00ea24dc4aa80e10b6217440bc81c712cd01d61bb8675122624cc11f841b22ae1dbc3ba87650f1e153c2a981e280bf22441bb8896805f00b400d848f08ee124401782a705522262017c02d004604ec00d8053005e01d4341808712d2225c4aa823d02f61cb406280b312da0c943b7873f212216c445588f3089e017c4b34075805a008c09d805306e60db403a872d12d218342ec858080eb0104029865900ea17644b640878d061a1c48440758082014c32c802912d900be1b6836f005e16c41de402f805e02a4017867500ea029444c4075805a0104011813b00a61cb4353886b0ec201d4043895b098a2412043c0df005901d60208053111a131444e402f8cea00b40208053005e01d4353886b0ec2022432c8687120a021c4464089804604ec016872d12b62274043c17b157501d6016802300a6242c4ab889902f6031406d87711002439c26488e306063ad2017c02d00a6092c0178957113205ec062828d02d6238c11988c8805f19d401686a710c61e9c1739160805b008c021801b004e014c043892b005a00bc33286850d061a1c490892711fe0ddc151891f08ee12443538923111e218c06280a710023ae419281e509d2059c264853e805f009c011801b010e24ac01780750bb2249c33485e311720ab42e989290082014c32c892f005a04ec241847709221a9c4908923111e2184062882d1d721c3442f4075805e009c011801b010e24ac021805306da0dc448f80751172176c49383771242136c229846f090e0284491888f018a056c75f81c080eb009c017891f00ea24a4011801b010e24ac029836d06e2076c15685e502fe068428787910f261d8443681b11242136c229846f090e028449180dd111d01d601380230036021c495837306de09d472e85cb11d622e449381c50cd24292017c02703c100b601380230036021c029837306da16c401686830c5d00b62d8892b0c86249c2e081ce8053014c1b9864c8047014c3a5801b804e022400d813b00a6008c37286ef124a0f641b9837107a20dbc020873d0cc61a7434d8f15124601d44948b57018e0e4448f848b0c0d006e01380890046014c1b983710e46028c02086ed0036185449586bf0cb2424475386850d0e23ac493892111fe00a445c85c10346099a014c089004e1c8c02180530082006c30a86590d0a24841b9802301460dc437686bf1d4e249c1bb891f0d0e23fc495909111d600a41b78e5d0bc624a432181c9212a2184416909d0c3618fa00dc0530cf600b40138089018624ac0518029124a008c02983d907920dcc017801b06e2137c2468177032a010437681c31da6191c47f81bd1172249c0d18d74805b009c04480c312561c8c014802300a60f2400d802d05b21c0c36280d7012a01cc83f819501772cfc5b640298046009c02983db07920dcc01483d10de604ec05180411e710226011802700a60f641e480bb01c60b6402084df0d0a196430a81c300520dcc1ed8023004e02ec05183d10792014c071833900823ce416c83710cf60cfc33183450d8a0b6c3aa808881c70104029802307b20f2426f868502ea009c05d80a306e60dc437686590c2a12340ca8bde8177008c02983c906e6006c1b8813b0dee1bbc37280bb0082196433180e300e62b3c1ec83d11e2a1a7407e82e7025e2c142218127163104be48784eb120903f6173890681c7181c01140c7a1a6009c04a802300a61bcc37283c906e60db400d8073032a010476d819d15f22cc459383ab029d02ee02980230dca1bbc37b837306e2090c3318289087202ec22190d281770f641e48ed080470f2400d807300a60dcc1b780e30046031c33286830cf61a1c07e813b0c6e18f439e80ba81fb076c01380530e46185484882391d6a0b6417d80fd03020a9439b8a41121605ac8a240fd9256249c77488fe818f008c0ed80e30082009c029802f0036) (ReplayFast.packedGroup 6 0x3240ed92be857f2e4c15ec08d17c10aee1dc83a085734484815415d82ba30ea157c635186d05768918633187223140098c2f06ce0fcc15c815d181617ac03388bb0c6a038456282af0f110ae64269117179204641f742b7a0c6088c86742b596ea0ad4020808f01162f845c9835315a604a45d78117179204fc0e08d0d1b360b2c07442b5825a3072159c11917910abe61a84a702aa2f22156c3b115890aae1fc807d0ffa1062004c4ad026e0022151c3f505450aa67aa91bf0b590a9e1d6910e854b0fcc1d69195231509b61368f3285470fe468042a190de0d74782429d878e0f4c2b742998d360e9a14bcbc3245a30120c1c09703050a5622a802e852717ac83b42378a2e08da148d2750f1104060a082cb0201034e01580d2851f0854064428d876a3eb41c289390b910a2637b8582850f4b645c1426588860992141c31d019d0a065f7808d174109fe0478be083ef102c02c851d08021c343fd87f51516213c3f8858d1eaa0ea41e181f684fb43e4108426b8a7209aa0ecc3b303b2021a13dc5ef16e109e681a91b284ef101413ac1990bde085c5464273a01e2fca138caab01162aba137c3b316fd08ce1198e4f00da033a136c53108c5010e1e98042836301bc0d841b3a2ce06ca133c06504cd034e00b80d28157101c055407580da01d2135c3b90a55099e1b28f7c84cb35cc92e4263876e0a1a109c0630425096606e8164839b057c61f41b58a661112069c42301a502b605681b5065629920daca8114fe1c9453e40d381a611b20d6c259035a06d40e64261807600dc5b44255881205cc1d0825084a70f8464d84b71a25094602d8f3d0535092634e91f4848f016411ac2350b9109167db80fe8487309c1d98c1c847f1f545c2423da24602fa11bc51f17cd027e04f8030846b11c41d442338d9e0b4a118c055011a2e52115c12502562e9a10cc52324a1002607c800900f908465e4820d822a30720fbc45509e9079e047805482bf396c5bb408182be02020f2c5f707510786046805483b33bf42d641cf8dfe160a0e6c0dd053507267288b66838f01e405f41c589763e120e1c3eb1a7d070609f9168837b01b404b8030837303ac02483e5089a10ec793853921a63d8400d89de836f088c1f4418781d6061a0d9cbad025a2ed20cec06d033905f629b817c833b025c020804903fe09840ce8da70ada426a0d8c083022e09a20d5c1170105068e075921882ef11542398176833b11747b391d683273c7c682815305a5061e2238df68173098486280b90056109c92384ec8307011494b4181859e04020bfc53d20b505f637b850a82f7151c272414781ce051c2344179823204ac5b58f0b16d105de951839882eb3f845ea41718bd638820b7d0970be905b61f78b9082d72fdc2ab8c3882bb148c02a415b98ba18cc62f413b8c6a317a09ccb93171e2e341008b90825f30646028201185503f61d68b9281c713044f840c395be2312060c639173902a62138458813304940868bc6810f0ecc7d3405597c602a40458b8b018202645f583b1010e02a403080c3096601ac20888c5157e2fb400f8013009a01545ee85eb087e0f941f98367071a15342ff883910821f843db87fb072a128c20c8455019e145421282cc80ab021c2088223010a02645f580c117da231402a8021157e0ec4054806107e60d9c2598be701c62f6c5ee85eb072e2fa40ac815503d62f0408c810f17be06e45d340e397ce03045f6809917d60ec405483f306ce2f74062c5eb00c241747108839099a1eda053c04f0189026631a8087810e029c05f401b8036026206fc01b0859037600d8f8681a7006c06940db80363f3206cc01b0d81035e00d906c819f006c1f14031803600c2064c5eb24563c9471040438a0a010a061c0c301523e845f040c785860b146828bc0818b085c2f7839c8183029c06040c3814e2fb4060c0bf0c66021a054cb6d014f2f8c72280a9014d02962f580a4816b3dbc792924a81532f841d680a907da425c8458bdf17b602cc5f6820117b902ce1f68fde81530eb45f380a9220e2fb45ee82051f2202c67168bda81530eb40548bed17ba2f7c10080af9f222f6a054c3ad041e408c5ed803f174e3e943ef879d17ba3dbc3198bee814f2e2c04388c50026029c7a88be6814f021c462801320462fb445d8bdd17c6029c88b8bde814f17ac0338119178205545f4917910720ba2052c84307fd028e2618f32812b111c52c408983d61efa043c3d717dd01d600d8097008e00c202fc01b012e00fc80280ff0f06058c14180c9019e3f6c0d580b480a712ec8c1404380361b24363826a805f01647d6840b042a02bc1d4402d8d3a125a014d10d17d9009e62783ad1885008e62383ad18a5006e01680230276006c0138053005200bc24784830922253439689510e7e424410c88a911de062c0b7402f8052008c00d8515004e014c1b6836f005e12142498ed303ee11e410881d9112622fc4a4894501c2170c06285d11cea071c4a5402f805200b4011813b0036014c1b6836f005e2534498872d12a21cfc8488219115201d4477402f805a010401180430036014c1e4836d06e20dbc34284db090e196422980a1005e0a9c0bd808700be03642998e1b0ef21d8443687d101c216c4044809512ee18340bf90950e0a098448740958082014c32c802d02f60a9c2d8808912ee)) (q (ReplayFast.packedGroup 6 0x3a609f8353032214544018d9b1a1a0d9c020812901d2072c0ed900f0fea06b4122848703cd03a65748bb7012e464c07441cb827e12940ed81cb0f3e01fc563824483cf0cf457641db959609120e8caab048905e62648179036203ca0bcc1d102f106ce0d981c1827e3ed47b681c083a304b47858129175905e60bc8b72839b22ec09f819a82ef2ddc00c804102ee066e08b8bca82ef2ddc0bb81e715b209120bbcb77013704b460f407597a6046461340199c8a01d404d815f02ee148400c417782ee2d9c5b580630c6a04c6253863317020fcc1b38b7f07620a4207dd2751589026e03a804101f62ddc05f809b0a42145c11f853516f9026e05f8b6707f2018c31a83670c662e045bf83b108321fdc77d813116e20b242f58b73206a2df4206809a826318cc5bf8b8116de41745b8407580ea04c40bbc08b079d04c68fe8b8316ce2ddc5b58063094e07345c081310fc60fc45bf81770a42066a0bbcb6700c6129c09887e307e22dfc423836704261e7c3b585e9017e013c2c583ab16e2085c915807d0c462dbc09981370e1607c419e857716fa05dc299850c839b2e0c8fe81cd0a420b420e6cb7716ce01740c3c63916fd01d60c380bf00ea039e04580e6835b0ec48f840e7a0ea039a0c3c075017e41d45b4853302562dcc1a99066814f2dfc2c983b1014e2dc203ac0bf23fa07340c38074833b17bc5c74075850e2d9c5be80630a2e129402e8b7f0c722e042f48131108e18f45b8823f042e3d5202ec3f107624192002c15d1c8a0574002912302ba0014020807500b904065c0800316d9017602e83b503b503ce5b5811916e501d6020815d000a016408091dd000a010402e8e7900ba01d40d680f3000606745b641ad80ba08641da85c921c2163422a81730c763eb42528601042a1c34312419d89922d840948ba680eb01646b9819d00ea17dc201410180ba39e402e84c9020209020d2d05916e505ce5be808f17d1040602e810100062f7c0968b6c820301747f880f3a2fe2e0202ed0f900ba03cc080816b977a044c5eb4101899243e47d686bb00ba03cc10a810102d60ed407790b30b92094c2c69281108e3bec07b416b97aa05060898bba820313248388255080503ce22382ae80bb43e4264852700933eb41da805d0b91007626481b117010016722801d00820ad414382df0452001200cc637047d001605f83530c6a09c42648b6717022dfc0248b6b16e200145b78637003201ee0898b68800b17ac25383f900c62a94554835305b2155c0b88199107220f441f8e350f6e1e1471781fd000a0dac1b481a705860b1c0d2824b053e0c2431b86d3170a148426c81d10cf21912024c63516fe2e041a984c900da2dc403d8b6f03fe01241da810102d605cc2bf8141035a0c3c38082cf060901ee2f580f307f22a9455482d90aae05c40cc80c9107220f403d8e350fe21e140fe82c30b9a2df428b84a503a613e4002836b06d21af47f381a70f823c2c3f6824f16d10b8e0468bea85c32104164c2c917010b7e3198286803b391400e42dd811a2f7c5ed8bdd0dbe02d2115c22b17be047c5d642db82322f5213cc6d90335007600e8229811603ec1e7419b8c7a08fa0c3c08b02523c2c5c340fb81160b6c073c129170d027628b8c64803b010430d80bf003a02fc15a8b7d013a2dac1da811316d23fcc0758187170242cc5b88b6f01ea2e12006c5e9001902765be8b670082027431c8b810bd22dc410b863d170a1b647aa80b5108e2dbc40b80a90679003610b8199151a0034711409d817e0ad45b38aab0c362dfc16d822917022dc410b80c916de18fc024c1ff009201b41a990b30a7a0d740738191233e0a6c0f58f690336027407d8f1d0dce0c2a114c2b516fa129428b8b6700c62aac1fb861b040e0ed479b8b710c7617bc10b8b8522ca1c347aa8279109623ec40f8df103f613d402d822908aa07541d342db9e1602fa15ac2b505ab04b40c242d18c7608fa166c12b16d10b261748b70856b0ad45b4812b03090ad605f81851e1604b430742b1973e022c5c041819de6060212acfad21f2102c0358639214e095c12a42af8d7603bc8c44255898e3f12119c2d30d9a08ca02ec3b5008e111c4ed838a803b00741da84071362119c2998f7b0742004c02e8f9b0b520e2432b83cb255a14240a6871b257641f4788401d876e101c4d884670a660e8402e801d029a347c12840f58332129428b83f701ee1c3441c8e350fe242b407a84f8848b0d4c09f8d0d1b3641f4900801f232506d626082b11fea06d203fc5ef1efe3fac10a82c300fe021400f905083030fd428b91a6803b101c29989b108ce4ab4009801d0e3a10d20b5c409076a0e84080856d0afe3edc1228181070504061da804909520e2412a83cb0201026e0a184c11f9e3c640c0809d1e3a07fc260810101363f3a00cd20903fe00620aec2b5055e0574426816a82bb0ad40ae8c0b1726085c7c88bf71fc230e405a80c90db23b1461b42c1875647c215fc3ab03b7076c87042af857e2f84157812507dd0abe2b8811f175d076e205805908d6119c040415d856a05740b5cbc902d6046460e416b8ae2044c5d7415d856a057461d82bf0c6630e47c88c0b03b6307436f82c102d60aba160cf9117ee02943018baf0586386c1e5900483b7302c7c88bf70c6630e41a99117040a18d40198c37034a) (ReplayFast.packedGroup 6 0x17a44e48bc923da20e492586d32412083200dd0f7011e2f840458b9317ee006c61a8ad30bd200e45e4813f07d203b4605807f042a14ec3cb854b187900e60478be1021e214c5d7401b95a614bc0e580ed042100460018005186601045ba8eef04fe1aec0778539223609f2001c0050006006c7a280050006006c02080110c6600e402a804300d6104431a809306ce0fcc04788c515562e045bf8b71009a0ec403385eb01922da40f8817301ea147c08387f520ba1e245b587e116de128c1ca8e932132115405140c98c6600e402a8093011e2e040218b710bd60d9c31a81e716d607c40b980f523da1fd2049c03902ae0152021c0bf0073010c0ee8039011607245c340398c6a057c0ee827107e60d9c31982b116ce2dfc5b4804f01922df421f853920aa2dac256809316e217ac7bc8039107206e2064c4b51ec900e601c855715790046002800300360044064805501ca39e2064c003000a006c02080d9000a000c064801b002247f4020812702ee089c0ee82411c0e1f740d0905500c212dc5d585ef0c7605f20d0cc1318c62edc5ff8593034207e2120c1dd0481089e31c822704832eec82a8229821e2f52113c04103b905de0938b8116e2381c5b787dd16fa08a431c8b7f0b262aac31d8b8521ea211c3cb8fa916e610fc0bb412796ee311c0ee8bb1024e073c60f417d86ce2e945dc8bbf095a0ec46b440c98036010406480d99706415425b81dd17790326020801b00221f742f480d903ba0324113905503ba17ec728817d0c7d089e2f48aab16e22df45bf843f0a7241545b58b3b107205c40dcd02d16dd03265bb8c0d188a2ec40648bf9072615342ff84b71072357c6cb83e8819303240d0c21507d212da06cc041003600443ee91fd044e09040d09055008203648988bc3021e2ea206cc5e903722b1c06c41a1a0aa068412980830bd2043c59d8bab1072093c7304253896e2eda127c6d30b0506860d088528483010400d91fd0022089c2f48aab16e203645b4824103962df411485e9167620e45308e2684832dcc0888229a0aa2daa113c5e915b22ddc06c8bb10393415425b41018db618f45ec4011817e0a1c02080110562057c8ba80a70116073c0c2811520aa2e22053c0a716cd004614391fd02be00440e49055020107265b38b7f16e20ec4310401184e217a406c90550022022c25b8b8680230d9c5b38b6b16d22dc40278093002244c45b7401180c606647b78039002105ee0c2815502f3022c957415596d604445b4413181162e7a080c08b096e07745c340d99e0e0eac0bd401b803639143198c5d18820fcc1b38ae500822dec030808b011e2e645f388bb14da18d4830813f06b2316c62c8bcf18220ec425685eb0f12043c28a8e551769006e7228c5f18820fcc1b38ae500822dec030808b011e2e645f3801b18ba30442f7863918b60ec406c8245179e1f7462c84ad0f1218ec70040d981162e640478be7184604540d98bce803731045bd808f17ce022c5cc806118be0d9c572804101b2316c1d8859318221f9410a91d118b2006c1a98245179e12dc2568bb50b16145472a40d998be17a46208b7b011e2f9c0458b9915ca01043ee8c59003609145e7810f16762ed441c847f16b9006e5bd8c2304d23c2c0938bb480073914001401597ce02345cc4003800a010400a9123017e000c1f2801b076a407480f843f070a415400981310391006e001808b0201005602080050006089c06c8f6302f202fc146840b076a407c0098155087e167400a83e500360f720bcd01f00260ed41c2843f07ca41540988e5081b32aac5b3806b081603640bc8b8081b317ec06c8b7f050a2dc47d6828f16dd089e03c8005000602fc0458041020341547b18b6907ca2dac1da901f087e0e14009813102222dca024cb6702022e0a001c003044e448c5cc400396f6000c5da82271732023c114400380063fc462e400398be2dec0248bb501162e64001822997ce43e47604049844e01245cc422781162dea0f8c52d0a25010e4628013044a18d421f853921ae3a4465a822711760f94111841100d6426431886370085079e22683e50976141c7fc41dd8372214a0edc46f21c1072e1a9852f20d106b6296912682f732940bd85650aea21046a787fb2486391a0bdcca50aca15d46a787e682f3407c1da8385087e16742bc856882ef0f9410386ff02f503661db85c90b36102c0358d7304c6426487083e50bf203640ee415d828641220aac69d053104c629c802d0a923d8442440e99f3a459437a830a815318641ea82491fa500660928119178100160ae80051c8a00640208177015203a402a808f04ba18cc0478b8116e217ac0338223082202140aa817322f21fd431a80f5811e2dfc1d8922481d3088c208808520c218d409f80e9026203d4062c0610c6a088c2088085027e18cc1b380c503fe0adc83185e7055a2bb2062c117018904c65b58b7d00ca145c09840e984461044042813f01e613241118411010a04fc0d840a982ee006405480071cf102a60bb8019008205e407481ab015103d608b8bd0818b0fcc1b38bc3178a2f4c5ea83b1018902a65c18b6b03962e040ed8367170648f440a87f50a2e06b45bf8b7101ea2dbc31e833d01522e1207ac0f52309072e5b581cb03b71f745be41cb80ca0d9c31c8b7f076209ec56240e9808207440748af30489)))) (q (q (q (ReplayFast.packedGroup 6 0xfd41b28a4d0aba2e345f982c5001103760888bbc816b0dd463281a7032e1b6c31e8c688137000c00e800f1c7a3e447f0809b01ba2f5204dc00302be026c10080fa800b3d440098e3d1f223f8446280b507660eb407c8137022a2adc5e980051795045671e8fe100ca057c2568114826f2bcc6368005189104567c883650bd2430441c81a9202a485c603863d24c503e61ba8ae9032e001401340b5816a2f545e1923b17ad02d60af812f2476026e0888ba8801f024c001800f01da0dd404d86390485026e3198c2b184a2f1c1b28c090bde4a143fa863b0b5a30b2007c093003a000c0418b6b16e22df403282c507ea12b404d8b67026e00245c18633170217ac1cf877b0f3e003c07c4009895a0fd403285ef042e0e7c3b5877b0011026e5be8b6b06ea0d9404d83ab076639645bf91230b923eb431c8b830b1a08549488b8081372dac16280b5170217ac0be809a816b2df425683f500ca0d943198b830bde1e2428e91fa810704540414093803a14bc0498155028605747fa82210a1a420c8d684752532450a049c01d008205ec7f0816f07da024c0b6908b1dfe30ac5fa8c090da602d20bdc0410fba06120aac01d000601040aa85fb02f60fb47a88aef012638f48458eff002600cc21386d303620eac1d6885d17f230340d08bb0836304bc1bd8e3f249505ee0018155001600740208b6b16e20b142f587dd02fa05ea0c4c635170505f694e85c71cae1b4c12583370f8e0bba0aac01d02aa05d67f081751c7a057e0888bba82ab00740aa8bd5022a2e020aac1c3013504c696b8b6e813739440aa407583122da200ec00306ca026c00e807502da30a41fc813104be3e445fa855d207e30220a2c7d71d1d04c603a8c23013630a400e800302622f1c7c8907517ea17345d6855d05863a3c3ef879d0ece3022098c01d00ea05b41fc8c23094e000c0318365013630a460485eb0fe61e7c7bc87d710723e445fa8e211ede462c6138c2b0b3e307a03ac01d0136000c03a81311f2221340a28c5d17fa2e642ae8c1103ae316c31a8c5f068e3dba0a2cf9102be1b7c0be81a707ea145c25281450aba06c20a2c36517522fcc214814483631b7c1b2812b175617ac7bc91a8834f304c5db8bff03431574052417d909a3e441ba8e1b012e0f2c84390050f060b0c1698a1d02fa145c0d081a7076606c431a9263182a180c60041b1983205dc60241a7825e18d49318a871536120c248818e834312941b285e9249620e43d081d3171d05f66098bff02ef1574301415f909a3e441b28c6518062e7c2528c1704ee31c47c88c03007a319431a8c6b03b218dc639413186ca04c462c8bcf18ba0fd4256806518220b142f587f30f3e3e440fe819917f90516033829282630b6c36f91ff06ca3e4408c8bd1178a2f0c1fa85eb1ef215748d440dd978a08045e14075803a01d40a185cd2322005c0398ff50a66088203ac01d0136000c0208075179e04c41d983ad1882316c06e8111176904c604d80410006007403a8c5d1822049e10080f39f222ff203ac2db024e0ecc1d6807502322f5c5e9859f179501d61d9807501e60eb436f83652496037441c923d1795049e36f8f91247204645e140fb82222eaa079c11902562e9200ec09b00060d9406c80ed003a03cc09380e717022d9c5be86df00c6145c25280fb07662dfc31a8b830bd243041ef883906ee17f207dcb8106ca03ea093c00301da04b409581c116d103ce076837520ea06d40798b690b4639647d282e10fbd03ce0058d510b46008a076c44b16e5039e0058130803b000c04d80d901e6000c04d80d90006002c00e40d996f6002c62e409b9fc2000c06c83b3030e03b400180d9075a026c0c2800301b20eb4076809b025a169204dd0f901363102060c08b0181036631980e7024e0a8c0a28b7b16e62e0c5be812b16d2129428b80eb02fe2e148db870d0ff61fd441187f124aa03620a2c2d50b49049e07681c103662dec1668b7281cf03b43199075036a0a1c0738b7b16d2443c8fd40e78116039c5cc40ed836203b207ac5ef158903b60798b7a81cb37045bf40df87d612ec141919880bf00fc0348e1b00e20f2c02f40dd880e0aec21b40d98dba4a9439c40d787da42f2064c1f70b59028e7d6840f0952276c927409387da3bfc57786850a5e12d4034840d01ae3c5413680de80ff16b436d9136809b3ef49638cb5097a494c37640438a5e0c2c2708eff204e0b5c23a83c7051500e620580591ae601a401f803923c2102c02c803f012e04d40de85f7048d00e602c840b10de020406881e501b9006e36c907b077e17f2008c2ed034d001629c886f028a016420586f91f5a0fb40348ae3077216842cd83e705420d4483e87630d5e037c2504003800a000c6198011003600e40618c3a8073425c71e8baf183a04445e4857d2066001c2058c2e8037000c5c980051866004415e83ed212e386c60e8baf0afa04445e44011800a000c6198ad300822dd4008808f01162f845c9801b036e29b45e48359021e395c5d7401b985e006c0708c3701162e4c0478be107e60d9c0308ad31876164c60585ef0fba30d429c80ed179212b459487890fc6211c820401b81162e4c0478be106ce2b4c31a8c3b003618e461c87dd186a00e45d7810f1792417c09f83e90976476c09e80170056366c10f83c705363c040ff81f28073) (ReplayFast.packedGroup 6 0xd9400483ab0766105420b80310a72446c0c892b901de1aec138870904d6037c01e80e7170218f411f80391cde41f402d85a11fba0e9423a8f6080732d9c5b584ad016500c6004841707660dd41b2803100721c2404d80d9007a039c5c08b6700c602ec03a84290c6a0a1c2f4827907bd02ee1ba80090766105420b80310072026c0738b671702036401e84a50e120d4c1b280eb031605fc099823f017618d40d1828716e2003405e40bb96ce2dac059c18900c617a47e38ce680730dd400483b300620d4c2d180ba80630eac1a9806b21f201647d686bb007243842e4821b01de033400f81f50d5e166c947819f009600c2004c353001202cc72b853904c2446c0c892b901de1aec1388d511702037c01e80ed0c6e08fc2d687f70fb218d486a80e481db0024059853922360d4c0c892b901de1aec13880df007a35445b383f900c62e0472b8075050e03b45b58e6f00b60a6c5b8821720a602f40f58ea103aa03cc38f823f0c7e1c3428e83b9150103ce85c829d09160e92076c5e906ca12b48f5858b0fae147486492b7047d037e07781ad08ce053495d829b0916032c85c85dd251902e601e8d5116d612b406340b380120d9406c80b9007a0fd428b84a5016635445c08b6700c60a42063cd5117020d945b3806307ea0a42059d0f9007202ca05cc35320e2168c2998d511caa01ea059c03b001601ea004c20700120fac37f92070a724a3488d84e3091643341e991d5074215ea004c633016643e414385a30c7608fc0048e0123e21fdc3ec922f0262068c03a910f0b5502ce06380df016618cc14380eb0c76002470091f10fee1f6491780b90261037e3198fad0072085431d805700f612dc06740d798b2032463040cf976e03245df40c786a641c405dc5331caa02ce03d808b014b2e645c4809982262e1a03dcb7b00f62daa043d155239901ce12483b903da0e941d182390b4237c48e3406d87ea2e6a02bcbd718be044c5de403b97aa050462e40398d760d4c72a810503b60aba00fcc5b17a6044c5dc4011803e004c857400580060dd40208005007201b40088055011a01cc25d805707da38f47a8908b00ee005c10480ff20fe035c19682330a02021c0618b9501fa00ea043c413023a037202bc07300aa023c0368375017e2ddc72c8aab000e39e43198223118a10441128b81010a37cc0a98b71040217ac5b781ef00ae09841e6863516fd015e009801f082234140c98057026a3fd432b86cd1fde390a039c055011a01b40438e3d01e601b404383ed013223140098072813301b404383ed211638f402a80dd016602640528c4918e20eb407c40b3980a001c5fc40a580da021c71e80dd00aa093404c8c4918320eb40cc87870ab218e46364099800e041c5e54087814a0152008c00500da00e40018041002202ca036cbdf011e02340b68b72802312ec00883ed1c7a3d44043908b00ee005c10480ff20fe0cb411984090132023408e8b86802312ec03680bf00f2102c02c91231f5a477473c821502e60044047804907d6033c31c8b7f04ae0ecc12380c908621802008c0bf1f5a08548918e79081635cc5b6801117b6099459c4011806e2f7425d806d1ffa1e643c28b390962031c06f801117d902ce00280bb06aa000c0028039017638f407680b32246042c04940b381760fb48458e3d01662f0c0838ba88167023405d8e3d016603ce0498107170d02ce05d83ed211638f405980f3057e03e691d812e81e72f540838bba81db2f040888ba68177069405d80a5811e3cb204ccbef17162f745ed8ba717da3dbc8c3807e810f102c819407f8aba0ffa01dc139173d00e60028003008201fc04c80a518460054608803918be056c8918c41075a049a01ccc1107ee001c2f78c4100723eb45da82150076021c62e83cd18b62b8c2c681f901e5021e01d820f17fa3dfc3cc87db010e02d631c8c5a814b026403f80050006010405280b50c6600a47c88635018202345c78b8d03ae2e72060cbdd17b6075c5f540b5816a029606080a500be08aa052c22b07de00e405240dd977a001c5d840c18456130482690b1200a00a41408f9105860b745c88b8f171a1b7c0bb40b587de448c052c12500a900e602c91dd1f2200e204cc005013200140528b73024a2db2052c08f025a2f7a03fc00500fd02665f3808f16f5024e5e0808d171101fe03f8c2317ce042c5e7407f803202645ef401da17e02fa007c14f22fd0016001801d012600142be8cf1001e03b401e807f0766039c5b38b8116e22dfc31a85eb1706085c31e8b85035248447aa407f801e00f40768cf11aa22e045b885eb014a01fc5c240a5801e33c46a880ed17022dc41008b6f16e217ac678818304c20f3431e80e4801f0fac780818507d63c0400783b3013703040c3400f87d63c0425d88750c66003c04d817916fa2d9c5c18b71170a17bc10b82a8813712ec682878304660b4c209865102d100f65be800b18c9003e25d887500123994098803d03b208fa004c63901c90016049801d0006003c7c88e3d000a2f1c612816f17ea2eb460484ad07ea2ae2002c01d001e3d4401980131c7a3e447f0809300060104002809b07560ecc1d680b502ea00245e18bc5174a2f4c2ae8101014900261fa8365095a002406e80f9058a3de40888781175200462ae81990022180a07ccc1510e23032004c4ad00ca)) (q (ReplayFast.packedGroup 6 0x6008800f000100763198023003a002473c4023803a008c008800180aa02fc000815680470074007401f83021e8a00ed1070009003e00480050006010400e800f003e008c05f8037003e35cc2058059011e05cc8918fad0df22f745f683f517de085410d85eb029e0f341d58beb21c21724128859b08ca16341a786af0dda07e431e8bdb17e245240ff8356803f02fc319801f17062df47d6863b042a1804064863904dd007e05f8633011e05cc73c8fad042a18ec5f880c90c724832007c01d0012000c00f800f004702fc03c91230091003e00480bf0006002400e801f06ca023c0b9912317ba2f9c5f683f50a2e129400784e7075629ea00fc01f16f602fc5be84a5043218cc66e8b8306ca2dc403385ef0f4240d43fa881d0582214200fc01f0766023c2b3401f80c218cc1b28e79011e05cc5ee80f517cd007600480050006010400f83ab0039007e00f823d001f003c5b6808d0091007e00f863308ce101c1ba80bf00d635cc02c90bf22fa008c1d481af1f5a3f047ad90a701461974025809e8047081c3198467080e35cc02c917d01aa0ea47d68f5b214e0d3c12d8657228e0c1200fd241017d0026002800306ca01040048011040a3f8484b91170ae2082c03b801f23f200c41d68023004e31045d88bf9094a10a481c87d71ef23032018c2051fc2425c88b8571041601dc00f91f9006600c401e80390086013431a84a506ca498c1be87d701e23de45d5404d97fe38b4609403da22e00cc1058571212e3f8431a809c806347e488b8033041615c484b8fe1040a00c4426803d0072010c026804f177a03c4633404f86ca106415287f504e62ffa026ce010c7a01d2021cbf91c5a303201ec365173e31746328bbb18e2305c03184a51f963e92018d1f9041615c484b8fe1040a00ec043803d006200e201ec36508320a943fa829717fd00c628b8bb702262f4200fc01706a614cc0a38fcf032a3c5c077801f075a021a00fc06d06a60dd401d8039003e015c10e8637047218d40188749077a498c2908a78803f021c01d8365003e0a94968858a80732ff47168c10803f00ec2f4808707e61484018863d24c613341bc4011801200141a980030082004429c801f00b60eb472b8195257203bc01c803d008609c4158841d009a2e0c31b821d047e147415280b9017a39bc794404d96ce013c1a98539032204cc1d68b71014e085c31e82ab0a3a08fa021c35303220d9409f804315562e045b58f9914da0194256829d1706162c28e8b848087002c1148bba807300441a9801f00b6395c13083ad03960ac420e80390c6a49cc07240398022007c02d81cb083a2d9c027853906a606440a6819504e241f4158906702664ae41d683f3050e00e431e81ed00ba08e410a81d500fa2dc4021876920a61b4c77d80bd19e61534026405d83fe48ec05e4039883a029a00fc53906a60dd431982071ae21bfc8e0863b1f1a481c074863901c20ef474b80ad177e12dc5c2401186a6004400f82b101b2016c00583ad007200f428b84a5018d00e62998038803f004400f805d016601ca02ec633050e47f45bd8b7716ce2df428b805d013501ce00f80110c660a1c1b2806101162e645cd819d1589007e2998353003e00e672a906700f5007e299801106a6022c72a9067014900461b287dd00e6036402d803d094a0eb428b801f15562e041228b6b00f601942c58b83118a0044536401f8a2e12943ee91f906a6002c00f803918e203ac0c5817f026631cc85b91b680e701cc059c639242501ce3ee86330c7638048fc835300e62dec5be8b8303a22e148ff91b70e1a01ec3fa80eb0fe249540c540738c6618ec03980b3016a09145798ae515660a9c57b40b58c6602cc02b8031016a3a6c5e740b5854e045c5d240b3988231245d8910f1895021e6208bcb02262ec2039c6330fba47e41a9836501d63954686818b02fe14540998073010e02cc5eb811718bd02ce01b8061040e0d9420c87f70fea1f643f88dd101662ff411d80b4816747fc56285ef09f21c3460d408780c218cc3ee8c5918ce47fc3c485ef182501ce0cd8c4080b72ddc0058c468073002c0948bba803f03140e64009800a0d4c0018041001208147f09097222e15c41058017002601dc1e383cb00720eac1d98415074611ac00f90f9232603fc0398c6b18b62ee460a92630bd63dda00fd1170026081403b83c700720eac1d2858d07660d4c1e5805b041615c484b8fe10166021c00f40b38766448c7d6803b042a007c03680b317fa30440fc813a81670d948ff928302d501b60328067178900e61a98205222e01dc1e383cb00b600cc0098017041615c484b8fe100da43e48c980ff027a00e40398075016602761b28bbb18ba300c60b8c6518d63e940ec87d718e6403c31b8c7080eb0d94700807524c618dc1be87df0fae1f6c42087f9013a316c5fe81711821027628b8b9b18ce018c2654073857201ca03ac09d18b901b61a98205222e01dc1e383cb00b600cc009820b0ae2425c7f0803b00da00e403a80870167498c8dd408784920d4c1dc83a3074a168404381fb0baa08e203ac3530a2a38040ca819125720cc40b282390c7a3922036d1231f5a1aec02b821506ba035c067910f0061016e00984670a66051c95683a90a1206540a680ef03d20f9c11c403987f201b2018cc6117b2044c5df400986a6) (ReplayFast.packedGroup 6 0x18c019802b0f6e17bc01e402d8c720dd407080050056010c008840506ca018c01e82170bde39043db85b5028900ae25384a5008a168c03a40058c72010400880a10122010c018853907d600f425b8f8d00a607140478017005600b400292c0805b080c2bd809e80230dd4008804a800f012c0038032804b00b40128061022e00c2016c06d00890096028801107ca10fc8ce8011087e014429c83e5005a01c402380eb203a13842e39297004a126c3a38e9680e301b40308045021e013a016c011087e0eec88185650aea014429c802d0082353c7b2406d8022018402890551e1600c4094804e80c3004402fce45001101460088e45038d0046319801101320524008c0510022017c29980eb012e3ab47c040118c66014402f80eb017201c400880651f2200fc70d80271ea2445c0bf83cb007601b4047806100fa17ac0cc84a5056614640c79005084e0b0c26c879b03f902e6028805f012e00fc7a89117011e02e40188119008902e6319803f1ea2445c075808f1f22063c2138031011a007401e86df0bd6029a04bc6330146017e03986330012017c04b80511dae00a40588030816f1b7c1628602812f017c0048635005202340288f1b02a213043c18097007e3b5c02080b7012200c4019846701960a6c8578125011d02de1c78043242600f41c380699f22007202fc06900120144014803100be02c60868044815715c4047405f80f2017a034c0511c7a0022028c63300e60234059800900a200f47c88635003a010c070838680a301cc046805100de01e400580be80a302c4004804f011a01cc00e855d00a200c474787df1082389c01e405180a215f484b80450222023a028c02900a2041c022405187da01a4020809100a212ec79a844109ee1bf405540b1816202ce04c8148816302c40468073009e00f42f580b300ea167c23380430aaa3a3c3ef884124ce00bc07180b582260112059c42906ca0e6c3eb88151d1e11642aa802f0c7a010a058c031243e002203ec6db0dbe01f2056d263190d02ae08e808e814f157487e9038814b04cc00640a381320022006c4050019009601280d2813f06ec7d181be813b42ec027409b86ca101403185e90fd640e204cc08d001601ca000c00123dd024e0008cf681230004570408f80023082046c00118a5022e0008da8811300046dd408780023812042c0011b2902060008d3c80fb0004701407b8002364a03ac001189d01ce0008c3080e300046f1406d80023772032c0011bbd01860008de680bb00046c3405b800234c202bc0011a4d01560008d3a809f00045d9404d8002346a025c00118a901260008d60808b00045e640438002314201ec001181d00ee0008db2807300046dc4037800235f2019c001187d00c60008c4c805f000462b402980022f92013c0011b41008e0008da4804300046d5401d80022fea00dc0011af100560008d228027000404840118002331a007c001172d00260008b78800b1564001cf6f230e0ffa000c003004200240f080050002425c0074001804201e4004801500220ecc004802105c618d400040118012004c01083f9000a02342b88ba71f4a1f6c3fc801b0022106200dc021011a002400280130ae22e9c7d287db0ff21f7c4208055000200740138beb0aaa006c5f887170156008c1e5908a804f0084046800900aa167c000402380120074010808d018100760108079003a00240144021800a004c84b800100260024002802117162e642b8811f170d00861029121118900060098009000a00045f78571212e2ef408f8c5e802701040048005000200741ba8365001e015473c801323f202fc0b9808f044a1044111851f17022aac5bb8e59010a2dc403385eb054a1e245b784ad03fe2dac5ad8df280270024000800f1cf201540208005003a103405f808f118a08947e0822317022aac0098021010a05648038b710c6a2dfc0eb8b6f03fe022200fc5391cae110c0758853008a3b9405b818d10ee00ac1938258800300040028009040a008c0388077002e004c1e383cb020603fc165801f004e0eac1d983ad005e058c06883a3046100be017808d10ba0152017cb9d20522e52013c01f004e00040028f91040a0024017808d01622f72017cb8f1c5a2e3200fc02700460004002820500e2005c03b83cb01fe04cc1e380131f22425c2b880090c36001c4018e370022085400f802f00aa310408f80dc805f0eac1fb90e10b9211542c69281108e212c3cb881f005e469c608922b17f900be609922b17fd007e0048001000a425c01188030022001c013820500e2005c03b83cb01fe04cc7c883f7083200e402680430ff6007c4278294804f000400290970ae2002400e8bed1776047c62e40238002001484b85710012008c03c808d002a024c0898ba68047000400290970ae2002430d80230062001c0138011005e01545e5810701b900be1fb886f0816016404080d1005e438442783ab2385009e0188027004500c60008005212e15c400480150132024a013c001000a425c2b880090c36001c01383ab217e31045e5811301b9009e00480070bd2000400290970ae20fdc30d80330bd2000400290970ae201041fb803108ce009c017918f1c5500ce6208bcb04ce0372018cfad10de35cc051821b200d009e5fe8bc304ce2ea2011c001000a425c2b8801d0075004611b821918b1))) (q (q (ReplayFast.packedGroup 5 0x6c319800702264904022401b800600a4007801900ea00c4027904d016100660028031007a0064001806700e60d94319804b080212942f787e9108e0f1440f800f003e18e409990f5008621bc2c98032803318ec0174005806200140278e45001704a400440058062185c004812303563c2c0144003801600c40018e3d0009000e0058031003200b400283ed009e0094025908b003a157484b8003011d006600280179fc2023200ac5390a91004632e864b0ad6052a006c5e91ea9002e0028fe1001a00ac04384a5002a00441b2800b04ee022200acfe1001a3d5a008cf91001a3f84045400d8016018c2f4800d1f22005c1ba801b011e15c40088019004600548b784290fae20547478459146a02b200cc0110036023c2b880170016006425280550852014401c4019802e006c0478571001a002c109809b0f3e10a47b780568023004400c401b8032004400b8f91001617a420280630256006c36f8055002a1294029401b8dbe005c7c8800d001617a400c840500c603ac0bf801b094a45bc029883901ee008200dc0391f1e008a00bcf91001a006400580170c2e009c01d801104ee129403240179f220064005801b011e0814722911700ee009c02d80170796004403284a5008e044c024401b9f22003400c800b1c8a009c01d801104ee129401b400d9f220d9400580191c8a00441e08079004e006c102911700ee005c1e580470092024c006803a808f03fc052803a8037002c7228365004e0f04047801b1c360f2c01d82b3014a37ea00dce4506ca023c095805a8033006400d804e806f04ac02a401b803604ac047401b8032002c7cf8047009a017401b8429003601ec0158051015d006e00583650032013480787d71d1e3e4488381df0035011e0238019815642c4005840500c60b640928019010a17a47c8801b00be025402e405f8dbe029c267805386ca40f49554051a0721e547b74047823e013a015c08d1fc2071c0088005800a0022008c533004a0044022800b0a66129c0898119011e3f841a9820b0ae2064404080150266003402b4011828600ac2e68011204e0882016c073000a017a015c35f20cd004685a8fce800b00b4008802b000a00c425a852d0886460a016c005002200b425a852d1c8e02ca002c0051d3900b6018802b802200140378079009e06ac83a80be803f12948d1401180161014002807900ea013c0b0801f0062129400881ab1e16068c039803d003a0d9413a401180f200140278161003e00c4096808e800b00140a44003800600f2002c00500e604a40e48030801700940254005801602340028079005a37040088fa50fae1f84892840506ca) (ReplayFast.packedGroup 4 0x10c00280730ab235c400b8009000200a400286ff006a013c003837f0fbe1e7425b86330096000401480050016357c1618feb0079003e16c800b000a003c678801b8106002400bc017000a3d14002800b1c7a487c84b83ef003601cc1b2800b009600f4027801d001e17a403f8013109a1e0403a92850089006e00580c30009006600080288027002c02087dc801f003c0144007884e4a32000c00f011e001484b8009000e001400c807308860004046800f011e0014009804523ae341401e801d058617ac0cc855d1eea42b2009c00f011e001484b80128033003c0478005212e002400c85070212011200cc00f011e001484b8009000f046c02740018002002c3198167000e0164205800f011e081c00283eb0dfe01ac04880410866110406d80a90a8a08d2000c00507d6003c04786ff233201140008571002704240044001800a0fac007808f0dfe4664000400f801e0484004400f800a38f408e804e8007000c009400b8006003a002c031000a013c00580190006003c42680b48033047c0144005803200f400280310036002405181230051006e00c808d000a01cc018801b0aba01a200dc571011e006c09280288037000c046800f014600fc7c89117109a007404780b700890066001800f0082006403a87dd0006003c00c80750062)) (q (ReplayFast.packedGroup 2 0x6400583e91f5a003c0038017001201d404c8045006612b41b383fb007a40fc087809c8023005c0048007000200a404c905500360a24047400f80260062003c019000e005c004808f000a002c6788082800f00141f580910082001c00e80110029001e31c800f000a00040478029039e0004014800f011e) (q (ReplayFast.packedGroup 1 0x8b4117803d002600542d8800100ea00bc386800d134a211c00187970eda48ac3c681e2802b002400582230022001c31f401380160024111804a8013) (ReplayFast.packedGroup 0 0x7011a0014005800f0022002410a82232292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29364 : (runProg 6 (evenMask 217) (s29364,get4 s29364 0) p29364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h22 h38 h68 h78 h85 h88 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1133 88),(R Z5467 u22 22),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u37 Z1972 37),(R (R Z6802 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7806 u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z348 u72 72),Z3881,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1378 91),Z5773,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z6906,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z668 u78 78),Z4432,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1541,Z6064,Z1541,Z1541⟩,⟨Z2417,Z7165,Z2417,Z2417⟩,Z3205⟩,⟨⟨(R u8 Z797 8),Z5198,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1750,(R (R Z6728 u4 4) u68 68),Z1750,Z1750⟩,⟨Z2588,Z7438,Z2588,Z2588⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3755,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1183 88),(R Z5489 u22 22),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2102 121),(R (R (R Z6831 u4 4) u68 68) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2829 u56 56)⟩,⟨⟨Z459,(R Z4196 u22 22),Z459,Z459⟩,⟨(R u27 Z1397 27),Z5861,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2275 108),Z6936,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u14 Z685 14),Z4520,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u27 Z1571 27),Z6258,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,Z7201,Z2449,Z2449⟩,Z3263⟩,⟨⟨Z883,(R Z5324 u22 22),Z883,Z883⟩,⟨Z1812,(R (R Z6746 u4 4) u68 68),Z1812,Z1812⟩,⟨Z2630,(R Z7523 u104 104),Z2630,Z2630⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5529,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2155 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2916 57)⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨Z1446,(R (R Z5973 u4 4) u68 68),Z1446,Z1446⟩,⟨(R u101 Z2317 101),Z6988,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z753,Z4586,Z753,Z753⟩,⟨(R Z1630 u24 24),Z6494,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2488,Z7278,Z2488,Z2488⟩,Z3294⟩,⟨⟨Z935,Z5406,Z935,Z935⟩,⟨(R u37 Z1882 37),(R (R Z6764 u4 4) u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2662,(R Z7625 u85 85),Z2662,Z2662⟩,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3858,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1350,Z5711,Z1350,Z1350⟩,⟨(R Z2195 u44 44),(R (R Z6873 u4 4) u68 68),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4358 u22 22),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u14 Z1506 14),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2378 u78 78),Z7032,(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3181⟩,⟨⟨Z774,Z4664,Z774,Z774⟩,⟨Z1655,(R Z6624 u104 104),Z1655,Z1655⟩,⟨Z2565,(R Z7354 u104 104),Z2565,Z2565⟩,Z3337⟩,⟨⟨(R Z1011 u24 24),(R Z5443 u22 22),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1903 101),(R (R Z6783 u4 4) u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2691 120),(R Z7744 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1137 88),(R Z5472 u22 22),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u101 Z1996 101),(R (R (R Z6807 u4 4) u68 68) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2781 120),(R Z7812 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u8 Z355 8),Z3962,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1382 91),Z5778,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z6914,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u14 Z673 14),Z4448,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R Z1549 u78 78),Z6088,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2429,Z7178,Z2429,Z2429⟩,Z3210⟩,⟨⟨Z822,(R Z5215 u22 22),Z822,Z822⟩,⟨Z1761,(R (R Z6732 u4 4) u68 68),Z1761,Z1761⟩,⟨Z2592,Z7447,Z2592,Z2592⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),(R Z5494 u22 22),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,(R (R Z6836 u4 4) u68 68),Z2135,Z2135⟩,(R u120 Z2838 120)⟩,⟨⟨(R u14 Z478 14),Z4220,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u27 Z1401 27),(R (R Z5955 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2287 37),Z6941,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u14 Z689 14),Z4536,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1586 91),(R Z6318 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2458 u44 44),Z7238,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3268⟩,⟨⟨(R Z909 u22 22),Z5334,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1817,(R (R Z6750 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2642,(R Z7543 u104 104),Z2642,Z2642⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5550,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2159 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z544 91),Z4304,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1470,(R (R (R Z5978 u4 4) u68 68) u85 85),Z1470,Z1470⟩,⟨Z2329,Z6995,Z2329,Z2329⟩,(R u121 Z3143 121)⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨Z1635,Z6520,Z1635,Z1635⟩,⟨(R u121 Z2529 121),Z7296,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3303⟩,⟨⟨(R u27 Z954 27),Z5417,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),(R (R Z6769 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2670 u56 56),Z7693,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3862,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1354,Z5736,Z1354,Z1354⟩,⟨(R u108 Z2203 108),(R (R Z6877 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z603,(R Z4368 u22 22),Z603,Z603⟩,⟨Z1513,(R (R Z6012 u4 4) u68 68),Z1513,Z1513⟩,⟨Z2382,Z7085,Z2382,Z2382⟩,Z3192⟩,⟨⟨(R u14 Z778 14),Z4684,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6714 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2573,Z7364,Z2573,Z2573⟩,Z3384⟩,⟨⟨(R (R Z1015 u4 4) u24 24),(R Z5449 u22 22),(R (R Z1015 u4 4) u24 24),(R (R Z1015 u4 4) u24 24)⟩,⟨(R u101 Z1938 101),(R (R Z6788 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 Z2703 37),Z7755,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,(R Z5476 u22 22),Z1141,Z1141⟩,⟨(R u101 Z2000 101),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u120 Z2792 120),Z7850,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u24 24),Z4084,(R (R u8 (R Z378 u4 4) 8) u24 24),(R (R u8 (R Z378 u4 4) 8) u24 24)⟩,⟨(R u91 Z1387 91),Z5786,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z6922,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u14 Z677 14),Z4472,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u27 Z1554 27),Z6194,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,Z7185,Z2433,Z2433⟩,Z3233⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5313 u22 22),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1773,(R (R Z6737 u4 4) u68 68),Z1773,Z1773⟩,⟨Z2598,Z7455,Z2598,Z2598⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5500 u22 22),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z2143 u44 44),(R (R (R Z6840 u4 4) u68 68) u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,Z2858⟩,⟨⟨Z501,Z4252,Z501,Z501⟩,⟨(R u91 Z1421 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2296 37),Z6948,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3100⟩,⟨⟨(R u14 Z695 14),Z4556,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R u91 Z1596 91),Z6340,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2467 108),(R Z7249 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3276⟩,⟨⟨Z924,Z5379,Z924,Z924⟩,⟨Z1824,(R (R Z6755 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2647,Z7565,Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z5616,Z1329,Z1329⟩,⟨Z2163,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2163,Z2163⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z557 91),(R Z4320 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1494 u85 85),(R (R Z5990 u4 4) u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2341,Z7003,Z2341,Z2341⟩,Z3155⟩,⟨⟨Z763,Z4620,Z763,Z763⟩,⟨Z1644,(R Z6570 u104 104),Z1644,Z1644⟩,⟨Z2547,Z7301,Z2547,Z2547⟩,(R u120 Z3307 120)⟩,⟨⟨(R u91 Z977 91),(R Z5429 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R (R Z6774 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2678 120),Z7720,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z3868,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1358,Z5758,Z1358,Z1358⟩,⟨(R u108 Z2251 108),(R (R Z6881 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z612 u68 68),Z4396,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1527,(R (R Z6022 u4 4) u68 68),Z1527,Z1527⟩,⟨Z2394,(R (R Z7099 u85 85) u104 104),Z2394,Z2394⟩,Z3197⟩,⟨⟨(R u14 Z789 14),Z4704,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2579,Z7385,Z2579,Z2579⟩,Z3433⟩,⟨⟨(R u88 Z1028 88),(R Z5454 u22 22),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1957 u104 104),(R (R Z6792 u4 4) u68 68),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 Z2732 101),(R Z7770 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1173 u24 24),(R Z5481 u22 22),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z6816 u4 4) u68 68) u85 85),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z2804⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),Z5829,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),Z6928,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u14 Z681 14),Z4504,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u27 Z1564 27),Z6216,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2438,Z7193,Z2438,Z2438⟩,Z3258⟩,⟨⟨(R u1 Z836 1),(R Z5319 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1791,(R (R Z6742 u4 4) u68 68),Z1791,Z1791⟩,⟨Z2619,Z7477,Z2619,Z2619⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5507 u22 22),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z2148,(R (R Z6845 u4 4) u68 68),Z2148,Z2148⟩,(R u120 (R u88 Z2898 88) 120)⟩,⟨⟨(R Z508 u78 78),Z4272,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1426 91),(R (R Z5969 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2310 101),(R Z6961 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z745,Z4570,Z745,Z745⟩,⟨Z1622,(R Z6370 u104 104),Z1622,Z1622⟩,⟨(R u108 Z2474 108),(R Z7266 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,(R Z3288 u56 56)⟩,⟨⟨Z931,Z5401,Z931,Z931⟩,⟨(R u108 Z1852 108),(R (R Z6760 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2655,(R (R Z7607 u85 85) u104 104),Z2655,Z2655⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z5662,Z1344,Z1344⟩,⟨Z2188,(R (R Z6869 u4 4) u68 68),Z2188,Z2188⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4336 u22 22),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1500,(R (R Z5996 u4 4) u68 68),Z1500,Z1500⟩,⟨(R Z2350 u38 38),Z7026,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3172⟩,⟨⟨Z770,Z4644,Z770,Z770⟩,⟨(R u88 Z1649 88),Z6586,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2557,Z7347,Z2557,Z2557⟩,Z3321⟩,⟨⟨Z985,(R Z5434 u22 22),Z985,Z985⟩,⟨(R u101 Z1898 101),(R (R Z6778 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2685 120),Z7737,(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3633⟩⟩,⟨⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R u27 Z1371 27),Z5768,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2255 108),Z6890,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨Z1533,Z6044,Z1533,Z1533⟩,⟨Z2406,Z7131,Z2406,Z2406⟩,Z3201⟩,⟨⟨(R u14 Z793 14),Z4732,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R Z1733 u38 38),(R (R (R Z6723 u4 4) u68 68) u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2584,(R Z7403 u104 104),Z2584,Z2584⟩,Z3439⟩,⟨⟨(R Z1065 u22 22),(R Z5463 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u37 Z1962 37),(R (R Z6797 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2748 u85 85),Z7783,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1134 88),(R Z5468 u22 22),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u37 Z1973 37),(R (R Z6803 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7807 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z349 u72 72),Z3883,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1379 91),Z5774,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z6907,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z669 u78 78),Z4436,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1544,Z6080,Z1544,Z1544⟩,⟨Z2418,Z7167,Z2418,Z2418⟩,Z3206⟩,⟨⟨Z809,(R Z5212 u22 22),Z809,Z809⟩,⟨Z1752,(R (R Z6729 u4 4) u68 68),Z1752,Z1752⟩,⟨Z2589,Z7440,Z2589,Z2589⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1184 88),(R Z5491 u22 22),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u121 Z2106 121),(R (R Z6833 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2830 u56 56)⟩,⟨⟨(R u14 Z471 14),Z4204,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u27 Z1398 27),Z5862,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z6937,Z2276,Z2276⟩,Z3074⟩,⟨⟨(R u14 Z686 14),Z4524,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u91 Z1580 91),Z6278,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2450,(R Z7207 u104 104),Z2450,Z2450⟩,Z3264⟩,⟨⟨Z898,(R Z5325 u22 22),Z898,Z898⟩,⟨Z1813,(R (R Z6747 u4 4) u68 68),Z1813,Z1813⟩,⟨Z2632,(R Z7540 u104 104),Z2632,Z2632⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5536,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2156 108),(R (R Z6851 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R (R Z5974 u4 4) u68 68),Z1447,Z1447⟩,⟨(R u101 Z2320 101),Z6990,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z754,Z4588,Z754,Z754⟩,⟨(R Z1631 u24 24),Z6498,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u57 Z2490 57),Z7279,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u120 Z3295 120)⟩,⟨⟨Z936,Z5407,Z936,Z936⟩,⟨(R u37 Z1885 37),(R (R Z6765 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2663,(R Z7631 u85 85),Z2663,Z2663⟩,Z3595⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3859,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1351,Z5712,Z1351,Z1351⟩,⟨(R u108 Z2197 108),(R (R Z6874 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z592,(R Z4360 u22 22),Z592,Z592⟩,⟨Z1507,(R (R Z6006 u4 4) u68 68),Z1507,Z1507⟩,⟨(R Z2379 u78 78),Z7062,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3183⟩,⟨⟨Z775,Z4668,Z775,Z775⟩,⟨Z1659,Z6658,Z1659,Z1659⟩,⟨Z2568,Z7356,Z2568,Z2568⟩,Z3339⟩,⟨⟨(R (R Z1012 u4 4) u24 24),(R Z5444 u22 22),(R (R Z1012 u4 4) u24 24),(R (R Z1012 u4 4) u24 24)⟩,⟨(R u101 Z1904 101),(R (R Z6784 u4 4) u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u120 Z2692 120),(R Z7745 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3718,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1138,(R Z5473 u22 22),Z1138,Z1138⟩,⟨(R u101 Z1997 101),(R (R (R Z6808 u4 4) u68 68) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2784,(R Z7816 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u8 Z357 8),Z4060,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1383 91),Z5780,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z6916,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u14 Z674 14),Z4460,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R Z1550 u78 78),Z6152,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2430,Z7179,Z2430,Z2430⟩,Z3211⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5216 u22 22),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1762,(R (R Z6733 u4 4) u68 68),Z1762,Z1762⟩,⟨Z2593,Z7448,Z2593,Z2593⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1229 88),(R Z5496 u22 22),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2137,(R (R Z6837 u4 4) u68 68),Z2137,Z2137⟩,(R u120 Z2839 120)⟩,⟨⟨Z488,Z4232,Z488,Z488⟩,⟨(R u27 Z1402 27),(R (R Z5956 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2290 37),Z6942,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u108 Z3095 108)⟩,⟨⟨(R u14 Z690 14),Z4544,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u91 Z1590 91),Z6328,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2461 u44 44),Z7239,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3270⟩,⟨⟨Z914,Z5375,Z914,Z914⟩,⟨Z1818,(R (R (R Z6751 u4 4) u68 68) u85 85),Z1818,Z1818⟩,⟨Z2644,(R Z7545 u104 104),Z2644,Z2644⟩,Z3568⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3822,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1307,Z5574,Z1307,Z1307⟩,⟨Z2160,(R (R Z6855 u4 4) u68 68),Z2160,Z2160⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z550 91),Z4308,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1476,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1476,Z1476⟩,⟨Z2332,Z6996,Z2332,Z2332⟩,(R u121 Z3144 121)⟩,⟨⟨Z759,Z4604,Z759,Z759⟩,⟨(R u88 Z1640 88),Z6534,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2537,Z7297,Z2537,Z2537⟩,(R u120 Z3304 120)⟩,⟨⟨(R u91 Z964 91),(R Z5421 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),(R (R Z6770 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2674 120),Z7696,(R u120 Z2674 120),(R u120 Z2674 120)⟩,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3863,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1355,Z5738,Z1355,Z1355⟩,⟨(R u108 Z2205 108),(R (R Z6878 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u108 Z604 108),Z4380,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u14 Z1516 14),(R (R Z6014 u4 4) u68 68),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2388,(R Z7087 u104 104),Z2388,Z2388⟩,Z3193⟩,⟨⟨(R u14 (R u8 Z779 8) 14),Z4688,(R u14 (R u8 Z779 8) 14),(R u14 (R u8 Z779 8) 14)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6715 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2574,(R Z7373 u104 104),Z2574,Z2574⟩,Z3390⟩,⟨⟨(R u88 Z1016 88),(R Z5451 u22 22),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1939 101),(R (R Z6789 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 Z2710 37),Z7756,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1146 u85 85),(R Z5478 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2009 u104 104),(R (R (R Z6813 u4 4) u68 68) u85 85),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u120 Z2794 120),Z7851,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4088,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1388 91),Z5787,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),(R Z6924 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u14 Z678 14),Z4476,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u27 Z1558 27),Z6196,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,Z7187,Z2434,Z2434⟩,Z3234⟩,⟨⟨(R Z828 u72 72),(R Z5315 u22 22),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1786,(R (R Z6738 u4 4) u68 68),Z1786,Z1786⟩,⟨Z2600,(R Z7463 u104 104),Z2600,Z2600⟩,Z3515⟩⟩,⟨⟨⟨Z35,Z3792,Z35,Z35⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5501 u22 22),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u108 Z2144 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u120 (R u88 Z2889 88) 120)⟩,⟨⟨Z505,(R Z4256 u22 22),Z505,Z505⟩,⟨(R u91 Z1422 91),(R (R Z5964 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2299,Z6949,Z2299,Z2299⟩,Z3105⟩,⟨⟨Z724,Z4560,Z724,Z724⟩,⟨(R u91 Z1597 91),Z6358,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2468 108),Z7251,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3277⟩,⟨⟨Z927,Z5380,Z927,Z927⟩,⟨Z1830,(R (R (R Z6756 u4 4) u68 68) u104 104),Z1830,Z1830⟩,⟨Z2649,(R (R Z7589 u85 85) u104 104),Z2649,Z2649⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z5638,Z1330,Z1330⟩,⟨Z2168,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2168,Z2168⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z558 91),(R Z4324 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1495 u85 85),(R (R Z5992 u4 4) u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u14 Z2342 14),(R Z7014 u104 104),(R u14 Z2342 14),(R u14 Z2342 14)⟩,Z3158⟩,⟨⟨Z764,Z4624,Z764,Z764⟩,⟨(R u88 Z1646 88),(R Z6572 u104 104),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2551,Z7303,Z2551,Z2551⟩,(R u120 Z3308 120)⟩,⟨⟨(R u91 Z979 91),(R Z5430 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),(R (R Z6775 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2679 120),Z7721,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3873,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u27 Z1363 27),Z5759,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2252 108),(R (R Z6882 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨Z1528,(R (R Z6024 u4 4) u68 68),Z1528,Z1528⟩,⟨Z2401,(R Z7105 u85 85),Z2401,Z2401⟩,Z3198⟩,⟨⟨(R u14 Z790 14),Z4708,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6720 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2580,Z7386,Z2580,Z2580⟩,Z3434⟩,⟨⟨Z1030,(R Z5459 u22 22),Z1030,Z1030⟩,⟨(R u37 Z1959 37),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2734 101),(R Z7771 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1180 88),(R Z5485 u22 22),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u57 Z2067 57),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2806⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z5841,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2272 108),Z6931,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u14 Z682 14),Z4508,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u27 Z1565 27),Z6238,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2439,(R Z7194 u104 104),Z2439,Z2439⟩,Z3259⟩,⟨⟨(R u65 Z859 65),(R Z5320 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1799,(R (R Z6743 u4 4) u68 68),Z1799,Z1799⟩,⟨Z2623,(R (R Z7493 u85 85) u104 104),Z2623,Z2623⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R Z5508 u22 22),Z1254,Z1254⟩,⟨Z2150,(R (R Z6846 u4 4) u68 68),Z2150,Z2150⟩,(R u120 (R u88 Z2900 88) 120)⟩,⟨⟨Z509,Z4274,Z509,Z509⟩,⟨(R u91 Z1427 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2311 101),(R Z6970 u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z747,Z4572,Z747,Z747⟩,⟨(R Z1627 u24 24),(R Z6372 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2477,(R Z7267 u104 104),Z2477,Z2477⟩,Z3291⟩,⟨⟨Z932,Z5402,Z932,Z932⟩,⟨(R u108 Z1858 108),(R (R Z6761 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2656,(R (R Z7609 u85 85) u104 104),Z2656,Z2656⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3840,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,Z5667,Z1345,Z1345⟩,⟨(R Z2191 u44 44),(R (R Z6870 u4 4) u68 68),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z588 u44 44),(R Z4344 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,(R (R (R Z5997 u4 4) u68 68) u104 104),Z1501,Z1501⟩,⟨Z2367,Z7028,Z2367,Z2367⟩,Z3173⟩,⟨⟨Z771,Z4648,Z771,Z771⟩,⟨(R u88 Z1650 88),(R Z6614 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2558,Z7349,Z2558,Z2558⟩,Z3325⟩,⟨⟨Z989,(R Z5437 u22 22),Z989,Z989⟩,⟨(R u101 Z1899 101),(R (R Z6779 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2686 120),Z7738,(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3878,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u27 Z1372 27),Z5769,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2256 108),Z6891,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z656,Z4419,Z656,Z656⟩,⟨Z1535,Z6046,Z1535,Z1535⟩,⟨Z2407,Z7133,Z2407,Z2407⟩,Z3202⟩,⟨⟨(R u8 Z794 8),(R Z4960 u22 22),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1734 u38 38),(R (R Z6725 u4 4) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2585,Z7408,Z2585,Z2585⟩,Z3449⟩,⟨⟨(R Z1066 u22 22),(R Z5464 u22 22),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u37 Z1969 37),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2753,Z7789,Z2753,Z2753⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1135 88),(R Z5470 u22 22),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u37 Z1974 37),(R (R Z6804 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7809 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3884,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1380 91),Z5776,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2261 108),Z6911,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2978 121)⟩,⟨⟨Z670,Z4440,Z670,Z670⟩,⟨(R Z1547 u78 78),Z6084,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2424,Z7173,Z2424,Z2424⟩,Z3208⟩,⟨⟨Z810,(R Z5213 u22 22),Z810,Z810⟩,⟨Z1759,(R (R Z6730 u4 4) u68 68),Z1759,Z1759⟩,⟨Z2590,Z7442,Z2590,Z2590⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R Z5492 u22 22),Z1193,Z1193⟩,⟨Z2112,(R (R Z6834 u4 4) u68 68),Z2112,Z2112⟩,(R Z2831 u56 56)⟩,⟨⟨(R u14 Z472 14),Z4212,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u27 Z1399 27),(R (R Z5953 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),(R Z6938 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3075 u44 44)⟩,⟨⟨(R u14 Z687 14),Z4528,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u91 Z1584 91),Z6308,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2451,Z7209,Z2451,Z2451⟩,Z3265⟩,⟨⟨(R Z906 u22 22),(R Z5326 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1814,(R (R Z6748 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2639,(R Z7541 u104 104),Z2639,Z2639⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5545,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2157 108),(R (R Z6852 u4 4) u68 68),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z522 27),Z4294,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1455,(R (R Z5975 u4 4) u68 68),Z1455,Z1455⟩,⟨(R u101 Z2322 101),Z6992,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z755,Z4592,Z755,Z755⟩,⟨(R Z1632 u24 24),Z6510,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R u121 Z2516 121),Z7280,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u27 Z941 27),Z5409,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z6766 u4 4) u68 68) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2667,Z7688,Z2667,Z2667⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3860,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1352,Z5714,Z1352,Z1352⟩,⟨(R u108 Z2198 108),(R (R Z6875 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2946⟩,⟨⟨(R u108 Z595 108),(R Z4364 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u14 Z1510 14),(R (R Z6008 u4 4) u68 68),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2380 u78 78),Z7067,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3187⟩,⟨⟨Z776,Z4672,Z776,Z776⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6674,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2570,Z7358,Z2570,Z2570⟩,Z3341⟩,⟨⟨(R Z1013 u4 4),(R Z5445 u22 22),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1936 101),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2697,(R Z7746 u104 104),Z2697,Z2697⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,(R Z5474 u22 22),Z1139,Z1139⟩,⟨(R u101 Z1998 101),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2790 120),(R Z7817 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u8 Z362 8),Z4072,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1384 91),Z5781,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z6917,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u14 Z675 14),Z4464,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R Z1551 u78 78),Z6178,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2431,Z7182,Z2431,Z2431⟩,Z3219⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5219 u22 22),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1763,(R (R Z6734 u4 4) u68 68),Z1763,Z1763⟩,⟨Z2594,Z7449,Z2594,Z2594⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5497 u22 22),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R Z2138 u44 44),(R (R Z6838 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u120 Z2841 120)⟩,⟨⟨Z495,Z4244,Z495,Z495⟩,⟨(R u27 Z1403 27),(R (R Z5958 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6944,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u14 Z691 14),Z4548,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1591 91),Z6332,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2462 108),Z7242,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3271⟩,⟨⟨Z918,Z5376,Z918,Z918⟩,⟨Z1819,(R (R Z6753 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2645,Z7556,Z2645,Z2645⟩,Z3569⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1324,Z5592,Z1324,Z1324⟩,⟨Z2161,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2161,Z2161⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z554 91),Z4312,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1477,(R (R Z5986 u4 4) u68 68),Z1477,Z1477⟩,⟨(R u14 Z2333 14),Z6997,(R u14 Z2333 14),(R u14 Z2333 14)⟩,(R u121 Z3149 121)⟩,⟨⟨Z760,Z4612,Z760,Z760⟩,⟨(R u88 Z1641 88),Z6554,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2541,Z7298,Z2541,Z2541⟩,(R u120 Z3305 120)⟩,⟨⟨(R u91 Z970 91),(R Z5425 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2675,Z7701,Z2675,Z2675⟩,Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3864,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1356,Z5741,Z1356,Z1356⟩,⟨Z2222,(R (R Z6879 u4 4) u68 68),Z2222,Z2222⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z607 108),Z4384,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u14 Z1519 14),(R (R Z6016 u4 4) u68 68),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2389,Z7091,Z2389,Z2389⟩,Z3194⟩,⟨⟨(R u14 Z780 14),Z4692,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6716 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2577,(R Z7375 u104 104),Z2577,Z2577⟩,Z3394⟩,⟨⟨(R u88 Z1022 88),(R Z5452 u22 22),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1940 101),(R (R Z6790 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2714 37),Z7759,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z5479 u22 22),Z1148,Z1148⟩,⟨(R u8 Z2018 8),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u8 Z2018 8),(R u8 Z2018 8)⟩,Z2796⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1389 91),Z5788,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),Z6926,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u14 Z679 14),Z4480,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u27 Z1559 27),Z6209,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z7191,Z2435,Z2435⟩,Z3236⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5317 u22 22),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1787,(R (R Z6739 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2616,(R Z7465 u104 104),Z2616,Z2616⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5502 u22 22),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u108 Z2145 108),(R (R Z6843 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u120 (R u88 Z2892 88) 120)⟩,⟨⟨(R Z506 u78 78),Z4260,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1423 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2304 101),Z6956,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z728,Z4564,Z728,Z728⟩,⟨(R u91 Z1598 91),Z6362,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2471,Z7253,Z2471,Z2471⟩,Z3280⟩,⟨⟨Z929,Z5381,Z929,Z929⟩,⟨(R u108 Z1846 108),(R (R Z6758 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2650,(R Z7596 u85 85),Z2650,Z2650⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1331,Z5641,Z1331,Z1331⟩,⟨Z2170,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2170,Z2170⟩,(R u121 Z2938 121)⟩,⟨⟨Z560,(R Z4328 u22 22),Z560,Z560⟩,⟨Z1496,(R (R Z5993 u4 4) u68 68),Z1496,Z1496⟩,⟨(R u14 Z2345 14),Z7022,(R u14 Z2345 14),(R u14 Z2345 14)⟩,Z3160⟩,⟨⟨Z765,Z4628,Z765,Z765⟩,⟨(R u88 Z1647 88),Z6578,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2553,(R Z7312 u104 104),Z2553,Z2553⟩,(R u120 Z3310 120)⟩,⟨⟨(R u91 Z980 91),(R Z5431 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),(R (R Z6776 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2680 120),(R Z7733 u104 104),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3620⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3874,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u27 Z1364 27),Z5760,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2253 108),(R (R Z6883 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u14 Z621 14),Z4404,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨Z1530,(R (R Z6026 u4 4) u68 68),Z1530,Z1530⟩,⟨Z2403,Z7128,Z2403,Z2403⟩,Z3199⟩,⟨⟨(R u14 (R u8 Z791 8) 14),Z4724,(R u14 (R u8 Z791 8) 14),(R u14 (R u8 Z791 8) 14)⟩,⟨Z1712,(R (R Z6721 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2581,Z7400,Z2581,Z2581⟩,Z3436⟩,⟨⟨(R u88 Z1033 88),(R Z5461 u22 22),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1960 37),(R (R Z6795 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2738 101),(R Z7773 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3752,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1181 88),(R Z5487 u22 22),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u57 Z2070 57),(R (R Z6829 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2824⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5854,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2273 108),(R Z6933 u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u14 Z683 14),Z4512,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u27 Z1566 27),Z6254,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,Z7196,Z2443,Z2443⟩,Z3260⟩,⟨⟨(R u65 Z866 65),(R Z5321 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1801,(R (R Z6744 u4 4) u68 68),Z1801,Z1801⟩,⟨Z2624,Z7512,Z2624,Z2624⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5515,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2152,(R (R Z6847 u4 4) u68 68),Z2152,Z2152⟩,(R u120 (R u88 Z2903 88) 120)⟩,⟨⟨(R Z510 u78 78),Z4276,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1428 91),(R (R Z5971 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2313 101),Z6982,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z751,Z4580,Z751,Z751⟩,⟨(R Z1628 u24 24),(R Z6406 u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u108 Z2480 108),(R Z7269 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R u120 Z3292 120)⟩,⟨⟨Z933,Z5403,Z933,Z933⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6762 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2657,(R (R Z7611 u85 85) u104 104),Z2657,Z2657⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z5671,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R (R Z6871 u4 4) u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4348 u22 22),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u14 Z1503 14),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨Z2376,Z7029,Z2376,Z2376⟩,Z3174⟩,⟨⟨Z772,Z4652,Z772,Z772⟩,⟨Z1651,(R Z6616 u104 104),Z1651,Z1651⟩,⟨Z2560,Z7350,Z2560,Z2560⟩,Z3326⟩,⟨⟨Z1004,(R Z5438 u22 22),Z1004,Z1004⟩,⟨(R u101 Z1901 101),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2688,(R Z7742 u104 104),Z2688,Z2688⟩,Z3637⟩⟩,⟨⟨⟨Z326,Z3879,Z326,Z326⟩,⟨(R u27 Z1374 27),Z5771,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2257 108),Z6901,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z665 u78 78),Z4424,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1537,Z6048,Z1537,Z1537⟩,⟨Z2414,Z7134,Z2414,Z2414⟩,Z3203⟩,⟨⟨(R u8 Z795 8),Z5020,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1735 u38 38),(R (R Z6726 u4 4) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2586,(R (R Z7415 u85 85) u104 104),Z2586,Z2586⟩,Z3456⟩,⟨⟨(R Z1067 u22 22),(R Z5465 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u37 Z1970 37),(R (R Z6800 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7791,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3715,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1136 88),(R Z5471 u22 22),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u101 Z1995 101),(R (R Z6805 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2780 120),(R Z7810 u104 104),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z352,Z3891,Z352,Z352⟩,⟨(R u91 Z1381 91),Z5777,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2262 108),Z6913,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u14 Z672 14),Z4444,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1548,Z6086,Z1548,Z1548⟩,⟨Z2427,Z7177,Z2427,Z2427⟩,Z3209⟩,⟨⟨Z813,(R Z5214 u22 22),Z813,Z813⟩,⟨Z1760,(R (R Z6731 u4 4) u68 68),Z1760,Z1760⟩,⟨Z2591,(R Z7445 u104 104),Z2591,Z2591⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1194,(R Z5493 u22 22),Z1194,Z1194⟩,⟨Z2117,(R (R Z6835 u4 4) u68 68),Z2117,Z2117⟩,(R u120 Z2837 120)⟩,⟨⟨Z475,Z4216,Z475,Z475⟩,⟨(R u27 Z1400 27),(R (R Z5954 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),Z6940,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u14 Z688 14),Z4532,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u91 Z1585 91),Z6312,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2455,(R (R Z7219 u85 85) u104 104),Z2455,Z2455⟩,Z3267⟩,⟨⟨(R Z908 u22 22),Z5330,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1815,(R (R Z6749 u4 4) u68 68),Z1815,Z1815⟩,⟨Z2641,(R Z7542 u104 104),Z2641,Z2641⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5546,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2158 108),(R (R Z6853 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z531 27),Z4296,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1467,(R (R Z5976 u4 4) u68 68),Z1467,Z1467⟩,⟨Z2325,(R Z6993 u104 104),Z2325,Z2325⟩,(R u121 Z3142 121)⟩,⟨⟨Z757,Z4596,Z757,Z757⟩,⟨(R u88 Z1634 88),Z6512,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2525 121),Z7282,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u120 Z3301 120)⟩,⟨⟨(R u27 Z945 27),Z5415,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),(R (R Z6768 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2668 u56 56),Z7691,(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3861,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1353,Z5716,Z1353,Z1353⟩,⟨(R u108 Z2201 108),(R (R Z6876 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z598 108),(R Z4367 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u14 Z1512 14),(R (R Z6010 u4 4) u68 68),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R Z2381 u78 78),Z7071,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3188⟩,⟨⟨Z777,Z4676,Z777,Z777⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6713 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2571,(R Z7362 u104 104),Z2571,Z2571⟩,Z3382⟩,⟨⟨(R (R Z1014 u4 4) u24 24),(R Z5448 u22 22),(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u101 Z1937 101),(R (R Z6787 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2700,(R Z7747 u104 104),Z2700,Z2700⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1140,(R Z5475 u22 22),Z1140,Z1140⟩,⟨(R u101 Z1999 101),(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2791 120),Z7841,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u8 Z368 8),Z4080,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1385 91),Z5782,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z6921,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u14 Z676 14),Z4468,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1552 u78 78),Z6180,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2432,Z7184,Z2432,Z2432⟩,Z3221⟩,⟨⟨(R Z826 u78 78),(R Z5221 u22 22),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1765,(R (R (R Z6735 u4 4) u68 68) u85 85),Z1765,Z1765⟩,⟨Z2597,Z7450,Z2597,Z2597⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5498 u22 22),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2140 u44 44),(R (R Z6839 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2845⟩,⟨⟨Z499,Z4248,Z499,Z499⟩,⟨(R u27 Z1404 27),(R (R Z5960 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),Z6945,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u14 Z694 14),Z4552,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u91 Z1592 91),Z6336,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2465,Z7244,Z2465,Z2465⟩,Z3274⟩,⟨⟨Z920,Z5377,Z920,Z920⟩,⟨Z1821,(R (R Z6754 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2646,Z7563,Z2646,Z2646⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3824,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,Z5612,Z1327,Z1327⟩,⟨Z2162,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2162,Z2162⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z555 91),(R Z4316 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1483,(R (R Z5988 u4 4) u68 68),Z1483,Z1483⟩,⟨(R u14 Z2336 14),Z6999,(R u14 Z2336 14),(R u14 Z2336 14)⟩,(R u121 Z3150 121)⟩,⟨⟨Z761,Z4616,Z761,Z761⟩,⟨(R u88 Z1643 88),Z6556,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2544,(R Z7299 u104 104),Z2544,Z2544⟩,Z3306⟩,⟨⟨(R u91 Z971 91),(R Z5428 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),(R (R Z6773 u4 4) u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2676,Z7719,Z2676,Z2676⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1357,Z5742,Z1357,Z1357⟩,⟨(R u108 Z2250 108),(R (R Z6880 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u108 Z610 108),Z4388,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1522 u22 22),(R (R Z6018 u4 4) u68 68),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2392,Z7092,Z2392,Z2392⟩,Z3196⟩,⟨⟨(R u8 Z785 8),Z4700,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6717 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2578,Z7383,Z2578,Z2578⟩,Z3432⟩,⟨⟨(R u88 Z1026 88),(R Z5453 u22 22),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1941 101),(R (R Z6791 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2716 37),Z7765,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1164,(R Z5480 u22 22),Z1164,Z1164⟩,⟨(R u8 Z2029 8),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u8 Z2029 8),(R u8 Z2029 8)⟩,Z2797⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),Z5802,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),Z6927,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u14 Z680 14),Z4488,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u27 Z1560 27),Z6211,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,Z7192,Z2437,Z2437⟩,Z3245⟩,⟨⟨Z830,(R Z5318 u22 22),Z830,Z830⟩,⟨Z1788,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1788,Z1788⟩,⟨Z2618,Z7475,Z2618,Z2618⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z5506 u22 22),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u108 Z2147 108),(R (R Z6844 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u120 (R u88 Z2894 88) 120)⟩,⟨⟨(R Z507 u78 78),Z4264,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1424 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2307 101),Z6958,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z739,Z4568,Z739,Z739⟩,⟨Z1606,Z6366,Z1606,Z1606⟩,⟨(R u108 Z2473 108),Z7259,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3283⟩,⟨⟨Z930,Z5397,Z930,Z930⟩,⟨Z1847,(R (R Z6759 u4 4) u68 68),Z1847,Z1847⟩,⟨Z2651,(R Z7604 u85 85),Z2651,Z2651⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1332,Z5642,Z1332,Z1332⟩,⟨Z2181,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2181,Z2181⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z586 u4 4),(R Z4332 u22 22),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1499 u85 85),(R (R Z5994 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u14 Z2348 14),Z7023,(R u14 Z2348 14),(R u14 Z2348 14)⟩,Z3170⟩,⟨⟨Z768,Z4640,Z768,Z768⟩,⟨Z1648,Z6584,Z1648,Z1648⟩,⟨Z2554,Z7343,Z2554,Z2554⟩,Z3313⟩,⟨⟨(R u91 Z982 91),(R Z5432 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1897 101),(R (R Z6777 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2684 120),Z7735,(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z3875,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u27 Z1365 27),Z5763,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),(R Z6888 u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u14 Z628 14),Z4412,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨Z1531,(R (R Z6028 u4 4) u68 68),Z1531,Z1531⟩,⟨Z2404,(R Z7129 u104 104),Z2404,Z2404⟩,Z3200⟩,⟨⟨(R u14 (R u8 Z792 8) 14),Z4728,(R u14 (R u8 Z792 8) 14),(R u14 (R u8 Z792 8) 14)⟩,⟨Z1726,(R (R Z6722 u4 4) u68 68),Z1726,Z1726⟩,⟨Z2583,Z7401,Z2583,Z2583⟩,Z3437⟩,⟨⟨(R Z1039 u68 68),(R Z5462 u22 22),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1961 37),(R (R Z6796 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2740 101),(R Z7774 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1182 88),(R Z5488 u22 22),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u57 Z2076 57),(R (R Z6830 u4 4) u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z2827 u56 56)⟩,⟨⟨Z455,Z4192,Z455,Z455⟩,⟨(R u27 Z1396 27),Z5860,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2274 108),Z6935,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3052⟩,⟨⟨(R u14 Z684 14),Z4516,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u27 Z1570 27),Z6256,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2444,Z7198,Z2444,Z2444⟩,Z3262⟩,⟨⟨(R Z878 u85 85),(R Z5322 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1811,(R (R Z6745 u4 4) u68 68),Z1811,Z1811⟩,⟨Z2626,Z7516,Z2626,Z2626⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5526,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2154 108),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u120 (R Z2906 u104 104) 120)⟩,⟨⟨(R Z511 u78 78),Z4280,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1429 91),(R (R Z5972 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2316 101),Z6986,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z752,Z4584,Z752,Z752⟩,⟨Z1629,(R (R Z6417 u85 85) u104 104),Z1629,Z1629⟩,⟨(R Z2485 u104 104),(R Z7270 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3293⟩,⟨⟨Z934,Z5405,Z934,Z934⟩,⟨(R u37 Z1880 37),(R (R Z6763 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2661,(R Z7622 u85 85),Z2661,Z2661⟩,Z3591⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3854,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1349,Z5693,Z1349,Z1349⟩,⟨(R Z2194 u44 44),(R (R Z6872 u4 4) u68 68),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4352 u22 22),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1504,(R (R (R Z5999 u4 4) u68 68) u104 104),Z1504,Z1504⟩,⟨(R Z2377 u78 78),Z7031,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3178⟩,⟨⟨Z773,Z4656,Z773,Z773⟩,⟨(R u88 Z1652 88),(R Z6622 u104 104),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2563,Z7351,Z2563,Z2563⟩,Z3331⟩,⟨⟨(R (R Z1010 u4 4) u24 24),(R Z5441 u22 22),(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u101 Z1902 101),(R (R Z6782 u4 4) u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2690 120),(R Z7743 u104 104),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3639⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3880,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u27 Z1377 27),Z5772,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z6902,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z666 u78 78),Z4428,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1539,Z6060,Z1539,Z1539⟩,⟨Z2415,Z7135,Z2415,Z2415⟩,Z3204⟩,⟨⟨Z796,(R Z5193 u22 22),Z796,Z796⟩,⟨(R Z1737 u38 38),(R (R Z6727 u4 4) u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2587,Z7434,Z2587,Z2587⟩,Z3465⟩,⟨⟨(R u88 Z1132 88),(R Z5466 u22 22),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u37 Z1971 37),(R (R Z6801 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7804 u104 104),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29364 ok29364)
