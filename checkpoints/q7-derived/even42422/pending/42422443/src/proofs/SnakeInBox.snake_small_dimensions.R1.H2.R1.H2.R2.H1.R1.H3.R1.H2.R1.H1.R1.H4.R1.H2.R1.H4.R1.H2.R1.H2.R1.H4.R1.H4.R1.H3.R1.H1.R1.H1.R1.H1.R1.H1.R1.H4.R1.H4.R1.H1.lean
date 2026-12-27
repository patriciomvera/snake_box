import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s27903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 57349) (lf 57349)) (node (lf 1026919682362589316) (lf 9371729710346070769708) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 6912925767) (lf 7674512142180183867400) (lf 6912925767) (lf 6912925767)) (node (lf 132507057856689) (lf 1071964473789366298) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1215997190170861574) (lf 102265185058846) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4228259887) (lf 9150666050922397696102) (lf 4228259887) (lf 4228259887)) (node (lf 53332555767837) (lf 84671790792716) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259417144) (lf 108863462883376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 990890333842407438) (lf 1515671) (lf 1515671)) (node (lf 15638241507) (lf 8191020979543525720078) (lf 15638241507) (lf 15638241507)) (node (lf 70927023743041) (lf 17181474944) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 34636831121423) (lf 9297996768450533867548) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971885) (lf 1071960077420576828) (lf 139100905971885) (lf 139100905971885)) (node (lf 1941613) (lf 7305604288900155785236) (lf 1941613) (lf 1941613)) (lf 3326241))) (node (node (node (lf 89070240841860) (lf 3449251) (lf 89070240841860) (lf 89070240841860)) (node (lf 57727649128457) (lf 9372062976718496792620) (lf 57727649128457) (lf 57727649128457)) (node (lf 1827015) (lf 882808890184925192) (lf 1827015) (lf 1827015)) (node (lf 111830139851395718072385586) (lf 130852219371546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 936847137911209992) (lf 62125695688749) (lf 62125695688749)) (node (lf 138553297895580) (lf 8707655913298387664908) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889492541) (lf 140749300564016) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143888236557) (lf 131956831289446) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 1062947928283119636) (lf 8120705081) (lf 8120705081)) (node (lf 61029942616135) (lf 882802293517713422) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358904033) (lf 120959567364166) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8191210140077751713934) (lf 8486529180390187106332) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 990900781685899334) (lf 8523341871) (lf 8523341871)) (node (lf 131957302001836) (lf 8117414150532183326740) (lf 131957302001836) (lf 131957302001836)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3309953) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289417) (lf 9298276001523035996206) (lf 128104984289417) (lf 128104984289417)) (node (lf 1744981) (lf 8117504215927661133832) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 8560136014899087638560) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 136350985551916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607919) (lf 1112473779751305228) (lf 132504104607919) (lf 132504104607919)) (node (lf 70925010329693) (lf 7674737324360576057356) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104664527037) (lf 8560181066288524214332) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237020685) (lf 8412426952121298173980) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 107764153319456) (lf 105016045559963) (lf 105016045559963)) (node (lf 7584161895) (lf 1071964472984059918) (lf 7584161895) (lf 7584161895)) (node (lf 9482770504547611443392) (lf 129756331606096) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 106113677893785) (lf 8486285987109820284958) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567457) (lf 15570231400) (lf 70922862567457) (lf 70922862567457)) (node (lf 70926084202605) (lf 8560226080294565445652) (lf 70926084202605) (lf 70926084202605)) (lf 3547567))) (node (node (node (lf 83572078723204) (lf 94568469331996) (lf 83572078723204) (lf 83572078723204)) (node (lf 33538393350157) (lf 9150666030031676768320) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553951430) (lf 7305550241306580729868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549845) (lf 130852622024736) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 138550545711156) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 1112511163147206668) (lf 1466531) (lf 1466531)) (node (lf 141302345375905) (lf 129751768203276) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985919) (lf 999907982081507398) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 121506840682645) (lf 8412490002516081475612) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 936845487502917680) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608659625) (lf 120955809267726) (lf 128108608659625) (lf 128108608659625)) (node (lf 3326223) (lf 130856782774366) (lf 3326223) (lf 3326223))) (node (node (lf 15369314467) (lf 8265006128515753967656) (lf 15369314467) (lf 15369314467)) (node (lf 141300197695665) (lf 1153049059969204328) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084153393) (lf 882802294323019802) (lf 70926084153393) (lf 70926084153393)) (lf 3195229)))) (node (node (node (node (lf 155655) (lf 3211631) (lf 155655) (lf 155655)) (node (lf 3154452519) (lf 8855392013067104190508) (lf 3154452519) (lf 3154452519)) (node (lf 5436399625) (lf 8781316786604770230280) (lf 5436399625) (lf 5436399625)) (node (lf 141303419314385) (lf 8560181047596826542106) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1215997190170861574) (lf 123155906297886) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7449468943) (lf 9372063014101892137072) (lf 7449468943) (lf 7449468943)) (node (lf 12839366271999406669852) (lf 6936696424625011425292) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1121531563521933496) (lf 8707755012281399296048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404368998033204142098) (lf 131955757547606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1466519) (lf 1062947927880466446) (lf 1466519) (lf 1466519)) (node (lf 130307766132933) (lf 882790198889627662) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889590849) (lf 1153042464040288348) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88521357615247) (lf 8412670146501176623132) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 1605811) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68726792429613) (lf 882793497827213332) (lf 68726792429613) (lf 68726792429613)) (lf 3522857))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 11879653543) (lf 9297969756748374245422) (lf 11879653543) (lf 11879653543)) (node (lf 1826959) (lf 8707709954294892953608) (lf 1826959) (lf 1826959)) (node (lf 2007251) (lf 8560289133987883630618) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 138549740404776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695672361) (lf 9127780360) (lf 62125695672361) (lf 62125695672361)) (node (lf 69825498701911) (lf 103363488743436) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419804) (lf 8560289146082511536176) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537051025429) (lf 138554572243056) (lf 33537051025429) (lf 33537051025429)) (node (lf 12416622745) (lf 846775146571595802) (lf 12416622745) (lf 12416622745)) (node (lf 128108608643271) (lf 882808890587578382) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751841) (lf 130855172161606) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 53330676293663) (lf 9371972895929856196636) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 1062958375723958342) (lf 12953575583) (lf 12953575583)) (node (lf 1957999) (lf 13154549780) (lf 1957999) (lf 1957999)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 16107044931) (lf 9597689991) (lf 9597689991)) (node (lf 1342104577880981538) (lf 8855301948771138011194) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 121510330785941) (lf 120955406614536) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 13154648096) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309060) (lf 102266258800686) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 1112485874379390988) (lf 132504104607913) (lf 132504104607913)) (node (lf 70925010329633) (lf 8560181039900245147660) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513900345131196) (lf 122058407919676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521223397525) (lf 6862945485923151052828) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004373065261234) (lf 12013797408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7047274537) (lf 8117459183229922230286) (lf 7047274537) (lf 7047274537)) (node (lf 3547567) (lf 8707854109065387671632) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649816) (lf 6641611585233067819048) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691421873) (lf 15973376110) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129856913489) (lf 127553281785876) (lf 62129856913489) (lf 62129856913489)) (lf 3162443))) (node (node (node (lf 92369178402948) (lf 105563585773596) (lf 92369178402948) (lf 92369178402948)) (node (lf 12685025453) (lf 9372062987713613070400) (lf 12685025453) (lf 12685025453)) (node (lf 6376104027) (lf 5682263784414951669772) (lf 6376104027) (lf 6376104027)) (node (lf 16443416757) (lf 8781650066171335786528) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122774184073) (lf 125356808634426) (lf 84122774184073) (lf 84122774184073)) (node (lf 93091568025198314593337364) (lf 1112518859728715788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1153045214564843680) (lf 8560280119092047478796) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445881521099733975230) (lf 13960249424) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386137229) (lf 9371720694350722990108) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 999897535378866224) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388457) (lf 130851414065166) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277077) (lf 140753058660456) (lf 3277077) (lf 3277077))) (node (node (lf 12148121769) (lf 9298167911833444024360) (lf 12148121769) (lf 12148121769)) (node (lf 9445602264933595545776) (lf 1153051258992459884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507192107241) (lf 8117360110635189665818) (lf 132507192107241) (lf 132507192107241)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 11745435815) (lf 9371909854331165917228) (lf 11745435815) (lf 11745435815)) (node (lf 745539) (lf 8707556831907562078216) (lf 745539) (lf 745539)) (node (lf 9445818464107210014928) (lf 8117504225823265783834) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10134659219) (lf 138549069316126) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410598) (lf 806225706286743560) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 139103322218709) (lf 8560009903114404757516) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 8191291214212866113584) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (node (lf 1368215) (lf 846775146168942612) (lf 1368215) (lf 1368215)) (node (lf 15638241477) (lf 8191048001141289992206) (lf 15638241477) (lf 15638241477)) (node (lf 70926621089889) (lf 1071984267817238632) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 122606352326799) (lf 9371900838335818137628) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808193998979228) (lf 129755526881388) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788191944845590572) (lf 8707583860102396117012) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 8486367060699206123566) (lf 128104447402121) (lf 128104447402121)) (node (lf 184725470445649) (lf 990899679288590344) (lf 184725470445649) (lf 184725470445649)) (node (lf 2023603) (lf 882802294725672992) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 102266124582956) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124826914795126824) (lf 1044933528968298504) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 69825364451359) (lf 936856484028481548) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224768221) (lf 13154877500) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51131384569883) (lf 139654889193596) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711688377) (lf 16577151002) (lf 16711688377) (lf 16711688377)) (node (lf 9076870068535266164902) (lf 8781496933888400261134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224555201) (lf 8560289158177139441734) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10625756967207516225564) (lf 9372026939125384740892) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 13959618640) (lf 17114325179) (lf 17114325179)) (node (lf 13503521126143666995246) (lf 1071964473386713108) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965370914) (lf 8486457139288823463994) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 134705007206549) (lf 130851011411976) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564565) (lf 1071964474192019488) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671562903) (lf 131953073193006) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880044) (lf 891789696731340812) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12987084341976450695200) (lf 8191291194421656813580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872510601273245884) (lf 140750105870396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86322065875085) (lf 8486258964412544385052) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 1112518861070893088) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121032805) (lf 8781541969884674048014) (lf 8121032805) (lf 8121032805)) (node (lf 3244301) (lf 8781713142954398154832) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880453062808) (lf 9150368779262130241576) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744817) (lf 1044956071842349148) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856716849) (lf 8560280123490093989908) (lf 62129856716849) (lf 62129856716849)) (lf 3342667))) (node (node (node (lf 147337511141389) (lf 131951865233436) (lf 147337511141389) (lf 147337511141389)) (node (lf 130304812916909) (lf 9298240000213807661152) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376087635) (lf 8117234002149041668108) (lf 6376087635) (lf 6376087635)) (node (lf 2040055) (lf 891820490170613808) (lf 2040055) (lf 2040055))) (node (node (lf 101715094446217) (lf 138550948364346) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058197) (lf 806232303759261710) (lf 12685058197) (lf 12685058197)) (node (lf 15504007331) (lf 8781695091172493295628) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 1062963874422947920) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6936696433977169445004) (lf 8264925057125391384604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665325) (lf 107764757454908) (lf 103916399665325) (lf 103916399665325)) (node (lf 1117020816129425576) (lf 8560289127390813863950) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3195163) (lf 8560289170271767347292) (lf 3195163) (lf 3195163))) (node (node (lf 15369314437) (lf 8855473075661373751336) (lf 15369314437) (lf 15369314437)) (node (lf 9445602263833815416992) (lf 76974940848136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141303419363561) (lf 8117414153830718210074) (lf 141303419363561) (lf 141303419363561)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 9371954890327439704108) (lf 11745419399) (lf 11745419399)) (node (lf 1712327) (lf 7674638242969750470664) (lf 1712327) (lf 1712327)) (node (lf 9445818464106941382832) (lf 120956614574106) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 846775145363636232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138553499295956) (lf 96766418878476) (lf 138553499295956) (lf 138553499295956)) (node (lf 17114816699) (lf 122057602613296) (lf 17114816699) (lf 17114816699))) (node (node (lf 102265051635858) (lf 126459138850916) (lf 102265051635858) (lf 102265051635858)) (node (lf 3825639465) (lf 1112497969544347668) (lf 3825639465) (lf 3825639465)) (node (lf 16443547845) (lf 882793497424560142) (lf 16443547845) (lf 16443547845)) (node (lf 116061638510497148122693696) (lf 114362497499206) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8191075032088930599054) (lf 8855446047466539712540) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 13288128563) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091565) (lf 96766955749396) (lf 139104396091565) (lf 139104396091565)) (lf 3309873))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 12416524425) (lf 9150620984139798331438) (lf 12416524425) (lf 12416524425)) (node (lf 14430150867) (lf 7674737322161552801800) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8191147090228696973344) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 123156845821996) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783085) (lf 1153019920025387016) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862871) (lf 1044942875085570060) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224653533) (lf 1071964476071067708) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537319477261) (lf 6862900449926877265948) (lf 33537319477261) (lf 33537319477261)) (node (lf 9150449853405299277976) (lf 1112511164086730778) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66527500755045) (lf 990899679691243534) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303419248833) (lf 9445795924111591833670) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 123705863954589) (lf 7822176178857304195102) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 14765416540) (lf 1581121) (lf 1581121)) (node (lf 16175194287) (lf 8707754996888236507156) (lf 16175194287) (lf 16175194287)) (lf 3375425))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 9298167925027583557696) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 8707854069482969071624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 120957017227296) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 102266661453876) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 12013633548) (lf 483379) (lf 483379)) (node (lf 141302345490593) (lf 9445669791436188024844) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 8781695117560772362300) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 121506572230797) (lf 6420241642551826022428) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 107764153450544) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642281) (lf 8191291195521168441358) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162383) (lf 130856648556636) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 9297969753449839362088) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 1153057309192093790) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926084186193) (lf 7674566195271317061658) (lf 70926084186193) (lf 70926084186193)) (lf 3293521))) (node (node (node (lf 11543879812) (lf 92369580261406) (lf 11543879812) (lf 11543879812)) (node (lf 15906218125) (lf 9372081019704308629600) (lf 15906218125) (lf 15906218125)) (node (lf 68725987057755) (lf 5903651734897633214476) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872528070710259515496) (lf 999906881227702320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 828750302635278484) (lf 131954281152576) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 107764153171982) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 13134604257418583777378) (lf 882786900354695182) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023808625) (lf 14899773534) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1302559) (lf 8264979100320919928860) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 990895284127760444) (lf 106115557138589) (lf 106115557138589)) (node (lf 8255283307) (lf 9445777878926756741134) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 8781713156148537688168) (lf 3490077) (lf 3490077))) (node (node (lf 15369412741) (lf 9372080988917983051816) (lf 15369412741) (lf 15369412741)) (node (lf 15302434948) (lf 7674485120582419595272) (lf 15302434948) (lf 15302434948)) (node (lf 141303419363505) (lf 13154598938) (lf 141303419363505) (lf 141303419363505)) (lf 3408231))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 155653) (lf 155653)) (node (lf 1026919682631024772) (lf 8855247897879028072492) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 12027736550504384708614) (lf 81372987424776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141303419347153) (lf 7674737332057157451802) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 148436083138566) (lf 105563719991326) (lf 148436083138566) (lf 148436083138566)) (node (lf 3288719375) (lf 9372026979807314968678) (lf 3288719375) (lf 3288719375)) (node (lf 68725987057693) (lf 8117261023746805940236) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284712) (lf 8117459201921619902512) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 32437673631771) (lf 131955623329876) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 999897533097164814) (lf 2023609) (lf 2023609)) (node (lf 15906676963) (lf 8559955861018387841038) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 1044956072983199836) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 52229017165839) (lf 9371783744745506291740) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971869) (lf 108864805953606) (lf 139100905971869) (lf 139100905971869)) (node (lf 68727060930667) (lf 7674539170375017906196) (lf 68727060930667) (lf 68727060930667)) (lf 3375401))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848227366) (lf 6862999539014284247086) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1958087) (lf 103363220307976) (lf 1958087) (lf 1958087)) (node (lf 2023669) (lf 140747824168986) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 126455112319016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 936823497270362120) (lf 35737416622121) (lf 35737416622121)) (node (lf 1826911) (lf 8781442889593360089100) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 8191345257408394657840) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537319477275) (lf 136354877866086) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639529) (lf 1071955127537877012) (lf 8120639529) (lf 8120639529)) (node (lf 108203214782563847118798886) (lf 7305703364793423233038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358904001) (lf 122059079008326) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1318945) (lf 8855464061865049227292) (lf 1318945) (lf 1318945)) (node (lf 8523341855) (lf 1112510067527876678) (lf 8523341855) (lf 8523341855)) (node (lf 138554573168812) (lf 8560136008302017871892) (lf 138554573168812) (lf 138554573168812)) (lf 3473717))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 8855301945472603127860) (lf 128105521160329) (lf 128105521160329)) (node (lf 1531287651155091538) (lf 8560226073697495678984) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8389599349) (lf 8707709967489032486944) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822230220957885309074) (lf 138550008840236) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 806232303625043980) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332690051105) (lf 108861046964236) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104664395965) (lf 8781541995173441486908) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569877) (lf 9297870667660967264284) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001528627387) (lf 891811143248035872) (lf 138001528627387) (lf 138001528627387)) (node (lf 62129454243881) (lf 1153029266276876302) (lf 62129454243881) (lf 62129454243881)) (node (lf 9482761497348356702400) (lf 130855843250256) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 123705863938201) (lf 8265006123018195828766) (lf 123705863938201) (lf 123705863938201)) (node (lf 70922862469153) (lf 16577790056) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129856946257) (lf 8707800032884510294036) (lf 62129856946257) (lf 62129856946257)) (lf 3162439))) (node (node (node (lf 92368171745412) (lf 95667980976156) (lf 92368171745412) (lf 92368171745412)) (node (lf 59927477755949) (lf 9298239982621621616704) (lf 59927477755949) (lf 59927477755949)) (node (lf 1108007568553951382) (lf 7674485122781442850828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 8560280130087163756576) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619751945) (lf 105565599039546) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466515) (lf 1044933529236733964) (lf 1466515) (lf 1466515)) (node (lf 1153045214564942032) (lf 130851279847436) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358887647) (lf 1044943978355294278) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103914654638221) (lf 8855211860285916020764) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 12013928496) (lf 35738221977645) (lf 35738221977645)) (node (lf 132506789404841) (lf 122055320911886) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178773) (lf 140752387571806) (lf 3178773) (lf 3178773))) (node (node (lf 12148121763) (lf 9150449844055423057960) (lf 12148121763) (lf 12148121763)) (node (lf 141300197695649) (lf 1153057309863182440) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454063665) (lf 7305703371390492999706) (lf 62129454063665) (lf 62129454063665)) (lf 3277149)))) (node (node (node (node (lf 286727) (lf 3285391) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 9298113870836938735660) (lf 6912548903) (lf 6912548903)) (node (lf 7047012361) (lf 84671522357256) (lf 7047012361) (lf 7047012361)) (node (lf 141303419314353) (lf 8707755000186771390490) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 95668115988614) (lf 126454441230366) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221927) (lf 9372081028500401651824) (lf 131403519221927) (lf 131403519221927)) (node (lf 12839492374438441861148) (lf 7674566187574735667212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153058410315186360) (lf 8781541988576371720240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10404369013426501156891) (lf 138552827412566) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564839) (lf 1071955127135223822) (lf 1564839) (lf 1564839)) (node (lf 15906709733) (lf 7305604285601620901902) (lf 15906709733) (lf 15906709733)) (node (lf 70926889525345) (lf 1044957172494827614) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 105014166282395) (lf 8855392004271011168284) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 2023620) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 7674566191972782178324) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 7084387489496965791790) (lf 11342766217) (lf 11342766217)) (node (lf 1958031) (lf 891820487486259208) (lf 1958031) (lf 1958031)) (node (lf 2007219) (lf 8707908122574102265882) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371454885892) (lf 139649252048936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62126769446957) (lf 990890333439754248) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690001951) (lf 8117414146134136815628) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 8707908134668730171440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237069845) (lf 139654083887216) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 1112492472388780058) (lf 16711622837) (lf 16711622837)) (node (lf 9076870068535266394310) (lf 7305757407988951777294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751809) (lf 140750776959046) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 53330676293661) (lf 9150620974244193681436) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114341567) (lf 1153030368271532102) (lf 17114341567) (lf 17114341567)) (node (lf 69826572574767) (lf 990899680093896724) (lf 69826572574767) (lf 69826572574767)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 1080958476085649452) (lf 10134560903) (lf 10134560903)) (node (lf 1342130966160048162) (lf 9150449853951027707962) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 117112149942421) (lf 122054918258696) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566565) (lf 990899680899203104) (lf 8389566565) (lf 8389566565))) (node (node (lf 1237015) (lf 105564793733166) (lf 1237015) (lf 1237015)) (node (lf 864788446912544936) (lf 846775145632071692) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 70925010313297) (lf 8707754992490189996044) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872513900345000124) (lf 127555966140476) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223397517) (lf 7822176177757792567324) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126003273486450842) (lf 1112510064977739808) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 66528037642341) (lf 8191246159524894654478) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 8707908152260916215888) (lf 3383707) (lf 3383707))) (node (node (lf 1008894837821505688) (lf 6862972514117985091624) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691421857) (lf 16577839214) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856913457) (lf 129752305074196) (lf 62129856913457) (lf 62129856913457)) (lf 3195211))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 9372081002112122585152) (lf 11879686285) (lf 11879686285)) (node (lf 6241869907) (lf 6936642381429482881036) (lf 6241869907) (lf 6241869907)) (node (lf 991351) (lf 882808892869279792) (lf 991351) (lf 991351))) (node (node (lf 88520954929289) (lf 126456320278586) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716797751741530132) (lf 1071955127001006092) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1153045214430625952) (lf 8560289126291302236172) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 9445881518900173848766) (lf 990906280384888912) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 121506572181645) (lf 6862972507520915324956) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714830349899919622172) (lf 1044933531652653104) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904835899561) (lf 140747018862606) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408153) (lf 130857722298476) (lf 3408153) (lf 3408153))) (node (node (lf 11611218053) (lf 8486529186987256873000) (lf 11611218053) (lf 11611218053)) (node (lf 9445602264933595545760) (lf 1153052358504087662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141303419363565) (lf 8560081968405024210970) (lf 141303419363565) (lf 141303419363565)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 11342766215) (lf 8855446056262632734764) (lf 11342766215) (lf 11342766215)) (node (lf 876611) (lf 7674566185375712411656) (lf 876611) (lf 876611)) (node (lf 9445818464107210014896) (lf 8191291202118238208026) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10403094675) (lf 139648580960286) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082833550) (lf 806229004821676040) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890928797) (lf 882802293383495692) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 8560226095687728234544) (lf 8523833403) (lf 8523833403))) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023591) (lf 107764153221140) (lf 2023591) (lf 2023591)) (node (lf 134706081079493) (lf 8559982882616152113166) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926621089857) (lf 1153049061110055016) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122608365609119) (lf 8265105201110486532124) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 130855038509166) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314358828) (lf 882802293920366612) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 12416589993) (lf 9298023799943902789678) (lf 12416589993) (lf 12416589993)) (node (lf 16175079633) (lf 1044942874817134600) (lf 16175079633) (lf 16175079633)) (node (lf 2056419) (lf 7674638256163890004000) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 105564659515436) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333678124) (lf 1112516660436992008) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825364418591) (lf 13154484236) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067180253) (lf 990899682778251324) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 6420178589958019465240) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 990890334647713818) (lf 12416524441) (lf 12416524441)) (node (lf 9076870067985174806694) (lf 891820487888912398) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956250849) (lf 8707863110767084290118) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10625756967207516225560) (lf 9298275991627431346204) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325167) (lf 16577593424) (lf 17114325167) (lf 17114325167)) (node (lf 13503584177088541573166) (lf 7674737328758622568468) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3522875))) (node (node (node (lf 13355901063) (lf 94568200896536) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 9150539925943575281722) (lf 1417261) (lf 1417261)) (node (lf 134704470204565) (lf 140746616209416) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 108862389141536) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893319) (lf 136351119769646) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880040) (lf 891811141905858572) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12987084341976316379168) (lf 8560226075896518934540) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 2089087) (lf 8560280145480326545468) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 9150341751067296202780) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 1071955128343183392) (lf 35738222026797) (lf 35738222026797)) (node (lf 66527500738601) (lf 9445624756539425865742) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260685) (lf 122060555403356) (lf 3260685) (lf 3260685))) (node (node (lf 1335331) (lf 9297942731852075089960) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 1112516666074136668) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084186217) (lf 8707854076080038838292) (lf 70926084186217) (lf 70926084186217)) (lf 3178833))) (node (node (node (lf 1206988891270258692) (lf 136349911810076) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130304007577741) (lf 9372026976508780085344) (lf 130304007577741) (lf 130304007577741)) (node (lf 8255168603) (lf 8191020978444014092300) (lf 8255168603) (lf 8255168603)) (node (lf 2089207) (lf 936856486444400688) (lf 2089207) (lf 2089207))) (node (node (lf 101715631349897) (lf 139650460008506) (lf 101715631349897) (lf 101715631349897)) (node (lf 16443154581) (lf 806241099852414990) (lf 16443154581) (lf 16443154581)) (node (lf 126459139874978) (lf 8781713105571002810380) (lf 126459139874978) (lf 126459139874978)) (node (lf 70927023841393) (lf 1071971073677705296) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8117288054694580748428) (lf 8412499009715336232988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021045) (lf 891816092325429308) (lf 139100906021045) (lf 139100906021045)) (node (lf 1117024664621465768) (lf 8781650056275731136526) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3277083) (lf 8781650099156684619868) (lf 3277083) (lf 3277083))) (node (node (lf 12148121733) (lf 9150620980841263448104) (lf 12148121733) (lf 12148121733)) (node (lf 581699) (lf 8190984947447971807240) (lf 581699) (lf 581699)) (node (lf 132507192074449) (lf 8560136011600552755226) (lf 132507192074449) (lf 132507192074449)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 8855473077860397006892) (lf 15503581351) (lf 15503581351)) (node (lf 1827025) (lf 96766150443016) (lf 1827025) (lf 1827025)) (node (lf 9445818463007429755056) (lf 122056126218266) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 107764153122824) (lf 1450033) (lf 1450033)) (node (lf 123160135106716) (lf 8117360102938608271372) (lf 123160135106716) (lf 123160135106716)) (node (lf 139654890217658) (lf 127555160834096) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 102265185853586) (lf 131956697071716) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825639449) (lf 12013699092) (lf 3825639449) (lf 3825639449)) (node (lf 9003074085041039229124) (lf 7674566188674247294990) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002305) (lf 8117504250012521594950) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8191210140627843104918) (lf 9150593952646429409308) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 13289021510) (lf 8523358271) (lf 8523358271)) (node (lf 139104127590573) (lf 8560081965106489327636) (lf 139104127590573) (lf 139104127590573)) (lf 3326257))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 15637881001) (lf 9298194936729743179822) (lf 15637881001) (lf 15637881001)) (node (lf 14295916691) (lf 108860778528776) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 882808891795537952) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 125355869110316) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030849709) (lf 806222408020246540) (lf 132503030849709) (lf 132503030849709)) (node (lf 1144037465621446814) (lf 1062957273595084812) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224653501) (lf 1153029269363884092) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129505521677) (lf 7822131141761518780444) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 1044933530176258074) (lf 1531963) (lf 1531963)) (node (lf 7047274597) (lf 999906878946000910) (lf 7047274597) (lf 7047274597)) (node (lf 9482770506747171700960) (lf 120960238452816) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 106113677910169) (lf 7895981169550786134046) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222010401) (lf 16577708126) (lf 35738222010401) (lf 35738222010401)) (node (lf 1144046262788341934) (lf 8781541973183208931348) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 139648178307096) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009357) (lf 9371954901322555981888) (lf 4094009357) (lf 4094009357)) (node (lf 1098995421161226388) (lf 8707908112678497615880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114389) (lf 122056528871456) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 16577036300) (lf 417827) (lf 417827)) (node (lf 141302345474257) (lf 120955675049996) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634616894) (lf 936857587298205766) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121508719730843) (lf 6862963500321660567580) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 891811144321777712) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161833) (lf 8560226076996030562318) (lf 7584161833) (lf 7584161833)) (node (lf 3211535) (lf 140752253354076) (lf 3211535) (lf 3211535))) (node (node (lf 1859747) (lf 7084387486198430908456) (lf 1859747) (lf 1859747)) (node (lf 141300197728433) (lf 1062977067421630568) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084186161) (lf 87971265249306) (lf 70926084186161) (lf 70926084186161)) (lf 3342673))) (node (node (node (lf 11544002701) (lf 94568603549726) (lf 11544002701) (lf 11544002701)) (node (lf 130304812884109) (lf 8855473108646722584676) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725718605909) (lf 6936669403027247153164) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950943288) (lf 1044942877501489200) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828746454143238280) (lf 136352327729216) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515699) (lf 891811142040076302) (lf 1515699) (lf 1515699)) (node (lf 1603345245998456930) (lf 7305577264003856629774) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 70927023808609) (lf 15570862184) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 18144022454287) (lf 8412553052910864777244) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 1112510066856788028) (lf 139101174472885) (lf 139101174472885)) (node (lf 893035) (lf 8781713106670514438158) (lf 893035) (lf 893035)) (node (lf 3178785) (lf 9445795942803289505896) (lf 3178785) (lf 3178785))) (node (node (lf 810742502202294404) (lf 7084333445201925619756) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 125358554259588) (lf 78074452492296) (lf 125358554259588) (lf 125358554259588)) (node (lf 132507191877809) (lf 990899680496549914) (lf 132507191877809) (lf 132507191877809)) (lf 3457383))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 286725) (lf 286725)) (node (lf 1026919682631073924) (lf 8855301941074556616748) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 126458200121478) (lf 8117233999950018412552) (lf 126458200121478) (lf 126458200121478)) (node (lf 141303419347121) (lf 108861986488346) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 148437156880390) (lf 116558836432926) (lf 148437156880390) (lf 148437156880390)) (node (lf 7449485359) (lf 9298276032309361573990) (lf 7449485359) (lf 7449485359)) (node (lf 68725718556701) (lf 8191048000041778364428) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 8191246178216592326704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738724379) (lf 138552693194836) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564851) (lf 1044933529370951694) (lf 1564851) (lf 1564851)) (node (lf 15369789637) (lf 8781316789903305113614) (lf 15369789637) (lf 15369789637)) (node (lf 70926889590897) (lf 1062970471492714588) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52228882915343) (lf 8855301932278463594524) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905906333) (lf 114362364092496) (lf 139100905906333) (lf 139100905906333)) (node (lf 68727060930661) (lf 8117261028144852451348) (lf 68727060930661) (lf 68727060930661)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 10920940896786378440712) (lf 7084360467899201519662) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630351) (lf 8117414143935113560072) (lf 1630351) (lf 1630351)) (node (lf 2056437) (lf 8191345245313766752282) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 131952670539816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695688745) (lf 9127223304) (lf 62125695688745) (lf 62125695688745)) (node (lf 69825498701915) (lf 882808890453360652) (lf 69825498701915) (lf 69825498701915)) (node (lf 68727329366109) (lf 8560280138883256778800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521691) (lf 138553901154406) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526453) (lf 806232304564568090) (lf 12953526453) (lf 12953526453)) (node (lf 108203214755541699262988326) (lf 7674638246268285353998) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358772929) (lf 127556637229126) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 53328528793629) (lf 9150611967044938924060) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 999907980940656710) (lf 12953575611) (lf 12953575611)) (node (lf 138554371768492) (lf 891820488291565588) (lf 138554371768492) (lf 138554371768492)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 10603749406) (lf 2617368583) (lf 2617368583)) (node (lf 8560118009301034123400) (lf 9150449850652492824628) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12544308438262509879316) (lf 8707800026287440527368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131109) (lf 8781496943784004911136) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230218758660702340) (lf 139649520484396) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833321) (lf 1112477078286237708) (lf 132503030833321) (lf 132503030833321)) (node (lf 70925010329681) (lf 8117459182130410602508) (lf 70925010329681) (lf 70925010329681)) (node (lf 139104127525053) (lf 114361826410556) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569869) (lf 9371657643955939688476) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 936847139521822752) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121032807) (lf 7674737325460087685134) (lf 8121032807) (lf 8121032807)) (node (lf 3318163) (lf 140751448047696) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 9150539910550412492830) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288241696) (lf 15839158380) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946225) (lf 8781587009179482718228) (lf 62129856946225) (lf 62129856946225)) (lf 3211591))) (node (node (node (lf 756688309476966532) (lf 98966515908636) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 9372026958916594040896) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108003719927611542) (lf 78074720927756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 8707854082677108604960) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428900450345598996) (lf 116560715481146) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 1112516660705427468) (lf 1482805) (lf 1482805)) (node (lf 1013431976714698912) (lf 140746884644876) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445881521099734106334) (lf 1071965576119566406) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 121506840682637) (lf 9150359765465805717532) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 16577331248) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835915945) (lf 127552879132686) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195157) (lf 129757942218856) (lf 3195157) (lf 3195157))) (node (node (lf 15369347235) (lf 9298023796645367906344) (lf 15369347235) (lf 15369347235)) (node (lf 141300197630113) (lf 1071986465699643500) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926083956785) (lf 7674638252865355120666) (lf 70926083956785) (lf 70926083956785)) (lf 3293533)))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 6912598055) (lf 8265105209906579554348) (lf 6912598055) (lf 6912598055)) (node (lf 7047094281) (lf 8117261021547782684680) (lf 7047094281) (lf 7047094281)) (node (lf 132506789224625) (lf 8781541976481743814682) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 806221308240166920) (lf 131404458762415) (lf 131404458762415)) (node (lf 12839492372788973043740) (lf 87970325725196) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 114361021104176) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426366930962) (lf 139652339056726) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564823) (lf 1153019920428040206) (lf 1564823) (lf 1564823)) (node (lf 134705812644037) (lf 7674539167076483022862) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889525313) (lf 1071978770259099742) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 122606352326811) (lf 9150539909450900865052) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 120959433859164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429734148749317144620) (lf 87970862596116) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 9150422825756193669166) (lf 15637749927) (lf 15637749927)) (node (lf 1071978771065127054) (lf 936856483760046088) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056439) (lf 8781695098869074690074) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 95669054717996) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 62126769446953) (lf 999873890375589896) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701855) (lf 8560136003903971360780) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658288700) (lf 8781695110963702595632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025421) (lf 138555109113976) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526441) (lf 107764153270298) (lf 12953526441) (lf 12953526441)) (node (lf 9076870068535266394278) (lf 103363622961166) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224686305) (lf 8191345269503022563398) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10625612834976808796184) (lf 9150666010240467468316) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 13959299123) (lf 12819325103) (lf 12819325103)) (node (lf 69826438291503) (lf 999906879348654100) (lf 69826438291503) (lf 69826438291503)) (lf 3473719))) (node (node (node (lf 11208302727) (lf 1080981565829988419) (lf 11208302727) (lf 11208302727)) (node (lf 1342130966965370924) (lf 9371810782835944980538) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 134705007206597) (lf 127552476479496) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 999906880153960480) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838675991) (lf 123156980039726) (lf 5838675991) (lf 5838675991)) (node (lf 8855301943827497320616) (lf 1112492471449255948) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332555735073) (lf 114358605185036) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872513899808129212) (lf 129754989428796) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638235) (lf 8264898035527627112476) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004372998078618) (lf 1044933530578911264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7584161893) (lf 8560181040999756775438) (lf 7584161893) (lf 7584161893)) (node (lf 3178765) (lf 8781695128555888640080) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079196) (lf 7084333443002902364200) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744829) (lf 17181335680) (lf 141300197744829) (lf 141300197744829)) (node (lf 70926084202577) (lf 130851816718356) (lf 70926084202577) (lf 70926084202577)) (lf 3260747))) (node (node (node (lf 147336437276676) (lf 123155772080156) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906250925) (lf 8855401042256591503444) (lf 15906250925) (lf 15906250925)) (node (lf 8255152219) (lf 7674512144379207122956) (lf 8255152219) (lf 8255152219)) (node (lf 1040503) (lf 103365904662576) (lf 1040503) (lf 1040503))) (node (node (lf 88520954912905) (lf 131953878499386) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685090997) (lf 1153019920293822476) (lf 12685090997) (lf 12685090997)) (node (lf 6913040483) (lf 8707863078881247084556) (lf 6913040483) (lf 6913040483)) (node (lf 9408965512754617893054) (lf 999913479639646288) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121508719730837) (lf 7084333436405832597532) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 1062947930162167856) (lf 106115557187765) (lf 106115557187765)) (node (lf 9150666052579048063144) (lf 8191345238716696985614) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490073) (lf 140753327095916) (lf 3490073) (lf 3490073))) (node (node (lf 15369347241) (lf 8855464068462118993960) (lf 15369347241) (lf 15369347241)) (node (lf 9445602264933595480224) (lf 6493884492663606050824) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192107217) (lf 882808891392884762) (lf 132507192107217) (lf 132507192107217)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 15503532199) (lf 9150593961442522431532) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 87970057289736) (lf 876635) (lf 876635)) (node (lf 8892402629997261095088) (lf 8560226083593100328986) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410574) (lf 806232303356608520) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103322218653) (lf 7305703363693911605260) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 8781587024572645507120) (lf 17114833147) (lf 17114833147))) (node (node (lf 86871888846994) (lf 138553498501216) (lf 86871888846994) (lf 86871888846994)) (node (lf 9076653869361316282518) (lf 135802840580116) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16443613413) (lf 8781343811501069385742) (lf 16443613413) (lf 16443613413)) (node (lf 70926620958785) (lf 1153051260133310572) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122606218076303) (lf 9371909845535072895004) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 140750643159168) (lf 4362592315) (lf 4362592315)) (node (lf 139104396091621) (lf 7305703368091958116372) (lf 139104396091621) (lf 139104396091621)) (lf 3211569))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 11879653513) (lf 8486529190285791756334) (lf 11879653513) (lf 11879653513)) (node (lf 16107962577) (lf 1071964472581406728) (lf 16107962577) (lf 16107962577)) (node (lf 2056403) (lf 96767761055776) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333678120) (lf 1062947927477813256) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12913288357932669026390) (lf 990899679557025804) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 139105067180221) (lf 1044942878306795580) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 33537319477269) (lf 8855211858086892765208) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622825) (lf 1112510064575086618) (lf 16711622825) (lf 16711622825)) (node (lf 1908841) (lf 936856484162699278) (lf 1908841) (lf 1908841)) (node (lf 141303956250817) (lf 8707908146763358076998) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 10625756967207516209176) (lf 9372062967922403770396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325151) (lf 1044949474772582480) (lf 17114325151) (lf 17114325151)) (node (lf 13503584177088541540398) (lf 108861583835156) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3178813))) (node (node (node (lf 13356032135) (lf 95667712540696) (lf 13356032135) (lf 13356032135)) (node (lf 4094042157) (lf 8855446067257749012544) (lf 4094042157) (lf 4094042157)) (node (lf 1098999269653364932) (lf 8191345235418162102280) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 114359947362336) (lf 7852433461) (lf 7852433461))) (node (node (lf 14429659287) (lf 138550143057966) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564863656) (lf 891789700019830796) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 141302345490653) (lf 8707800028486463782924) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023726687) (lf 8707854098070271393852) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506572230805) (lf 9297915703657241051164) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 1153019921635999776) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258153) (lf 114358739402766) (lf 7047258153) (lf 7047258153)) (node (lf 3293453) (lf 127558113624156) (lf 3293453) (lf 3293453))) (node (node (lf 319523) (lf 6862999535715749363752) (lf 319523) (lf 319523)) (node (lf 106115557171377) (lf 1153042462899437660) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129722695761) (lf 8707908119275567382548) (lf 62129722695761) (lf 62129722695761)) (lf 3211601))) (node (node (node (lf 94568470126724) (lf 138548935098396) (lf 94568470126724) (lf 94568470126724)) (node (lf 12684992653) (lf 9298276029010826690656) (lf 12684992653) (lf 12684992653)) (node (lf 6376087579) (lf 8559955859918876213260) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 13154779184) (lf 2023655) (lf 2023655))) (node (node (lf 6789122479188201341064) (lf 116561118134336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857885867424759956) (lf 846775145766289422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 5682263785514463297550) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 1153035866970521680) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8117414157133615939732) (lf 9297942725255005323292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021037) (lf 12617932860) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117024664621449384) (lf 8707908115977032499214) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293467) (lf 8707908158857985982556) (lf 3293467) (lf 3293467))) (node (node (lf 15369412781) (lf 9150666016837537234984) (lf 15369412781) (lf 15369412781)) (node (lf 15302557893) (lf 8781280757807751200776) (lf 15302557893) (lf 15302557893)) (node (lf 132507192074417) (lf 891820488694218778) (lf 132507192074417) (lf 132507192074417)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 9150666019036560490540) (lf 15503515783) (lf 15503515783)) (node (lf 1958097) (lf 8560081958509419560968) (lf 1958097) (lf 1958097)) (node (lf 1007715) (lf 127553684439066) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 26941189365801) (lf 891811141637423112) (lf 26941189365801) (lf 26941189365801)) (node (lf 1135030266232471708) (lf 8191147079233580695564) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2072701) (lf 129754184122416) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 136354743648356) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 990890334245060628) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 87970459942926) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 8560226107782356140102) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8191210140627843104910) (lf 9298167905236374257692) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 13288529990) (lf 4228341791) (lf 4228341791)) (node (lf 138554573168868) (lf 8781442893991406600212) (lf 138554573168868) (lf 138554573168868)) (lf 3375413))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 15637749897) (lf 9371981913024715604014) (lf 15637749897) (lf 15637749897)) (node (lf 14430134419) (lf 8560181037701221892104) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 103364830920736) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 126455380754476) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783081) (lf 806225706555179020) (lf 106114751783081) (lf 106114751783081)) (node (lf 1843297) (lf 1071964472849842188) (lf 1843297) (lf 1843297)) (node (lf 141304224522429) (lf 108864268189756) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384602653) (lf 7895918118056491204636) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124059) (lf 1112516661644951578) (lf 4094124059) (lf 4094124059)) (node (lf 57731273498665) (lf 1044942875219787790) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171700928) (lf 122059750096976) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123705863954585) (lf 8264916051025648255006) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738221944865) (lf 15570108467) (lf 35738221944865) (lf 35738221944865)) (node (lf 1974385) (lf 114359142055956) (lf 1974385) (lf 1974385)) (lf 3440961))) (node (node (node (lf 92919001325701) (lf 86871887822876) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315365933) (lf 9150620994035402981440) (lf 7315365933) (lf 7315365933)) (node (lf 1098999269653250196) (lf 9445777875628221857800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114357) (lf 127554087092256) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 123157382692916) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 990890333708189708) (lf 1482931) (lf 1482931)) (node (lf 123709890896033) (lf 122055186694156) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138711701987074490430) (lf 13289160774) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064438813) (lf 936845484885434416) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121032745) (lf 8707800029585975410702) (lf 8121032745) (lf 8121032745)) (node (lf 3260687) (lf 127558247841886) (lf 3260687) (lf 3260687))) (node (node (lf 11611218083) (lf 7822257249148155150376) (lf 11611218083) (lf 11611218083)) (node (lf 141300197728417) (lf 1112518865902731368) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129722499121) (lf 8117288053041151606810) (lf 62129722499121) (lf 62129722499121)) (lf 3391829))) (node (node (node (lf 94568470126724) (lf 95668115193886) (lf 94568470126724) (lf 94568470126724)) (node (lf 1062952877965025420) (lf 9150621013826612281444) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725718605853) (lf 7305604284502109274124) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515448) (lf 1071964475265761328) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 828750302635278472) (lf 138551351017536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 936847138313863182) (lf 1564857) (lf 1564857)) (node (lf 130307766132963) (lf 7674512145478718750734) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 15839297644) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 52229017165851) (lf 8855274910680699322396) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557073053) (lf 1044938479656304700) (lf 106115557073053) (lf 106115557073053)) (node (lf 909419) (lf 6936669407425293664276) (lf 909419) (lf 909419)) (node (lf 3211553) (lf 9445804950002544263272) (lf 3211553) (lf 3211553))) (node (node (lf 1026919682631073954) (lf 8486285994806401679404) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 125358554259588) (lf 8190993954647226564616) (lf 125358554259588) (lf 125358554259588)) (node (lf 141303419347177) (lf 999906879751307290) (lf 141303419347177) (lf 141303419347177)) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 8191020976244990836744) (lf 7047094343) (lf 7047094343)) (node (lf 132507057660081) (lf 8117459189826991996954) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 148437157003279) (lf 117658348077086) (lf 148437157003279) (lf 148437157003279)) (node (lf 61026184060943) (lf 9298276037806919712880) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441861204) (lf 8559982881516640485388) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410315284664) (lf 8560181059691454447664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404224882845128286226) (lf 123159664394326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466535) (lf 1112516660839645198) (lf 1466535) (lf 1466535)) (node (lf 134706081112293) (lf 9445399576558056931342) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590881) (lf 1071977670747471964) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521357615255) (lf 8265096193911231774748) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 1605683) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129722662957) (lf 6493974571253223391252) (lf 62129722662957) (lf 62129722662957)) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826477860678582280) (lf 9150395804158429397038) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1958111) (lf 8560136001704948105224) (lf 1958111) (lf 1958111)) (node (lf 2007267) (lf 8560280126788628873242) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371656237074) (lf 136350717116456) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62126769446959) (lf 12013600776) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690034719) (lf 7305757406889440149516) (lf 53332690034719) (lf 53332690034719)) (node (lf 68726792364093) (lf 8781641067768174051376) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944730714125) (lf 136355548954736) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622761) (lf 806241100657721370) (lf 12416622761) (lf 12416622761)) (node (lf 131407277777123) (lf 96766553096206) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751857) (lf 129755660517446) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53328528793625) (lf 9298185919634883772444) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575599) (lf 1044943977214443590) (lf 12953575599) (lf 12953575599)) (node (lf 1135039063399366828) (lf 936856484565352468) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522869))) (node (node (node (lf 4764852231) (lf 11677491246) (lf 4764852231) (lf 4764852231)) (node (lf 3959808045) (lf 9371810779537410097204) (lf 3959808045) (lf 3959808045)) (node (lf 121510330785989) (lf 8781587002582412951560) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 936856485370658848) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230220957683957892) (lf 98967723868206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 806241099718197260) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332689952801) (lf 8191246158425383026700) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345131228) (lf 120958896275516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280084) (lf 6346436651858344083484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855787295844221082) (lf 1112503467907874848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500754985) (lf 108861181181966) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 8560280156475442823248) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454617) (lf 9371981904228622581790) (lf 123708011454617) (lf 123708011454617)) (node (lf 96718788228421268019740704) (lf 16577822828) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70926084202601) (lf 120956211920916) (lf 70926084202601) (lf 70926084202601)) (lf 3375433))) (node (node (node (lf 92369178402950) (lf 102265050841116) (lf 92369178402950) (lf 92369178402950)) (node (lf 59927477723149) (lf 9298276011418640646208) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553853078) (lf 8117206980551277395980) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 8781641058972081029152) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363716799950966136882) (lf 1062947927746248716) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1153045214564941984) (lf 8191345237617185357836) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445881521099734106302) (lf 1153030369412382790) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 121508719763613) (lf 9297933718055750565916) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221912093) (lf 990890336124108848) (lf 35738221912093) (lf 35738221912093)) (node (lf 136905372803301) (lf 129751902421006) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227925) (lf 130857453863016) (lf 3227925) (lf 3227925))) (node (node (lf 15369412771) (lf 9371810772940340330536) (lf 15369412771) (lf 15369412771)) (node (lf 7121298999747529801888) (lf 1112519965682810988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 111225898279995991999184944) (lf 96767358402586) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 8855401020266358947884) (lf 11342766243) (lf 11342766243)) (node (lf 180325276237832) (lf 8191047997842755108872) (lf 180325276237832) (lf 180325276237832)) (node (lf 141303419117745) (lf 114359544709146) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1812111379) (lf 136350046027806) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 806222407751811080) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12839492374438441811996) (lf 8117288045344570212364) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 8117504237917893689392) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426501148690) (lf 125359358771296) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 2023615) (lf 806229005626982420) (lf 2023615) (lf 2023615)) (node (lf 16443580645) (lf 84671925010446) (lf 16443580645) (lf 16443580645)) (node (lf 70926889394241) (lf 1062977068562481256) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 105014166282383) (lf 9298113862040845713436) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298010295745849426076) (lf 127556503625832) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788193594314407980) (lf 8560009907512451268628) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309867))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 97318121824393) (lf 9297996778346138517550) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 13154451464) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 9445777885523826507802) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 98967589650476) (lf 99516071190675) (lf 99516071190675)) (node (lf 11215908654132681343016) (lf 999873892053663752) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232909938719) (lf 891820487754694668) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224768237) (lf 891820490975920188) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129237069837) (lf 139654620758136) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526425) (lf 12013748250) (lf 12953526425) (lf 12953526425)) (node (lf 9076843046387410583718) (lf 8560136005003482988558) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224686273) (lf 8707854103567829532742) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10625756950164884652056) (lf 9298239962830412316700) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 13960110160) (lf 12819325087) (lf 12819325087)) (node (lf 13503584177088541573222) (lf 1044942875622440980) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 1144046255204073539) (lf 13355786375) (lf 13355786375)) (node (lf 1342130966965354530) (lf 8412670162993851039802) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 121510330671253) (lf 129751499767816) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 1044942876427747360) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893331) (lf 126455514972206) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026328744) (lf 107764153155596) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 70925010214945) (lf 8117504218126684389388) (lf 70925010214945) (lf 70925010214945)) (node (lf 9335178535360133824700) (lf 130854501072956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682651) (lf 8412471988117571960860) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 1062947929088426016) (lf 1548349) (lf 1548349)) (node (lf 62129454227497) (lf 8707754993589701623822) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195149) (lf 9445777915210640457808) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453079192) (lf 8486285992607378423848) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 1112511168515915868) (lf 106115691323553) (lf 106115691323553)) (node (lf 70926084202545) (lf 140747421515796) (lf 70926084202545) (lf 70926084202545)) (lf 3293515))) (node (node (node (lf 147337511018500) (lf 125354795368476) (lf 147337511018500) (lf 147337511018500)) (node (lf 103915728511117) (lf 9150666047623862812768) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241869851) (lf 81373255860236) (lf 6241869851) (lf 6241869851)) (node (lf 974951) (lf 8707709976285125509168) (lf 974951) (lf 974951))) (node (node (lf 101715631349909) (lf 136351925076026) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622741) (lf 806225706689396750) (lf 12416622741) (lf 12416622741)) (node (lf 15504023779) (lf 8781650055176219508748) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 1044949475913433168) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730829) (lf 7822203199355556839452) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 1071955129416925232) (lf 139101174472891) (lf 139101174472891)) (node (lf 1080992019110461608) (lf 8560280120191559106574) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162395) (lf 140753461313646) (lf 3162395) (lf 3162395))) (node (node (lf 15369412777) (lf 9150611973642008690728) (lf 15369412777) (lf 15369412777)) (node (lf 9445602264933327044768) (lf 882782501905465352) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192107185) (lf 103364428267546) (lf 132507192107185) (lf 132507192107185)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 9298167914032467279916) (lf 15503515811) (lf 15503515811)) (node (lf 181426532859970) (lf 882802293115060232) (lf 181426532859970) (lf 181426532859970)) (node (lf 9445818464107209818288) (lf 8707800036183045177370) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111059) (lf 95668786282536) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 806241099449761800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103053717661) (lf 7674638245168773726220) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 120958090969136) (lf 16980598971) (lf 16980598971))) (node (node (lf 102265185861787) (lf 139653010145376) (lf 102265185861787) (lf 102265185861787)) (node (lf 4362543157) (lf 891811142442729492) (lf 4362543157) (lf 4362543157)) (node (lf 15906676933) (lf 6493974567954688507918) (lf 15906676933) (lf 15906676933)) (node (lf 70926084087873) (lf 1153052359644938350) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 7010483411371519295630) (lf 8412724189696705167388) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 936857586157355078) (lf 4362592303) (lf 4362592303)) (node (lf 132507057823917) (lf 7674638249566820237332) (lf 132507057823917) (lf 132507057823917)) (lf 3260721))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 15637815465) (lf 9150611976940543574062) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 1153029265874223112) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 8117360113933724549152) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 117659287601196) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124835161333661736) (lf 1071955126732570632) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12913288357932669026334) (lf 999906878811783180) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 139105067049149) (lf 1062957276816310332) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51129505521685) (lf 6346391615862070296604) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622809) (lf 999897533902471194) (lf 16711622809) (lf 16711622809)) (node (lf 62129454243941) (lf 13154500622) (lf 62129454243941) (lf 62129454243941)) (node (lf 141303956119745) (lf 8781713137456840015942) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 106113677910173) (lf 9372080982320913285148) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371810785588751483038) (lf 1153035865829670992) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114734831) (lf 8117459186528457113620) (lf 17114734831) (lf 17114734831)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288702989) (lf 9150593972437638709312) (lf 3288702989) (lf 3288702989)) (node (lf 990909030104334484) (lf 8560280116893024223240) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980582645) (lf 8707800039481580060704) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671546515) (lf 139649654702126) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 936847138179645452) (lf 434227) (lf 434227)) (node (lf 123710025212065) (lf 8781587004781436207116) (lf 123710025212065) (lf 123710025212065)) (node (lf 69827243663455) (lf 8707908141265799938108) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 103914386186381) (lf 9371702679952213475356) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 846775148047990832) (lf 33539064504365) (lf 33539064504365)) (node (lf 8121098345) (lf 8117504219226196017166) (lf 8121098345) (lf 8121098345)) (node (lf 3326221) (lf 129757136912476) (lf 3326221) (lf 3326221))) (node (node (lf 811043) (lf 7084360464600666636328) (lf 811043) (lf 811043)) (node (lf 106115557171361) (lf 1153043562411065438) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722695729) (lf 6936696432321592819738) (lf 62129722695729) (lf 62129722695729)) (lf 3260753))) (node (node (node (lf 10470137988) (lf 139648446742556) (lf 10470137988) (lf 10470137988)) (node (lf 15906349229) (lf 9372063005305799114848) (lf 15906349229) (lf 15906349229)) (node (lf 1810525) (lf 8781316788803793485836) (lf 1810525) (lf 1810525)) (node (lf 2023639) (lf 990899681972944944) (lf 2023639) (lf 2023639))) (node (node (lf 720660063086346376) (lf 123158187999296) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516153) (lf 1112492471583473678) (lf 516153) (lf 516153)) (node (lf 64328745951333) (lf 6936642382528994508814) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023841345) (lf 14765555804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8117414155484147122316) (lf 7822257242551085383708) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557138605) (lf 16577429564) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449976939) (lf 8781695092272004923406) (lf 7449976939) (lf 7449976939)) (node (lf 3326235) (lf 8707908159957497610334) (lf 3326235) (lf 3326235))) (node (node (lf 15369347205) (lf 9298275998224501112872) (lf 15369347205) (lf 15369347205)) (node (lf 14228693124) (lf 882783601417109512) (lf 14228693124) (lf 14228693124)) (node (lf 141303419363537) (lf 936856484968005658) (lf 141303419363537) (lf 141303419363537)) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 9372026947921477763116) (lf 1384489) (lf 1384489)) (node (lf 1712271) (lf 8781442887394336833544) (lf 1712271) (lf 1712271)) (node (lf 811091) (lf 129752707727386) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 936823494652878856) (lf 35737416622125) (lf 35737416622125)) (node (lf 138553499295900) (lf 8560081960708442816524) (lf 138553499295900) (lf 138553499295900)) (node (lf 70926889492573) (lf 130853695766576) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143888236565) (lf 139653278580836) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543145) (lf 1044933529773604884) (lf 4362543145) (lf 4362543145)) (node (lf 61029942616163) (lf 8781370833098833657870) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304358969537) (lf 8707800060372300988486) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8191210140627843072142) (lf 9371954881531346681884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 16577511494) (lf 8523341883) (lf 8523341883)) (node (lf 1135039063399366828) (lf 882808890990231572) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 101716705222793) (lf 9150666020136072118318) (lf 101716705222793) (lf 101716705222793)) (node (lf 117661972979858) (lf 114358336749576) (lf 117661972979858) (lf 117661972979858)) (node (lf 9224480056518695862450) (lf 8117414157129253093408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6641530511650192507012) (lf 131952938975276) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849705) (lf 806229005090111500) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690051153) (lf 1153029266142658572) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664527069) (lf 8117459208518689669180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537050976269) (lf 8264852999531353325596) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 1112492472791433248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 1062957273729302542) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482770506746634698944) (lf 127557308317776) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 123708011454623) (lf 9371720695450234617886) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567473) (lf 15570722920) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856946281) (lf 8117504222524730900500) (lf 62129856946281) (lf 62129856946281)) (lf 3522881))) (node (node (node (lf 756688309476966532) (lf 92369446043676) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315234829) (lf 9371981922920320254016) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 882783601685544972) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 129753110380576) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 131953475846196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 1112510063635562508) (lf 1532083) (lf 1532083)) (node (lf 141302345474209) (lf 127552744914956) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358985967) (lf 990900782826750022) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 103914654638229) (lf 8264916049926136627228) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860077) (lf 936847140595564592) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404901) (lf 9445669792535699652622) (lf 132506789404901) (lf 132506789404901)) (node (lf 3293455) (lf 129757271130206) (lf 3293455) (lf 3293455))) (node (node (lf 12148088995) (lf 9297996775047603634216) (lf 12148088995) (lf 12148088995)) (node (lf 106115288670369) (lf 1071984266676387944) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084153425) (lf 8560009910810986151962) (lf 70926084153425) (lf 70926084153425)) (lf 3178845))) (node (node (node (lf 1171471) (lf 98966650126366) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 9150666049822886068324) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 7674539165976971395084) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164280) (lf 7674737344151785357360) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 828750302635262088) (lf 139650862661696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515687) (lf 12013649934) (lf 1515687) (lf 1515687)) (node (lf 128108474425541) (lf 81373390077966) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023743073) (lf 15973515374) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 18144022421519) (lf 9150422815860589019164) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472877) (lf 1112516663926652988) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007723) (lf 882790199292280852) (lf 1007723) (lf 1007723)) (lf 3277089)) (node (node (lf 1026915284316078212) (lf 9150368781461153497132) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1630279) (lf 7305577260705321746440) (lf 1630279) (lf 1630279)) (node (lf 132507057856721) (lf 1044942876025094170) (lf 132507057856721) (lf 132507057856721)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p27903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2102c6a7091507f611d83148033081400c81fc9bb31f942c8424384860c52645cc8b0272426a645cc8b025a3762858c7450ee91dc64158770a15f0ef472a4e3f8aea15cc27785329baf00bc11e82049913375c6448c7b024a32aa6ebcdd7024204ec6f84dd79c7e04bc6eb474f90561d3a75dc03d07f138961e18ed099cf3acc34f8eba990b389467381311909389609681451c4937760c49072991f1a9c2c749f984fa323a4fbc025044201bc7df82b693d327dc4f486fb13f1323e13188be99070124016805e98f331e409c8123027a320a63ccc8f028a04c463c4c8f991e04b46ee50ad8d463d5a855c8ff11ee1bec47d50a98efe06b2853c3bd0565429600b801f03fd1e6e3db879aa1470434007824ea14300740ff509f803a07ea84ec73912c5426e0918c7e8667034419950998912425e3f087d48fff1ffc41587d48ecb20ac3b24fe1861a0f9a40cc0d11fc11d9e40c876686930b7c1a4476f8ede20a43bd5095809200ac03147818f6e1e02810c6772041424e1de81b08fbb005400e827d03fd1dae3b587dca123058424d508f82ca420a846c02f01e608e4034508b8d2e0d224efc02b00ed27664ef835113b1422619783e6a10f1304245508581da0182841c03500ed3f761298fdc8eaf1edc3ab477f90161dfa840c79505651f8641587e088cb19dc232507f867a23c283ec6610d9141ee09e848aa0f300dc83bc51107f141d609c8070a0e7024c08a507182ca01da837c02500dd41b63cc87d8a0d70c1c31d852ca0d3059c0e8506785ca08023b9c80b0ee5409e018806490071ff440188290fda1dbc3aa9026a0cb0994831d05900dd418613482caa0bf1a9c13381450b1e3e2403847e5a0961f9282ec3d307c60c5282dc2e305c2008282ccf890b1d415e7a984cd1cb53f0e01282211f8540be27d83c5205e1fca82ac69d0b1d1e663f68798a0a7090c0788064a0a300ec22783f6a09f00a4099806c8667018c030833301f1413601480731f121632825c7ed1005412601e83faa08f03642314fff8ce60ec47ff46e98ce61ba21b8c3750d2e1b221a3c2df06e20bd41a3803903c6024c01050458d1e19b437985ab0db1410e16e80b506520bd20d0c30105fa0682820c4d7093d1f463e88416a07f1d5c3db87daa01b0eac1f446878ce21a1a41bd00d106d40f62c7903b8eb640e641587fe9f4f19c47d35037866e3e9a81ac3ab0e460fba19fc2d902060cfa819c2d9067d40c618082fd032d1ee63dc8839907220da817c8310f7540b633883350d0940ae23a8185021140a60478108a04f01b40018108a04b0424811cf8f0e99408621c84648f7f1efc3e088348f4320843d047af90721eba80fc12f1afd08461d38210a03b0af414944fd89fa18fa7fec671066a3ff2108c211057a0a3a80dc6710ad61a1280cc6711ff93686335831d1b41405e31a86caa02b05146d147a78286320a3a4c7490f4d0ba616b82e8a02719cc34a86e4a02320c43ee500f85ba0dec192866305e9403641c881a8f0f204c3c3481f9042207a805c65f0d951d1e3a38824a0131e1c40988229b4319fc173819d8f3e20720ccc199061a06723bec74f10561df26becd7d025e3682803c6630d951fee40987fa902b19c432e832b0d091dae418876a8e971d2c40a8620a00b1e7c3b5500389de14ba800c7bb0f3f20c43cf4fff8d321ba23d4c74b0f520be23dec7bd0f0b20843c247f790721fda7fec6570d09204640988108edb18dc18a47478e8e1db21a6c2df0d320d3214ac25f0af6163a149c29306160a527fdc16103a13fe606780fa8ed3202c3b44ff78316061c08c86d185be0d2431683148d9b1b4431286cc86970b7c34b834a9feb19dc06a843908c53f3633886591f993fce16f83469f9319c47f944f18ce23f221f8c675042e13c429640ff8c4a18d422c40f781fe0c0407b43ed87e20bf41f649e193ce278437d89e29fe70cd432d86889fe3296c539871314ed2a1e5308a870dee2a227f7c161089e126a7f6c1651fd700dc03b47258e4a0eac3744fe9866609127f3c0fd01f605760ae8fe29fcb02dc7f1c03300ed064e07e819306293f8619781bb01f90f861f083d106293f7e13c8fdd806a01e27edc32d048a3f6618583e89faf00cc0b580768d170cc43454fd5806e0fe222ec67108b93f4e01b807888bb0cd4345445788ae18a422e4fd18c4a18d422a4fcf842a14c27e6c3350d113f2e19b868a9f930cdc3444fc7843613bc2964fc58cb21a0a7e1c06f1f830ac47dfc74f10561e523c5c8290f153ef613580789f770514353807109163ee63a987e390161f8a7dbc17b0f1f011c04147458e8a1e3a7dac41d083e0a622f6c5ed0b413e2e7c5824a8f1b20ac3c64fb3808e3ec614380849f5f02147c5cf8b0f193eb620d84e69f571a9c2c84fa98afa0a141254fa78cae1a1a7d2c24100c51f0e41487c29f47007400c80629f4317142c64f9f8af616327cec23500c53e6e07181ae9f331e2c414874c9f2f011c0424f95847a018a7c9c74d0eb320a43ac4f9181d60c527c7c8290edd3e363b88f8b90561d6a7c4c8030fda1d527c3c47f0c9a1ab23f7c7f10fdd3e1633a821506290d361d8834c9f0707840f880209f030cbc0e080f88a9f086c29945378a6e2a042a789f28a6f14dc29e89f49eff085429641eb81aa118a0eec1dd03d6008233cc66b0cf1) (q (ReplayFast.packedGroup 6 0x12628f0c7ad0ffa163a3d1c0351f791e1e3c387a2875f0ebc83951df829e126a8eec03302d601f286fc45321bd476e01291d9827601b2082c78d0e9e15ec12f87cb00e201bc0828005049d475e0a4818d20e5475611b826d05a9419e0a79066a3a7142488c4191832207328e8c6b92299169e35c85a6a0cf06340e640a9a0ce02a28e7c4470c7d47367c987faa3970f9416a51c98ec21f6a8e3c6b9093145d628b9174a38b40e42c651c3804a16347c4806ea38311bc3e551bf805201ba8dec7590f2546ee26a849ea3730a0c3ac878b1f6246de00591a2a36b10847fa51b3865203e28d8c7590f1d02063a2875f010143be12c90ee832b065483950cfa19e1f228d7d11b021946b627a8fd4a357412c3e451a98af61eb28d3c57b0f9546961438086a34715ec12c824aa34315ec125519f8232457c08a519d82b201da8cdc31d0cf546661448f968d33023c8bb43b18d320ec437343af875e04628cbc27300f146563f18416a32740e47d05191a22e459c3b087e6a31f16c48c6c80d0ebd0cce1998060a31705ec86051898a2208027d0c5771f41090e1188242a30f1d3c827518588ea1eb28c1c32905e9460601780491f3945fe21e8464a22f130c88b517d82aa45ee0498118a2f3079c0104621a0661ecc310517782fa11d4084517584da006287fc46f02f643fc084517381e242d28b8c01d040145be3bf875ca04b0554812516d805e01828b5c055062945a60bd8082a2cf060c0415165875e0d228b1c04702f604848b0c0831f2601b28afc3af0f6d447628b911ca2bb145c861515b865203f28acc4c1090d455e2848fd4a2ab09e403d47698ed21d4a89dc65d2275201e0c28806a2a71424822514ba2963e5a8a8c185010d077e0ef8020a29f02fc33480c0a29b137c24f514b8eb61d3c0375149811e049c815514783f607fc28a82f4a28b00c428b826d046a0ff400c81ff0cd2007402f80ed01e60bd28a1c2570afa41bc3ab87d0a28315f43d6513f8afa1f2a89ec55112a514a60ed852909e544ee1958686a173145c75d40c9a1720bd2061c0c9002e030a27cc7f90fda13e2814c12720514476136911ca2731d343ac9120a26f1d3c03951058062441289ac22f00bd44ce35c859c90271d543a687450eb2204a898c00b010944be28b90449f333e647d450bb84da42ea896d12122571d6c3a78070864f0c9c33482f4a2531d340395127807a145c1fe51259f2601ca3a1c7430e821a54376450787621a6437644fd8a0e13f2891c4ef0a5944861418f968ff70a2482942f98ff60be288fcf99049544762f785a0a2371dcc20b51198bd2168285dc02f0bde08d416790b705aa0a2c7c890baa22f11a42444f9181e63e4288ac75700d9444e0ec8298a223180428585a0a21f1984365510d8c0214242d0510b8b4a125c1fe51098066031a883c03504d601d2882c04f00c1440e047812b0211035e06b80db004144063ac8082a1ff1dcc3ae8082a1fb062c08c83490f6e18d4312845b094143ee7c58088a1f31a7c2ed8592a1ef013c01050f58d3e176c2c750f3850643c43ad8084a1e31e342bd82830f96004c12550ef85063ebc42050eda16a017a875c29310c543a60208fb0a0d7076c83550e7829241ca872c24105a5438e3a68070a1c3076401050df889618fa86ec3e50bf20b4a86dc141005201ca86cc03b07f9435e2c78415091543560a49024a1a7141428c863ea1a303ac11750cf901a16c2866c0312197013c03147ab8f5620f2864c4690f59431e017823500bd4316012806ca18700ec22783fca183010404150bba176017a845c26520dd03be07380ef062941ae28085278a4e13ca829c0410109409604980c09bbb01bc6d0c001010921062bd883185060932417c69907620d22415c185205620a60048082847f15dc14385b2845f08bc11f8314904301043a688178eb20212409c0850016092a0c9c0d10325201e01490248fe319246d0467d805a414a292c66f0a49148e33785228cd719ac33e46818cd61a0233dc66b0cf519fe335867e8db719b436d46dd8cda1b7236cc66d0db1100e1f9840285cf0b5c17342eb85ae0baa3e0c1491bb91ede16f908a8f671f043d947898f821e223d5c8210f551e463db87908eef1edc3bb47618f6e1d823e5c82b0f951de63f887788feb204c3fa47f3906220ba3f6c8310fe51fa63f688408f5b20a43d647cf9052201a3e6c8290fd1188640b8620882f1f3420b47cb8f96105a3e4c7cf082d1eb63e4841685f31eb417c47ab8f560be2823c14b00ed411601883f8a06f19c481b501b87424112801c43d208d0cd619a901a9f9f19d480147258ce61c927e5c6711f953f163388fc48d1719c43454fc78cea3f1a7e6c6751f9d1b9633986e48ddb19cc37646e78ce61b9a344c6710d111a1633886848d0719c434146eb8ce61baa04dc2e301350bd616e82f48a5f19d4297454f8cea153a299c6750a6514ae33a852a9eff19d47bf452d8cea14b2298c6750a6107ae33b81ea88c319dc23044638cee118a233c67708cd18c6318906a901715ac7e647eb90161faa812c127011e4094039444d807a113428c83fc901b1fb440650bf8af6097c82650bd8daa16ca859c0ed216542ee1ef90b4a17300e40ff50b5809642d285bc3cf051a0b4a85ac04d062942ce060801b00bd426e0b289de80d30904033c067002a) (ReplayFast.packedGroup 6 0x4b4601792d0a59f01a43068241259e10d2990c18b079e073298fc02900d94c7627785611efd4c6e26b849aa50300e494040ef85e201540779218a6331a742c953178a22412298ac6030b454c4e01b807c8147038c051531182aa41ca3b4c76901454c3e0ad84a0a1a305341a0818b022508be117806121a2018a117c04d00963e441178066a61b06340a6811480f309ec03c530b88d2480a842c02d2109431e07690c69f3b00bc7ce53098d0e189c32c93078a6615ba982c3370d0d4c0e132903fa53240fc956530180623e9297fc02d21654bf6143920ea36f1f4c3ac87d50f1a0a0c8db927aa5f702bc01052f98082459a97bc46909151d2e23886ad8e9620b43564699823e1a6297ac2790b494bce32d8682a5e3144475d52ef87e64322976c4f507e94bae01d83f8a5d314241fc52e780620fda972c03300f94b8e306843488c310e423052e18aee16fc2c6502b850e40aa96fc08f2055067696b819d233546be19e857d235d4b76049811280ab015487052db81aa03e296cc6910d59322632586910b0a1aaa63ccc791911460e33480bd23054b06191867a8d030c8c2ac86808f7f0e7c96043c59066207c33543218642190c1aa8691078a1efc35552d78c920b9a96ac72b06623e9a969c0b501f105c605a8170a2d719248b552d1846a07fa967c1c705a94406348903287670ecc37550c58dee400634786da8f770b9c80083c48f3b440486247498d1e0e6c3ce879f0e9220e43dd88350db60f1426186ac821b1e2c7c7824d04921054007810ca59b1fcc40e52cba392454293ec46f24fa408c03852c98d7a127a963c31105314b1634986daa587060c70d52c18d2612b436d52bf8cba4afa195c32b05e94afe1958688a57b09fc16947858f0a088a95dd2bb1a3a05f46b152bb830a05ec72d52b98d8a168a896c25f00e5403612b912c8e3f0cc438f900c9f7f0acc7df8072a56f196c27852b59f961174033502b830a40ac7c69220a51711bc19e928b21623f22959c37d07d94ac604392afa37a0aca956c13b00e14aae0159282a5530ac418f82b29d6f3adc1308cbaa54f05bc94a52a582b201f2951c261028a01c2361c6c30c7d01460288020a54305447f1529ba1d20a1c94d529f85064a7693d929ba37a0ac294ac03525294a662668430a52f00d413a8078a52b09d403e4f9b826e3e6a1b5c3bf06d53f262be8fc8a5274a4c0425097a12e122a0bfc04302fe020a850c01521414a4e3af880d0b654a462ae88a2a51f13bc295528d88de05ec0855069805601e21b5c6a306d51dd63ad874f0ec5104e1ec906888231044008841325160cf43ba8745049d4a2e19e813102194a260ac89dea50f05ec0d8877b0eb2021a942c097030e0452941c16300e94a0617881fa832b054c0ca527f845607640fd527d825e042293dc283010949e611a82d4a4ef1454281863ea4eb47c43b15273897e10c2938c03107f549be353857720b149b619480bd01f549ae105852589da1492934c5c30861499e12b806ea233142c13c91188f9315ec12e833d082e1f243b98745021a003c3de526584f601ea931c46f024a0422102c13d098611a41025261827201ca92fc2590bba15ec218925d8ffe163292dc26500dd4966285859ea22b122c88a87e6a4af198422c51c78d76167a26ac4d5238d48069008070a3c70c6c8f1516b863a19aa029c05322d549560ac849a905720ac3a65253884e14ca928c60d0ae9493e096882aa49b00dc1fe524b84464926804867e888b10dc2225247869204621f5c32f07d5491606a8464a4870c3417e80fca2e300548b85241833a0baa8b2c11922ca045291fc01f040148f68b8805e86a70d4c46d523b830a430291cc16500f548de0b680c2a46b191c3355233876a1baa918c16f00f902ee232842108c502c605d80b1004148be8699048a45b237c47c835111d948ae13685a29daf097c12d8ed6871b059c1c652299d5e098c7384e099dba35362048ee881a735340c28e08819f034c0678020a44f2e3c2068a9aa43f22842ac891aa2130b741719108a43b487490f8c2ca44b1af424e482b9f1e1d644155137a2a2483c3ad8003226d488e06c8020a3d31a3c8f486ad10771fcc41d4227872e0a8c1048226a443011c044521f88163b6a90ec407081a30aa8cdc6492335155e3d7882c8a8315042ab855b13e5486e5cd8407175d486601c80bea42f10246265215a42a485c2058c3ea42f3c6490ac407081a30ea909c08f0252483a908c2b3237a3e5a907d1511f1a40aa906c4071db9482e905920d0ab615344f7520da41627d42aa8a7ea417155c2ae855113d948262bb87aca40f17742185101808244043a6520584ca17142c7520382821d8c900cfb9091147fe23487caa3171d3c3ac918b00d947f606d80d100c147ee0159196a3f305bc137807aa3ef005c03b5059a0b201ca8fac3d905a147ce0a78114a26b3e4489a510388de440a8f8d03f086143f687e8114a3df1d543af806f2317000404147bd8af6093a3b1c029028201b2052c0e3023e023c05287630eb2462a113c31f044d1c9637586e505fa189434344b98c8a19e21e3c4b90e4a18d40f54227844e1ef41e351ed87421b627e4c2850499202e4058fc907f547ae324867ea3d31a3c36c51e78dee0e6c1e251e58706410a8f1c09f01c91ba634a86e8a10f11a484344998d3a))) (q (q (ReplayFast.packedGroup 6 0x24c0a480bea8df08dca37547382f6498a1b9c373018d51c60768066a8df142ca0d546d8c5e1152a35c1830f1d51763ac945ca2e700b4031917300cd518e19b80f8a8b70a2ca2d40c585c60312683d4631a0d51a60a99072a8cf0f2485a54658cea19c42b9546384fe514aa30c3db05a9517e16e82e103f5517698881790f1d516e1468314a6bf0bc49af5459827204ec6125457813218fa8afd31122fa457c9fe53e785ba4f9aa2ac26902b6429408a54538c165132a28c2692501513e19e87bd001e041aa26c3db0599512e378819c904320848375449a78e3952a23c6d321561bf43818912a88b125c367544387ca182c872473d8c4618b4339873ca8830b8c16f811aa87f20545028a1f0dfa2872a1ec6a1275d492e191924aa0c30f64830543b8b7e3da2a1cc7e3091950de23a911b229150d60278404876f062c1db54338c6a1b1aa18c6d525252ace5598ab1062950be2bb85c10b1550b626e849ea85704fc7695015a02a3742a14c6730b75121e2348486a78b0bc49e254278d4224a29e2d3c52501509634f8f3aa84717042bb9058a1670584859542181da01a282cc6a1027e41629d7c5c1275d507e24d849f0cc21b2431a845aa83b04fc039541b84d24b5aa03c3d9280d5066a068f66a82f4734837541583a203440e654138c1e5012a08c2892815503e2bb85c30b1d50362bb85c30b19204e409806ea81701bc3aa874d0e8a1d64898d13123413fee0768ffaa8133e44876540784d20b52937c14524dd44a628786630031043619e812d021a44a2a02c4e10869500e12f806ea80319b433785aea7ff056c24f536985e24da29fec15509414fee093806ca30b049c8c291288153003c0e980a8a7f31e649d952f789864bda9fbc0491f294fd619e810ca44b05b491253f3829e045a1b7c3a506de1eda9f8c16109394d560a79354a7df050434f90589e9b17142eb8f4ca7db076c01041b389920f0c0d940c585ba0312997c5db265d45de0909176a7d720dc36c53e98d3a0a527e0cfc124b51dae1aa82b2888b03943b58444a7cf0c9418a53e583b2076c29953e3806a4a0a9edd3db208d4f8619e8fc8a19f15dc86753df8aee16c29eec42518751f963f28592a7b7005c0c4814b02294a0e13a9282a77f098c23793bea7b319dc33984baa7af098c3538592a7ab07a406153d38afa433a121c2431f22019a9e8c18923e54f3e8c182f50cc612729a6c02f01e64d329e6c57721914f2e2128f18a6a710e40f580be8edf048c9a9876f26fd4eb62e293aca7930d0418a53c781c636f29e2c01f24314f0e2bb87caa7831ce41f653bf8d4e47829dec8f912564eee1d586eaa0ab056403e905509414ee68d387d4a6a70cf49a9505584a64152279c1db09e54ede34e93b58af609642c753b3877a4eb29d8c28526d54e8601a93a0a75f15dc2c750d784c61a9c09e90d6a75b0a1412a82b2a2f705448bd44f989da13e4291473d8d9e1cf2177c4750f9103c607882eea7571ff4002878b23454ea61d4837d07cd4e9e14288d0a74b0d940ce53a385ba0b8410053a184ea4e5a9cfc4cd1d454e762158614a73714849b15399a0da0ac29cbc16900e94e5616e82e10c5618ec28d8200812300b4074809101814e4e2f2932ea7230cec128445188a218fa9c7c15302314e36178827ca71713d47cf42ef85de4862853c263214d037e074809101bd4dfe0be937ea71311bc09887c8a70f17542e18eaca6db11bc9b653858ba2178c7bc5383898e415a9b5c25526d54d8e2be9362a6eb00bc11c9374a703007c0fd523785e248da9bfc12321254df61318c8e9f3f09647cf537b850a16ca8f0c5770b8a47829bcc3c3099206c2116c46f253248243e941fd845a07f29bbc09702354dd617781faa6e70954091833d1f9242c49a9537188ea446c34c536fa0721e529b6c1230f914dae1de8123067a0acc0868792a6d3024c0a99218a6cf056408b536585e203e29b1c2850b614d861d483e6a6bf0cec1c7525da4ba4d1a9aec04926b700bc82d517983f245e29acc019201e0b529abc2dd05c2080a48ec919123614fc48e53558312045a641c0ed1905398e13886c50b3d363e73181411b1d445e09d9116a28311a48a052598c024962709c46f08d2384a9a9c47502fa042a9a8c2dd05be0e3a9a7c2e305be04629a6c23900bd4d2e049815300720bc40635349809242129a3c4c708614d168f8806ca687024c08d53418d8a059c8204a838a42171c36a8a82a6631b5449552d785e200623a4c6f50e9149be133926ea1ff049487f50f184b243c2945c255251549f6097927c86431c24190480788ea201a11fc5c5047d4b161369330833b0c740ce528d824a4a32208c013082149860129260a42f101c90b40a5804e02928eac60123a9210613691108fe3096442042d785ae1fc293fc31d25ad4316017927e87370e6c862439f873e4b12935c53d24d547ae18e91ea8e531ca481b51e5806e0fda810c66323c9400e06a90208cb319dc80143358cb20cd299fc57d049d4cf636285a4a6771b5499cc92f11fe1c24498533787b20b527cac02f1f2903260648018a66b013c7ce533184821804017850b03fe167c35c801d26620192999c14f093d4cc681b8574a65f0f0c159532d874e0a5a995c5c50b614ca61448086a64f08f403340ef807203ba992c2770b414c8e01680ed21a9) (ReplayFast.packedGroup 6 0x4044228aab10ba05d4137949e908b029422091e5171903165e2817b0c6e18ac17082df05ba0b8c062802b108a220443f8021007e020c3ad87590fa62c5c58e93970d9e2bbc5bc4b178fc21334092846f25321f2c588c583091503160628b1d16222a42062c17b00662c5c55584cd024a11bc591877b0fbe06bc24480e10882031258bcbb9162305ec86087590fa61d6c3f08041099a049423790ff2532122c00885830f952bbe1ad889090f70c141848101032e2b648fc887b02f60b7c44042738fa649a20b9cb4929a62d8c1398aef15b22bfc090817b02e6527c129827100e21d343ac8f8f01060024083887b867a2dd20b9c12102f61e745888305061204040cb82df05ba2174440833d153209c40b6817310f60ee41ed82471572133c9434b1195fe2c5c5884b238eb23e3c4144b178002000c01190ff171a09b49a14b11824201b43a687591f1e20a45dc4b0f965e05e4a204abf82f20b7c171811b157d2bbe5b194d3169209cc577830506120b7c1718b2f023605e40cf842715b2413c3a6875915fe021c1448bc895df0b7c8ab8aef22fa2cba577c2df05c62af45778b0f269e04740ad811b162205e412d80710e9a1d643c78087162e0a242118b22a2af2bfc58d915727ca2a6c5678b8d29be04ec3ce53e580760fe428494db154d455e2179157159e454ca67921b15c5455e8ab94ad171a537ca6793e5170646c68d8874ca2af2ee49f2874d0eb22cbc01f82df22ad4f96956935184a6527a9a1c2e105ba145c1015157a2ae020a946c26d293d455e0bc934284e7534c5a4827316c53e6e0bc811a84e747ec5538273081a4d447cd8af922ae2c127cdc4cd27ca537c860875b0eba1dc43bf8f9b162600cc03e815102d22cb45b8833d25194d46206935127cb3f542848bbea6a347ec1399227171a18049a891dd27c9537e16f82e302f205ec08d8b2ca9bb08dca2f518985c20b748c4549f846a527a592c11d024e4d3c59254db881a2efaa6cca9b29af10245c154d5806a0082a69cb6323022a9c2048425173543de17082e321ed53460ac934ea99f0b84171802d21ed44260b59108a99b0124a5654bf82b64d3aa5ec64f25b152e647388dd06a223daa2cc27b00f950f604790fea6a305bc362827b26a10e0e13882370a1649641c18018a7cb08dc136850b24b200642ba86bf06554f2e7c4940ca71f10347aa536d8e9e4cfe12f8070a5d7003490451af81260d149c7448f827a123a6a6c267287930460ca9181084a30ec0ca8425182235342069197a5e23c9262ccc591e793bc6333863e9a9b06549e54c5989863cea614c40d1df530468c08c2f084a38220cad181032a30542048e55032b35341f99181032a4bac7eb8033272e3bc47f58fd3295e04741298c1107e63124611936d181530460199197230215f47eb8c59272e30a49f28c1108de0cf43e891af0f22003c99f53e582a2441a975c1951a9a460477894b9242e41448c094bf27ca4bac2848c4ea7cb460412f85c327ca1d3c3ea94bca7cb01c493094589de306548c08c2e9bf73f3494783f103fd06563d184090329334e0908dfa8b2300e4134823705e2533a0cacd4d032a16a401c826d07fe102c85c8eef046e180428581ff27ca15ba0cacd4d0b22334ca6681951de249842058f4a832b00942be83f328061d343d6840b032a498479f41959dd645042378eed032a37daa67c0c7003e4a02669ccb124c2102c6695261846e1444a0d45919d8a3534a668ccd04b649843aa904b1e8215f412d8f3b0d4e164427a803907f23ba2a66d0511dd1532ea2f823715c5531e2048c2ea98311048f24d4d8f4635329e7c329279d3536a608ccd298246046a694c7182630b48c08c010266310c85c8ebb188a13d4a64c5bf217d531e6a694c108163cfa6a6d4c12972531c75d8d4ca98f14446a654c5881a337a2d3c6050b4d530e2048bf0a9834604204921723024bc461754bfa3022fc2a5ed299189152ee28483f4a973460461f54b7899e173421854b581264e3aa17c6a71da1446e34f942ea207446c88142238646088a247c6a7091d1eae3a7904f1b510eee1dd87aaa967517c1369394a9630cec9aa54af82a23faaa56c03120b552ae25485aea953049c70754a78ffa16320b9c389070e1b140b954a5899e10c2a51c0d508cd4dc61f99370a9431ffca06539784de4e5a858d0b1020d2b065608abf0629527e017945ea93b105425b549b995a048c6484be7824e37c25f2cbe517ce0c5280bc629202d36161f284df03a135f66be812d028a36125a8cb4f16a20c529ffc6c527fd526635e93fe8d871adc361476d8c5a1db283ec49b20fa127a197c32f01f103062248095018121a643888690e0221da085c1070216003c20a824ea92f3b54852549585fe03ea76ac23304520c52414c17b1052498a721ce43027205147324e439c8604ec76a4e6382ce0f6413886c50722398c0f79336a92704fc69752518c0216743949250a6b309b49ac4d739ae6108c6a553598c0208dc285935924b15246166948b85fe522aa47c4191e4d52360279084a9170bf414c54898ff63d82a43c093029204627fbcff7022952161898298a90709043008271266d4c6e0b0931aa90309b42d0547f8d46421aa3ec17d1a1951ee13891c6a8f310847af5477874a0b4a984c43528ca136c20e93091c7d42ce01690b2a8eb)) (q (ReplayFast.packedGroup 6 0x2b9a011c0c5053e21ec0b980c505360a7c1838305051e22b413e834f05ba231c4688023033a1bbc0d488cd0e661cb446988d50c860c7493f879f103a19aa0d4c2ab069e031414d88ad05be232416e88c705f6133426381a911960dfc81a88d511ae52f441d839e83530aac3c987590f2a1d3c0b981ab035201c40438aba833b008c15587950e9e031414d8307060a0a3c17d83ef119606741c242ab8f261d643ca874f02e62b0c6ee8af0833b05cc06283c3035601c45764023818a0a6c0b98307060a0a3c468829f115a09f418482b30562087c0ce838500464e4c26682ab17aa52fc0cb4023818a0a6c217829f0c3605cc1838305051e0b8416e8ac3169e2bc45aa857b0e2a204c46980230ace08021c2c29f018a133c1e18b4f070a2bc2267c29f018a2fa45868385a36e10c20cec42f018a0a6c14f8173060e0c1414782dd118e22b413e834f11a24aa4159819d0b520b7c464839505621bbc2f884cf044216641c288cd0e421ccc39688d711a6235434786d924fe1e8441e4599952a101c01790f716850e1637785a9018a0b7c46482b3072a0d3c45682dd118e0c1418481ab099a0aac431819f070a1b8c46a88d70c9e47a2267c29f02e603145a68bdb15c62c142bd8813236e00140008431035243ea0cec6150c2e14d4377819d11a61c9c38e873311aa235c466864f0e920b9a1bec285161d0aae15981a910f90a7e26780c505360c1417d83ef05561d3c3ea829f0b322d2416f82dd06fa1b1458e44cf8b321aec26782df05ba1aac1c483b917920a7c15587550f32031442b828505651aae13b8598899f166414f84cf0bd6215c13b88be899f133c14f8b4911b6215c062829b060a0bec1f782df05ba1664362838b023a01c43a787d5268e1aac2138bd68d57215c46d80710e9e1f5414f94a51691133e5a4829f05561d3c3ea837d88624a642678bd4853f03142f285d10bc60a7c5f58be108462eac5ca915308122ae214fc5bd162203142e88bc916922b7458084cd018a16042cc88f50bca178c35d86ab0b7a0df413b829e86fb1aec2de837d0b451aae1a782df05ba0e2c43a886710ca21b432786910e6e1aac4398833103e466a580cadd018a236c2118ba1201a10ac5804add91b62d2408e813b02424d3c59942ab91b6166442b82ab018923d62cc8857169205cc062827f11ea2c7c3628b2327261e643ec8b2925322b72594c0c51692215c13f8b2327261e543a7859905570a6c038811d04ee0aaa591c599163e1b1435d88f510ae2d240b98aed207e2f5258fc8db0b32215c16f82dd163e01c408e8277071d2c7e47a8599018a09fc42b82df05ba1d543cc82b307722c7613b838896270ffc2038aee9623166413b92b891eb03142f188f5177d2bbe183830505f60c245d38b8f0812533455945098a12167247ac0c505360c1c182829108462e6c2048aa722a62e22157d1bd055d1666062829b060a0bec1f38b49060e23d45ba83bd16222bbc212828f1106232c2cc88f90ba2108c587c28316152bbe0628b49077a2bbc9ae8b0e95df0a6c1838305051e2bbc57d4b11818a2d245ba83bd053623d418282fb07ce0c1c17082dd162200bc9ae828f1106232c2cd8599040223e411e85e305062c12588c3ff161f42e4a6c4a91808249ea47acb75018a2d2442b829b060a0bec1f383bd1165215e42b88db82e62b6242bc257018915ae01e82772685069e13b850b1bad05ce0b98b411fbe03140b981a70ad6215c5c88b7115f2177413183bd0506537c958487b8bba2f1242bc02b0c7618ac17082dd04ea080c0fd823d0a3515ae015804920b50b5e1de88ca85570c1417d82df05ba0e1c1c786bb07dd069e062829b060a0bec0d383e702e618dc31582df1fbe2d045b883bd11c6220c36794d1067a2cb214fc2ab053e22cc15388be853f0a8414f88f8855722b446582ab11a1069e01a82dd05c209d40fd8203060e0bec062829b048a142c29a856b0ad20d3c0b982dd034e17745c841a7924e0b5c46f4173a52e2dd443d80c516920a6c18282fb07ce00dc31b862b06120b741de81a71fa63fac46d88830d9e125c0b983fd11ea03d428881ed10ae227404f8a9104422c7a577c2831195069e0628b49077a21ec14d830505f60f9c31b862b034e1b3c441c2df05ba236c471835b11f9069e3bd8049018a0ef418282fb06120b7c16e94d102e6065c07c8feb11b6238c441885706b6069c47e849511ed21fe8de90a690f700dc13c934282e7113c88440c596c6534c5a4817301891dee01b905a818b031457f441784d600d4a6e40c5818a4d443bd426f8faa462c3e940c5818a105c09080710ef605ec3a6875904de020a3bdc41702f60314090879d154d105e5978417018a4d3c08e8aa705be0b8c7cd879c882f031420b874d0ef64d3c08e935100e11deea4f826904a641d459444178eb209bc587808284df00fc9ad41af84d6527a062cad9035e0b8417180c504de00fca6a426f8eb20b7c1718f9b010503160628b2e835f09bc56c80c50c6e18ac597934f023a05440ab86cf082e2e345898b91099a1f7c3bd82dd29be2dc40d786a7091e027c47044178c5618f422c91e484df2b6406294d1165d031643d8ad9060a0c24080819702f62f14062811f011e09bc266846f21fe498c00687731f1e1f5c20b87df16224a62422c02b21ed09be08f809d02f6) (ReplayFast.packedGroup 6 0x230253fc119032d29f61d483cf25ba31e24d5c24711a5254e4a98549135527b648e81f5058e482a48ec23522b607bc164854d06520b741e78f851239153619482dd13da0b2453e83cf1f0a153253ec9ed13e708d48ad49ef816a3e023d3c9ef0f4e31a40988c708f4f04a43d349ef827e35f24f6c5550aa2229a04dc2f50c52026a4f5c9eb0a7615542a889f293d727ac2a2854913dd27ae4f5855d14f9153629d854d0aa22a0240cc97912fe1bec4c1453f934e25ec1af8960842f085c40c45378a7e14dc53f89ed14f9264e19482dd00a64aea40cc21d2575084e1d2832905ba2cfc4c983490c5a084c85a88189fe7121424189008b5b088c3218ff289f316b427c421386520e941a4862505ea084c95d4ff3a01219e233dc3230cf52f7610c92ba96972f4c5728bdd158a2dfa59fd2e920852b1613386a712cd26564ca8ac515be04f45664995932a2dec09c8b4a932b04ec0a28b3e93274bec1d290731fe525161d28348927b24f449fc93f132612cc4cf493f895a12ac4ca493d927e24f42548944a5f70ca41d282f525d318941a452e5a58621b423f886aa58721d4482848112293ade75b8e7d0b8639ca75bc5dd0b8a3bca652ceb704c6099465246d192be259c23f895c84270764368420f8426083c95dc0b925f54ac63498839050a47b25d0c47517413fd62108ff4a10f1a7c84352959f26459a943c6831f8a195c2ce527fa36e481a58bc17b21fe020c008875b0eb21f4c58b52658f1a469c142801323451b760c191a48cf716ac37c83a10cf620dc36e52638b924a62917d0d3245e18fc3348202a4b34f2c0385247a576376c9618d0ea4371dc43c6944e9c533f948f24a7b867a37fa4f6c54313dd20fe0c1817b1c5114fe29f883f13da14e44f8483f8aa6151c53d453f8ab214fc2a589ea9023204441f52059da20cf471751f59fe60eb4a3b427b82d209ea3c8c7910fcd47ce81c8592a3d300ec9744273a41209ca8ecc3a907d142b68a48f8d24752846a509268941b10ec08c427b84f64b92415c87b025e20aa2abc557206526fe2a584b8937b26f4766869f1d8d26f635090ac937726ec50689bd096628624ddca11137612a44df4a11895612b45084ff5809e00c488280631fea4c74a1a51aba2ce47249a3519b8062464602780649cdf096c7374c7b8dfa31ea614cc29185d3d362ee8f4ca31717749c251898bba4e1a0dbc1b72751461e0d1938286430e54190513f87e644fa3c3c3310f0d0ebe04983ae964b04cc592517f807a462232ac03d2685027e32a809ea2af1814a3d40df8096037a884c26d24b1036606c917e968b008c5a240ef82be03ba879c25921e543ee3c982b0a1c3024c1d78454a1af00c4288823d07f600648c19026a1ab11045ea4b7196e23eca417c82f097542ce01d844f26223fbc0de90d4a1531d643d6800d22cd428e2e193dea0eb0fcc9044af795ee2bd48694e6f84be095c737504d800249ea814d1d71bd9408e28890449fa3013c7ca48298faa20a43e94f9b8aee46ac7d04f31a0d2411401881ed00c5375e2bb92048c4f18e431384589b1f42a43ae4cf58c125012655c1c700cd32462df852127bd2a2e6f08e79030a3482069c0d31e612a1e00b801b00c5299e99c8a67150e2a2c6484a678df21c043798a6695171c4c37e8a8a99231be43788a6295171c245454c7b8de21bec52c42af85060abc93d4c6b8b9e4cc25f5d1870eb52f5e0aa849a97ab445c09d91910fce00043ab91d8974300a4814902327f52e561de92b086e70dcc9874b9189ea49325c6c26716f304fc8264b7584ca0a0ca054b718ba21d643e9929890531dc43ac882896ab1d647d84b4f8f320aca5a6c63f089610fa5a0c5770b8a4df2599c5c525612cb62e290a6965706348f94b29899a177494c87d50fc240e486b4b238ba210c258fc02500e52c760ab929486e705b4049837322f92c4e22790b28f4b00b411742e985d2051c3bc87a48f0f1cd42b3868485d71c249d242e785ce1e1c112409f8636027c175445588ae024c0788b1308aa00bc85a8b1d01d2438418a4b1d88ae024c7e89369248d2c4e311946c88ab18f43158454962304bc5954b0f825a04fc67a4b01936226b437d899895e32bc45808a570e0229da580c6ff0e2e29a2578c7130e221be452d4add80720bc4101412b995631ac0958c7a952b2a547ad84bf1e892afea238916952b13042628f3a91eb3d8c79e84cb1ea50c46188949491bb23746c78c9091bb237467481331ba1237609b813b18e9236e017923c90f704bc036443d887a036404d48658cb61a1a42bc8a5113a0a9c44b483b84ae4ab23c8c7770f22428a3d0cb890f4220ec2068aa690771e843cf8307060a0bec18494db15651e863cf842f266a486c5df479f807a08dc8c441058e9e500c003810482131dc408445998b322e223a4c0051f510e1616f82e307091cce13682370a160062396d1c923311c8614480848e3b058c93246e384ae2daa028c2e105c60142355c8e711ba0d6c48a468f8296277a2ccd0b91789133e29f855911450b2e14c82ca87df09c48fa4385831a046a155c40d15c50a7e25f930a818b00f482d402380464d74011842529b2031454e840d25e22e9a062c02325e22c4a011caff018a0a0c01141a98faa1f4c3a787591bb905ce55d817b157d008e14f8173018a008c12c819d84ae)))) (q (q (q (ReplayFast.packedGroup 6 0x46ca443c4c724fd221625f927e8a6f047416083a9042614dc379c117023a4f3c841812a8ae704747f992c28a6f084c33988e905820ea41e98573227603b408e92dd2306221421484bb0de614dc443890d200e18d42108464921b047447892c302063862443c483110e0d8447788938e0e3d6a443c4831da237c4383810311dd1bce05780b90842015c01081e30de5221608e92dd110a0574486488587d607ac31486350d962214473890111122454081848506c237c2442c537095a23cc498810306c237ba29bc885111e224c24086fb1eb50fae1f58537112612a4443490d990a3b222b9c11d0ae5241e7688ec9098a3b1247accdd025a386a29bc4ab095a2432160c329002a0f9c9f3862305ea084c0dd81c125ba071c1f48673230614dc5bb862305ea2cc49ec812d026223d44838fe30581241e33b8fd7093a1ae45748ac904fa098c4dd48f595c23f5c5e748e9802a0e9c148c28f08560a42086c25b0219066e1d4819a84330e9c10c93e681370ca4057809a91bb2a5447a47a786be257a277c6fb136d133e378899e894329fc38286f113610d766438cad026233a2179c1d903fd0b0616082f316222dea179c145025a2cd2160c313061e2b7c5608131159904ae3d3812b1afa05045f3412b8f4e04aa111c4a118f1032624d8c78802b133c14d82132306005416382c105920bcc82180c906ba456c1f2913b04450d7616482c1058e0a6c7ce90a10f0e088e27788dd11d2241c11188b506ba2392483c8c106ba23ba474c8c906ba22b246ec89506ba226a3b6c209249513be42f886b10c621cc111c20904460c8c3239248896704b40a28e268193133c0648ecb0a223ac2064c32905e6005416382c9099e03240ec8fa3096613bc9f346f3919a239c12388b8896719c433a857116fd0bce00a866705e60b24163832921423e7407d43d19b4632b40a08ed2857b25744bb835f131d0ae66458ec480ab30a47774015857a199c32e84cf0426460c19482f320920f442598f81220e00540e386f2802b0af4311865d0cce0bcc16e8329042612cc1e89183099e1db41e78ed5002a2a1c07d401585ba0ca48c18213099e0af4311865d0cce0bcc1e884b30eda06ec1e793e71daa3e0488390490226005402a82b9123a265202ac1d9059e07cc010401585ba0ca410982bd0c46199c179865d1f02460c26783d109661db40dd8113079e4f9c76a83e5086a00540268219214209b402a476d9f02441c82486f381ea23748c08235150e23a408989a087a3460c82484cf04260ca42598f81279e441c0e380f5230208d454388e9022a27c215ec32907a20bd41f2913b2086071c0dd83cf015e02e4267821323060af4848826d09660bd496e91070de6076411481ff22f2086416746f38ce64f9c3b68be317a62cf457286cb025e1bca15ec32907a20bd41f2913b0966084c82181bb25ba441c1e780af0172133c48386cd13ea0ae415e8a7b27ce2f4c59e8ae5025e2d2a53dc1d9043245e40ff49f587a20f9419482f5227612cc109904303764b740e3843501da0f3c05780b9099e460c02ac9f500aa19ca4fac6cd096601549f38be317a62cf45bf81310de501561148055059e27b40fa83fa920f0f4482181c70ae7460c24d43d186520f4407e44b3846e15d42b981f513e90fae48b8907096622221e8c32905ea0fac828821322fa02bc82184cf2306460488388e907a227c64f889a19bfe3ad47278d3d14f626824f9d43508460fc21e8c32913e608d41e8857313eb086c16749f38d0e4b5439b849c87a308d4a3282dd03ea45cc2ba83d10d0d27c64f8949b190d27c64f88df30272377a4f8c12d024239021f5c32905ea02e48c189f107d60e9c4f98ac513ea09b41674a7d8a1615d24fac21320860fac19482f5220e29f489d89f3075602e42679183150227d2562c3fb03ea0b3a4fac9f51e2607d42ba4a818d9a29fc1fb8a808b5b2b141af897f12d616b44a44ac5928e25644b285ad841216b24fac6cd13ea29fc540ca8119ce3b32540c6a30d423c1253fc9af13661be44db49f58d9a3b447848f15158a32fa379cb0113ea1c2c379899e93eb26cc388899c92a30cf44a849f1865227c411a80fc93e3133c4f89465178527c619482dd07a20bd48b9915a93db30cc77184091ddd26860bd8938932b3ad465c8a7b12a3096c4ad491d9bfe3c0c0988eb4899f14d495f84ce8a8327b42a085450aba27c2474c3a914fd19ae7ad8ce504b61b4229bc67727b224f45dd44cf8a6e2474267866a8a9b15142ae895089df0f3c92144cf8a6a133c277854d0cea08749f3852f079e013c921466b8a8a4a422a6c3290cce0bd40579178899f084c26789f5058e14dc48e854d23060b748508a81017202d40ff910703b219cc48f866b038e1ce41f58f9d248519ae48788e90df614d43498995129e25cc4c483230a8e191c33589a110360fc441c85a923d9265616389951da20d7445d499587ca0f84397849d132919ce33983ab27cd2a0619480fb06520bd431189f5058e4b440ec93e7079e03e24fac4cf123a0b3c2a681f5243e14da267c537123a0b0410d84cf0ab226ae2a38920899f133c4524537923a26ac160821b13ea14da10dc3a70cea086c9f349f593560b0448e853506520b744fa89ec8a87150c49149f58cea516c7e349ed8a822a042a489f49357084c47789ed1356) (ReplayFast.packedGroup 6 0x26e1b092d880eb26e44ee839d02060d84348855725b10176194801500b60c2c1f381c1230621ac194801500b60c2c1f381c1038e460c04d869d093a01d402e83e90dde06ec0d18213106e0324391886d10e611fc33c881d104a1fcc3f784d310ce21c434886a90bba3a5a064c86d10e61a7441b835e813701d402e801500b6084c194830b07ce06ec1f481c1038e460c43a871b10da0b041e940758652005402d830b07d20f9c0e083130cba1cd417a81d9017203b495f8217132615bca0281f50a16144403a8e09182e3294430405d8a6a4afc02e8329002a016c18583e70382253a02ec5350652005402d830b07ce070433381e705ea4afc95d821d0a99016e0f18535257e078c111809b002a032429a8fe900ba016c0ef40c983c6088c33d8171019221cc2ae885e83c70ca40f18663057a07cc111867b02e203248c182c190d6191c43942bd8e561a1a045c049011507ce00a81e3057a07cc111867b02e2032416083a90ce6084c436835f90ba0e4c43342bd838e1cc41f641f38192088c33d817110e5078e8c182130ce60b041d480c9044619ec0b882bd03ea0d7c0f981e312f625044d48989134a265c25688370cd5078e0f9835f044619ec0b880c905820ea43398213230614fc0f1881909de26d4267899a8a7f1914328898c87a7219c42e8873072719ac43b41e383e6084c33982c10192088c33d82bd06be00541c981e307a513be29f89b687a7088c33d817123060d7c24e82bd04a60324160832901c20b9407c83d309dd14fe4a1899d0cd626ca277ce2319ca373c7ad808f00521da486d4393844619ec0b89183093a0324160832901fa0f4c9728f5a83c7078c95d80ed009e0fb439d81e902e207d41d4839309de12ec7ae85fd04f913be1d49183248a528c31c8429084e4364299857113410e4e25194a3127907ce1af8329057a07d4111867b02e2032416083a9061e19cc8c182dd0cba07cc0f4868720ba1cd495f80fd219613bca51893d072513be1d484bb248a18e4929856e8727412477c435f857a088c33d817101920b044748673002a084c0e3893107da1bbc39b886323060e4c0fa835f09de26a44c489a3134a406c41b876c89df21c41c981f506be21dc80d883d103e12e4439435f930226dc4ba89a7135e26cc34985ab0db220f440f84b8857b088c33d8171019223a4339801504260d7c27a84ef0f7e14fc15e81c712620fb42cf86ef0d1a16142c48e6f194116164b489630b56406c2c288110bcd0af68c182bd0f7e12743d3868d08fe326c4a88de88d1b260412389668a7f084c47480c9044619ec0b880150ce60d7c27782550a7d19ae37d891c8a7f0324111867b02e22182277c4f5230639b4277853f12ce25744b4895b12b2259434886f11da24ac44168f87191224e229fce6d0d1a167c29f866a8d1b39b412c8ecc8a7f17f429f466b9da216b643a88770de221ca277ce6d09ea0ca432e886104b23b342cf87350d0d0d7e111867b02e203244748673002a084c1af8e6d09de197433581ef0f0e16b44ac8947054a258a335c97b12e6091c4b044ef9cda460c43781ef09de16b612c8ecd0a1614fe12b8cac89df259c4ae896912b625644b289470c9a1bc4958881b25810d7e111867b02e2032416086730426460c194853f057a199c17a85ad038e0f4c9f887a722760d7c4f884ef0cd516b60f780c9044619ec0b8801507da16b439b9183093a4afc285851112a621d22d6c01507da460c10980c9044619ec0b882bd05820ea41c988e90ce620dc2d6435f92fe26cc1af89648b5b1bbc3df87850b5a26cc4aa868d12cd16b637785ad107224dc4b48947095a0a9449cd09d12bd20e61af829d12911efe4b5897506be25623c2c7850f7e25ac1af8974906f191c32689b28f7f1e143df897f06be26ca3dfc6790d1a206c4a48957073f20e41cf478592ce25a44b290010edb20dc33c4171838205c233dc9ef0cf51b6e191820904491a3614e876c8cf719ec34681c71fae4f3a346c67b1fae46ca340c323246919ee06482c107520e4c47486730426460c4bc86632042455436686cf0dde1cc4395872f0d1a24e436d86810cf624ec4b78991131a262c4a587bf04120c8c15285590f0a20f236dc99f12e2261c4cd8999129a191c2d593eb0db524e601a902103d201d236dc559258119ee4bc902122aa1b34397872b0e620b0406483a911d219cc33d46819272260c4bf897d095a1b6c41e881f137e1a044bd81ef129119ee810803500ea07d40f488730c8e218c43b885d10e2217c437854b0cf525e60648673002a25e41f681c1230621ac1f681c1038e21d489d886d13e311fc7ad89b58e0e1bd44da497984460b74160830f20ba27c47f189f492a73bdc77e86a71d61250e4ce8943095a26da3d3c9790f4e26722a6c54d12a5253e4a785552279253e4d2855d129d27d619482dd05820c3c82e80f893e302d40ba49bb9182154445d42238652088c0e092d2932b130c25f8e328a5f14d429789ea9263071c9e0485d90da21742568876923b19e441b839e8447084c16083a9022d032616083a904260ca408e80c9038e088c96e80f88a6f00d403a4223a306005406481c707da1cc411182c1023a277c9214223823a088a064c11d05820ea410991830a6e247496e89310191263e8c38e5892ef076c31f4931923a04747f1491d8a6e)) (q (ReplayFast.packedGroup 6 0xea40118b4507ce014c16b8ec4875318ac31e909b08b109be14d82fb060a0fa45f0805b16f9088e15581df04de10741118afc84df10ac13742ab88562bfc1558ad90506166419fc57b16ea00140008faf04950aae20e81df07520aac5af8b6b081a2a5a155c3a9083a077c2de85f9067e2b5c1558a8c867f0cfc1e3d22717090cfe2cc87a1176e2a842bd802520de0cfc83143a9883a077c1d4841d078b1e845d743a996be2dac5ac83a9080e2d6a1d4c03121ed0e762c6839389ea41121c2cf9f0ffa20143ac8757209a496a1bcc4f506be2a6a1b6c4f515f20d7e01e93a2867f1d54350904b007a3b142c6826909ea4d5a17bc5810b31014601e80508583229c451853911410af610f939484df211457d84071609088ea668b84843b058c7f54207806a4e8a0efc5f303be081a109d17f15f1081e2118baf154e10245cd41f99536535c5c241df8b3217d42de93f7005e08f49d184f522fe108c5ac81df05062be20efcb8315f23e5c81d8f9e83770fcc2c787fd25de1eb45b4846f070a2c9a03ac8e106a223c202dc3bf1105014e1418afc802b005402981bb002a0de41bd849f00b6081c07681f903de199c00a82dd00ea077c107c04d00c501d600a82070796016c1ec8075065207e40f782dd16ca42d40314075802a084c0dd820707ba0ddc955837906f6083c03a825719b5086e4d58926843338e44ca8e3683e7096412f8c9283cf2494200890a81371bc4455405d813632d202dc05d24da00541bb805d017a19a402d832905ba032407c81df87963e4407ec62f08b1032601780c880f748744f6405d83be0ca407c801506f20dec0e38075002a017402d837706f201ec1fa8cb4815f02bc6d581331c9502be09d81411b11017619481f3038e03f400a837b06f20ddc0f3821b03e6071c109805d24e208640ef80af043a21d443788730b121544787421d827605046c382651b21086e4618861090a22d210cc1c700b600541ed8fad09d5085e1d483a70115079e0f981c7042600541bb837906da0dec1a7832903ce086410b886e84330ca400a834f06f60db41bb821303e6079c02d805d043224b42c4821a843319141948015069e0dec1b68377042607cc0f3805b043a09942c48587120a24a4111855104320b2433f83231151088e8248e76843b016c02e821a83cf071c4dd88c11176230c45a864503ce1bc438288c5117e0f1c81a88b7059210dc44a84430646404440e867e83cf079c46041f3842600541bb837906da0dec1a7821d03e626ec46088bb118622e438381e78446079a10ec01506f20dec03a821c84474b3425c421d80b6017412f821ba0923c1210cc823103a1fd480884fb0c3e110a10bc25f00b6017400a8e6502660bc46e942138cba19c400a832905ba4afc34383dd079a03e407e93e7046245ca0ddc015065206ea0f9c6d1042607cc50b4213890a120c503420f9186230403a88931171081e00a832926c907ce2408a0a83cf230c45888c10c864b620f1c17b04dd077e178801480b70ca400a805b0377071c9b24171805648c202dc01506f20dec24e926d002a0ddc017805b019308ac179405b802a0de41bd836d05ba19cc06481bb07963e441ee93f327b2016a064c01506f20dec24e8329017a03e205cc02f2142018a057c23d21423e5202ec01506f60ddc2d2405b8ce219dc1f58b3917b2017402d409b99a6392a03ac57325c9017602e8075020621b4383887480eb23c438388e680bb2224383889080b721cc4778103111d014e19482f101f50056194805b002a083c11580fa802b0ca400a805b0426460c16e805d00ea198c80780b9015e0c2c1f380ed037607040ec83e90e5e1cac38d81c706260084029821d0136032425d8465263618d43679127083629f42a089ec81934b747f188f51d91026e25194a307d501d602e8329002a016c18583e7038206ec0e383e90426460c24e80750cba1c7c39a82f525ba032404d81df0ae605c20efc1d917b905c60b883611be2040c43e8879054a22320b8c89b11da0a94464409b8652005402d830b07ce07640e081c72306127418982131cda0d8495d8219043a16ec2b988f311da23242d58ea680eb0ca400a805b06160f9c0e081c7230612741098075013623c410988ef00ba084c44d8329002a016c18583e7038e084c4738213002a0ca402d830b07d20f9c0d181bb090a220432686ef0d02206c40e88250fee1fcc3f784d309a212b474b8329002a016c18583e90dde081c10988f30e4623b42ac85dd054a174435488c90c3a086c29188ea813701d4194801500b60c2c1f3805d07d21bbc0dd80c9090a19341b08691013620cc416881f0f5e077c0b880150652016c18583e70376223a0efc39d067d05c6340923505ee40cc081887881930ca400a805b06160f9c0dd889100ba084c00a832900b60c2c1f381bb0382071c8c1849d01924b7448640c984260054194805b06160f9c0dd81c1038e1bca03ad183120a0ca400a805b06160f9c0e081c723061274480805d0652005402d830b07d21bbc1f381c10376084c8c1848300ea2714529839d02060d8434890331be21ecc96e883505ea190404d407580ba120c194801500b60c2c1f486ef07ce06ec10991830c8601d419180c90aa6151c0b883c5013505c68c18329149e2944333821705e9032637784830c864b0440e87f311ca) (ReplayFast.packedGroup 6 0xa5c31582fb04de081c5d4426f8a6a18ac17d8521139e27f45e286030b2e1a1451a8553147101d62de8053057a077c109805b00ea1064137837d060e0c1414b82ab064600ac467854905ad0c8e2c085350b7a18ec315832306da146c1e9436d8aee0e72191c7fd100a1f3c5aa8757192200040378ad28557160429a8307060a0a5c1e984f505560e1457542ab860a0bec01589df20d209d49ca8b8107ee019c05b82ab07ce2d4c1de82ea84df0af410980750832016c0ef8307060a014c14b8afb06fa014c585852113fa0f4c27a8597161232448c9880880eb084c02d8535060e0c140298297057a18ac17d807504de2c24301831f8d0a0fac1e6426f8426016c0ef8307060a014c14b826f04420fac44b426f80ea084c02d8535060e0c140298297057a18ac17d8ab7156a0a1c103c6030d0a0f3203ac21300b6077c02985bd00ea081c1378ab706f22a342bb858d0ffa20143ac87571f620004037426f844201040d78aeb06fa3f0a103cb0b151e0db455d906f1f123e8203ac21300b614d402985810c26077c1838305052e16f431d86370c5618f416f82dd040e00d427a851b07d6517c3bd8275007e09bc5478af70442273c4e489cb0a8a0d6c1a8807513a109be1378ab7153246e487787fd0f261dac2c9426f84424a72109caff00a618c42af81df07a6014c318832300a60af431886090bfe077c2de821304de2bac837874d0eb20fac829426f8c62157c103405b83be0af402985bd060e0c1417d830900b60c7c304860317be2c145598bdb050e43a4020875b0ebe1d3c81c8799056641bc5718207006a13d4a2f859321de09d41aa8b7c84270a1c109826f05650c7e02d81df057a014c2de862b05f60c7c5858b05151e17fc5848577086e2aec012806f0eaa412c2c684f50d0e15c221bc307060a0a5c1f5929716122c3431b862b060a0bec1f486c9086e2bd218fc05306fa016c18f8ab106474bc454d431f83be014c15e85bd063e17fc10982b3179209be874875b0ebe1d3c81c880d20de0c8c2bb823f08fe09bc576447f8dee4eba191cbe915ce0efc01a8ecd04ea517a18fc0530c2642e45c7431980a62f22109c041102e1e4a02dc2bd00b2077c183830500a60a5c31582fb0c7a00bc1e9945f0b2e084c02d8bdf160a184c9ca8b7d050e0fdc18c82eb0e5e1ce41f3806701da070424f845886330b7c16e88c706a22322175c6370c560b7c16e8a2514560d6c1ac8a33288a25b202dc307060a0a5c31b862b05f60b7c16e86090ace0fa4364805b041227345128a2b146228cc18c864f0901082616f82dd04120c7c1758a29145e290451d83510c9211fa175c31f05be0b741758a39145a289c10583550c9e0b9a175c2df05ba1c241758ed106aa288a104c9c913a20bac4e9405b84120a8c02d8b81050e2bd2104c3050c6e1b9c16f82dd041229a45238a6b149a297c4f383230c8612061ad847f84160b9a104c47f11fa082416f82dd0902291452583190c9e0d6c17344818c861b6c3788789104e4b0223fc2df05ba275c4ed89e313ca0d6ca25421383be0f4c017945f0b2e13d42de827508fe4bc410980530b7a12045758ae70afa46e4a5344818b7a0e1477e447f960a2f6c1c28ae287eb2dbc2908b5a87d70df45b7828915e50f361e6853b0a8a27fc2cb8a36879b27f451c85970aa228d20efc3f500a60af41e683070832087c18282970b7a077c1f581ed08fe2dbc5798b5b0a420a244fe447f83da014c1be88ac87d716f402982bd043e0fd417d8307048a10648228b59208a0fac8228b9283bf2dac5ef8b0503be2e9a221c03504ea4d5a21bc3bf0d4228ca1fac2bd0832014c11e92f1060e0c1414b830905c6015c5ac837d03ba22b21f5caf903be2e0a1e6c5630c610af615e821f00a616f42cc85810c2a15a411e83cd084a3aec0fc43cd879a3aec5ac8b9325362be21e6cab7152e2a3c14383cd21f50f6e27a83d3805e4e8a1e6d1b90b310ea627687f90fda13ea15ec0530b32160415e861486cb0fcc8f042bda2fe2e22155c3a923c909be2c6822389ea081a0efc047035f0a1c94e40758e6a1c9c4f2405b85be0b744ec82df05ba0d541b289d480a70aac7ef859900a61e8c155405380a60aac0ef830705f6091402d8075035e2ed20ddcf9f207649ea0d7c0230c6e18ac17082df05ba00d40fd8275272a41c45be8feb17a21b3c0a586a720fe2cea03ac05b05f60c1c02981df048a0aac03a8aa1004618dc31582e105be0b7401a81fb04ea4e548388a991fd62aac367814b0d4e41fc54940758556014c02d81df00ea186c17d8307048a0b7c16e8221112a226444d840d04ea3b141a8835b113a1cbc45440758c6e18ac16f8b5f00462d647f58fed02c6052c5b386cf16ae2c9c353907e80b7014c0ef82ab0bee06bc02d92971d4218dc315830505f60b7c16e83e90d922d5c3508075110506be15585f703be2dac31b862b252e1b24137405b85f60c1c122862b0d0a18dc182929707d21b2402d8221114e22a444e87091799016e55c805b1531014e02981af0bf62d8a0d7c053055616f411181bb00a60aac0d78b5e83771664011909b035e4f8c5b38b570af61a9c0dd4223908a06bc5ad40538556077c2de8223083a0bdc015805305060af416bd29d007e416a029d29700fe0a6c0158307060a0bec7e9828f1faa07b41fb80671c52))) (q (q (ReplayFast.packedGroup 6 0xbdc6118ecb1d7642e427a8ecd0b7e15dc12f91c2860f1104976430584ca3e843fe88050eb21d5c7d8800124b50bde17b90451d610bde2d49335251e3b2c75e8521046a228c144857d23321d7c406855b0b610bae3a787d5240d0b8625f927485af0b5c2038ebc85bf04cc85f42dd887210ec4f9802085af0b1c99a8c22858f0b142068eca858b4bc475842bfa132481a15ed23b030a11d4047810982121d6a15dc095007205b41788449018d0aae2e582212535033e06780f8852f15ec12e8c8e84df095c3a49266812f025ca4b424d819a13a427181a308ee1112121c3310d0908c632d9304813f027c80291e28447197419540dd81ba488a05dc4390175084e80985a28413455428b9127092e4bd20fcc4411721079e0f3804d0096090a0f3c06100c608c47c8419d8afa1f420b9c5770fa103d611b8018814b2e2402dcb6300b602948c0803102e60f1420c905107ee106c2208197177203d457d8ba517aa2d0a07ad181078a05cc02890510836016c01883f70882065c5dc82e305be0c24182819f023610d425e8b4901ea1f7c3ac819d16063edc59b419d97aa2bfa0cbc0ed046a019a0b9c3c50062016c20e841907ee106c0b98637060a1bb402884350c560bec31e868908b2137426d849309222c6c592805110e612845e6417380a218ac18382fb0c7a09049848458814b2d8c052879f177d03d609d82df05c6445c244846f02362cda062c469097e4452052cb63014a0f1418383090832015c06240a5884a2a9c2058b9a80b71e8c56c4053a9820292028c05301ea0bdc5b6805b16d60144129825f04ba2b1c7368035088615a4a2f40f585ee01440b9806b01e905ce0b9819700a2094c17082dd03ce15a40ce820283cf014412982e105ba07ec0cec03504b22b9a0cbc05300a2094c18382fb048a07e20b9c05104a600bca2f823d00b6014c02882530dc641a4571405b80a2016c12b817300a60144129865516b105ce02d805300a205cc12f8b6c82e7016c035805101eb09940ce405b8a6a0bdc07a805300a2094c18382fb04b2016c56340f580a60144129830705f62b9c02dc1f920d20912029c7a303ce183417d862b0c1e1a1418286370bf61b9c303805104a60c1c18482df05ba016c5f48ae7293e07e455a82c904b63b340298389070e2d44363849502da03d40cb8b2080b7079c30786070c6e18ac10486c70412079c303860d00a2094ca4f81f9057e0b240f3805b297e014412986070c1e014c16f82dd070e05b40b9419781c6511c42d417386120bec07a87a3060a079c2fd805104be2bac5468ac3157a038c20f8abb032e05cc144893284131e8c0f386070c1a014412982df05ba07e4164838904be084a0fcc63b0c560b8416e81fb003200f428d405387b2014a0f3c05103ce105c3cf81f90b31079e0f382088427097456542098b3201441298b8f007a1e8c12f94ca83cf079c2cc805104a6527c3d1825f1519079e20681e683f3097c56741e78b3201443d1825f15ad016e31b862b0c0e183c36440538c6e18ac16f82dd07120e1c0b386c680a3016c02980510c1a46043cf842503f1014602d80532302079c1e3805300a21094577805300a2109402d80532302101c2068a9c80a3014c0f38bb5041201445cb420980b6014c8c0840b1541079e20f805380b6084ca4f822300a6016c306863108320bec315860f0d0a0c1431b86e70c0e0c6415d82c703ce2c245f48bdb175214841448a31147a1bf451c41e784120c6402d82c50446084c029860d0c621064315860f0c0e18dc017826907a652cc364806707ee400c12681e70c6e18f41448af6849b0a2458641e78d420a240f38afa84130c642bb805b058a0b1c15d82230426014c3068631083218dc307860700b216f431582dd005e09a41e994b30d9213d41fb858d0ffa1e2c3e7820919222eac5b986a1049a09bc17542098c5618dc36482fb0d0a2df410482ea84df0d44514422384462eba109c3190446084c57e829715ae2a8401294110b31084e14b831900b6014c31b862b060a0bec16f82dd0c1a181c30786e70d0a0aac01e82bd04de13d410982d7151e2ae418f82bb058e09a454c86c90d420a245198a2906a228ba18fc319063e016a109c2fb0c561a14182863700a61b9c318831900b62aec5718aed04260c7ea2f82bf05920a244fd8a010dfa27fa109c31915da0c1431b80530dce016c2de862b05760b1413486c915960a2435082131482151c4e942d780b60aac13784f506320af42bb85bd23850af602d860717890aae14b831915362b3ca0b8af8852f1e8c02d426f807a0d7c162935684471e8402d420788f241d20efc9e113d21bdc384870f14ed01d63fe87cf1921016e15e841f00a6077c02d8b6f15e6081c54b80750446505c563407580b62bcc1038a970082014c5b7807516da15dc2de83eb010a47143ad420780a60fac029805b16de01d40ef8307060a0a5c15e85bd040e2dac3048ea116da15dc13787fd07b61632137c5770f9e42f420d8b68842715dc2d88a3d1472202437891f2840f2dbc5b685770a6a18c420c8b5b07ea32444e78555238a202203ac05b00a60c1c1828297057a18ac17d85ff0c0618c418f8b6a80b70c1c1828053052e0af431582fb0612084c02d853506fa01d4137820717c909be03a8053057a077c109805b08320df429a8307060a) (ReplayFast.packedGroup 6 0x3bdc8a98f548d7b0ef471246b5898e020a33ed0a121ad0ca61948e528cf309a4a30456184da449c28b84470b4a1acc2b0461784d251322b8c241006214440ff9271040209a48c1432384ee0c8c2d2438b88d24ee2194c67903b34bc472440b1806208f4032851124e202dc33e80b108a6112c07480bd03b2076c00c853304fa15bc2b886170ce21cd4393838b0629081e2bb85dd05d6496c83182070e990a060188511047a3e5499392711f4645c405e8329019d051e3e99272820b1e3481c93b5020a469c8d087bd08fa0a040a346af9f464a02354d21b0eb51a4e3ff82968d2309fc08646738ce643b2346c0b72375043e141810e8cff4bbc3fe4185a0da10c2087c33d08ea06148a8875b0ee21e3433f810e8d0309543ea87d30f1a1d647d4800b1f6119fe00782488cf711a425f848a882310449c446758cea50a215ec129057919e62038e5c8cef096472f467381d200522b0c1ff0032076c334863e842b08542b08fce8cd730bc8c08d36868f06140979160858f0b1c61140db9d2e1e8c66d40bf82d602fc8ee40d1888249c205fc093006645ec08a83af033e0d7c06880db229e0d1c05f46679932338493f8c64815b383c6de8d551e7a452466640a7815a000c0534663808e43fc00191628cbf472436e465da2be1b149fe435991da21c41ac88de8cb7159481646558a823f1c9054651a4163f3c2a0464f8242193203ac07525c119368958fb68c930de46ce4643a1a20de2320c13904ce01c22a3c13b0a8d0c061808fe08c7b11bc879430386060c3c1f4463b82ae516231cc261198518de72e84c71e7d18ae324862a8c630a141448d248c570c74920916a8803100478e45fb84ce17ea30fc25527c10e360b3838c833b0fcc0ce45f3805217ca294c5010a5118761628e6c8487195c121460580524612116c5c3045917ee01490588bef00a49f740a3a8ca38fa013c027014517ce13394228bcf19c439e45df87e64f0a2d5d28d217516260c28dda85cf14f4105835105cd07ce0f98efc89fb1a6c27e45879d8a0cf46fb44d189a20a241428d2087830f0473583c31c750f061df83c11c6116168de82b48ae70bfc7ec45679e220a2469e4563867a37e22abc0470a8f060c8b0453f84c63b4229cc58325dd148e41492988a37178c2e88f7c89f70994143914a88cb013c025846489df461c62c44eb8eb24ca2269c14d031a045a25cc4b922c9020e0238183010645bc84944cf8a16337a25cc2e3013249da17ac2ff05ea43120c3c18726ed0dce2ef8ea085f70dcc80f8daa83e307c426742438e56090a0f8c4b90072145c285865f0b2a115c0f886710d124a1c18082fb0d5e49dc2698ee9002e106c20c8467087d134e2858517005e30a20f8c517005e07c4285859509a512e601781f10a2e142c2ca84b9099e134e2a084d318523ba2269c419083a4a3a267c5170a163bea25dc4bb099e286437c8a1489a339f41418d40899f1bfc3888a208977287450f86fb142512e635c850b0b2a4a1a25ac8bf112a0a9445644a187e2448c100449d84da146a242c46921e5120e8f28fd5088213d43f2848c8903171413281af050e00047e0447fa52a413a156c3b90b7a0ab442b444585fa0bfc17d8303060244d2221d375003e03c21ccce9b1aca4604626432d87321ea2161c32d05860fa21f3c1c121110dde19682c307cd0c96192837707cd089610585490449051e88081470ef21ec2173c65305cd03968f5874701c9039e0738014887340c49b044378a2e168219fc26505060cfa20bce77201a34e21fac08f20550f369659272873b09dc2cf439184ee4cf2191c6b50d82449c28b844b12ee0c8a1c2ca6f14e21c2452a4379870a049c1bc8c0a871b137c9644379873a0de4a54438b8c7e0d0c1c54379824e37e40938b31079a04cc0938ddb053602941bc8031045d0de608e813f06e60f3414d80a5071a0c3c16284170266049c6ed83cd023a04fc1b9837900520e341c8869d07ea387a20bc03107b612441fb43f584be01bc3aa904b052a17642ea8e2e87231af4162438d823a049c0998ddb06e645340938e23023a04fc09381331bb60dcc1e683790052387c2ec94030e9e41043ea83f508610de66f786c52682398c1ec948304e20de41c8838d0c0a141c95f8e231c364cec71043d389ea4c6424f43cd879a0f4c1b98133024e376c014813f023a105c26f849f0d7a37ba20bcdf91c3e1774132925b05d61d54825904509ea164c34e904107eb388c2628e1a87d73f1497983fc85d70bac92d43db806241141fb84ff088e1b0c24f43d3824e04fc6f7811d06e600a41e6827704ae01bc3a787d50d8a127c25e92b90b7a10c21e6c1271bcd0f1e3ac85770f5a00347d84385870a049c707839d823a04fc09381331bb60dcc6fc8b31165e37bc01e8ebb07ee141422386c328590e2636286bd0c250e1e92d8f931f610e161c28127081a4bc470e4385824e37e21beca7714f21c2452d43798bde168a1b9c127028238621b6c6bb0bfa167a1afc30105fa067a198c03b089e0dca195c325065a0802191c27715b90c7e20a858a863311a434f915885ef198c17a424586160bf412242d78daa42f42da84150a3a12d422f9434858b0bdc76282d7058a3b2a0f3c5f5048242dc0f343098aee097c1448813000a00047d791a085ef3ac420e8ecf083e34b43d18ca925e2)) (q (ReplayFast.packedGroup 6 0x51e8648146893312642c946b58e9e1e341374539899a04ec9a244098cd211620cac5d9294905463a6876281a30514a3f40b1897e11a401481410ec649d488a85390e9902ae27a80d081071e8c0418e750106101c83c8e9a8107101c05583ff01060544204909b06524a9c0ca80b10dce056435a80491f2a1cd2058c19501564a9c0a880830dce0564890875b0f1a02c475846e7a2aa3bf20cac0ab080e0ffc204909b254e0ca40a880830bba065494486b500923e547888eb5276237fa35ac71f1a8106562ee80ab07fe102484d92a7065205440418eff0db23ac20a8c083080e02ac1ff8fd509ea1cc484d8329254e3f7c83c8f6523163d9c765857704c61b6492e86e68107101c0558195085e0ffc204909b06524a9c041842b02a2109c88c91551a7a3ad4785811d0d69054621781950156101c20483ff21360ca4041802b1dfa34dc2ee80ab07fe4a9c194804723561ce42138dfd02a23b2239cc5dd01564a9c95282530e723ac2041d2a7213641e46e48ecb084e10ac09a8f5d1aca18dc041440988121cc46174527803e149a39cd12105060ef4957472d8ebe0a0c5a7447982b2420a06ccb2b09ae063408b80d9105d02ae05584071dee41e47aa40ab806a3ef439c876900d60ffc0558739032a36a473a85dd0e5a096423c472da7c61cb223cc0470af61774879927f224211e481e47398e721daa3b6c42b1acd1dae83c8fdf0e8f101c7b2473980d60ffc39887390157101c0554739a0f20fcc10e868f080e3b2c9c48e1c8e6341e490b472d9a6e3ac421481430d4e3be423484bf212e49ca38dc1430d4e11a424146e79aca10a47ae46e382de277a35dc42b1c011aa667c84291b59042e12a810a899f05948aa448f8d76186223ec4cd065111ee6b7918118ad06567eb8194821705ec19e81230215065603583ff080e065218fc0ed27aa4bfa0cac15d015502c66fc861f1dfd02ae05580b1032a0c7c1408cde8717454c13e90d6863f02ac0588cb2837709dc96b41958156530c058c7a3032a0ca405881bb008e2c5c266831f24fe37ac73d8b1d0e3639b218fc4cd24fe41e473a41bb8f460ca40ca84cd016206ec20490791faa13d418f86e324be0bcc736431fa4be3072179c27520d106ee19481950162531c0dd842b1a7906ee26683f3047a425469092070faa15ec8d391c123fe06ea15fcd3d08523c2a116ce79085234820ddc7d52072177459493b504b21a7c23e86e70856350c69485f104ea055c4b14195816206540238ef720f23f5427a81bb0f463a920ddc5dd0375054612e86a881e300d40a8809322f603c41d7833b216a1ef40e98020832b10ac6b040b18162065485c8f64832b1cd4058d07922323bf2055c329015602c41168c6519b6338c2668194845b0ca415f82f3045a011c7aa84cd162e06547168b1d1db22ca43d18eac845b0fcc6bb8d6f0b8608b426692991a261f5458e87e1207234bc0fcc31f03f2123a179cd3d1e0613340ca8f10857f0ca483c8d371dee133477f81958e5a49a2058c0ab0162065485c8ce0832b02ac0588cbb197202ac058832919b6065463242738c024b4406481db260d06562678cbd16e2324c1368601046e4d648ea82cf00720e9c179829881630ca43b480b120f242e47bc8d7516e21e8c75540b19fbe3d5a055c3f30652008c217842901560e2c266847b04e6102415f819524d21f543e99141007a16042178ceb193a2fcc2888049016208f4938902718e611040708746857f1604266842f19e233bc5fa851108d246040589271194631dc2208137057d09ce26683f3197a32dc234827288f70ca41c584cd085202ac217873908121cc40ca876d08d21dac21781950ef211ec6504779a2a62fc23b6cceb19da454c5f9473199e61cc45fa473986520e2c21480ab085e338c0ca8739196d1dae23d8c9e8e7311a42668c9308f71db4591438b8852336c055c3f3065211ec266876b081202ac2bb822d24d21f548ff87a31d322ca47648275163a41a460740ab865211ec3b580ab0f4641e47568b29252e3b62055c4cd07e610bc204838b0aee065493487d523fe133493487d50f1a39e439c8137050a02aa1c5cf0d0716460461a438b871639f239cc4cd1cf236b45948ec904ea1ce23b5c32908f613343b487a30ed641e47ef8eab1eee2c8c234876da27e1f523b5c76920f23f7c7bc47699fbe3bf223dc47b1dee1e8c7ac876920f23a923b4c5c3065241e47b893470fb24a5c3cc93b31da51d269d98ec888f711ec7ef8f7488f741e47ef8f0485cf4fe43ec40ab8b8649a43ec880d0aee16c43cc87d50f1a1d9481c825924be499436893b51f920acc15892a9000a003c23d82e7015502c602480b08e8f1d943c686d101530014054473d83a64e4239cd25f0da213d40e98adc863f1a9c18f86208e6f3f7c7b247359fbe3c3a398ccf122a632f2397c7710f1a042a354c1230d511cae263876e8e4f34dc8a98d648e3f34842688d290e3e34221bbc21706ed1c8e3c6861e8e3f17449b5471b899a1b8a383d46301451b8e2bd825d0dc51a4e34992988de70ca4376c4cd24fd1b9e6fe84291a110e2e1f984cd0716481a354cfb702f61aa2371c6a7006e47941fc844109ea376424746db82ae3faa310c6a720f511ae235862085b30b6412746d99f660a1c43f46d1850a468a2bfc57f0f951b3e2138f0a8d83) (ReplayFast.packedGroup 6 0x24c02493ed08a23ac2112c3ff0652154c00d85dd04ca01c43a787d5268e3be42a9805907e60894222c4271dfd105e2a9801b04ca17741ff8329207e3bda1e9c09327da1e821b0c3610162101c1cfcf5520a23bea1b0c553003602c419f83ff0aa6006c13285dd207e0ca420393491ac902c613992f105f609cc97880b0840f0cfc6b040b18aa6006c1038273073e0cfc2a9801b04ca0e641bc91bf0eaa1d3c203904b0faa02c2082c2650e9e01bc002878d20724ed43de836102090e7e103855307fe0ca40998399880e3722103c273073214449388441047a006c2a9933f040e3e54993875122e203843b382e5014d081e1038d988733081c17d436da6da1f5217dc4071d350b062038398857f006c2c080590aa60ffc1948dc900521c7a103c27300360afc2a940b18036481c25e855304ca17740589045029e0f4a058c01b0aa6081c2148f5501623d72103c553005209946b780b1040e35c42138d76857f09940388755209617749c5904484e739d406c822d80360cfc2a94147826636a206cc36d0e7502d6288867c803702d4978801b1df902d63a3801b803609b411a80b50b520ffc06c850b04e5036685c873a8037036400d814722ba39d206cc01b028e457405a85a90aa610bc1ff822d023a0afc11e850b03763ac409681391bf20ca406c8c8308590afe00d814722ba1cea116c2bf0169051e85c801b016a154c39d823d0a1606ec160822d0afa174477b855307e60ffc09d81470f3e0ca2160ce75057f01642a983f3044b17442be8257050a01c43aa874d0e9e1e6440687450f5a1f5415892a905664d8c2d98fc91646089438184a5073e1e0a116ce77028a39b200dc0b5045a0b0415f90b907fe16a48c08235005e154c21782fb02660de4194806300362cac21642bf87fe02d42d482c1057e42e429942fb8b52101c20b42c1a17236a473a8553080e3bec12b91bf0e9a1d64354422d816a16a42cc802f0aa60ffc116811d05f608d413682bf1bf6159c8ba8517224e19a495f90a10192116431782c102660de41948a0d250a451422293c8858308d41608dc88acf0ffc05a85a905f60afc11685530ace05042038f028acf0ffc05a85a905f60afc299c4071b5d0bee85c822d0aa60bec0a08ef685f708b405a84071b5636bc285823d0aa60fcc1ff813b028a0ca46c982fb1b3e174413b857d214a051c9868dac845b02d42d48407045a42e420bc3ff057e46042a986c11b5e00a4036874d0eb2159c7cb42bf84da460411a802f0a161804399910903fe0324894900f03b60b3429982990ada0bf411191570d0d08b685c80b5080e154c2dc802900da1d343a787d5057e08b49fb8416845b1d6405a83f30d5245048cc822c8d5302d47d9836c857f39ec78185d10f0a49cc15f45b98aa60fcc6c98dab0ba215f480681470d51069e2dc9060816b1c9c97881a7016a1d1a393c1a71dfa02d685c80b48d9f51c4194465184da110c11a941b05e2145486286890ca102d677f80b5258a1cea360d1811a7902d6136823507fe16ac19487270d9e1cec29a850b0e664424a3790a521421b0411a802f0aa6198c6fc8065016a467a367c5530e4e0ffc2d583290bde09b411a86cf0e66442480782cd04fe3e5c3d5875a8d9f154c02383ff0652101c6d7847f0d9d1c9e8c0876b0a6a1c9a3b5c4071a79069e0d390b91d3a1ebc3b681a72172154c1ff876b25e21ec43df8ecd025a04e419490b31c3d1efe22792f10aa60ffc198923701da0ca409087e48f63011c2a984070fba37523b5c7af034e42e401785530f7e1fb417887b10ed51fb676681451ead1dae3b5855307fe04ec097832901da4da43f2c4071c551efe3d7876d008e069c85c85530f7e374c3eec02924f61f467c992668f7f154c0a08dca8f5f069c85c87af1d391ece288823d0fba0e2a3d8c511047a45c403147af8aa640343b6c76d034e42e47b5476d834e42e43b647a985e245c47ca47a1a35e437c9a5448fa02a0504a1543238a2e0c8a124c277091e16820d3cefd034e1cec73a87a1008e01fc285823d0aa61ea42688257201a49ec3ad874f0f1a01bc8df80051b6209240dd833b1d7245f40968e008f53142c11e85e90bd6167453e87a7a27640dc46d47a19dfe10ac69b41a79dfa39d439d850b047a154c1b681a71e0e40340a281410f423ae20d3c535034e1b042a987871d611e860dd8db08f3f05140a0812f1d9240a46cf436da7ee34da0d3c23d0bd229f42858277034e0db489d47898052499a3c3c14520191e162a9877b828240323bcc0ed26d11dae2038f74891f123c2d2473b880e3bea1cec6c50739114615d934b235e114200fc03d04d2056ca2a8115022e141400f8099068a48ba16dc6a509ee162a16cc2db05b11ce613b87388b5709b42f785ab046a188c31691cb280e1b2c2d145eb8bd644ca279c44d007a0ff427991ce890f12fc2434571a60200742b880688aa7154c978873a8ed305341a281168aa7020c2038cde8583148416089190aa6248a39fc017247d1cee0418cb28aff15f49bd446d88da15fa36fc6df0e761cfc1f186888e7317ac8e3410982121e3a39ac4e312211cc609d874d0ea61d3c97787e30faa4bdc2c1929881af035c0cf471f80de1d543a68f65189a412c3ac904528d613d47ae842728311b9e7b384271eb917d62fa829b014a0904018946503cd))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc04197435186a60d421e8ca4914860d6c531414382860f4215bce77028a324a0a1c48f18ea050c67441859d8a39b40c282b68b5741340374385870a16ac53a871314b116ae386870b0e0a295a2cfc7170dfe29aa2c8cec51cda241c2f28a708acf159c7894589839647640e8409b9152026c453437d9d4209547684363858e3b121abc37d18f629d437b8a5686a70d8c1ab835286c723641b188e2896723e447d86f911fd0d761ae84b31d95161e2c38ccf028631b22c3c145027e36fa2b6caf11fe229bc37e8a548acf103461b4563812600e487080c68aa745e417b859e8a87365c0948de48a670954087452780824a7a287c72b1be9140682b84bf131d134e19d84d286a322bc4588351116511ee4888705122511560a1947e88a301042a344459c1230aa221ce7122a63a1a1cfce830a46378a1ccc02b0c75037e01691fd01bd0e3e9068ee282633b1469a85871ce63bd47758df7050604c21b9c5631d610db62f1837286d712fc234909924e50a7e742829f1b2904c612a813106d64fd43da436186f22c3c67b4343829e43f218acfb90cf50b062f4814f0292149c8cf42738dfa26c210dc3910293053c18a859c81b34c8c0a490e703161152041c083223a086a041cfdf01b2020a0ddc1830b11036600d81bb01b209cc2158d550436006c28b915d07223b141608dbc862b1afc3599457233d0aee1bc812d1b050896014941c8377006c746801b187e009400d842b1aaa03d689c926681b3006c7468225057603d4215801b01b240340a2850b1d8a08f40dd42c1827e403207ac01b1e76006c74680f5058208943bd801b1b2e369c8e9915304a6300489c906e85f7058c76242c1844a006c88c8ccc844b089415dc01b1e7508b60148133224a459a112c2bb07fe01ec00d8eef05820c54112822d0b56006c72386631bee011c1a18ec506c21d343ac916705f50d8612d92ac868717bc1ff81530ca10c561ff807b0582089411685ab008e006c6d38e4708fe0bee2138eec858308941ff807b003647ec6664225844a0afe00d8e72845b08b415dd11d00360894746427380363a32116c01b085634d2112c01b1e763f7c07a801b010608943c38ec4844b086c07a8083003615ac5d98323201a05046de421b80363ba20f3c72d24f503d600d842b1aa903a62058bf0803b09e400e40d980363552058c4c30edd029e10d85590a85020e00d8ccc803b145c2f6401b803a00f483b801b242d01961c68610803b531c00dc01d003615c4032401b814e007403283ff00365084194401b8aa6020c00d81391d61006e04180a70aa6006c03280b101b20b1413386410c9a1d34a2e8df88163154c00d8ef704be01c481f87310b86111477c40838346029c00e8065053602942a98235010609a4a0d82f10a02143c86280b1023a04ec2c893c5088603a407a82bb17160656361863f062a0d0c1c740f5823a0174a5a834108a902c6032855300360164058866b003a019411a82690aa6006c780825f0af6514c13f80f481630db40ca40a7803a01942b880a70aa601946d480b1027e0b12058c5531b5200a4032801d07fe089419480b1014e01b43a687591f2e09fca218f010aa600a403687552096019400e829b014a006c01782c5171635340f38efe844b02c40238553003636a423f8ef9084e051e1848efe81630074032857101b1029e00e8065046a09a405880a700ca007414d80a50aa608d41ff814706523e548468a871b522e2c32190b4828f154c0a380a681eb154c4098f97000a3e2a053c06504d200742a9823507fe029c19481a704fe02c406c8f970eb61d3c98f8da8814f0194134801d046a029c058c5110171029e053806504d200742a9801b046a097c038874d0e9e1d643ea8f97032a09fca298f00814f0194134801d230208d400d802f0aa603642889271214207fc07a8441204e074c17280e104be01c43aa87510e9e1d143b387d52342029c0ca8d06803b019411a855307fe1cec00e80b1044a101c116832916263b2c0a28f54845b04ec09c90511da508960588065046a09a435740b1803a006c2c0855307fe02c41128407045a0ca476b839904e646fa116c1330272368a112c0b1003a01948c08553080e524c68140b180ca006c2a983ff0162101c12f857b044a0ca40d3827f102600a46e44225880e00742a981331b91069e11a906081630194134801d230208d400d858100b2154c21783ff080e340c0a0813308f60ca41c69337034e184200ec065046a0ffc11286cf044a02c4203855300360074038874d0eb251ac37385c3207e0e7a00ec01d080e006c2c08ed70aa50076058822500ca08d400d855307fe09a4940801d218e0ca4203825f0c9a01c43a687590f1e05e4a348e1c844b02c41168407044a006c2c085531dae01c4139c74d0eb23e5c13f8065046a006c2a983090af63b2c6e48f6721ba3da42ec85fa845b02c41128065046a154c830827f080e3e5c3ad8dc90e9e4c7a112c0b10aa6006c12f8407057e1cea058c06505360892032c0b104e60194041851124e208f4116838b22e202f4993422d8a2208f43d4422580b20b02032c2fb045a020c00d858106c208f401780b1044a03b422880650a2242849c688da88a308f46418d36882f0bc40af9218844b08b41b092f10162008c1ff83290aa6105c1128139024200bc6fc8d371716) (ReplayFast.packedGroup 6 0x50c777435ba50e12ca15fc08300ae005407382770b36405c15f82cda4ae449a15fc293202608441ad84b30cae3ff4365809b0d2e0a8637b8e6c81cf020c02b8293002a404c073835309c617ac75088dd05422442073c08300ae039c00a4211852607de75082111de9039e149901303ee039c12180a7057d07de1498eef1dea07dc26888d081cf0a4c07382bf84223a82073d0130ad612ca04ac1610182025422480e7018d0a9612d8a1e83e3053408b40838106142ca40408384da168400a81f107be0f5c1368057054a020c2b342a5802a0a941d286c507be0f5c768826d00ae0afc78982cd03de0d42166c26d00ae167c16643df84da10da1ebc26d0b4200541eb824306de0a941368057202607c404183df03de17ac2488495037e071c06193f30c990f7e1368057059e167c02a4083879e08d40419485059d0f5e00a826d00ae404c15f84b2874b1b14359834b0f6e053c18784b8854b09b421b83d7054a09b400a83a507be1682123c8d1117e091c47643df84da07c4805862d0ace020e1e783df01050e9613683a487af0a9413683d9074b49e42b3435b89c6090c2f542a5802a0a9402b835a86db21cc43886f910ed0d6e1218315a026029a152c01500ae404c13682a5057f3ff4a489018855b3bbc2e38ef2854b2374271856c84e726b4139898485470afc73842119e2e043c9d3401587ae0052087c5d11e2d026e42b809b055a0a9204dc8f90546234200ac21100ae10b408783152456015c9dd80150d16168c1ad809b1e010d6e027802f0d9e017c0e081c7093d026e2b9932d1fb6026c02a855d0ab6134451f43159e020c5424742c3a13e4d32113c8ed12520d6c46f4083846a020a053c4e30bd5005600a80a68423145c2ce41f78b8e178474a41438bca0db42e68eac814f015c21640159fbe043c02b821127761a2c053804f0b4609b49a688dd09c60fa42c8830d074a00540f486aa802b00bc02f80150d55029e02b810f04221a2c2d1825304da3f6c0a180a72415050e9dd83b902863a847a78f7d1af231742e8804103cd050e2f582c30b5a06fc1ae90e70285029e2d1826d0422043c7ed857300ae1a2c9dd851703ea07dc89185670bd6026c16185ad038e029c0a1947506b908462ce80570b46084418a805904da0a4c0d181ed11ba138c1c288cd11ee227c2ac8226862b3f142ce42118b461b3c2d1826d00ae0a4c0878211062a123c9058ea11e9e3df46bc85d1050e234218ac26d00ae138c1a9831507571bac37282fd0c4a1a1218ac815062a159a1a9d2f3224d0c5631d84ef0d820aa2108c5170422123c2b342c3838a11ea160c15f01da4f12108c5150d05043e13b85a2810719ac8764057885642e421384230b02020c2cc83150d0e17a4285859d0d7e1acc83588410b420a3c31f839d088a44cc1f682c1128a44642b983ab021e19d411e821105863b9c2dd830d0aca015c2f581dd038a02541a986c31d5d17ae2f58611124e1bec49545eb922e244c37c8910862b109c33e869d01061a1c88c84230bd6142c2f493250c720c521d5c3ab0dd119d634385e90cea29f2334c059242919562e5939a871741e41c5459f8a6a19522b5cfc50cd113be385859e8647128c27740b5847a02d218dc56b0645039618d80e48ceb111496a867c8bd72104343428f86260a3a222d0b90d0e111433a850b0bd208f42ba86870a1617a42ce85eb0e0119d62138674821f18e408746758106108c34391190cea142c38287390cfa18e434e83159db63b7c6578eaf1dc21abc18a8070821f043c65341c38386019a382c6870a1617a4222823d0aea1a1c222850b0cfa1c0611e87a6821f331c630810f192919d6222868704da17a493c44458106108c222428f861e0a3c33a46ff89c618ea33ec67d0d0d0a9615288ca8def088c39f922d0256046408d81b9297205de38b86ff11fd04ae095817710d11bd689d8fa7047600620e4c1c90e520732373c02f102a40648b8833700bd10268b8934c81671cfc05984088d9f07b42ce4687a1721a1a087c10f18f91b0e096813f1b011b0648383bf07a2298c7ff86f514c9044e354873f02251abe65781451dbd1aa639f9218853f39fc64a829f1d0518e631c8e6d04ae329a1e8c3bf07a118e631c825b19291a1e2118083071f0e3c76d4113822604aa03dd0b900f519f62f483d78a16167219ccd6b1c46043c7b142ed837651f468d4239847234ec726817b1bf908e60dd8d1902fa3422079c23905da0f5c07983388cf70a84750466b81d600548628f90891f123c335870d0e2624b2335c8fb0e0a23f2334c81508ba0062150c8b905422332331d0ab288e2afc38a892e8bdf205481680188acf159c77a42a9855213042658e90896b17bc25a462f90ea21cc382887085533a8c2628e8e853b215c25a829d055223422f7c5ef114a0a7446842198432131c9cf447b8c5e11ea328c92712561bc4494464d9852369c69a8cb1185a3bb48568df68c8729cc53886f714a918ee47b89110e02245a317c61112561bd449446118e221bfc49745599222244c2ac889e8bdf0aa4150889688f711ec48a45ed91f223b41aa89288b73005c9c045919d8a39b476889070bca164453786f114e512ce25985b38b661c4c380892e8b0f161c76245b3924e1bf4495448f9252249c38488f886e7239c47b835512290d4e1b98866865f)) (q (ReplayFast.packedGroup 6 0xb0e0208484857f094c13182fb26250ade19f8bf8855b1a7499942a9866e03ea153c33f1aad0a960cc82ed11110a8e9e38c3e854303dc42c9449187d0a7619f8cfc80c301240304277975a2ec46aa81c91e85091e19f8d54848b0c8c72a40a7814e3a62105c4071e45029e10580a71e7a103462540a79df23cf40538fd300363c8c866824383da4112053cf3d1ebe029c6b1833f19b908ee7c1919a84173d7474c8ef920f23d7c1058f3d084a358c66e822308463d82111c481043e0a1c132830509ea15bc28e90a31012203c3a787611bb9086e19f8d4a842346740cc92471119082e1058f3c841b1bb47b941138846044a105c01b1e4507f62ee81f789ca140448841c984ca17142bb8287060a12047d8823f1f66469495485b1041649ac02183a305f107168d2818f8ec205ca0c3c2650af64ed414193ab20c50616076841682934114089cff525cd043e3778a71021e044c378868b14dd050e274810f8dde29cc9dd9013021d044e3778643021f0eac1c240d1850a095c35a908081831f643e9880d0f9a0b5a02ac0551dda043c02a80a78036109479140839c2611d470840559dd2020c05385cd021e1bbc02b80550a0e4eec80982130b3a109400d827703ea0f44757405580aa029a041c0c10106029c2e686d5021e1bbc02b8fdf01a22fb40bb892a81a33f7c8c08bee8183020c7ef8c9900b22104614408380ae043c05386d5098a173406080d10dde020c0898c171cda050c129857d029205de37583b3031e022a0a4c1491b261f040b08de1025a26c20a4c84f027e18144d8814f1bc1050e109892a822746041368c2104260a92068c6ef004a10c49a287d50fb21d3c3f4806f04a6044c736836906ce1c62041c0c100ae1bbc08780a70daa13142e6814301a239dc73686a3010503468c0826d184230c42be825b08d203444259194828701ac0128431268a1f543a7806f04a6061c089c92b27760ecc16840c184ee4ae405385cd098a1b54377805709c6030453983b920261c941c240a78226029a098c6ef0e6904ae10b83e88227015c087801b084a3b9203dd1811082109403d410f8dde16042cc801481cf0a4c46840c194e64eec52a40a780ae3d0a041c4e314e2404c53940558b9a4cc200cc545143900567ef801521723c0200ac019005e020c02b80152026029c02a80ed021e1acc36286bf02c20304073863f24ee076c2d0831f09223fec195858881cf0c0c2594055803200bc02b8055047a432c2164055822600540878019014e020c02b901301ce403c1b784770346015c2f58491092a06fc893836d00aa249c46f88ed1236240c1ac888d0c8a0c7408180a105d1044e00a810f0106015c149850b0a2e166c1d28055048d043e00a8019014e015c18a40e780ae005480980190966029e05380e7047a3e9c89d840881cf3ff437340a7805e142c2cd833520322054161409b8dfa281204acaf10ada025438a8703151102562b68af114ca1bec530405582860ab200cc0a70032457478080a7003200e400a86bf0d8a1acc04180570526404c073805501360254181863f0a5210b204dc113096501568ae80390d7e1b14359809b048602541818fdb24ee0152073c0a70032457401c80150d7e1b143598083021e039c04a83030c7e14a415140e7802a020c0538019021e457402b9013096644ec073410f8d8a00e435f86b300ae404c04d8243012a0c0c7ed927724163a6a04dc6830965006685c80190a16005405386c50106015c0958ea11da20df477a801b1dce026c181852904360ce204dc6c51da23a842858293013608ec17b85290262043c91641318d8a0d2c3db830f029104ae00a80a70d8a020c02b90130256403c1b792d50bd612540df836d27e604c41b183590bca173c15d8cd6826339b42a183590b9a1924651412b8032005405386c50106015c14990130966088c0738113813608ec7d340e780ae00548098083096619c428580a70d8a39b4151852904360d2c91681770c7612547d381a10391006600a80a70d8a1acc04180570526404c00c803d0a2e449c1a98497092217ac75080e7201e15cc1818fdb094213ca073c09b03a20c447f44019802a029c362808300ae0a4c80980190b36039c7508ef51da2146c0898243201e0dbc7ed88ed06b2482c0a792048227026c0f482450f6e48b2073c6c500ae404c1ad82431fb60156905805480331b1400c8ea106fa12d445f88ad1fb60a9c45940198d7e1b1407385ef0966403c7ed801881cf1b1402b83a501ce090c2b98fdb224612d42a08e7a81cf12cc7fe8815053a0d4473640a781060054073850b042209dc08992f100ae0a4c0fb80572026029c29a86570d961a5ca43813125aa015c14990130b0204ac15486fe8257195c2f2809b123624ac46881e90cb6237c4908653041a13e2089c015042209dc80b825301ce142c0418057059a0a4c0fb9013025617ac2d984b3097a07140df81c7201e0dbc1b685870226087c0c385e506b206120c3c2b71cd904ae14990130cae1b2c34b92d50ce204ac0c383b703fa026c150421181ce020c02b8293002a142c02b901309c6237437a89110bd619ea073c08300ae005480982bf01ce09dc2cd8211224e0d4c271910f0bd6237434b8911121e244c47394870a964812108c057202608441ad824306de3f6c2f5920b038a06fc96e835d10e2) (ReplayFast.packedGroup 6 0x9143ea41e983d20f1a065cc2d1a6a4be47234019a62e110411e851100363cbc66584bf08d2480c6dc80ed204e236c85082f104a6032c76640038422000c00c824380363c9a108c11325e2006400181b9989e10347b2410588621f5421284230d6a1f4c3ac87d50e9e35ec12b85aa81bb00942284023897e3d5a001c019014e0414011800301ba1b8c0dc909b0652006c26382108373426c19485dd268e1f6c3c0801b098e277c8349289085624441298493249a13d45088ec326fe383206ec003020a029c00c85dd03ee00dc7f58fd301ba06e207ec62301f906e62ee801b109224240fe920712221f540dc888d095e469a082c023044e000a011c0030032029c08280231fda0ca42ee93470fb21e642638329254e090c00d85dd058e4ecc2158f288487006c108d27f1a8d081e00d81fd897e3c820f4c23f09624692082c003006e00642ee8425020a08440fe410580063fb4011c00325e200640538023235a497a011c4bf271e0a5a001c019000608ec08981e88007006400d810503d2177405382070652131c9a382eb0faa000400180290e9e1dc48d591770c82008c0fb8cfb1a160cc46954023865217749a387d50e9e19041328771098e0bac0019177005240fc00d802300620124121842b0bba4d1c3ea874f098e0bac3c68029003609942bd925d04de13d48618dba84872e8c6db8e0707a63afa103c265003207a42ee90cd048622fa082c0a7003207a410381050477006c6614207884a04143338105097e33940f58cda820b081c13281a30bba041400d82650062177425e84bf1e562e6c5cf8f21089a4bc47f78db5237e1d54825904507ee13d42238593281a434c34e86df1e51081e13281a30bba081c082d20705d61f540038104840f109425f820703d60cfc6b541eb80620fdc2239045089a4144811804f071a09f417a8423224650d432c81eb047507a600c80a703d2006c15f8cc317e20b0c90387d30eb2323497c82b68587131c64642bf803207a400d85dd014e07dc15f8329098e0bac012802920a22ffa15fc01903d217740fb80a7057e0b0c90387d505d600a421190510d6a3022161c4c718290afe01282eb081a4bc431b41e983d2339400c81e90036314c79582bf084a35ac11184231edd0afe2068f6883d34bc40f4410580521d3c0828070852f12fc62441e9803207a400d92151e4907a600c81e9052e2fc414b94c4856f10946324297856e099426f85dd1fde300c14b91be856f177484582978eaa412c9c58eba83d3006405381e9097a481c0f88297236e109463342978bba12f490387d508d2091642491a683e3481c3ea874f04ca46fc03881a30bba07c492d41e9803207a405341f1800e04120f4c5dd03d212fc48841e9a71e31220bec04f05b9006600c8f40810705140a0812f1d9a370c3bc8e1680334bc416b817d03d23fb40be81e9043a006405382b7010630e462082970af619fa041c17d03d205740be81e9056e4bc405380830586091410e8ec5057e088438d82d08107087476282bf27b63fac04181f1023a0fcc20587c91c290ade00c82b7187d0b7e234857b090a00343d642979d8a0a5c62042b782fa07a4053815d056d0b462938d5685873d1c1618d5a856f1094122821d1d8a0afc38d8f3a848b36fc1618cfc83d305f40f48245071a3d120f4c0a725e205f400c82b703d209164fc8ec483d3096479f8c3f04420d3c0d18425117e22940f481ed11be246c27b82d118c6010412242d193ee3f0c18b83970f75031e32c9353018d0ade97882b900334bc416b811302fa0064153cfeb0d1e426c0b18fd31d8a094c150cf3b0822383a0f8cf1b0822380a06ec46108ce49340f280dc81970514900409f88ce032ca51865908c2117c06e917903ca096416f8a03013e24d200cd2f1003207c493882a711b64afc15041f1a5e200640f88519199a13c479f8541251e10ac12341f1806207c210ac80b03da085412c8a1b143a283c2a28400803300c4822880b03da085479f8ccd04ca006450d42a7a56e0a869058f3e83e301840fa418b83160d040f8429d808e0916667848518c508b61538cce83370a74636417da5e20b5c72a817d03360b447eb80f7054621620cdd2f105ae05f40cd8227a08a3f4c0f690cc842f085c1f3419b82fa00dc053819b08c23fac7e982451212125c249816f233a244476284ab09522234495834d076a089c19285ec833700dc9268feb1fa609148ce8fd702de3b140cd90af11f1066e0f6830103363e04446805f00920bb20bed2f1014e05f41748ccd056e08b4122844f05410ade2118f4c845b099445f822d114a109479f8221056d0ba60be811382264112168c0a7048b1394122891082fb4bc40be82b9a42a3cfa116c1ed209105f697880a705a205f46668265089e0ae46aa8f191caa36f4023822c857309942278f3f1b7a46fc3aa904b07264b842158f4283eb091c666417d999a4bc416b82d1014e07d425e826500620ff427a8f451caa0ba46de8bd7244a383c15c847502fa200c24c42e9a37e1d54825849883eb0b4497881f5014d0b7e5048a6d03ca196401041f584ca00c41fe84f51caa0b7c6de844d05d213c445f892703ea18ac46f42e99caa48dc8128ec50572383c9bf877d00e10b5e2eb8f3e85a34bc405384e5048a3cfc2eb8910859b11a409d84c32401083e7e78215041d))) (q (q (ReplayFast.packedGroup 6 0x3552118c23d0a224c5c2ba913b0462236a14ecc6319820a74668432b8bb2006c1954339899606c219ac4290e690cc61bf8094862f176c18b90db08821d54938904b09ea43e2191c3311d3a3ba406c83310646426c37793e30d9a03642ec93e3284e39b2198cee901b21794191909b0dde4f8c36689bd1251039e26880e6865724a43508ebe86470c8c73a43258036348a191cefd19663ba400d80d90bca0cfc19186ef1a6610a42158ee102ee4cc47724323884a34da18bc1410d3e436c2fb8753082a50e218ac2f10d510c468d487fd27690a9e377838106f650fa04dc09b143d086668784111a59036610c82a701b2089c7ef801b0d1e426c790801b1fa6094c10e8e051d7a104479343018036351a06cc0d90842086417dc01b1db90bde1f993be854f0bdc15390b905f6108406c42fb8432006c6618219054e036400d805708523b940888d32854f0a9c17b42bf803610a46a342a78432036415380d904320afc06c82190852108400d833f1a8d0bde06c82190842088a17accc505af0cfc6a442bf884208ea055c5dd0d4e4a8c0a2905f0eaa1d4c20a904b0fc6123405593d6854f006c2108f26854b342c63e833f1c15086674682191fbe086484d80d91dd23cec10e8ec502ba1a3c1538e171b86023c94584271ea109f60888ef2845b015c779421984323a320a6c3dd09b2053210ccccd01b210a46aa821902223d0a0a6c18d029a073210cc42701b10846076827c831f360c6e28db319fa370c23783f3031d08167a4822d1d1d03660498fdf01b106de00d8ebc8363006c790417f80363ca20bec01b1e490366049912f01b10586018915325ce4114289817d08b10556947852b0c4e0ff206cccb301b23ba409ec01b05e9036604980d9027a3a8426f86b9266647440b08e79151637845d08d92827b024c02b8d370253044477f40d99cea024c02b80d91ac604447b040d99dd2024c02b80d902523bfc2e8813c825300b4076801b033e3b7206cc0570252036409ecda905c23bda06cc05701b104a62e885e31e21036669b8ef71df63bfc14385e3079a03646fc4111850e15f412b86b510261d6c15f40ef811e04a497e40c58ec24882053d1b100e102460aa80908127024c0018e9c8127024c0018211084a088a049c093018a03bc00180a70222349c74680371c6a060c09e919d1fae066407b82fb10a104f611382228223000c69380ef09ca029c0018093018a04f471a821903063fac7e9888903320d7c0db86db295e044473694b905ee0dca09ec0c501de024c00180a716c22d747198e8f1a4a130c09e8ec509ca1b6c152413d898611a4102813d0fbe15dc854413d830611a4102813d0fbe1f9c3ac87cd21521e048b3817f010e12dc2bc81b1008a47b41d083ba81df024c0018ea1014e3a3406282d70446109407783111d2e137c180821d1cd90c0674f8d27062a414418043158b860594989825324aa4ccc22392850d3a118ca0787fd20961d643ec90c124d212ac253884d24110c4621182228603349c6cc82bd1bcd03be077822285af029c00180931d1a031406584bf1faa479427a844108460b5c3538e6d02c64c4c1298a111d3d0b5e25f84870fc63a7c3eb926881df089c60d40cb84463a32062c0031ce9024e0018c990126029c1088003018a088c73a8e35084a032c60d90511a4e010423f8d98819707dc2e180cb1d2e037469340cb8846307a062c00304220b5c73a40938006326406580031d420e3418883010422029c06580031d2e109405280931836009425f84691a4e3664856814124ea1d8c6f380c50e9a05342c188430f59024e60d80251a4e2d9402083471bce024c86880ee8623084400182228603029c10880cb00063a841808c988607006c64a4301871a39d4111804f210a408c74b8423097e462493a8d98818f013c01882f10456031c21184052246411213ec15f03a1032e0018ea1014e3a34065827d03d50bee71a8c1b01c6366213ece6d04fa0b5e089822284fb006c6498e311ce219043a787d5268e108c75b40cb81963a340f5ce7525e23a6c2068c1a81973a340658e7503d6088e00d8e808397137c859814f03124f440e581cd07c63fe2065cc991d1a39b40658e968423000c74640cb84be11a425f8fba80e7097c03991a90e99000e0018efd0422088c95380ca8473038c6d440cb86020bec001827d014e084411180cb047239242ee93470fb61e043ec8799098e3ac49bf90a7050a1aea11cc22308f20842065cfd70472391c0658da70eb611e43b882d68473177423c823886030844847822283931e64406875903910bee13e82110446426c9538003014e006c17d9289084a0ca42878eae85f709f410882232136029c00182e905f349fc69b422384fa006c001822305eb109476e42ed867e34da111c27d0006088a175c265237d088e659801b05d6108c11142eb867e34ca111cd371dfe0c1424082230aaa3bea174c4c71c9108e60cc823911190b760eb86ac81af035c98842d78d3237da161c4c705850b46702924f1d79035e01c8155075e035a0cfc23d2321024683983af0122067a163d09b1999084600182111df90b0e32f8b22857f00047d842118006084477b42b78e760e3a108c0a708d209f42ee8210852f10942118d4083fb07f493f427d80063ba2137c11f241d09163ad8086831f063c7d94211a4e6) (ReplayFast.packedGroup 6 0x29c01181870475031e06384210205031e030815f01da036408180c72335040e05380d900c20874011823a81a7006c14f402380aa040c211805500c202841c680230446029a011c4230856029c02b8023011b090c19f82be804701540538057011a006c2de80d31e5e3ccc6dc802324e9034e053801b0436030e10381f0811b10ac02a80d900c2029c00d80ed02be0bc40618441030a02343bc8057043a16f415284270036034c7978f33025e0daa069c01b05ea0994097927d06d6082c06941059a8a0cfc78f40a7814e0364030821d1999029e74680a700aa040e30a806101b2145c12440a78856029a041c33f01064032053c057048e3d02030c061009203640188055014e02b60568062814f036408180a700a9040e215806180c2040c075c0d922a6108c075410381b20154081912f0c29040e211806180c2088c0308e8c81d7036402a8615015a466c07580bb0abe411205dd43501764b9a030c06102260362056c569208902ae1038d6280c3018406c907901b2454c3d9406180aa036403080a7a1721852030c061014e06fc06c805700c2029c00d823b0d1e3f4c7938ebd04a6006c79084111c09029e03082c700ae3d040308ec504c6029c666406180aa015c05080d904ae018400d80ab0206090c75e801b0b7a02b409f833f19f502b626f801b00e21d543a68d472096411427a84270b261a7499982d11e4502ae00d80ab1a560cfc76640ab80363c9c00d80ab05ad018602a80a101b2018408180571e823b1412b806b015a04fc0cd40ad89be01c43aa904b015a35141f981050d3a4ccc2138d0d05de3562082c5bd276902b6038874d1f1e1d6426f806b084e02b478c8f3d029e477c3c785b708c224fa081c4df1fdd018602b806b040a3b1402a85bd02063cfc6aa8f19084e018479e410380ae3d0204fc09f05d5036673a80d927ee036421282b71dd10366087909b0206036400d8fd102ee32ba081c103021e426c6594103821e015405084df020618541c686b909a24ccc08281291a52342409693f521c50366087909b196234d413e8d35021e426c06c8cb0837f426c11d41b7850a35da0cac0ed062905de699833f02223bf402b8ee4821f043c7ef81771fa205dc02a8187884618520bbc2fb1dd1043e774810f02ee006c2128ede82ef043c212810f08523ba402a85bd269232cc00d8ee105c23692095d27308d20f1c3e9410f996634dc0818128820b098475841039a6e036602b833f1df9032e7e8823a80df099404f806e814f1a3c15040a18c36015c30c409f8eaa07243a640958e9a1d643aa880d0f3209dc7a0406188d2011c13281451f7601c405387550e9a12ac82587c3080614ec9eb405580aa025403080570291015604a806101b2108402a4095812a3a0400d80951d19026e1308029027e3efa04ac0612172018402b80d900aa025421485e500360a4c4688283050a354204ac06101b201542148d5500c23f7c65881110459022e3ba8fb280c3018474e80610646036404a82270116026c8288ce10bca027c8f887891b95027e262947881370c8c04a822700c2338406c80610116025404d85e50209026e2658f56812b022c030824281173d04030c32300c2089c065806106463f4c129909b01b21bbc10e86cd044e1a3c2ed808b12521a7c195408b85423b12030c3230226022c030822281173a34030c3230226025434e80d90bb60c8c01886ef25e20fac030842902ee1942030c0d9012a1a8434e808b0bb60c8c03080310dde4bc41f581b702ce410424f81670dde006c328848f0c5e3ffc0df88ed111a4fcc04d40958116036419180310dde4bc41f58095084a10a40bb809f0476176c13282151251027e04a8049269a0364377842902ee0c8c01892f107d604ac25940958646044c04a409b82060a9204ac08b00360772045c0d90646018401886ef25e20fac04a869d0d423b140b39041093e07d4024817714ce0f2c0e381bf00be022c1158290812b0364191806100621bbc97883eb089a043c0b380f3012a013c2129105219a411497380eb045607bc0f68f830a0a111c7fa82e3051e065204ac10f01b20c8c0308095069a3334377842902ee0124978803107d60d2c0b385db03460994153818709220ff404f892701360dfc0e389631412280c50789350c8e028418e824c81371bbc214817702ce09cc04d816706ea0c7c9aa83791b79085645f837f0965061e1988a12812b036419192f100621bbc1f5810f069612f41a6842902ee02541bf82590975043e191806125e200c406c86ef07d6176c494844d0d921a5434b8ec5077e098c666834100924d549a6812b012a281424a8491063e0aec4c2406181b201840c380d90dde0c8c08785d9125208c40279085042908c60308223021d061e34f8e96821f3a34030c32301b201840c3869d0d3e043c2128334821f036437782310bb60ce417a842909c610ac08742f580360bd219acd61067e336a0c3c0d90dde0c8c0c3804f210a08541a5418781b21bbc03085db06720cd42ed801b030d0856973866101fe1b1a0eec0d90bb6061e6a381871985018606c942500c105de215817680c30364191834b0bb600c4377823104b20d342128049085201849a4806311ba138ca518a13042a07741fd843b24ad0d361a080d88697176c49443479f9644ec22e8fc524790d062ed8ccd030e)) (q (ReplayFast.packedGroup 6 0x3c9c00d8001099a053493485c30faa1f8481c80b503f2034c6918d2b163a078c68540d38b86133493487d520721f840fc801b02fa2c74069417da4fe39b2069d27f073d02d62e1801b0002053405a8d232606318205ac14d016a0c242e180d2816b068c14080a0800300040a6817e80031e8c00085c90b8617342de814d0142006c6658d4f1e723cd4120857d0512144498b856f02fa02d41298005a55a0014409417da4c2185c313854e80031e8c0a68000825f0f54a334001a5e2006c09784cd08621f4c3ac800101a7148c26684310fa61d643ec880d0faa1e3481c801b15aa2b446658cc90aee034c144932905b6428c04281810a3e002c00692eb04a211b4235412f9a9e04bc63040018a720004390414d82920282002c005223d031e17f80ce814302840638c2e816f00ec05b83f682072abc5fe8aad013e301a050c14d036e040c050833f02f906de00d80c727b905360db80c7029906de063842508422fc42118103053602842c0842f036e07ac04990790c2907ae06384c5189507a63ac81e8836f040c050927f02fb2fec063c40d018e108c0db842f0cd2031e063817c836f10342128103053610bc14980a10b02031c30a85dd036e23420f1c46f24c9031e06381e283ab0d549da40c7a0f2031c0f5810301420a6c2c0842f03aa018477c810301423c0426282f883ab031c83c81f2818f10ac83c80c70a6a040c00d80a10bba00d4953907103aa3bfa063c535003641e421280c683d710840f541d59c92075475841f38a6a040c00d80a10bba0a6c2688d37008202143ad875f1dfe07c681c878d101a06e20f5c1eb0036330c21484270a6a006c83c8d331dca040c874875f101a1d6c3c69039003602842ee81b883ab4ecc3ca879320721e343e781b99f3e4ed432586d103724d8a063cedf1dca040c00d829b0142031c9ed93e31bea3abc9148410818f028408185dd08fa031c3ea87d920721e34406801b0142040c2ee925f050a4ed48d193630d4a06e60ea81b883d701ac0f1d2f105f632cc0508103084a0bb20dcc3a90a49028600d81b9014230ea0dcc0a1048642e4050842f1c1102860dc8fdf084a028485c8103085e015c5fb8bef022230d20dccc4f0143028497881b9217202820eec283050a35a20dbc283036d07262e893991645028677e8fdf0141039e1748ef88143040c14d8425014232ec0f98d3f05062082050c42f02060a6c21280570526134442381c90ba2039c2be842103ba317c65b804125261b5465f85fd014107762e886b50222450c3ea88091a7610c4252857e83930a6c2688d41197a010404280250fa106fe8ee92a50879066e26684c71ad90656336866f0b69064e19e817b0e5e1d6c8b4800b001242c412740158c0200520c8c14b031a47dc08a40ad8af602b2081c10303d504b61448eac820704b40818c2e825b040c096814c827b182c95e412d8f46108c081812d027905de1338224825b040c096810317e20c24628413d884a2fea090c12103c5040e3d18102821f0de485f4103821e006c76e84230205043e0818423021d040e081813d02ed063e0b383d909ae06420bbc177020630a20bbc1031dfe21040c7401582ee00520c7cd371966061e1848efc82ef1ae488441038206043e978810e82071094081412589ae00f413685170ac20f7c88582c9045208cc0e6819303a1040e0bb8103081a4bc46b24103824a0c24081418586123d620bbd0b925e206e20b0c44f0cb9049697894c4815b0494237825d0159057e21785bd0bb2024a098c1310125054e3fe8294829b006c61d412f84be40fa096d0b9189d045e1848d46822742e4121410f8036103479241058f4608ea075c42f01d5040e978840d1ecd026676780a71c41025e3b4809921a609a40c58097261902b6056862081d7015c79340d38b861a4a063d2991c91030e23490a8815b0cf43c840ab822a045c04c85b9214a0d1477840a784ba1042050c40d197102560a982f10ac502360248377042e017a041c5c516820a1c402879b214d018637785f1012501562e286d88047036497880228033008c07580d900c2087404180190606325a00cc083004603ac06c8061043a08ec06c802300c2020c00c842901d6454c10e80550b7a33546608ccf18c609641f9857b011a336434f90f506221ff4237878b18fe134c418408d81060364030821d004603ac66080190852318c0238ccf22a633540a6863d18fd020e0638083004603ac11140838032008c07580d922a60234041802301d63c62041c0190852008c07580d922a6018410e8055047a1444056820504ae020c2f8814d031e025486d408381b2018410e802322a608f42888257003210a410280ad0106028200cc02301d603648a98061043a015405381030032326400d8cc718c207f4665401982060184011823d01b214440569317088203ac10e80d300aa036401180a701d6040c030823d0a2202b42de801b003202ac6a4927519f5006606c802322a6006419f8f5e8033040c06c802301d6454c030821d01860062081c0610046036402a80a701d6454c10e80c7192e0a7466a40c781b2018410e802322a6015405380eb040a3a3408280831aa902b60af8194814f00c402480ac814333f46ae8d57062e357a011c02300aa02841c680608047031c01180a701b2018410e823b02c2015406c8061043a) (ReplayFast.packedGroup 6 0x1a348b6400b81aa023413680d900021f543e9878d0eb204842be8289265206a4042817904b6002c9888ded04a21b140b6935e803703642e4801b011a03cc0738503015610c421080c081570354046826d014208d406c85810b3200043ea87d30e9e1d648278b1505124ca40d4817902f6096c6bf80ab1b3d039e046826d014208d4217805725a2169c1f8856b13d503660008e49085e000405080d9266a03e2055c15b0155023604680011df902a621280f8811b03e404684250301023607c808d000202a2060c1a30002039a054c423028d023600080a1085e045c06a802302be03ac054808d020a1094089857b04b204ac0cd934724ba1f5481c93b50c960a5c12c857b0faa1e3416c9039276a1f644068799050a499436893b328020304234847308e20b72095c0011a31044e0008d3a820b0414046c0eb01aa000404684251a41023607580d50142023411e8071212a0c92054c0eb022e03540af842f0142008c038802b011a4a9c089812b07fe108c0cf842501c202a46b98d1f1a62131c9a383bd0e561f6c68a8781017e06d409a8d0481530284015819f01c210941ff823d0a6a06e405493470faa07c43ec40a98aee4a9c764874904c64ec43ca8d1120721d943c680bf0b1a41543688d0109ea1104054412b8226041603881170209044e03880d501d606dc08b80011cf215ec0d840eb814210bc06a8023022e057c0d580eb022604c444381310256108c10641318652108c73388851cd1044e089918724fd04ae00d86f31e59044e050842f0046044c0958e588227028421780231cb503ae0d5811701aa057c038813101d6221c0bf80eba54e10bc05080230652108c7228e6904b214cc141927f01d6376c25e87fd276e044a098c071254e06ac08b81a5058604c20d2c0d5034906ae0d5801b022e03540af80011cf239c40c1934708461f4c2758e7c8373109468e41b7885e02840118329084a345a0d8c001014234842128fd7251239c46c993711bc106ae05080d5036d04be09782d482ff4a9c098cec904c605fa082c42f01420a6c01185dd00020ca400d8ee1268e1f543b8810503622ca475793a104ea369429b869902ae37d2082c5dd085e028414d802306524d1c3ed8781098e006c00092a71d5e4dfc9448df4811b045c050842f03720a6c2ee802300e202342808105273a04c2082c42f01420a6c01181ab011b0284015842f0536008c2ee8001254e04142159069011a277a082c0010392041426382f8835714040d5408d811a185404983c111f10416050842f053604120dcc1b900e107260008ef8837300043d18e74836f10bc0118e348357000417c41a5885e0284082c023020906060008d3682ff177414190a701d61e4a0a6c0011dfd045e21080f88227056424f41058002392207cc01b01e7000476e405f846a00bc02f80f904d208d48c082ff05fa0f5416540eb8eb21e2c89840c99dca011c6a040bb861a4b1a03cc4d720cd01c6659800181760004215801b1a8e02ec0898001084603ac03880c900363a0400d807924fd03ae2138000819310bc050807100460ca405dc423000101c605093350036000407580010846006c8cb80a1266a01c40509181060101c605d832901aa175429a8105014208d4134857b04be01c42c684f524e2428406492d1204e076c95b852e80e3201482587570fb247bc03881a5086102ee06a801b0a6a0414050842f078a0004018823504d2069c05d82c104fe0a34145834701e6502458c857b04be00a4409410581424cd406a81050652006c9788f25003600042ea81170e9e1f54218842700f1045e00d86411d79041605080010bea006c79285d501aa006c050823500ce3af40768267208a15ec6da84f516f1035605093350209034e76880a71c5d031e11a92f10062069c1c6828d05160fac0799408817717e433c40b589be034a000c14d0001006682892e7208a466c2828018800305fc00d90b9000101e62638f22803300c403c801925b6035417f852d01750066a1a80c7224500060a68f270002045c95380a1085e02d4011814d065200640c084f51d0209642bb858d100a1e6c9d98ebc83033f5408bc0b5029a006408b8e81085e028401183291986097c50892590356034208bc3930141034e0a7933323be36148cf86b1088e460c869873e80cb0194a0340b5829a3c9c0a687a3198602848c0811680f346d44f9400180360534790801b0302006c03c814d085e0284000918100460ca400c81b7016a034a0dbc0a1036e05340009181003210a421780a100463f4c0fb85971fa9034e0508019085e008c23e8329192a034c65341b7829a02840009181003201e4217802308fa01241c5842f0142460430a8429026101e600d814d0002028403c9181003210bc011847d065210c43ea874f0fa614e4003883b228210a474240198ba2170c00c8e8880f300040a680a1006206dc03c8cc2836f4a5c21780a12302008c23e8c951996174459187d50fb240e43c6880d036e332459187d9101a1744142936304b2497c29e81c8836f14d40dc4001829a00040d84181829a3ca20bec27f034d034e1738b22816b18e481f4019814217442e48442800342e40a6817f029a090c0a680010652028421780190f46006c0a68d47003605341848cc280030004266814d003602d47458d5124fe3cda05ac01b029a)))) (q (q (q (ReplayFast.packedGroup 6 0x25e04b930c82ff180ca024115a80a3a82034c4190c1a50849678cf5290609040348a8708ae10d40e19465038e06f492894a321ca04542cd843f076647d427e40c18c1a52ec886850901fe09c488740af818202bc0d7806f02e105660bc93110375040e92d87550e9a20340f4841b020504b626e84348247137408bc6070869042e20c8022820b107402b405d869e068c0bd887d0872232a027c7a3009e02a420c8d271aca351c02e840b17f501769538d2d2512106c68793731ac5013e953805d0f46013c6268e9b1d9643a41de875b0ebe1dc43c68799020a38740ac9155275a3d92082d2a702163b2a077c3bd02f6048c077404f8f46017402792a7185e39d475890e904420a1c2e583bd0b09017602792a70f4603e49448fdf0832017474d8f2502fe3b2a02ece75050e172c02e40f9809e051a077cd8f2349013e953804f01de03e420c8105050e045c874875f0f3204b4765820902ff01547b2412da54e3b041048b2d1e69045e9538c27187a082402a8c5a820b1e8c74d40f981f23fac0ac816b022d03be02792a70b5203bc14d82870b96041420c817f041204b20bfc5cb050e43a4110875f0f320ad420583bd1d7904b662781a1187504167ef82930c2a2342077c04f01de1e8c20c8c1b08163a02077c095009e441c0ac816b033d013e0d185a90f46013c0e88105050e03bc944841b107e0664149887c81df4a9c0d580ef041201540bf41059fae068c02787a3254e04147438d9b1cda4a2420d81351bd63aa409692de83a316a40d181d1050e013c3d1803520d24b9c822820f03da0a4c06a889683a316a40d1804f0f4600d404a8e812512106c8228521041e06649238293051227020cfc1310352014c0734117833e014c08b416599b600ac0b2801a837f09b435c931482cb10640df816517e2337c2058cc282cb06fc0b241c989b652620b2cc6502ca07248978cb28393326466f8ce1019606861438fb303274634648416598ca32cc99a8cc30b52046466f8521046a00bc0d1844d1d76414420d80671f4613c49478cdd0a82060c067860f05fa0d7c67286eb0daa271a08cd335046a00bc3068fa5264e013408c414d8246064a08cc0a3066e4c22015c02b002e4bc477b4017802e046420c808c8233323408c8d1d011a392420d8fd7006e3fac8ce811d1bb638d47298d8d07ea396a08cc7a3191901f68f284931fd501de120860d2602019c026804b0e0d005e01581c92136059403e84dd02ba106c03b8fed247210d400b849b285a18242ff866106e2507c08c837f034101f62678fed1dfa02a40b2814d00821e8c04a90e90b8a1d6c81c8035254e01f40d5825321de07540f3414da13605320e4c02b037f4bc465941a1839a0744a0a81a11fcd06e62e790bc836f4ccc8ef86bf08b610ec1a1400180020ae20dac001054506c60008630835f000454f41ab80023b120d4c0011c1d06960008bae833f00046e0419b80022eca0c0c001168d05fe0008f4a82e30004622416f8002395a0b6c0011e81057e000840e82b7000474a415580023cf20a6c0011859051e0008ee8827300046c54131800236f2095c0011e8504860008c46822f000470a411380023d12082c0011d2503e60008c4281e7000479f40ef80023c72075c0011e3103a60008c1281cf000461f40c180023062057c001154502a60008d54805702a472c80a91eaa02bc20c80af015200ac66d841b1ac203040738edf081630c2073c28702ba00dc7e9821d208e094c1558c0518aa30949098c0c818302a406d402b815202bc66d815d13be1a3c20d8163018200ac6b78dd11c4e3dc40778ed28057358477b85cb20d2094c2d4815d083200ac9738f3102aa00fc0d780d5843e15742a48067256e248a060c00b015302bc0548c8d0182397406a80d98832394a06ac40b182903067eb92891bb6277c0b7841b0f4638d468e82871b1a396c9098e3c8153423c0549051196502a605780a901a902ae66f840b019502a663280af0832030464c8cc3015202aa060c0af0182035666f80e90197106466140c199be08d405784190b52504c7ce92b5009a14c466185212522248a057c0011e7600040578e54809f013c0159045003214140f68f831efe06fca1a40afa11e006a054c4dd050e106c21a8c6f196633748228595015102ae65984dd053616a497390450836111c21a80510c262b6c6378c6519ba434c14386b1015350b4999811d25be3202050c0011e7502560008e8c811b000472a40718c0e0f7a00dc0011999002e3d18e96800302a40c08001085e023402b814c800300040468fdf0142032c00d8001801600040888e748037002c06c8001003601c473d8cb91e06174404a929880e303640558071012b01fc0058001085e023402b84d101b202843e98759010e05ec04a83991bf1025673a86811d61006e00580d9014200bc0468001003639ec65c82870ba209e40b892a51d6a4dac6ff401b803601c42e4800b01b20284017807f085e023402b800102e24a94268805d9cea3ac49b58df88037023413c807080170234136911100023bec06c80a1011a47ec06a800b00ba0304144801a80bb068c00080a1027604e402e80af012a3aca060c0d9015700049318ef680371f543e9874f0eb23684036400b80023bec04680a101b200042e4801b001610c4a5b920d01823c0402786b909aa) (ReplayFast.packedGroup 6 0x17cc290861d0b5e059c404942d20724fa2039c0730092313c60d8aa51552027a039cc4928260124627857718a6170412f85f68093313c01ec00118a1009e20d8e98803f3d9474d8bc1177a027a00cc023015e0482001c0a90256000c00c804902da30442bb81a50336009c0d5818f23f2059c0aa801b028e097c21280eb20a20fcc09886050352062400f4027a302039c3d1801b004a051c21280eb20a204c42f9811307ca072c20581a901e6043411b813c8033000c0958c11004e006c7ef801902d9009e00180a12302039c0958025009205b40a38027035600f421280eb07e6102c03980f3028249840984027a302039c012857d028a44b43a6842501d64bbc013404980f6000a01ec469004f10a40aa4019814200640d58021843a051a00cd3db014e06a2001c12b012a000c00d8019028e00847f6808d254e06ac0138429251205549b981a8804f023404a92a703560ef40b68263025617149d693b10f2a1e5c0d4878d0efe41447e48131036a0cec09a81ad02f24d9a010c095003205b409580a100420234001801b004e4a5c0d540278b8a2d049b793b2804300640a3816d0006006c04a812b27b6087421280eb03520bdc0d5401980063f7c00d4003812a04ac04d85c504ca051c0018021004e02d497880f3050a1ad43ca88090562195410f801901d5009e04a82650b8a15dc01184d701ce009484590630eaa1a743a2849f2666059c0cf81a88043026c0a3803d012a099409585c50aee0284061808d02764ab482f87550ea206ac82587990e8a1d9c7d084f5004e012414286d10562074c10f8021016649c2013c08d028e00f404a85c501ce0a1436882b1001e074c10f820105ca0bc401381308187028404a82650b8a15dc0d1802301ce0094845906324de1d54352869f20961e643a28fa1050a1b440688fc925523f0c0eb8395205d000e04d8581028e025409585c502aa030c04692f10c2a000c37786d50992050a05ac2650169030e095809b028e02541328023016b039c845875520963e8427a8eba813710a40a3816d012a04ac0aa80b5011a145c8938441050a095c16680a122ba0e4409881ab077a026c2de85cf2266044a05ac155028e05b404a812b0046039c28b828504ae004c050915d072204c40d5813f163e1d543a6874527ea02d2009c257004a11a48a1926700263e6205ac1a929623f22049c00103f902467a992f91cb1021e2c089bd285e3d6a030c0911c6900060008061083a07e2000c087083a07dc21192f10001021e043806103ee107499a80eb012607cc0fb841d01420fcc2bd825f03e203cc2c0846925de054c3a6811321b6079c0984093883a15ec0f880f3033608d414d805b018e065c0d5813103aa00a408980b521ba1a440d440919d2e2f5474c4087883a021c046806101ce010412f906f0e9a1d648b381f2810f018412f8087011a15ec050825f255a1d3406181f2810f023421180eb008e193c0d48427011a07dc03f815508fe04c4227809080c31074043806100361e8c04a802301ce010424281f2810f1074030801b011a1e8c04a808703e5018620e820303ee160400d80a10f46087484d8427012a06ac073809304b2010409781e5077e03cc03081128407109c0fb803d083a05362c0808d02aa006c05081830af64a9c0d5825d029a06a4952826b012a024c1418b9483ff0fcc03941fd883a015e02b816c83f30cfc04a41538ba646a434f815283ef10740a341e58bae079208fd0c9023d07d626483c3138507960208221253d06ce071818325f245bc0d9411f8ffa0792084c08f023e05ec08441f3884e05520dec46f02f6440a092c18326f1005601e8517224e04941368015072206f42d283f10d6613ca0d3c167285a1adc26e843500a24b9c22390451f3a434c0d3804d061e3ed2032c023046a4bc403240938b7a176c04941f18bea008a040c33d010106363149432812f063414d80a5012d07ae2bd825f20c5079e2fc83e50536029411a8679216e179c3d241e58d3e174c2c541d58ba617ea02ec3bd00b906c682292e70a26116202ec28300b906061ed8388810f0a0c0c18469010e43c43ad4081850602043f84175a1aa4b9a0b7c1ab04aa0532097c25903cd046e134812e8233107408c40f183022d140b7867702ea046c5a087fd0f1603c20bacddb014e046e9d081aa81af06c404340cfa5ce411433289df20d200dc07f845904ea07940f6843b02ea019c20d80cf05fa0d7c1a4811a817741a482292e703da3f94033405f81ae1cf48be402f8536029411a826d0c0e00e416782d5005e02ec1e481d500bd012e120829b014a012c866807683c7411429a8031041e4b9c06ac53501aa019c45192b70a8a229a01cc039046a078a0f4c2370c02142c3999109070642848528553201e52420f1c2d5059e0e9ca458299062619cc862402f874e522c01740a3875e45ca025c03b07ee112c1fc84ff0a1a18341208fa5083210d420d8067150e5194026804b08ca2d34273917301461b841f087290d360eb416941dba3821d6c8b441d5809a0a620e8c261163d00be11a826d005e444c8a341c7850e15dc2e2823f0b1e4aa415991e70f720e6a0e1c5772655000e14d8002803b007402b40b3887602ca069c1c308663fdc2a08a6701a63dea0dec1ff064e080a00fc18b250a3b5400f41af8e461d6a0cfc61f0355)) (q (ReplayFast.packedGroup 6 0x3daa014cf61002a3734012882b20a23d62013c03d004e313a00ac0150832006200ac015007e016472e80290816011202cc03f002a0762014c015007e30540149045007e00547244029807e006400a809d008a00a471a841d1c924b9c0188077041e397411a80d4805300a407a4045807e0054729403f8032005404e804500ca01bc2d48059013e021401f80471e4630ec0c19045006201dc107806306663c94405888b0a8a223a057cf6508163c9a04fc041010b027c5f58084813f0a24037409b8aee099c7d540979eb2151c7b0406f82660064014841b083a3d842ab8f2880cb3b7400c804708fe106c77c404580321074032809b050e00a404b8b9d1dba2e640378f27225e011461d409b80ca3ca404bc133201901e6092916f22cd019602c8e81008e11fc74c405988360062022cbeb20a500660a390b902da015c184812a802b01e40228019012e011403c8019008200a400a80951f620e1c143875b0ebe05b43a7880d00ca06ac0b3934123a205542be81b902250056022819b034a026c03c80570032016404e807f061200540b6409b808a051a04bc0a1239a1d8a03dc30902d901e602280698256015e0008056808b0064020802900d20114000807900f63d641c38e9680f701141848045000201e400c8e9f0836000402084851ec101e6022800100d2504c03c81410ec61d4c3f1807b1ede421c045c41b1ec101ee184804480f300040c2406da77a24ac1dc90130e4a123a022c069008a01b47ab404988323c82022c41b00321d8c3a68759008a1074a44404580321d8c3a6875920a609fc3a987e300920a6ca09841d00f601e4022861d08aa3c02024c04915223a72024c1050ff6012203dc0190ec61d343ac905304fe1d4c3f18069013a0a6ca09841d00f2011430e841908aa03047b4840b1e5501e63fd8f6a80e711bc70d406da1723bda034c06d00d201cc03c90b909ba01e49ff809d036d01e60348efd00d2006420c8f2708164bc47b240739c3e42e46fc406989ba01a4999869d005204b42de81ea80d3000420d806d003201040148069070e379c096860d083238742058e0480db00a4093806d0e9a00643ac81010ff6107400c841b00d33d848568e2080cb04fc0e8404995223a7a00fcefb1df23c04144857d0b8e50c200cc0650032007c024841d013a106c0bf8079083210d426e807300f601a495a912f1df6022c9478fcd241501a6052915300d239d2045cef91e023b745418efa80f702943728213202618d431286330b3a06c473a8069093901ce0bf841b083a16040d1828700e64eec1d9872520260ec446588d511a60c844644073883205fc20d841d00e6454c77c8c6b1e0101ce143843500fe4ad403d8f011ed241142e5928f00e501ee2e784b311a240746554079803e012400c817f0836019420e86070bfe4ad48978e751df23c0477d82870daa01e403d892f0aa2247a03dd3bb0766404c46588d50e12234a03cc17f0bfe4ad4303841b083a165403c88d511ae234c38493bb119501e620e807f052501ce49385451241019600f8049003210748978efe809330bc85c8018808b181c1f74027820a314200fc0192172051a00cc029003e009c2d48019008a051c0738049022601940d580730b7e15c407940738aee0e4c5c64065833615dc2d4838d014215c40a4806501d620241f985df238211a40d4809702a901962d480f3029203ac028c17d192101262bb85c104be17dc05085f3035616a40324045803e05b2013c01f02da007c000812a803f012400f829b2826009c02280511e0217cc30e807309ea08d413480b880e70a6c02280272826014478085f30c3a0f642e0857704be0a2485f85f70b1a0de477b87fd00f21f3c85e8ef880a315dc14d80a52826027482292e7006213d4332805108b203f49788f9d087608bc03982c50be650ec5c64073846a0a6c052811b21a216f40874051a08a13d414d812d0b7a2e340d3861c808b009c77e85a908323c9c20d8f5f013a0a24022837925be387a022cbc705360294018822f008a13740a79320808b4b9ca098bc705360294018822f05fa21941e7830b08363d7c82286651eda116431380ff1eae4bc411a843b031a14b437284c10316034c1ab402780860a6c052800117963bfc822803109ea08bc01384dd025a16f485f811d26420de2013c00108323ca420d8f6100523d640a0846903fd007e0248029003e009c02180011eb23a7c92d841b0e9a0b7c7b04043883a3daa013c049003e009c7ab8e9d0832022c7934027804e16f42e285c10229009e01480431d2e009c0a0841908d207fc74040438aee0a1c92d8265060a0e1c3aa874d09ea011402180470f3220343ac904502be4aa41599401234a2e1c19687c6803f00a408584dd083610d420e85bd00e6007c74c8f2309f63d7a00fc41b083a137421a85bd00e6042c0288f270afa3a747d9875f101a0a1c85e85b11eda148467a801e80a3042c014857700a20de403d828704ca0e1c89b80471c0901ee7408de707e650da028c0510b7a1374014814f26661a748328b651cea411427a858b100a1d5c0bb81810c3901ce26e80291d3e3dac7b08eff24b609948228755100e13d48258e21055a164a024c073009200a404e807f189e040c60d8c4f0aee01fc04e802902061374a09812d25c6106c2de841918a631346258c3b0daa) (ReplayFast.packedGroup 6 0x47678029006e411c20d8e21057a3d82017c007001a000423b906913be33d4129811d02c63dbc04385db090600a2016c007252e008c017802d007200fc00d8007001a11dc6118ecb20d2106467a82531d7a021c1b2403f850e0a6c2bb800100fe43a43ad87cb0526211a01cc02d005e001c006802308de11a401c90e90eb61d7c81c8799101a3f740e3403980721a3c0c88c4a805b00bc5a087fd0f9e08fc40087e30d4e0a1c2bb8007001a008c01a9083208e047401680a70073106c70d402f800e008c3d192970c3a00d482380a71bcd008e724801b25e2397200dc00700461604017801b004e1e8c0d08e348037011c003800d0072102c20d803f185e3be44ef811d02c6006c758403f800e003401c841b0aee00dc7e983f9208e094c27a92e10ffa41d497780728073001c0008029006e08748238098805f00bc76e8419001900be011800d01b2001c01b800d208e4a0c20c8e05014e3af2011c0071fbe008c021800c8047001c0108e5f02ba372c77e8037043a411c7668e1f011e1e8c9458e9c80433f7c003401b8a4211a42bb85bf0d4e41d42ef87df0f8a202424594ab080500663ef87fd22360c1c18c4007800a001c646801b19ba060c23480210046338c00680190195001e0028cb3000a00840118ce319c215dc006800717e2106c20c904519ba330c27a84690bbe4bbc40487fd22363394a098cf51932337c14385210385001e0068005004233840118ce300363374234802f000a3374671857709c233942e086d5000e3264055800519ba338c67286d50b821834036402f800a10d420c8cc30816177c66f875b0c1a43a464c4023800a000467040158a420052010c005217232ca00dc41b001b0034008c005003500363d180208013002400680110011008601092a1012a0084034802f004605b40d4808d04f615f40b74023812a0084034802302da06a4073827b21d206bc0d5402f805e06ac9d08020805f160404a802100d200bc04180f1007d0026237857703b605cc004877728e500867ef8021035600e404a816d00d2020c046402d8eb200b201fc069007e1ff43ac90e902e2020c074403f80d22d040b64039807205b4011803f0082039a01fc069004206ac04a8fb10eb61e3430f81a90296455201cc02103560254017c02300d22d043fe875921d2039a016c4692192122c00684ad01110086016808d00421c740b6402d80d20254143805700fe04c409b802f0352023c0bd94731f1a4692010c021005900be0ab90ea805b04c4046802d012a04dc02b807f052601a4143802f02ae06a2017c27504b22562016c09500d215dc143802d02720096012800d0023004487f402d80d215dc04681bd001a50f2012c17b2382091200fc283008e09541de82af0ab6484200ac2890afa463c8cc40138512064c8cc400780820a1c9494005800a007c0738025002a04c40168007002606a43fd875b0e9e21ec050915d028d004e00f80050026005409891d7011a039c01680070ff61d6c3a791db014205840a3402d800e01ec00fc0050836004a003c0050026106c0344005800a01a420e80071cc20014034841d003e022a003c007000a01a420e80151b9a5084a468f671e520fcc0168f6b0af63bfc8229051083613d4a098f591ec2047c7b7402d800e0014034841d002a373414d80a500fe181c1368038800b00140a38309217205b2002c5a9000e00fc01682890afa0114017904525ce414427a841900964a3c897823500ce3e8c05b92b7017a07ec1298269058a00142a6804d028a3c82002ce5d000a3d52026c54d00ea390a017c0450b52001c03f8309005e3bf2022c03f032e001a01fc0151b52001c20c823525e2078c6e44019851203140ce400f88323ca2003c00f00d2001c0078019020a022a014c1f71dfd009e72f80011cc1006602180010115003e00381111d32106c04a4007802a128c00c80071cea366482292e720a213d42208e9700c211a408590851d02118406f804d001e44bc74e400f883a3a7c00a8d9916ca029483a87fd2236026c750861d09c24174108400789460054003800f208a4b9c01886650222009c0858461225e095c84692f10d12083c014803d9b9a00046e5402981da019c0f781ed115e22f442988b7118203342a280e4804f3984000912f1cbd003e0fb8128800f001c00f800103ee44bc007401f802a3bfc6e692e720a211045ea8f58801f005477e8175003d001e00782570dba1d7c40687990eb640e43a7828703060054956801f0b8a0c1492d8dd7214e08fc0e1932f032a13d4003864b0dae13b482281c5170e1d2a00fcdcb1dfa41447ab400f8dba1d6c3c687710e9e0a1c0d184a3002a01fc12b92ad225e36a477b857d0496017c00791771bf1004e0138013003e044460d401f8026039c6178027061201c462740138026009c0c38027002601ec9788419061202ba009c0270052007c8f480291df2004c4208e74802743a43ad878d028e17fc285857d04ae004c4188ef706760e748be8eb10c3e37e200fc02721723bec00f8e7504ae0aaa00fd0b9004e010400f90b91df2051ca0981bf1c92037477b4029802a36a400a813125e210646e4840b1b69009e0498eff004e024c0128041002a04ac6e68f611796106479483f3005238848288f59012e11a473090e702f243043ce875b028a1f2c767857b0636))) (q (q (ReplayFast.packedGroup 6 0x45043ef401988d241d400c401d897a015c00e805900be018408b841f08d2106420e800f007e018c67a802280c70fcc00680330a42172c0ee93d280c3007420f8057001e007402c8cf500b2007402b841f083a106402f806108d20044019803f001a0fcc03185bf0a4207748674063803a107c0114061a826003a02fc01d083e017602a801280b3007420f80550026007420f84c30079015e02a84c102aa130420f801280ab10a4029c41b0035013e1c6861280571074019401588ee01ac00a4007800e000601392f100460004010840b0013106401f40018036009c834825320f2002423b80bb05e6033c3478000801301ac015804f001100060008218809b00041b040498002343a023c0011a9d01160008d12808700045834041800233ea01fc0011a8d00f60008d1c8073000463240378002340a01ac00119fd00ce0008d68805f0004696402d800234aa014c0011a5d009e0008d36804b00046a9402380023592010c00117f5007e21580038002000a00ec001000610ac00dc0010151004e0008d62802300046b3400f800235aa006c0011a4d002e52e870f15090026002841f000f00042d48002800b3584000c007003e0014005801f000e001401c80011d8e002462493a1163a371c70c80531ded00260038005000200bc7634001800a00e40048001000e3d6405080550091001600f800f0036001483c8146800b004c03f8007000a003c015801f254e006c0068011003a4a249938df9083603840778ec8803b007c0078011002601fc003800500564a9c14380090b8a003461790e90ebe1e64853841b1d91003e00480010256022c006c0090002003400f815d094601fc00e80bf004238840ac800f0026010495380811d9d0086006801f003a4774129815d00fe05640098007000a0044015802d254e3ac200ec00d003e057400780130946002400080071eb2396404885c5050e1d7c3cc93a1214e3b1a009c01f000a001c06d800900021e8c74f80111ce9003e0068007000a003c06d801f02d61e8c4ef8c1a801f003c00680090002001c00f815d20a231247ac8e5920d2277c0c1825302d200b4763400f801a128c0048007000a007c019800f0046068c0a6400f801a007c0048001000e057461789df083205ac0b48f211eb2396402a8ec6801b007c010800f2512009c0088c2f003e008401380110f46003473a4011a5e2006a006c027003a00940068021001e072400880131d61009e012800d0042003c0e4801f0f464a2400e800900023bfc74f8c511d9e00dc8388e6100270ef409a8034801f0094010800d09b6007c007801b0c1210d2007c02500120004710800f08ea008400f801d0012160408480271fda00a2006c03f007a008400f92a7007e001c002807f003600ac9788e7503060024009800d0a7d00fe3d1801e80271af4009403d807a0084012801f09460024000807f007e41a44ef841925124acc08e81990376010c7288e7d019201e478b4043807a008400f80090002160403e8f6f004e07d474f403f807a007400480010b0231447b7802703663a7a01ec01f211e0086010803980120004003800500fe00ac7ac4021803e1e8c01040358306038c6c792f88043002400080071eb2007c00e8009000e3a5c2e286dd050e1d7c01087991c32429c58e8ec6805f0bcc00f402d877a004a012c025003e128c0048007000a00d40a640258346008e003800500fe00ac0344021811e09ba00fc0090002001c002807f02ca338a00ec0071b8e00146378da900121604978801b0079004e00482871665004603f8007000a00aa006c6dd050e0032004c00902da004402b8007000a01fc01a827922aa047403480a1005603e495391dd254a07a40d581310352023c0bd807f00ae0a4c19e81070ee61d74009805d02b5004e03f80d6801300247ef80128037001c002807f002b013c0154013a91e004c00487a3000e3a747ab908f254e397c00f8ecc8027004c7b2400d8b9e0032009d2f11df900363ae87eb0ebe203436a84c90306527485e4009800e001403f8165083a338a003c013001237e400387a3001239d400d800d050e15f4012400d80520026006841d08ee0034003801b0346004c00e8fdf25e21e8c03f8419019e005401080091c3a38140d08de68043006c0038dcd18a2014c710401d800e3f7c00d80070f46004c0108001003a379c0048e9e803b006c0098007274202ec010802300024bc41de808318a200747b340238002006c76780091bdd008600d80070f4602ec9d092f11d3a3b347b28c4f077a0076110804104aa0aba00ac0af189d004e00d8007163a00843d181a300fe004c0fb8eb1005239d414984d1077a020c4658efd065e09e442a9069047230ba009c021000e2c743d180150026000400e8e9c802742e4003800d0f4610647408e9f25e23a6c0098e9c802b003497880070f46006c0d1847700fe0a0c00a800104b2033c149841901ee008c42a802d03ca004c628402d9b92038c6264015a5e2001c39b800d005a10640178ecf1d7a172c00a402f8036007c85c8f26805b107400640238002006c75e80831e51008695080068037006c978802300423bf200dc0070046006c39b40238036001c0008023005a3d9c017846f08d238840c88f60805f001c000802f0f463a7a017c007000200bc62892970b02001c006815d007a) (ReplayFast.packedGroup 4 0x13d4a64912f0021002e0058008802f106400d400b8066008c0058027006a14d400685cb0816008400d904509ea04b489784770346005c008804f0aee2e340174023804e4bc4011400b8066017c00880090036009c012812d0b7a411427a81191fda00e42bb802d001600dc5c680288017009c02f8025001200b47f680390062006ca09811907d604b420c9045251e4b9c26e8521008e125c00581c10592019a005c5770b7a13d400586d30b5e202481c825f25c1002e00d9413046a01641ab81df0aba002a023c0270062006ca09811907d63fb401c829b014a137483e862d045e08d4990804d0a9900b62bb801b025a16f482284f50232059ca16869d0046162c3fe87cf00a1009602f80271fda00e400d841909ba014c0198063008e0194030802d004a059c1ec81cd2466198a030c3e50c1e0182032c01b2826009c7f680390036106426e802d02ce0f6420994150551018e010801b00c61834205802280c704b400d40618e861d0418682fd076a03ec0e7405f8246006a004c0090035017620e801a80070084013800325e210640118041881600fa016c02d008217cc0124007800e008c010840b00bd001e008805d000e00e401391e92976110401a801d2615001e01980071fbe0042010c021083e039a02fc0090005016620f800e80af)) (q (ReplayFast.packedGroup 3 0xf409d801b208a002401d841d083211dc025820f25ce114c00e829b00b608d400b806728a202dc278854d008600a405180ad0089000e013801b0006002401e8011001a0154132801308d20054a469045007e13d41f98f9b0055000e00d8011001a009c13292ad0eaa412c001801b208a107427a800b0065000e20e8002802f07847d1400980a6009c0048012801709947d040098012017400b844107e6002c0028033006a11a401080111fbe00e40a08057003a1222010c01b000200e49e68150802f4b9c00ac05d0005002e00d841d002e002c01080410045002e005803d006a00cc01380230a6a005401c8133208a) (ReplayFast.packedGroup 2 0x801f083e0006000800900064574013400380ba009c0008581000a44bc0034001804e0004002905100110006004801b000600e40ae87a30022003401e800100664e8401792a1009202c421380128007006c0018011002a01740199335007e009c00580552826004c00c800e8017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27903 : (runProg 6 (evenMask 217) (s27903,get4 s27903 0) p27903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h72 h82 h85 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z933 82),Z5430,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u36 Z1773 36),Z6756,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2898,(R Z7360 u34 34),Z2898,Z2898⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4772 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1150 21),Z5863,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2342,(R (R Z6925 u44 44) u108 108),Z2342,Z2342⟩,⟨(R Z3077 u44 44),(R (R Z7653 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4869 u8 8) u72 72),Z618,Z618⟩,⟨(R u91 Z1381 91),Z6146,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u82 Z2571 82),Z7048,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3273,(R (R (R Z7753 u34 34) u44 44) u108 108),Z3273,Z3273⟩⟩,⟨⟨Z732,Z5136,Z732,Z732⟩,⟨Z1544,Z6526,Z1544,Z1544⟩,⟨Z2753,Z7179,Z2753,Z2753⟩,Z3475⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3861,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1008,Z5507,Z1008,Z1008⟩,⟨(R u103 (R u101 Z1995 101) 103),(R Z6829 u34 34),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨(R u57 Z2929 57),(R (R Z7381 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z478,(R (R Z4793 u8 8) u72 72),Z478,Z478⟩,⟨Z1205,Z5998,Z1205,Z1205⟩,⟨(R (R Z2380 u102 102) u109 109),Z6979,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3173,(R (R Z7672 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z673,(R (R Z4894 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1401 27),Z6222,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2600,(R Z7108 u34 34),Z2600,Z2600⟩,⟨Z3298,(R (R Z7776 u44 44) u108 108),Z3298,Z3298⟩⟩,⟨⟨Z776,Z5178,Z776,Z776⟩,⟨(R u27 Z1571 27),Z6578,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7242,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3891,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1034,Z5584,Z1034,Z1034⟩,⟨Z2117,Z6857,Z2117,Z2117⟩,⟨Z2946,Z7440,Z2946,Z2946⟩⟩,⟨⟨Z507,(R (R Z4810 u8 8) u72 72),Z507,Z507⟩,⟨Z1236,Z6040,Z1236,Z1236⟩,⟨Z2438,Z7001,Z2438,Z2438⟩,⟨Z3202,Z7701,Z3202,Z3202⟩⟩,⟨⟨Z689,Z5067,Z689,Z689⟩,⟨Z1476,(R Z6310 u34 34),Z1476,Z1476⟩,⟨(R u36 Z2653 36),(R Z7135 u34 34),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3315,(R (R Z7800 u44 44) u108 108),Z3315,Z3315⟩⟩,⟨⟨Z815,Z5230,Z815,Z815⟩,⟨Z1622,(R (R Z6639 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2861,Z7268,Z2861,Z2861⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4753 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1109,Z5747,Z1109,Z1109⟩,⟨(R Z2217 u108 108),Z6892,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7472 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,(R (R Z4836 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6084,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2481,(R (R Z7019 u44 44) u108 108),Z2481,Z2481⟩,⟨Z3241,(R Z7736 u34 34),Z3241,Z3241⟩⟩,⟨⟨Z710,Z5096,Z710,Z710⟩,⟨Z1510,Z6463,Z1510,Z1510⟩,⟨Z2677,(R (R Z7152 u44 44) u108 108),Z2677,Z2677⟩,⟨Z3390,(R (R Z7825 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u82 Z913 82),Z5366,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1650,Z6698,Z1650,Z1650⟩,⟨Z2877,(R Z7333 u34 34),Z2877,Z2877⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z941 27),Z5477,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1825 36),Z6762,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2902,Z7366,Z2902,Z2902⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4777 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u21 Z1164 21),Z5870,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2351 u38 38),Z6935,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3102 u108 108),Z7657,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4879 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1385 91),Z6158,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2579,(R Z7058 u34 34),Z2579,Z2579⟩,⟨Z3277,(R Z7758 u34 34),Z3277,Z3277⟩⟩,⟨⟨Z752,Z5159,Z752,Z752⟩,⟨Z1548,(R (R (R Z6542 u34 34) u44 44) u108 108),Z1548,Z1548⟩,⟨Z2771,(R Z7192 u34 34),Z2771,Z2771⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1016 82),Z5519,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6836,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨(R u121 Z2933 121),Z7388,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z483,(R (R Z4797 u8 8) u72 72),Z483,Z483⟩,⟨Z1214,(R (R Z6003 u44 44) u108 108),Z1214,Z1214⟩,⟨Z2388,(R (R Z6985 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3179,Z7678,Z3179,Z3179⟩⟩,⟨⟨Z677,(R (R Z4899 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1423 91),Z6250,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2623,(R Z7118 u34 34),Z2623,Z2623⟩,⟨Z3302,(R (R Z7780 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z787,Z5182,Z787,Z787⟩,⟨(R u91 Z1585 91),Z6590,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2806,(R (R (R Z7250 u34 34) u44 44) u108 108),Z2806,Z2806⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4035 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5659,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2150,(R (R Z6863 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2950 57),(R (R (R Z7446 u34 34) u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z511,(R (R Z4814 u8 8) u72 72),Z511,Z511⟩,⟨Z1245,Z6056,Z1245,Z1245⟩,⟨Z2445,Z7005,Z2445,Z2445⟩,⟨Z3206,(R (R Z7713 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z698,Z5076,Z698,Z698⟩,⟨(R Z1495 u85 85),(R (R Z6322 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u36 Z2657 36),Z7139,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3339,Z7805,Z3339,Z3339⟩⟩,⟨⟨(R Z824 u72 72),Z5327,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1634,(R (R Z6646 u44 44) u108 108),Z1634,Z1634⟩,⟨Z2865,(R (R Z7274 u44 44) u108 108),Z2865,Z2865⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z4757 u8 8) u72 72),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u82 Z1132 82),Z5751,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z2278 37),Z6901,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2982 121),Z7481,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z593,(R (R Z4843 u8 8) u72 72),Z593,Z593⟩,⟨Z1330,Z6092,Z1330,Z1330⟩,⟨(R Z2486 u108 108),Z7023,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3260,(R (R (R Z7741 u34 34) u44 44) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z714,Z5101,Z714,Z714⟩,⟨Z1520,Z6474,Z1520,Z1520⟩,⟨Z2686,(R (R Z7156 u44 44) u108 108),Z2686,Z2686⟩,⟨Z3417,(R (R Z7829 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u82 Z920 82),Z5401,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1654,Z6706,Z1654,Z1654⟩,⟨Z2886,Z7337,Z2886,Z2886⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z5487,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1882 37),Z6776,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2906,Z7371,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4782 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z5962,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2367,Z6942,Z2367,Z2367⟩,⟨(R u57 Z3112 57),Z7662,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z647,(R (R Z4885 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1390 91),Z6190,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u82 Z2583 82),Z7063,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3281,(R Z7764 u34 34),Z3281,Z3281⟩⟩,⟨⟨Z759,Z5164,Z759,Z759⟩,⟨Z1552,(R Z6558 u34 34),Z1552,Z1552⟩,⟨(R Z2778 u38 38),Z7199,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5537,Z1025,Z1025⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6842 u34 34),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2938 121),(R Z7424 u34 34),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z489,(R (R Z4801 u8 8) u72 72),Z489,Z489⟩,⟨(R Z1224 u8 8),Z6014,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2398,(R Z6993 u34 34),Z2398,Z2398⟩,⟨Z3187,(R (R (R Z7690 u34 34) u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z681,(R (R Z4903 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1427 91),(R (R Z6268 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2645,Z7126,Z2645,Z2645⟩,⟨Z3306,Z7787,Z3306,Z3306⟩⟩,⟨⟨(R Z801 u8 8),Z5189,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z6603 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2829 u39 39),(R Z7255 u34 34),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4734 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5675,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2162,(R (R Z6867 u44 44) u108 108),Z2162,Z2162⟩,⟨(R u57 Z2954 57),(R Z7451 u34 34),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4822 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1251 u72 72),Z6065,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2458 u44 44),Z7011,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3210,(R (R Z7717 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z702,Z5083,Z702,Z702⟩,⟨Z1501,Z6340,Z1501,Z1501⟩,⟨(R u36 Z2661 36),Z7143,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3375,Z7815,Z3375,Z3375⟩⟩,⟨⟨(R Z829 u72 72),Z5337,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1641,Z6658,Z1641,Z1641⟩,⟨Z2869,Z7279,Z2869,Z2869⟩,Z3670⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4764 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1136,Z5848,Z1136,Z1136⟩,⟨(R u37 Z2287 37),Z6911,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7643 u34 34),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z605,(R (R Z4847 u8 8) u72 72),Z605,Z605⟩,⟨(R u82 Z1350 82),Z6110,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u121 Z2529 121),Z7032,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R Z7745 u34 34),Z3265,Z3265⟩⟩,⟨⟨Z718,Z5108,Z718,Z718⟩,⟨Z1531,(R Z6494 u34 34),Z1531,Z1531⟩,⟨(R Z2697 u100 100),Z7163,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3443,Z7833,Z3443,Z3443⟩⟩,⟨⟨(R u82 Z925 82),Z5408,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1658,(R (R Z6724 u44 44) u108 108),Z1658,Z1658⟩,⟨Z2890,Z7347,Z2890,Z2890⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z5493,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6821,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2910,(R (R Z7377 u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4786 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),Z5986,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2376 u102 102) u109 109),(R (R Z6975 u44 44) u108 108),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨(R u121 Z3144 121),(R (R Z7668 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4889 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1396 27),Z6200,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u82 Z2587 82),(R Z7072 u34 34),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3288,(R (R Z7769 u44 44) u108 108),Z3288,Z3288⟩⟩,⟨⟨Z772,Z5174,Z772,Z772⟩,⟨(R u27 Z1559 27),(R (R Z6573 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2794,(R (R Z7231 u44 44) u108 108),Z2794,Z2794⟩,Z3550⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3881,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1029 82),Z5578,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u121 Z2093 121),Z6848,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z7429,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z499,(R (R Z4806 u8 8) u72 72),Z499,Z499⟩,⟨Z1229,Z6026,Z1229,Z1229⟩,⟨Z2414,(R Z6997 u34 34),Z2414,Z2414⟩,⟨Z3198,(R Z7695 u34 34),Z3198,Z3198⟩⟩,⟨⟨Z685,Z5061,Z685,Z685⟩,⟨Z1446,Z6276,Z1446,Z1446⟩,⟨Z2649,(R Z7131 u34 34),Z2649,Z2649⟩,⟨Z3310,Z7795,Z3310,Z3310⟩⟩,⟨⟨Z807,Z5199,Z807,Z807⟩,⟨Z1606,(R (R Z6630 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u103 Z2842 103),Z7262,(R u103 Z2842 103),(R u103 Z2842 103)⟩,Z3614⟩⟩,⟨⟨⟨Z141,(R (R Z4747 u8 8) u72 72),Z141,Z141⟩,⟨(R u21 Z1099 21),Z5736,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2166 u108 108),Z6871,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),(R (R Z7468 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4826 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6074 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2471,Z7015,Z2471,Z2471⟩,⟨Z3233,Z7728,Z3233,Z3233⟩⟩,⟨⟨Z706,Z5088,Z706,Z706⟩,⟨Z1506,(R Z6454 u34 34),Z1506,Z1506⟩,⟨Z2665,Z7147,Z2665,Z2665⟩,⟨Z3382,(R (R Z7821 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5350,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1646,Z6688,Z1646,Z1646⟩,⟨Z2873,Z7299,Z2873,Z2873⟩,Z3694⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4768 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u82 Z1140 82),Z5852,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2332,Z6917,Z2332,Z2332⟩,⟨(R Z3073 u44 44),(R Z7647 u34 34),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4855 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),(R Z6130 u34 34),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2563 u18 18),(R Z7043 u34 34),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3269,(R (R (R Z7749 u34 34) u44 44) u108 108),Z3269,Z3269⟩⟩,⟨⟨Z724,Z5131,Z724,Z724⟩,⟨Z1538,Z6510,Z1538,Z1538⟩,⟨(R u37 Z2708 37),Z7169,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3456,Z7849,Z3456,Z3456⟩⟩,⟨⟨(R u82 Z929 82),Z5417,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6740,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2894,(R (R (R Z7355 u34 34) u44 44) u108 108),Z2894,Z2894⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z934 82),Z5439,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R Z1791 u39 39),(R (R Z6757 u44 44) u108 108),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2899,Z7362,Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4773 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1151 21),Z5865,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2345,Z6926,Z2345,Z2345⟩,⟨(R Z3099 u108 108),Z7654,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z621,(R (R Z4872 u8 8) u72 72),Z621,Z621⟩,⟨(R u91 Z1382 91),Z6150,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u82 Z2574 82),Z7049,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3274,(R Z7755 u34 34),Z3274,Z3274⟩⟩,⟨⟨Z733,Z5137,Z733,Z733⟩,⟨Z1545,(R Z6534 u34 34),Z1545,Z1545⟩,⟨Z2755,Z7180,Z2755,Z2755⟩,Z3508⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R Z1011 u18 18),Z5509,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z6832 u44 44) u108 108),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨(R u121 Z2930 121),(R (R Z7382 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z480,(R (R Z4794 u8 8) u72 72),Z480,Z480⟩,⟨Z1206,Z5999,Z1206,Z1206⟩,⟨Z2382,Z6980,Z2382,Z2382⟩,⟨Z3174,Z7673,Z3174,Z3174⟩⟩,⟨⟨Z674,(R (R Z4895 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1403 27),Z6226,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2616,Z7109,Z2616,Z2616⟩,⟨Z3299,(R (R Z7777 u44 44) u108 108),Z3299,Z3299⟩⟩,⟨⟨Z777,Z5179,Z777,Z777⟩,⟨(R u27 Z1572 27),Z6580,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7244,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3979 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z5604,Z1035,Z1035⟩,⟨(R (R Z2138 u34 34) u44 44),Z6859,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 Z2947 57),Z7441,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z508,(R (R Z4811 u8 8) u72 72),Z508,Z508⟩,⟨Z1238,Z6042,Z1238,Z1238⟩,⟨Z2439,(R (R Z7002 u44 44) u108 108),Z2439,Z2439⟩,⟨Z3203,Z7703,Z3203,Z3203⟩⟩,⟨⟨Z690,Z5071,Z690,Z690⟩,⟨Z1477,Z6314,Z1477,Z1477⟩,⟨Z2654,(R Z7136 u34 34),Z2654,Z2654⟩,⟨Z3316,(R (R Z7801 u44 44) u108 108),Z3316,Z3316⟩⟩,⟨⟨Z816,Z5261,Z816,Z816⟩,⟨Z1626,(R (R Z6640 u44 44) u108 108),Z1626,Z1626⟩,⟨Z2862,Z7269,Z2862,Z2862⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4754 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1110,Z5748,Z1110,Z1110⟩,⟨(R Z2219 u108 108),Z6893,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),Z7475,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z576,(R (R Z4838 u8 8) u72 72),Z576,Z576⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6086,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2482 u108 108),(R (R Z7020 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3245,(R Z7737 u34 34),Z3245,Z3245⟩⟩,⟨⟨Z711,Z5098,Z711,Z711⟩,⟨Z1511,(R (R Z6466 u44 44) u108 108),Z1511,Z1511⟩,⟨Z2680,(R (R Z7153 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3412,(R (R Z7826 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u82 Z914 82),Z5370,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1651,Z6700,Z1651,Z1651⟩,⟨Z2878,Z7334,Z2878,Z2878⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),Z5479,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1828 36),(R (R Z6772 u44 44) u108 108),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2903,Z7367,Z2903,Z2903⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4779 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1181,Z5871,Z1181,Z1181⟩,⟨(R Z2353 u38 38),Z6938,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3103 u108 108),Z7658,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4881 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1387 91),Z6162,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u82 Z2580 82),Z7059,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3278,(R Z7759 u34 34),Z3278,Z3278⟩⟩,⟨⟨Z753,Z5161,Z753,Z753⟩,⟨Z1549,(R (R (R Z6544 u34 34) u44 44) u108 108),Z1549,Z1549⟩,⟨(R Z2774 u38 38),Z7194,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1018 82),Z5521,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u103 (R u101 Z2000 101) 103),(R Z6839 u34 34),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨(R u121 Z2934 121),Z7392,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z484,(R (R Z4798 u8 8) u72 72),Z484,Z484⟩,⟨Z1216,Z6006,Z1216,Z1216⟩,⟨Z2389,Z6986,Z2389,Z2389⟩,⟨Z3180,Z7682,Z3180,Z3180⟩⟩,⟨⟨Z678,(R (R Z4900 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1424 91),Z6252,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2641,Z7119,Z2641,Z2641⟩,⟨Z3303,(R (R Z7781 u44 44) u108 108),Z3303,Z3303⟩⟩,⟨⟨Z793,Z5184,Z793,Z793⟩,⟨(R u91 Z1586 91),Z6598,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2815,(R Z7251 u34 34),Z2815,Z2815⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4355,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5660,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2152,(R (R Z6864 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2951 57),(R Z7447 u34 34),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,(R (R Z4815 u8 8) u72 72),Z512,Z512⟩,⟨(R Z1248 u72 72),Z6058,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2449,Z7006,Z2449,Z2449⟩,⟨Z3207,(R (R Z7714 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z699,Z5079,Z699,Z699⟩,⟨(R Z1498 u85 85),Z6328,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2658,Z7140,Z2658,Z2658⟩,⟨Z3341,Z7812,Z3341,Z3341⟩⟩,⟨⟨(R Z825 u72 72),Z5328,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1635,(R (R Z6648 u44 44) u108 108),Z1635,Z1635⟩,⟨Z2866,(R (R Z7275 u44 44) u108 108),Z2866,Z2866⟩,Z3663⟩⟩,⟨⟨⟨Z247,(R (R Z4759 u8 8) u72 72),Z247,Z247⟩,⟨(R u82 Z1133 82),Z5752,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z2281 37),Z6906,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7633 u34 34),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z596,(R (R Z4844 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1331 u18 18),Z6094,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2487 u108 108),Z7027,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3262,(R Z7742 u34 34),Z3262,Z3262⟩⟩,⟨⟨Z715,Z5103,Z715,Z715⟩,⟨Z1524,Z6478,Z1524,Z1524⟩,⟨Z2688,(R (R Z7157 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3433,(R (R Z7830 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u82 Z921 82),Z5403,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1655,Z6710,Z1655,Z1655⟩,⟨Z2887,Z7339,Z2887,Z2887⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z970 91),Z5490,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1883 37),Z6785,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2907,Z7372,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4783 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),Z5966,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2368,(R Z6972 u34 34),Z2368,Z2368⟩,⟨(R u57 Z3118 57),Z7663,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4886 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1391 91),(R Z6194 u34 34),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2584,Z7064,Z2584,Z2584⟩,⟨Z3282,(R Z7765 u34 34),Z3282,Z3282⟩⟩,⟨⟨Z760,Z5165,Z760,Z760⟩,⟨Z1553,(R Z6562 u34 34),Z1553,Z1553⟩,⟨(R Z2779 u38 38),(R Z7228 u34 34),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1026 82),Z5540,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u103 Z2045 103),(R Z6844 u34 34),(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u121 Z2939 121),Z7426,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z495,(R (R Z4802 u8 8) u72 72),Z495,Z495⟩,⟨(R Z1225 u8 8),Z6016,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2401,(R (R (R Z6994 u34 34) u44 44) u108 108),Z2401,Z2401⟩,⟨Z3192,(R Z7691 u34 34),Z3192,Z3192⟩⟩,⟨⟨Z682,Z4923,Z682,Z682⟩,⟨(R u91 Z1428 91),Z6270,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2646,(R Z7128 u34 34),Z2646,Z2646⟩,⟨Z3307,Z7788,Z3307,Z3307⟩⟩,⟨⟨(R Z802 u8 8),Z5190,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z6604 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2830 u39 39),Z7257,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4736 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5677,Z1095,Z1095⟩,⟨Z2163,(R (R Z6868 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u57 Z2955 57),(R (R Z7454 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4823 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1252 u72 72),Z6066,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2461 u44 44),Z7012,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3211,Z7719,Z3211,Z3211⟩⟩,⟨⟨Z703,Z5085,Z703,Z703⟩,⟨Z1502,Z6342,Z1502,Z1502⟩,⟨Z2662,Z7144,Z2662,Z2662⟩,⟨Z3376,(R (R Z7818 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z830,Z5338,Z830,Z830⟩,⟨Z1642,Z6660,Z1642,Z1642⟩,⟨Z2870,Z7280,Z2870,Z2870⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4765 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1137,Z5849,Z1137,Z1137⟩,⟨(R u37 Z2290 37),Z6912,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7644 u34 34),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z608,(R (R Z4848 u8 8) u72 72),Z608,Z608⟩,⟨(R u82 Z1353 82),Z6122,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7034,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3266,(R Z7746 u34 34),Z3266,Z3266⟩⟩,⟨⟨Z719,Z5109,Z719,Z719⟩,⟨Z1533,Z6498,Z1533,Z1533⟩,⟨(R Z2698 u100 100),Z7165,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3446,Z7835,Z3446,Z3446⟩⟩,⟨⟨(R u82 Z926 82),Z5409,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6726,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2891,Z7349,Z2891,Z2891⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z5499,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z6822 u44 44) u108 108),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2911,(R (R Z7378 u44 44) u108 108),Z2911,Z2911⟩⟩,⟨⟨Z455,(R (R Z4787 u8 8) u72 72),Z455,Z455⟩,⟨Z1201,(R Z5990 u34 34),Z1201,Z1201⟩,⟨(R (R Z2377 u102 102) u109 109),Z6976,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨(R (R Z3155 u109 109) u117 117),(R (R Z7669 u44 44) u108 108),(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4890 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1397 27),(R (R Z6206 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2588,Z7074,Z2588,Z2588⟩,⟨Z3294,Z7770,Z3294,Z3294⟩⟩,⟨⟨Z773,Z5175,Z773,Z773⟩,⟨(R u27 Z1560 27),(R (R Z6574 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2797,Z7234,Z2797,Z2797⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z1030 82),Z5579,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u121 Z2100 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),(R Z7434 u34 34),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z500,(R (R Z4807 u8 8) u72 72),Z500,Z500⟩,⟨Z1231,Z6030,Z1231,Z1231⟩,⟨(R Z2431 u109 109),(R Z6998 u34 34),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3199,(R Z7696 u34 34),Z3199,Z3199⟩⟩,⟨⟨Z686,Z5064,Z686,Z686⟩,⟨Z1447,Z6278,Z1447,Z1447⟩,⟨(R u36 Z2650 36),(R Z7132 u34 34),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3311,(R (R Z7797 u44 44) u108 108),Z3311,Z3311⟩⟩,⟨⟨Z809,Z5214,Z809,Z809⟩,⟨Z1618,(R (R Z6636 u44 44) u108 108),Z1618,Z1618⟩,⟨(R Z2854 u117 117),Z7263,(R Z2854 u117 117),(R Z2854 u117 117)⟩,Z3615⟩⟩,⟨⟨⟨Z175,(R (R Z4750 u8 8) u72 72),Z175,Z175⟩,⟨(R u21 Z1103 21),Z5737,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2167 u108 108),Z6878,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2975 121),(R (R Z7469 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4827 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6076 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2475,(R (R Z7016 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3234,(R Z7733 u34 34),Z3234,Z3234⟩⟩,⟨⟨Z707,Z5090,Z707,Z707⟩,⟨Z1507,Z6458,Z1507,Z1507⟩,⟨(R u36 Z2666 36),Z7148,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3384,(R (R Z7822 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5352,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1647,Z6690,Z1647,Z1647⟩,⟨Z2874,(R (R Z7300 u44 44) u108 108),Z2874,Z2874⟩,Z3696⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4769 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1141,Z5853,Z1141,Z1141⟩,⟨Z2335,Z6921,Z2335,Z2335⟩,⟨Z3074,(R Z7648 u34 34),Z3074,Z3074⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4856 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),Z6134,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2565 u18 18) u34 34),Z7044,(R (R Z2565 u18 18) u34 34),(R (R Z2565 u18 18) u34 34)⟩,⟨Z3270,(R (R (R Z7750 u34 34) u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨Z726,Z5132,Z726,Z726⟩,⟨Z1539,Z6512,Z1539,Z1539⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7170,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3469,Z7850,Z3469,Z3469⟩⟩,⟨⟨(R u82 Z930 82),Z5420,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6741 u44 44) u108 108),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2895,(R Z7356 u34 34),Z2895,Z2895⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z935 82),Z5460,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6758,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2900,(R (R Z7363 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4775 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1152 21),Z5866,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2348,Z6927,Z2348,Z2348⟩,⟨Z3100,Z7655,Z3100,Z3100⟩⟩,⟨⟨Z628,(R (R Z4874 u8 8) u72 72),Z628,Z628⟩,⟨(R u91 Z1383 91),Z6154,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u82 Z2577 82),Z7051,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3275,(R Z7756 u34 34),Z3275,Z3275⟩⟩,⟨⟨Z739,Z5144,Z739,Z739⟩,⟨Z1546,(R Z6538 u34 34),Z1546,Z1546⟩,⟨Z2764,Z7182,Z2764,Z2764⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1013 u18 18),Z5510,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6833,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨(R u121 Z2931 121),Z7383,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z481,(R (R Z4795 u8 8) u72 72),Z481,Z481⟩,⟨Z1208,(R (R Z6001 u44 44) u108 108),Z1208,Z1208⟩,⟨Z2385,(R Z6982 u34 34),Z2385,Z2385⟩,⟨Z3175,Z7674,Z3175,Z3175⟩⟩,⟨⟨Z675,(R (R Z4896 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1421 91),Z6234,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2618,Z7110,Z2618,Z2618⟩,⟨Z3300,(R (R Z7778 u44 44) u108 108),Z3300,Z3300⟩⟩,⟨⟨Z781,Z5180,Z781,Z781⟩,⟨(R u91 Z1580 91),Z6582,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2804 u102 102) u117 117),(R Z7248 u34 34),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3983 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1040,Z5605,Z1040,Z1040⟩,⟨(R Z2140 u44 44),Z6860,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2948 57),Z7442,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z509,(R (R Z4812 u8 8) u72 72),Z509,Z509⟩,⟨Z1240,Z6044,Z1240,Z1240⟩,⟨Z2443,Z7003,Z2443,Z2443⟩,⟨Z3204,(R (R Z7705 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨Z691,Z5072,Z691,Z691⟩,⟨Z1483,Z6318,Z1483,Z1483⟩,⟨(R u36 Z2655 36),Z7137,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3326,(R (R Z7802 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z819,Z5282,Z819,Z819⟩,⟨Z1629,(R (R Z6642 u44 44) u108 108),Z1629,Z1629⟩,⟨Z2863,Z7270,Z2863,Z2863⟩,Z3644⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4755 u8 8) u72 72),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1111,Z5749,Z1111,Z1111⟩,⟨(R Z2220 u108 108),(R (R Z6894 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2980 121),Z7476,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4840 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1307,Z6088,Z1307,Z1307⟩,⟨(R Z2483 u108 108),(R (R Z7021 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3258,(R Z7739 u34 34),Z3258,Z3258⟩⟩,⟨⟨Z712,Z5099,Z712,Z712⟩,⟨Z1513,(R (R Z6468 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2682,(R (R Z7154 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3413,(R (R Z7827 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u82 Z916 82),Z5371,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1652,Z6702,Z1652,Z1652⟩,⟨Z2879,Z7335,Z2879,Z2879⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z954 27),Z5481,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u36 Z1837 36),Z6773,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2904,Z7368,Z2904,Z2904⟩⟩,⟨⟨Z406,(R (R Z4780 u8 8) u72 72),Z406,Z406⟩,⟨Z1183,Z5954,Z1183,Z1183⟩,⟨(R Z2354 u38 38),(R (R Z6939 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,(R (R Z7660 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4882 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1388 91),Z6166,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2581,Z7060,Z2581,Z2581⟩,⟨Z3279,(R Z7761 u34 34),Z3279,Z3279⟩⟩,⟨⟨Z754,Z5162,Z754,Z754⟩,⟨Z1550,(R Z6546 u34 34),Z1550,Z1550⟩,⟨(R Z2776 u38 38),(R (R Z7195 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1019 82),Z5529,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u103 Z2009 103),(R Z6840 u34 34),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 Z2935 121),Z7393,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z485,(R (R Z4799 u8 8) u72 72),Z485,Z485⟩,⟨Z1219,Z6009,Z1219,Z1219⟩,⟨Z2392,Z6988,Z2392,Z2392⟩,⟨Z3181,Z7683,Z3181,Z3181⟩⟩,⟨⟨Z679,(R (R Z4901 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1425 91),(R Z6254 u34 34),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2642,(R (R Z7121 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3304,Z7782,Z3304,Z3304⟩⟩,⟨⟨(R Z798 u8 8),Z5187,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z6601 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2824,(R Z7252 u34 34),Z2824,Z2824⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5662,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2160,(R (R Z6865 u44 44) u108 108),Z2160,Z2160⟩,⟨(R u57 Z2952 57),(R Z7448 u34 34),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4819 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1249,Z6060,Z1249,Z1249⟩,⟨Z2450,(R (R Z7009 u44 44) u108 108),Z2450,Z2450⟩,⟨Z3208,(R (R Z7715 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z700,Z5081,Z700,Z700⟩,⟨(R Z1499 u85 85),Z6334,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u36 Z2659 36),Z7141,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3372,Z7813,Z3372,Z3372⟩⟩,⟨⟨(R Z827 u72 72),Z5329,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1636,(R (R Z6650 u44 44) u108 108),Z1636,Z1636⟩,⟨Z2867,(R (R Z7276 u44 44) u108 108),Z2867,Z2867⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4761 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1134 82),Z5792,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z2284 37),Z6909,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7636 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z602,(R (R Z4845 u8 8) u72 72),Z602,Z602⟩,⟨(R u82 Z1344 82),Z6098,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u57 Z2490 57),Z7028,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3263,(R Z7743 u34 34),Z3263,Z3263⟩⟩,⟨⟨Z716,Z5104,Z716,Z716⟩,⟨Z1527,Z6482,Z1527,Z1527⟩,⟨Z2695,Z7158,Z2695,Z2695⟩,⟨Z3437,(R (R Z7831 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u82 Z922 82),Z5404,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1656,Z6719,Z1656,Z1656⟩,⟨Z2888,(R Z7343 u34 34),Z2888,Z2888⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z971 91),Z5491,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),(R (R Z6786 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2908,Z7373,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4784 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z5970,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2371,Z6973,Z2371,Z2371⟩,⟨(R u121 Z3132 121),Z7665,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4887 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1393 91),(R Z6196 u34 34),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u82 Z2585 82),Z7066,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3283,(R Z7767 u34 34),Z3283,Z3283⟩⟩,⟨⟨Z765,Z5171,Z765,Z765⟩,⟨(R u27 Z1554 27),(R Z6566 u34 34),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2790,Z7229,Z2790,Z2790⟩,Z3546⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3879,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1027 82),Z5572,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R Z6846 u34 34),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,⟨(R u121 Z2940 121),(R (R Z7427 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,(R (R Z4804 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1226 u8 8),Z6018,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2403 u39 39),(R Z6995 u34 34),(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3193,(R Z7693 u34 34),Z3193,Z3193⟩⟩,⟨⟨Z683,Z4962,Z683,Z683⟩,⟨(R u91 Z1429 91),Z6272,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2647,(R Z7129 u34 34),Z2647,Z2647⟩,⟨Z3308,Z7791,Z3308,Z3308⟩⟩,⟨⟨(R Z803 u8 8),Z5191,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1598 91),Z6614,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2831 u39 39),(R (R Z7258 u44 44) u108 108),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4737 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1097 21),Z5734,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z2164 u108 108),Z6869,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2956 57),(R (R Z7461 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4824 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u72 72),Z6067,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2464,Z7013,Z2464,Z2464⟩,⟨Z3219,Z7720,Z3219,Z3219⟩⟩,⟨⟨Z704,Z5086,Z704,Z704⟩,⟨Z1504,Z6346,Z1504,Z1504⟩,⟨(R u36 Z2663 36),(R (R Z7145 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3378,(R (R Z7819 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5340,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1643,Z6670,Z1643,Z1643⟩,⟨Z2871,Z7287,Z2871,Z2871⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4766 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u82 Z1138 82),Z5850,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 Z2291 37),Z6913,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7645 u34 34) u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z612,(R (R Z4850 u8 8) u72 72),Z612,Z612⟩,⟨Z1356,Z6126,Z1356,Z1356⟩,⟨Z2541,Z7037,Z2541,Z2541⟩,⟨Z3267,(R Z7747 u34 34),Z3267,Z3267⟩⟩,⟨⟨Z720,Z5113,Z720,Z720⟩,⟨Z1535,(R (R Z6506 u44 44) u108 108),Z1535,Z1535⟩,⟨(R Z2699 u100 100),Z7167,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3447,Z7837,Z3447,Z3447⟩⟩,⟨⟨(R u82 Z927 82),Z5412,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6729,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2892,(R Z7353 u34 34),Z2892,Z2892⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z5503,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6825,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨(R u57 Z2923 57),(R (R Z7379 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z459,(R (R Z4788 u8 8) u72 72),Z459,Z459⟩,⟨Z1202,Z5994,Z1202,Z1202⟩,⟨(R Z2378 u109 109),Z6977,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3158,(R (R Z7670 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z671,(R (R Z4891 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1398 27),Z6210,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2594,(R (R Z7075 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3295,Z7772,Z3295,Z3295⟩⟩,⟨⟨Z774,Z5176,Z774,Z774⟩,⟨(R u27 Z1565 27),(R (R Z6575 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7236,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,Z3563⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3883,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1031 82),Z5580,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u121 Z2106 121),Z6852,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),(R (R Z7437 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z501,(R (R Z4808 u8 8) u72 72),Z501,Z501⟩,⟨Z1232,Z6034,Z1232,Z1232⟩,⟨Z2435,(R Z6999 u34 34),Z2435,Z2435⟩,⟨Z3200,(R (R Z7698 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z687,Z5065,Z687,Z687⟩,⟨(R u21 Z1455 21),Z6280,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2651,(R Z7133 u34 34),Z2651,Z2651⟩,⟨Z3312,(R (R Z7798 u44 44) u108 108),Z3312,Z3312⟩⟩,⟨⟨Z810,Z5215,Z810,Z810⟩,⟨Z1620,(R (R Z6637 u44 44) u108 108),Z1620,Z1620⟩,⟨Z2859,(R (R Z7265 u44 44) u108 108),Z2859,Z2859⟩,Z3616⟩⟩,⟨⟨⟨Z181,(R (R Z4751 u8 8) u72 72),Z181,Z181⟩,⟨(R u21 Z1104 21),Z5744,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2169 u108 108),Z6880,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2976 121),(R (R Z7470 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4831 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6078,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2476,(R (R Z7017 u44 44) u108 108),Z2476,Z2476⟩,⟨Z3236,(R (R (R Z7734 u34 34) u44 44) u108 108),Z3236,Z3236⟩⟩,⟨⟨Z708,Z5093,Z708,Z708⟩,⟨Z1508,Z6461,Z1508,Z1508⟩,⟨(R u36 Z2667 36),Z7149,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3386,(R (R Z7823 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u82 Z910 82),Z5354,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1648,Z6692,Z1648,Z1648⟩,⟨Z2875,Z7301,Z2875,Z2875⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4770 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1145 u85 85),Z5854,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2339,Z6923,Z2339,Z2339⟩,⟨(R Z3075 u44 44),(R Z7650 u34 34),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4857 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z6138,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2568,Z7045,Z2568,Z2568⟩,⟨Z3271,(R (R (R Z7751 u34 34) u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z728,Z5134,Z728,Z728⟩,⟨Z1540,Z6518,Z1540,Z1540⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7177,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3470,Z7851,Z3470,Z3470⟩⟩,⟨⟨(R u82 Z931 82),Z5426,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6743,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2896,(R Z7357 u34 34),Z2896,Z2896⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z936,Z5474,Z936,Z936⟩,⟨(R u36 Z1824 36),Z6759,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2901,Z7364,Z2901,Z2901⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4776 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1158,Z5869,Z1158,Z1158⟩,⟨(R Z2350 u38 38),Z6928,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3101 u108 108),Z7656,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4876 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1384 91),Z6156,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2578,Z7052,Z2578,Z2578⟩,⟨Z3276,(R Z7757 u34 34),Z3276,Z3276⟩⟩,⟨⟨Z751,Z5158,Z751,Z751⟩,⟨Z1547,(R (R (R Z6541 u34 34) u44 44) u108 108),Z1547,Z1547⟩,⟨Z2766,Z7190,Z2766,Z2766⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1014,Z5518,Z1014,Z1014⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6835,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨(R u121 Z2932 121),Z7384,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z482,(R (R Z4796 u8 8) u72 72),Z482,Z482⟩,⟨Z1210,(R (R Z6002 u44 44) u108 108),Z1210,Z1210⟩,⟨Z2386,Z6983,Z2386,Z2386⟩,⟨Z3178,Z7676,Z3178,Z3178⟩⟩,⟨⟨Z676,(R (R Z4898 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1422 91),Z6246,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2621,(R (R Z7111 u44 44) u108 108),Z2621,Z2621⟩,⟨Z3301,(R (R Z7779 u44 44) u108 108),Z3301,Z3301⟩⟩,⟨⟨Z784,Z5181,Z784,Z784⟩,⟨(R u91 Z1584 91),Z6586,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2805 u102 102),(R Z7249 u34 34),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3995 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1044 21),Z5607,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2148,Z6861,Z2148,Z2148⟩,⟨(R u57 Z2949 57),(R Z7445 u34 34),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z510,(R (R Z4813 u8 8) u72 72),Z510,Z510⟩,⟨Z1242,Z6054,Z1242,Z1242⟩,⟨Z2444,Z7004,Z2444,Z2444⟩,⟨Z3205,(R (R Z7712 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨Z694,Z5073,Z694,Z694⟩,⟨(R Z1494 u85 85),Z6320,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2656,(R (R Z7138 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3337,Z7804,Z3337,Z3337⟩⟩,⟨⟨Z822,Z5306,Z822,Z822⟩,⟨Z1631,(R (R Z6644 u44 44) u108 108),Z1631,Z1631⟩,⟨Z2864,(R (R Z7272 u44 44) u108 108),Z2864,Z2864⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z4756 u8 8) u72 72),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1115,Z5750,Z1115,Z1115⟩,⟨(R Z2221 u108 108),Z6895,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2981 121),Z7477,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z592,(R (R Z4842 u8 8) u72 72),Z592,Z592⟩,⟨(R Z1329 u18 18),Z6090,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2484 u108 108),Z7022,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3259,(R Z7740 u34 34),Z3259,Z3259⟩⟩,⟨⟨Z713,Z5100,Z713,Z713⟩,⟨Z1514,Z6470,Z1514,Z1514⟩,⟨Z2684,(R (R Z7155 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3415,(R (R Z7828 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u82 Z918 82),Z5372,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1653,Z6704,Z1653,Z1653⟩,⟨Z2881,(R (R Z7336 u44 44) u108 108),Z2881,Z2881⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z5484,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),Z6774,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z2905,(R (R Z7370 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4781 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z5958,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2355 u38 38),Z6940,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),Z7661,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4883 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1389 91),Z6170,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u82 Z2582 82),(R (R Z7061 u44 44) u108 108),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3280,(R Z7763 u34 34),Z3280,Z3280⟩⟩,⟨⟨Z758,Z5163,Z758,Z758⟩,⟨Z1551,(R Z6554 u34 34),Z1551,Z1551⟩,⟨(R Z2777 u38 38),Z7198,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3874,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1021,Z5530,Z1021,Z1021⟩,⟨Z2011,(R (R (R Z6841 u34 34) u44 44) u108 108),Z2011,Z2011⟩,⟨(R u121 Z2937 121),Z7394,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z488,(R (R Z4800 u8 8) u72 72),Z488,Z488⟩,⟨(R Z1222 u8 8),Z6011,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2395,(R Z6992 u34 34),Z2395,Z2395⟩,⟨Z3186,(R Z7688 u34 34),Z3186,Z3186⟩⟩,⟨⟨Z680,(R (R Z4902 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1426 91),(R (R Z6266 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2644,Z7124,Z2644,Z2644⟩,⟨Z3305,Z7784,Z3305,Z3305⟩⟩,⟨⟨(R Z799 u8 8),Z5188,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z6602 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2827 u39 39),(R Z7253 u34 34),(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5674,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2161,(R (R Z6866 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u57 Z2953 57),(R Z7449 u34 34),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4821 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1250 u72 72),(R Z6062 u34 34),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2455,Z7010,Z2455,Z2455⟩,⟨Z3209,(R (R Z7716 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z701,Z5082,Z701,Z701⟩,⟨Z1500,Z6338,Z1500,Z1500⟩,⟨Z2660,Z7142,Z2660,Z2660⟩,⟨Z3373,Z7814,Z3373,Z3373⟩⟩,⟨⟨(R Z828 u72 72),Z5335,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1640,Z6656,Z1640,Z1640⟩,⟨Z2868,(R (R Z7277 u44 44) u108 108),Z2868,Z2868⟩,Z3668⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4762 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1135,Z5847,Z1135,Z1135⟩,⟨(R u37 Z2285 37),(R (R Z6910 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7640,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z603,(R (R Z4846 u8 8) u72 72),Z603,Z603⟩,⟨(R u82 Z1347 82),Z6102,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u121 Z2516 121),Z7029,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,(R Z7744 u34 34),Z3264,Z3264⟩⟩,⟨⟨Z717,Z5106,Z717,Z717⟩,⟨Z1530,Z6486,Z1530,Z1530⟩,⟨(R Z2696 u100 100),Z7159,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3441,(R (R Z7832 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u82 Z924 82),Z5405,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1657,(R Z6721 u34 34),Z1657,Z1657⟩,⟨Z2889,(R (R Z7346 u44 44) u108 108),Z2889,Z2889⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z977 91),Z5492,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R Z6819 u34 34),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2909,Z7374,Z2909,Z2909⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4785 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,Z5982,Z1199,Z1199⟩,⟨Z2374,Z6974,Z2374,Z2374⟩,⟨(R u121 Z3138 121),(R (R Z7667 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4888 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1395 27),Z6198,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u82 Z2586 82),Z7070,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3284,(R Z7768 u34 34),Z3284,Z3284⟩⟩,⟨⟨Z771,Z5172,Z771,Z771⟩,⟨(R u27 Z1558 27),Z6570,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2792,Z7230,Z2792,Z2792⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1028 82),Z5574,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u57 Z2067 57),(R Z6847 u34 34),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),Z7428,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z498,(R (R Z4805 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1227 u8 8),Z6022,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2406 u39 39),(R Z6996 u34 34),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3194,(R Z7694 u34 34),Z3194,Z3194⟩⟩,⟨⟨Z684,Z5058,Z684,Z684⟩,⟨(R u91 Z1430 91),Z6274,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2648,(R (R (R Z7130 u34 34) u44 44) u108 108),Z2648,Z2648⟩,⟨Z3309,Z7794,Z3309,Z3309⟩⟩,⟨⟨Z806,Z5192,Z806,Z806⟩,⟨Z1603,Z6626,Z1603,Z1603⟩,⟨(R u103 Z2840 103),Z7259,(R u103 Z2840 103),(R u103 Z2840 103)⟩,Z3613⟩⟩,⟨⟨⟨Z139,(R (R Z4740 u8 8) u72 72),Z139,Z139⟩,⟨(R u21 Z1098 21),Z5735,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z2165 u108 108),Z6870,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2973 121),Z7465,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4825 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6070,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2465,Z7014,Z2465,Z2465⟩,⟨Z3225,Z7727,Z3225,Z3225⟩⟩,⟨⟨Z705,Z5087,Z705,Z705⟩,⟨Z1505,Z6450,Z1505,Z1505⟩,⟨(R u36 Z2664 36),Z7146,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3380,(R (R Z7820 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5341,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1644,Z6686,Z1644,Z1644⟩,⟨Z2872,Z7296,Z2872,Z2872⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4767 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u82 Z1139 82),Z5851,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2329,Z6915,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7646 u34 34),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4852 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1363 27),Z6128,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2552,Z7042,Z2552,Z2552⟩,⟨Z3268,(R (R (R Z7748 u34 34) u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z722,Z5129,Z722,Z722⟩,⟨Z1537,(R (R Z6508 u44 44) u108 108),Z1537,Z1537⟩,⟨(R u37 Z2703 37),Z7168,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3449,Z7843,Z3449,Z3449⟩⟩,⟨⟨(R u82 Z928 82),Z5415,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6738 u34 34),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2893,(R Z7354 u34 34),Z2893,Z2893⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z5505,Z989,Z989⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6827,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨(R u57 Z2926 57),(R (R Z7380 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z475,(R (R Z4792 u8 8) u72 72),Z475,Z475⟩,⟨Z1203,Z5997,Z1203,Z1203⟩,⟨(R (R Z2379 u102 102) u109 109),Z6978,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3172,(R (R Z7671 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z672,(R (R Z4893 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1399 27),Z6218,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2595,Z7080,Z2595,Z2595⟩,⟨Z3297,Z7773,Z3297,Z3297⟩⟩,⟨⟨Z775,Z5177,Z775,Z775⟩,⟨(R u27 Z1566 27),(R (R Z6576 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2801 u117 117),(R Z7238 u34 34),(R Z2801 u117 117),(R Z2801 u117 117)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1032,Z5581,Z1032,Z1032⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6856 u44 44) u108 108),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2945 121),Z7438,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z506,(R (R Z4809 u8 8) u72 72),Z506,Z506⟩,⟨Z1234,Z6038,Z1234,Z1234⟩,⟨Z2437,(R Z7000 u34 34),Z2437,Z2437⟩,⟨Z3201,Z7699,Z3201,Z3201⟩⟩,⟨⟨Z688,Z5066,Z688,Z688⟩,⟨Z1470,Z6308,Z1470,Z1470⟩,⟨Z2652,(R Z7134 u34 34),Z2652,Z2652⟩,⟨Z3314,(R (R Z7799 u44 44) u108 108),Z3314,Z3314⟩⟩,⟨⟨Z813,Z5221,Z813,Z813⟩,⟨Z1621,(R (R Z6638 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2860,Z7266,Z2860,Z2860⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4752 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1105 21),Z5746,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2170,(R Z6891 u34 34),Z2170,Z2170⟩,⟨(R u121 Z2977 121),(R (R Z7471 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,(R (R Z4834 u8 8) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6080,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2477,(R (R Z7018 u44 44) u108 108),Z2477,Z2477⟩,⟨Z3239,(R Z7735 u34 34),Z3239,Z3239⟩⟩,⟨⟨Z709,Z5095,Z709,Z709⟩,⟨Z1509,Z6462,Z1509,Z1509⟩,⟨Z2674,Z7151,Z2674,Z2674⟩,⟨Z3388,(R (R Z7824 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u82 Z911 82),Z5361,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1649,Z6694,Z1649,Z1649⟩,⟨Z2876,Z7303,Z2876,Z2876⟩,Z3742⟩⟩,⟨⟨⟨Z300,(R (R Z4771 u8 8) u72 72),Z300,Z300⟩,⟨Z1148,Z5857,Z1148,Z1148⟩,⟨Z2341,Z6924,Z2341,Z2341⟩,⟨(R Z3076 u44 44),Z7652,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4858 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z6142 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2570,(R (R Z7046 u44 44) u108 108),Z2570,Z2570⟩,⟨Z3272,(R (R (R Z7752 u34 34) u44 44) u108 108),Z3272,Z3272⟩⟩,⟨⟨Z729,Z5135,Z729,Z729⟩,⟨Z1541,Z6520,Z1541,Z1541⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7178 u34 34),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3472⟩,⟨⟨(R u82 Z932 82),Z5428,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1765,Z6755,Z1765,Z1765⟩,⟨Z2897,(R Z7358 u34 34),Z2897,Z2897⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27903 ok27903)
