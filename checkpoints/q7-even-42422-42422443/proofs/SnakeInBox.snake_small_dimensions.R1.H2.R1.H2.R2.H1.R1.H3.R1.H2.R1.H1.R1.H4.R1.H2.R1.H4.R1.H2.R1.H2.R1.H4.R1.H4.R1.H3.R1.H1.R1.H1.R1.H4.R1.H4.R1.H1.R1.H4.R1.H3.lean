import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s20205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333855924252) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 14899634270) (lf 55528894308389) (lf 55528894308389)) (lf 565315) (lf 843855)) (node (node (lf 92919001391241) (lf 1135032463510175844) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686285) (lf 78074720927756) (lf 11879686285) (lf 11879686285)) (lf 1925339) (lf 14020088513050675216444)) (node (node (lf 2080563219) (lf 7822194192156302082076) (lf 2080563219) (lf 2080563219)) (node (lf 1515699) (lf 999913476015767566) (lf 1515699) (lf 1515699)) (lf 14430052505) (lf 3391797)) (node (node (lf 52229017165839) (lf 806229004821676040) (lf 52229017165839) (lf 52229017165839)) (node (lf 95509714830349899919622172) (lf 990888686051360804) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 53332690051105) (lf 3244397))) (node (node (node (lf 1335443) (lf 878300894658461736) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 135803646296134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412634141899923931268) (lf 2056371)) (node (node (lf 9887652997285959254020) (lf 756691608480841758) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 97318524477583) (lf 6936696424625011425292) (lf 97318524477583) (lf 97318524477583)) (lf 14966989007) (lf 17114833089)) (node (node (lf 10805780617) (lf 9371783744745506291740) (lf 10805780617) (lf 10805780617)) (node (lf 4362543157) (lf 13959954464) (lf 4362543157) (lf 4362543157)) (lf 6376087579) (lf 3375425)) (node (node (lf 122606218076303) (lf 1112510063635562508) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905971869) (lf 999913479773864006) (lf 139100905971869) (lf 139100905971869)) (lf 123709890896033) (lf 3539321))) (node (node (node (lf 13221798021) (lf 1026927929101942830) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 8190993954647226564616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 180324806475844) (lf 16980549845)) (node (node (lf 927837191354318991) (lf 102264246042682) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 864788446912544936) (lf 8191345237617185357836) (lf 864788446912544936) (lf 864788446912544936)) (lf 5704933395) (lf 3326217)) (node (node (lf 1286173) (lf 7822176178857304195102) (lf 1286173) (lf 1286173)) (node (lf 864792845361676440) (lf 108864268189756) (lf 864792845361676440) (lf 864792845361676440)) (lf 53332555767837) (lf 3457353)) (node (node (lf 53330676293657) (lf 114358739722254) (lf 53330676293657) (lf 53330676293657)) (lf 12953575611) (lf 13134604253569890156580) (lf 107212988088350))) (node (node (node (lf 13355835527) (lf 107214866939962) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 6051252706886319079432) (lf 12416524425) (lf 12416524425)) (lf 13490495625) (lf 2056315)) (node (node (lf 97317584773257) (lf 6641539521041959993372) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716799950966136882) (lf 7231862345302922264590) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 134705007206597) (lf 3490073)) (node (node (lf 121508719730843) (lf 8265105209906579554348) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 990888685380272154) (lf 33539064504365) (lf 33539064504365)) (lf 1826911) (lf 3391835)) (node (node (lf 123708011454617) (lf 1466544) (lf 123708011454617) (lf 123708011454617)) (lf 1441187618913452064) (lf 15503794345) (lf 138551552508028)))) (node (node (node (node (lf 286727) (lf 1135014318951071772) (lf 286727) (lf 286727)) (node (lf 88255274414894044026257412) (lf 846764698862321696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1614019) (lf 1007699)) (node (node (lf 7379382255801213173892) (lf 711654512695427100) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915728511141) (lf 11812306956) (lf 103915728511141) (lf 103915728511141)) (lf 14027432077) (lf 16980549853)) (node (node (lf 10671546515) (lf 9371720694350722990108) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 11812421658) (lf 2023609) (lf 2023609)) (lf 15101141145) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 891811141637423112) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557187741) (lf 891820490170613828) (lf 106115557187741) (lf 106115557187741)) (lf 15101321437) (lf 3482023))) (node (node (node (lf 1089541) (lf 1135014319756378152) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 120960238452787) (lf 3154452519) (lf 3154452519)) (lf 98530627489893313900199942) (lf 9224480056518695862450)) (node (node (lf 918828891648401540) (lf 837761899331797032) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855780697969049742) (lf 8117306059743079727116) (lf 855780697969049742) (lf 855780697969049742)) (lf 14966972559) (lf 17047716032)) (node (node (lf 1269787) (lf 8265105201110486532124) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 103365099356196) (lf 4362543145) (lf 4362543145)) (lf 16846135515) (lf 3547567)) (node (node (lf 8191075032088930599054) (lf 720654013691068430) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298023808194401697948) (lf 1843361) (lf 3375485))) (node (node (node (lf 1543577607) (lf 878307492533633076) (lf 1543577607) (lf 1543577607)) (node (lf 11342766245) (lf 11812274184) (lf 11342766245) (lf 11342766245)) (lf 110514274869385) (lf 16443416757)) (node (node (lf 114908697059469) (lf 1135017066924834888) (lf 114908697059469) (lf 114908697059469)) (node (lf 864788446778294416) (lf 11812323342) (lf 864788446778294416) (lf 864788446778294416)) (lf 8043744303020015894674) (lf 3260685)) (node (node (lf 33537051025421) (lf 9371720695450234617886) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104750433446281242) (lf 108864805060676) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 12839492374438441861148) (lf 3293515)) (node (node (lf 10625756967207516225564) (lf 1112511163281424398) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12819325103) (lf 16443547845) (lf 107214061830190))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 102266259734690) (lf 8117288043145546956808) (lf 102266259734690) (lf 102266259734690)) (lf 1646729) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 7895918118056491204636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 846777897163571364) (lf 8191093037137563779086) (lf 846777897163571364) (lf 846777897163571364)) (lf 12618104419007622332438) (lf 3326235)) (node (node (lf 121508719730829) (lf 9371954890327439704108) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 8191345245313766752282) (lf 68723570860061) (lf 68723570860061)) (lf 69825364418591) (lf 3162463)) (node (node (lf 8265006124671624741008) (lf 12617441340) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12953575601) (lf 126459139653800) (lf 878300893584719896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304192522305566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 114361223118884) (lf 125906229436579) (lf 125906229436579)) (lf 1613893) (lf 2056437)) (node (node (lf 7379454317793767399556) (lf 864776900026302492) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 13959790604) (lf 846773498580074636) (lf 846773498580074636)) (lf 1695823) (lf 1139548161054572732)) (node (node (lf 7895918115861830975622) (lf 8264925057125391384604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 13959905306) (lf 1564839) (lf 1564839)) (lf 117661972889752) (lf 3522871)) (node (node (lf 88521357582479) (lf 16577036300) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399599773) (lf 114362498285638) (lf 103916399599773) (lf 103916399599773)) (lf 15101321377) (lf 3539315))) (node (node (node (lf 2483134469) (lf 878307491996762156) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 792710509358055432) (lf 15503532199) (lf 15503532199)) (lf 127008023060679) (lf 8121131093)) (node (node (lf 9961593097067773902854) (lf 954857688666898476) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751783081) (lf 114361021595660) (lf 106114751783081) (lf 106114751783081)) (lf 8265082710607389065360) (lf 3227907)) (node (node (lf 85232590957988797898440714) (lf 9371954881531346681884) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639529) (lf 122056797306916) (lf 8120639529) (lf 8120639529)) (lf 14967070875) (lf 3342661)) (node (node (lf 8191210140077751713934) (lf 882783596854009870) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592315) (lf 15504023779) (lf 3539325))) (node (node (node (lf 2617368583) (lf 107214464286772) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 13959757832) (lf 97318121808009) (lf 97318121808009)) (lf 1646791) (lf 974951)) (node (node (lf 114909770817679) (lf 1026938372449140822) (lf 114909770817679) (lf 114909770817679)) (node (lf 417827) (lf 13959806990) (lf 417827) (lf 417827)) (lf 12544308438262509879364) (lf 3211535)) (node (node (lf 51129505521677) (lf 954849990474891294) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325083) (lf 13960265798) (lf 12819325083) (lf 12819325083)) (lf 139103322218653) (lf 3424597)) (node (node (lf 106113677910169) (lf 12013797408) (lf 106113677910169) (lf 106113677910169)) (lf 17114325167) (lf 1099004218327990436) (lf 107215269789760))) (node (node (node (lf 9740205143286557491204) (lf 1135014321366990912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128655344124066) (lf 8117306057544056471560) (lf 128655344124066) (lf 128655344124066)) (lf 1679555) (lf 16980598971)) (node (node (lf 7674638256168252833928) (lf 9297870667660967264284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1098981675319574692) (lf 999895883829723150) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 14967038151) (lf 3227941)) (node (node (lf 990895282853224588) (lf 9298185950421209350228) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221912093) (lf 8117414157129253093408) (lf 35738221912093) (lf 35738221912093)) (lf 140202833862815) (lf 3440993)) (node (node (lf 11208532131) (lf 1703987) (lf 11208532131) (lf 11208532131)) (lf 106115557105825) (lf 1925347) (lf 1135014318682636312)))) (node (node (node (node (lf 1597573) (lf 1026927928028200990) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 16577593520) (lf 125906229502117) (lf 125906229502117)) (lf 97926681115941660810297348) (lf 2056439)) (node (node (lf 1155085) (lf 1026906486611935260) (lf 1155085) (lf 1155085)) (node (lf 1360121175480778766) (lf 792718206208000012) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 778319) (lf 17114816703)) (node (node (lf 1261038684137005078) (lf 9371729701549977747484) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 2023591) (lf 11812470816) (lf 2023591) (lf 2023591)) (lf 6376104027) (lf 3522875)) (node (node (lf 122608365609119) (lf 882803942651101196) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138589) (lf 936857587298123844) (lf 106115557138589) (lf 106115557138589)) (lf 15101305041) (lf 3424633))) (node (node (node (lf 11074084997) (lf 1135014320024813612) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 6051171642093026263048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486466154191170060422) (lf 8389566517)) (node (node (lf 96217938927759) (lf 1026919680751468596) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390276241) (lf 8117414146134136815628) (lf 97318390276241) (lf 97318390276241)) (lf 1008921229187940496) (lf 3383707)) (node (node (lf 981871590655615122) (lf 1134992876326813724) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 1704112) (lf 12416622745) (lf 12416622745)) (lf 53332555817045) (lf 3342663)) (node (node (lf 53328528793625) (lf 891811142040076302) (lf 53328528793625) (lf 53328528793625)) (lf 4228341791) (lf 1876069) (lf 3506559))) (node (node (node (lf 11208302727) (lf 954870335869190202) (lf 11208302727) (lf 11208302727)) (node (lf 11342749833) (lf 792718205939564552) (lf 11342749833) (lf 11342749833)) (lf 14027399365) (lf 2023639)) (node (node (lf 114908697043081) (lf 138548129792120) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466531) (lf 7231844330904412749838) (lf 1466531) (lf 1466531)) (lf 14295916741) (lf 3326223)) (node (node (lf 103914654638235) (lf 9298023798844391161900) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026805) (lf 122060555403356) (lf 35738222026805) (lf 35738222026805)) (lf 9298167940976811344028) (lf 3408215)) (node (node (lf 106113677893777) (lf 12013830180) (lf 106113677893777) (lf 106113677893777)) (lf 1441187619047702584) (lf 15503777959) (lf 123158389719136))) (node (node (node (lf 84122371432583) (lf 1135024766928781398) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 936857583271591944) (lf 3020201997) (lf 3020201997)) (lf 1794255) (lf 2072701)) (node (node (lf 14161240211) (lf 9371702679952213475356) (lf 14161240211) (lf 14161240211)) (node (lf 516135) (lf 936857583674245134) (lf 516135) (lf 516135)) (lf 9076798001593970114710) (lf 3457321)) (node (node (lf 52229017165851) (lf 806221308240166920) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 999913477223727136) (lf 68723570810925) (lf 68723570810925)) (lf 9371954918371161194654) (lf 3457381)) (node (node (lf 1351717) (lf 14764703795) (lf 1351717) (lf 1351717)) (lf 12953526449) (lf 1024045) (lf 878300893853155356))))) (node (node (node (node (node (lf 155653) (lf 1008913529384468508) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 16577708126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 581699) (lf 843823)) (node (node (lf 110511187435657) (lf 126456924405862) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 84671790792716) (lf 12684992677) (lf 12684992677)) (lf 1053962173398220994) (lf 16980599005)) (node (node (lf 5838725143) (lf 8264916049926136627228) (lf 5838725143) (lf 5838725143)) (node (lf 1564857) (lf 8191345238716696985614) (lf 1564857) (lf 1564857)) (lf 15101239497) (lf 3473717)) (node (node (lf 52228882915351) (lf 806232303356608520) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714816837451367415836) (lf 999895885306118180) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 193520556818524) (lf 3309933))) (node (node (node (lf 1597587) (lf 878304193193394216) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 990900781685899334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670170696942895236) (lf 1859795)) (node (node (lf 95118293082253) (lf 864777999537930270) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155279) (lf 936836692818788364) (lf 105015240155279) (lf 105015240155279)) (lf 14027448463) (lf 17114603713)) (node (node (lf 12416458905) (lf 8412670146501176623132) (lf 12416458905) (lf 12416458905)) (node (lf 3825639465) (lf 120957017227296) (lf 3825639465) (lf 3825639465)) (lf 104576584825608357357961242) (lf 3408193)) (node (node (lf 122606218043535) (lf 999897532962947084) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905906333) (lf 999920077514719324) (lf 139100905906333) (lf 139100905906333)) (lf 15101304993) (lf 3187075))) (node (node (node (lf 882795696314450053) (lf 107214061633582) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1333096278779019300) (lf 84671522357256) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 180324806475784) (lf 16980549813)) (node (node (lf 927837191354310790) (lf 1135009370343440442) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 797232803100295312) (lf 84671925010446) (lf 797232803100295312) (lf 797232803100295312)) (lf 102157552558725185994768402) (lf 3178765)) (node (node (lf 18143888236557) (lf 7084324430306089467934) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 13960183868) (lf 1531963) (lf 1531963)) (lf 68725987057693) (lf 3539273)) (node (node (lf 10625612834976808796184) (lf 999877188910473230) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953575599) (lf 15369789637) (lf 107213659177000))) (node (node (node (lf 13355901063) (lf 1135014320964337722) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 6936696422425988169736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1712329) (lf 8523849851)) (node (node (lf 114909770817673) (lf 7084261378811794538524) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916265447589) (lf 7305649321597894688782) (lf 103916265447589) (lf 103916265447589)) (lf 1098999269653364932) (lf 3162395)) (node (node (lf 103914654638221) (lf 9371909854331165917228) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 8117414153830718210074) (lf 68723570860085) (lf 68723570860085)) (lf 69825498701911) (lf 3178845)) (node (node (lf 123708011454609) (lf 1441911) (lf 123708011454609) (lf 123708011454609)) (lf 106115691421873) (lf 15369576617) (lf 139651064135806)))) (node (node (node (node (lf 548871) (lf 1144021518205829148) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 891811143248035872) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1630403) (lf 811091)) (node (node (lf 7379454313395251101828) (lf 774704907478728732) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 103363488743436) (lf 97318390243469) (lf 97318390243469)) (lf 14832738501) (lf 16980549821)) (node (node (lf 14429642899) (lf 6862972507520915324956) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 103364428267546) (lf 1564851) (lf 1564851)) (lf 123159665344712) (lf 3408183)) (node (node (lf 88521357615247) (lf 999897532694511624) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472891) (lf 114362364067908) (lf 139101174472891) (lf 139101174472891)) (lf 123710025212113) (lf 3359091))) (node (node (node (lf 872488965) (lf 1144021519011135528) (lf 872488965) (lf 872488965)) (node (lf 6912548903) (lf 120960238674012) (lf 6912548903) (lf 6912548903)) (lf 98531217785703672605851654) (lf 2007157)) (node (node (lf 918828892453732493) (lf 1134999474738790440) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318524526761) (lf 846773496364630028) (lf 97318524526761) (lf 97318524526761)) (lf 114912724066449) (lf 17047486656)) (node (node (lf 32437673631771) (lf 9371909845535072895004) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 107763145932836) (lf 4362543129) (lf 4362543129)) (lf 14832853147) (lf 3178821)) (node (node (lf 8191210140627843104918) (lf 806234502782550030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401632412) (lf 15101206689) (lf 3391869))) (node (node (node (lf 2617319431) (lf 954870335466537012) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 103363220307976) (lf 97318121824393) (lf 97318121824393)) (lf 14027399367) (lf 2023543)) (node (node (lf 97316511015049) (lf 1008922874427998292) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466419) (lf 103363622961166) (lf 1466419) (lf 1466419)) (lf 1744981) (lf 3293453)) (node (node (lf 51129237069837) (lf 7084360459103108497438) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751532957909018) (lf 13960249412) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 12839492372788973043740) (lf 3342667)) (node (node (lf 10625756967207516209176) (lf 10335182874) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12819325087) (lf 16443547813) (lf 107214464483380))) (node (node (node (lf 22541666164743) (lf 1008913531800387648) (lf 22541666164743) (lf 22541666164743)) (node (lf 128654538801314) (lf 6936714436824497684488) (lf 128654538801314) (lf 128654538801314)) (lf 745539) (lf 13946306041455445753914)) (node (node (lf 7674566190327676371080) (lf 8264852999531353325596) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9002857885867424759972) (lf 882802293517877262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12618104422856248573974) (lf 3359007)) (node (node (lf 846764701413228684) (lf 9298023803242437673012) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 936838893184253984) (lf 35738221977645) (lf 35738221977645)) (lf 105785658228184424664186958) (lf 3211615)) (node (node (lf 8265006124671490523280) (lf 16577429564) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12953575585) (lf 126459139653800) (lf 878307490654584856)))) (node (node (node (node (lf 1106053) (lf 864777994370547742) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 114360216117284) (lf 99517413531813) (lf 99517413531813)) (lf 55531042054213) (lf 2007267)) (node (node (lf 106507) (lf 900805697045331996) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 120955675049996) (lf 1433647) (lf 1433647)) (lf 6375989319) (lf 2089087)) (node (node (lf 1253401) (lf 8412499009715336232988) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 120956614574106) (lf 1564823) (lf 1564823)) (lf 123159665246360) (lf 3359035)) (node (node (lf 122606352326807) (lf 806229005090111500) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021037) (lf 120960239140956) (lf 139100906021037) (lf 139100906021037)) (lf 15101321425) (lf 3252619))) (node (node (node (lf 4630618117) (lf 1008913530458210348) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 7305541231908302716936) (lf 15503515811) (lf 15503515811)) (lf 8486466157489772093634) (lf 8121131061)) (node (node (lf 9961593105863866925062) (lf 1026915282704957484) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524493969) (lf 990888684440748044) (lf 97318524493969) (lf 97318524493969)) (lf 941365585509941392) (lf 3252619)) (node (node (lf 102815008792731) (lf 1026906485001322524) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 12617908284) (lf 8120639513) (lf 8120639513)) (lf 14698569883) (lf 3162439)) (node (node (lf 1318945) (lf 882803942785318926) (lf 1318945) (lf 1318945)) (lf 4362592303) (lf 15772475619) (lf 3359103))) (node (node (node (lf 4764852231) (lf 1135014320561684532) (lf 4764852231) (lf 4764852231)) (node (lf 11879653541) (lf 120955406614536) (lf 11879653541) (lf 11879653541)) (lf 13490512009) (lf 974935)) (node (node (lf 114910844559503) (lf 1135030261064368224) (lf 114910844559503) (lf 114910844559503)) (node (lf 417811) (lf 120955809267726) (lf 417811) (lf 417811)) (lf 1531287651155091538) (lf 3244303)) (node (node (lf 51131384602653) (lf 7822257249148155150376) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845856923) (lf 120959567364166) (lf 16845856923) (lf 16845856923)) (lf 139103053717661) (lf 3490133)) (node (node (lf 123705863954577) (lf 10738393120) (lf 123705863954577) (lf 123705863954577)) (lf 17114325151) (lf 1892455) (lf 109964250185800))) (node (node (node (lf 9740205152082650513412) (lf 116561319755860) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 8191093033839028895752) (lf 1417261) (lf 1417261)) (lf 1794253) (lf 17114816699)) (node (node (lf 1204243) (lf 9371657643955939688476) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 7305793436785970806798) (lf 516153) (lf 516153)) (lf 14967038103) (lf 3309861)) (node (node (lf 1302559) (lf 9298185957018279116896) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 936856485370560544) (lf 68723839311917) (lf 68723839311917)) (lf 140202699579551) (lf 3490145)) (node (node (lf 1351843) (lf 1704115) (lf 1351843) (lf 1351843)) (lf 12953559217) (lf 2056427) (lf 878294296783290396)))) (node (node (node (node (lf 1204359) (lf 107212987891742) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 135803646279748) (lf 125906229436549) (lf 125906229436549)) (lf 11953940565910645915652) (lf 2023651)) (node (node (lf 1206980094170578948) (lf 85771571626012) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11879702695) (lf 6936669403027247153164) (lf 11879702695) (lf 11879702695)) (lf 6375989263) (lf 17114587327)) (node (node (lf 1261038683667218440) (lf 8412553052910864777244) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023575) (lf 103364830920736) (lf 2023575) (lf 2023575)) (lf 6241869907) (lf 3277117)) (node (node (lf 87421577519247) (lf 891811141905858572) (lf 87421577519247) (lf 87421577519247)) (node (lf 139101174472885) (lf 990906280384888900) (lf 139101174472885) (lf 139101174472885)) (lf 1843421) (lf 3449251))) (node (node (node (lf 13221568645) (lf 878300895061114926) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 6936615357632695353352) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 7852564565)) (node (node (lf 783713206245908614) (lf 954865385248292922) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766673) (lf 8117450174931155845132) (lf 106114751766673) (lf 106114751766673)) (lf 1728595) (lf 3178761)) (node (node (lf 981886983952629915) (lf 1144000075715772444) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526441) (lf 14765391964) (lf 12953526441) (lf 12953526441)) (lf 68725987057755) (lf 3375433)) (node (node (lf 53330676293663) (lf 891790799531458574) (lf 53330676293663) (lf 53330676293663)) (lf 8523341883) (lf 6778806309) (lf 107212585435160))) (node (node (node (lf 13355786375) (lf 963877535123947578) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 7231817306008113594376) (lf 101716705222793) (lf 101716705222793)) (lf 114912455598217) (lf 206716307161204)) (node (node (lf 97317584773261) (lf 7084261376612771282968) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466515) (lf 7305631307199385174030) (lf 1466515) (lf 1466515)) (lf 14832804037) (lf 3358995)) (node (node (lf 121506840682651) (lf 8265042159511796252716) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026797) (lf 6936696432321592819738) (lf 35738222026797) (lf 35738222026797)) (lf 9298167940976811278492) (lf 3490135)) (node (node (lf 123705863938193) (lf 11006828580) (lf 123705863938193) (lf 123705863938193)) (lf 11806208975238779568160) (lf 1108012517094375590) (lf 125357412974692))) (node (node (node (lf 110511187370119) (lf 123158389522528) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009357) (lf 990906276358357000) (lf 4094009357) (lf 4094009357)) (lf 1925327) (lf 8389615709)) (node (node (lf 945853788618670227) (lf 6420241642551826022428) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 516119) (lf 8117459183229922230286) (lf 516119) (lf 516119)) (lf 14430150809) (lf 3522857)) (node (node (lf 18144022421519) (lf 806222407751811080) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 8191345248612301635616) (lf 68723570810909) (lf 68723570810909)) (lf 9371954918371161129118) (lf 3359079)) (node (node (lf 55528088969251) (lf 14765416540) (lf 55528088969251) (lf 55528088969251)) (lf 12953526433) (lf 8389435437) (lf 878304192388087836))))) (node (node (node (node (node (lf 286725) (lf 1026927927893983260) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608610) (lf 999897533902471194) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 680003) (lf 1040431)) (node (node (lf 110512261243017) (lf 138551552344184) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611185293) (lf 87970325725196) (lf 11611185293) (lf 11611185293)) (lf 14027432133) (lf 16980598973)) (node (node (lf 10671562903) (lf 8412490002516081475612) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 87971265249306) (lf 1515687) (lf 1515687)) (lf 15101239449) (lf 3506485)) (node (node (lf 52228882915343) (lf 806234502379896840) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557187765) (lf 936856485638996004) (lf 106115557187765) (lf 106115557187765)) (lf 1585320401457348640) (lf 3285391))) (node (node (node (lf 1597603) (lf 878307491728326696) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1112510067527876678) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8412670172895966150788) (lf 1859763)) (node (node (lf 774704907479523460) (lf 86871083253790) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419407) (lf 8117288045344570212364) (lf 11745419407) (lf 11745419407)) (lf 14966972615) (lf 16980385985)) (node (node (lf 12416393353) (lf 954848890963263516) (lf 12416393353) (lf 12416393353)) (node (lf 3825639449) (lf 122056528871456) (lf 3825639449) (lf 3825639449)) (lf 14967087323) (lf 3440961)) (node (node (lf 122608365592719) (lf 12013649934) (lf 122608365592719) (lf 122608365592719)) (lf 7084401006900703232156) (lf 1843409) (lf 3219847))) (node (node (node (lf 1105927) (lf 1135014320159031342) (lf 1105927) (lf 1105927)) (node (lf 1333096278779019272) (lf 87970057289736) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 13490512069) (lf 16443547861)) (node (node (lf 88520417992845) (lf 1026926277821235264) (lf 88520417992845) (lf 88520417992845)) (node (lf 864788446912544912) (lf 87970459942926) (lf 864788446912544912) (lf 864788446912544912)) (lf 14430150867) (lf 3195149)) (node (node (lf 33537319477275) (lf 7895981169550786134046) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091634) (lf 120958896275516) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 68725718556701) (lf 3162443)) (node (node (lf 10625756950164884652056) (lf 999897533097164814) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953575583) (lf 15369789605) (lf 94567664214060))) (node (node (node (lf 13356032135) (lf 1144021520219095098) (lf 13356032135) (lf 13356032135)) (node (lf 12550791341) (lf 7231844327605877866504) (lf 12550791341) (lf 12550791341)) (lf 14027399305) (lf 8389615707)) (node (node (lf 114910844559497) (lf 7379409283991684235292) (lf 114910844559497) (lf 114910844559497)) (node (lf 134702591025317) (lf 936838891976294414) (lf 134702591025317) (lf 134702591025317)) (lf 1761367) (lf 3195163)) (node (node (lf 121506840682637) (lf 1008900882584829996) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064438813) (lf 990906277566316570) (lf 33539064438813) (lf 33539064438813)) (lf 53332690001951) (lf 3277149)) (node (node (lf 8265006124671624773784) (lf 2023600) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 12953575613) (lf 15436906696) (lf 878287699444989976)))) (node (node (node (node (lf 286739) (lf 878296495940796446) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 135803645984800) (lf 99517145063587) (lf 99517145063587)) (lf 1728707) (lf 111830139851395718072385586)) (node (node (lf 7379454317793297612932) (lf 783712106733486108) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915728511117) (lf 107761535320076) (lf 103915728511117) (lf 103915728511117)) (lf 13758931085) (lf 16980353213)) (node (node (lf 10671546503) (lf 7822203199355556839452) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 107762474844186) (lf 1466535) (lf 1466535)) (lf 1008923978503880856) (lf 3424567)) (node (node (lf 105014166282395) (lf 806222408020246540) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665309) (lf 990899681972944964) (lf 103916399665309) (lf 103916399665309)) (lf 15101321425) (lf 3391859))) (node (node (node (lf 2483101701) (lf 878300894926897196) (lf 2483101701) (lf 2483101701)) (node (lf 6912598055) (lf 135804451684444) (lf 6912598055) (lf 6912598055)) (lf 98531217821732469624815622) (lf 8389599349)) (node (node (lf 918828892453707908) (lf 837764098355052588) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751783085) (lf 882802293383659532) (lf 106114751783085) (lf 106114751783085)) (lf 123709085556881) (lf 16913268928)) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 13959987236) (lf 8120705081) (lf 8120705081)) (lf 14967070931) (lf 3195205)) (node (node (lf 8191210140627843104910) (lf 1112479277443743758) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808193998979228) (lf 6913040483) (lf 3416479))) (node (node (node (lf 4764803079) (lf 1008913530995081268) (lf 4764803079) (lf 4764803079)) (node (lf 11879653543) (lf 107761266884616) (lf 11879653543) (lf 11879653543)) (lf 14027399367) (lf 991351)) (node (node (lf 114908697059465) (lf 1026937272937513044) (lf 114908697059465) (lf 114908697059465)) (node (lf 434227) (lf 107761669537806) (lf 434227) (lf 434227)) (lf 51132995625029) (lf 3326221)) (node (node (lf 51131384569883) (lf 7379562407478526738462) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819341499) (lf 120959433146436) (lf 12819341499) (lf 12819341499)) (lf 12839492374438441811996) (lf 3342675)) (node (node (lf 88521357631633) (lf 10335739930) (lf 88521357631633) (lf 88521357631633)) (lf 17114325179) (lf 15369543845) (lf 107214867136570))) (node (node (node (lf 40134926082057) (lf 1026927930309902400) (lf 40134926082057) (lf 40134926082057)) (node (lf 128655344124076) (lf 7305649318299359805448) (lf 128655344124076) (lf 128655344124076)) (lf 1486237360290545674) (lf 17114833147)) (node (node (lf 7674638256168252850316) (lf 8412426952121298173980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098981675520925874) (lf 114361021612046) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14967038163) (lf 3440927)) (node (node (lf 990895282853224602) (lf 954865383637680186) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221977629) (lf 882802294725836832) (lf 35738221977629) (lf 35738221977629)) (lf 105784551419033653416149022) (lf 3318163)) (node (node (lf 2617548835) (lf 13154803780) (lf 2617548835) (lf 2617548835)) (lf 106115557171377) (lf 15436677288) (lf 1026927927625547800)))) (node (node (node (node (lf 1204357) (lf 878307491057238046) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 135803646017572) (lf 125905692598437) (lf 125905692598437)) (lf 11953868501719538221060) (lf 2007251)) (node (node (lf 122891) (lf 954848892573876252) (lf 122891) (lf 122891)) (node (lf 3154436111) (lf 122055186694156) (lf 3154436111) (lf 3154436111)) (lf 647239) (lf 14093884496544902398014)) (node (node (lf 18143619768329) (lf 783712105122873372) (lf 18143619768329) (lf 18143619768329)) (node (lf 2023615) (lf 122056126218266) (lf 2023615) (lf 2023615)) (lf 123159531028632) (lf 3391803)) (node (node (lf 105014166282383) (lf 806232303625043980) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021021) (lf 122059750768734) (lf 139100906021021) (lf 139100906021021)) (lf 123710025113761) (lf 3375481))) (node (node (node (lf 4630814725) (lf 1026927928967725100) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 8117197971152999383048) (lf 11745419399) (lf 11745419399)) (lf 7896134315035445444742) (lf 8389566565)) (node (node (lf 9961593105864873598986) (lf 94567664648236) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783057) (lf 999895883695505420) (lf 106114751783057) (lf 106114751783057)) (lf 1008921229322190992) (lf 3514795)) (node (node (lf 102815008776339) (lf 9298185919634883772444) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526453) (lf 13154779204) (lf 12953526453) (lf 12953526453)) (lf 16846119067) (lf 3211591)) (node (node (lf 35736342749213) (lf 882783600276701198) (lf 35736342749213) (lf 35736342749213)) (lf 4362592287) (lf 15504007331) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1144021519816441908) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 122054918258696) (lf 101716168319113) (lf 101716168319113)) (lf 13490512009) (lf 2089207)) (node (node (lf 88520417976457) (lf 125353990226020) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482931) (lf 122055320911886) (lf 1482931) (lf 1482931)) (lf 1531287650685304900) (lf 3260687)) (node (node (lf 51131384569869) (lf 7084360466799689891884) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 14765654108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9298167940976811344076) (lf 3539285)) (node (node (lf 88521223381137) (lf 16577200160) (lf 88521223381137) (lf 88521223381137)) (lf 1581121) (lf 13208400238163494748198) (lf 116561319952468))) (node (node (node (lf 9740205152083657170950) (lf 1135023667417153620) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538124849165) (lf 882802293115224072) (lf 33538124849165) (lf 33538124849165)) (lf 1925325) (lf 16846119099)) (node (node (lf 10109185075051814371347) (lf 6346436651858344083484) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 466983) (lf 936856484162600974) (lf 466983) (lf 466983)) (lf 14430036119) (lf 3375401)) (node (node (lf 18144022454295) (lf 98415821119502) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723839311901) (lf 936857584882204704) (lf 68723839311901) (lf 68723839311901)) (lf 9371954918371161194702) (lf 3514795)) (node (node (lf 1368227) (lf 1704055) (lf 1368227) (lf 1368227)) (lf 12953559201) (lf 1024101) (lf 878296495806578716)))) (node (node (node (node (lf 1335431) (lf 1135014319085289502) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 114362497417267) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172896167502018) (lf 2056419)) (node (node (lf 1206988890263601156) (lf 1134992877669023772) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12819243183) (lf 8117261023746805940236) (lf 12819243183) (lf 12819243183)) (lf 647183) (lf 1148555360443547838)) (node (node (lf 10805780631) (lf 837755300651417628) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361316282518) (lf 107762877497376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8255152219) (lf 3309885)) (node (node (lf 122606218076311) (lf 114361222922252) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557073053) (lf 999913479639646276) (lf 106115557073053) (lf 106115557073053)) (lf 15101304993) (lf 3473785))) (node (node (node (lf 11074117765) (lf 878304193596047406) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 936826796945555464) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 7852433461)) (node (node (lf 927828394321764486) (lf 1008908580776837178) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751733905) (lf 8117459182130410602508) (lf 106114751733905) (lf 106114751733905)) (lf 5839167571) (lf 3211529)) (node (node (lf 981886983818403986) (lf 9372080982320913285148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526425) (lf 14899609694) (lf 12953526425) (lf 12953526425)) (lf 68725718605909) (lf 3408201)) (node (node (lf 53328528777241) (lf 114358739165198) (lf 53328528777241) (lf 53328528777241)) (lf 4228243487) (lf 7852564517) (lf 85771571191836))) (node (node (node (lf 10134610055) (lf 1008913531397734458) (lf 10134610055) (lf 10134610055)) (node (lf 12416589993) (lf 7305604282303086018568) (lf 12416589993) (lf 12416589993)) (lf 1646789) (lf 1693419988264583224)) (node (node (lf 114909770817677) (lf 6198817663272125448220) (lf 114909770817677) (lf 114909770817677)) (node (lf 1482805) (lf 936836692953006094) (lf 1482805) (lf 1482805)) (lf 16443482325) (lf 3391763)) (node (node (lf 103914386186381) (lf 8265096202707324796972) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 8117288053041151606810) (lf 35738222026781) (lf 35738222026781)) (lf 9298154428528259072156) (lf 3539287)) (node (node (lf 123708011454621) (lf 16577232932) (lf 123708011454621) (lf 123708011454621)) (lf 1441187619047702560) (lf 15504023753) (lf 126456924602470))) (node (node (node (lf 84122371432581) (lf 1135030264486920288) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686309) (lf 999913475613114376) (lf 11879686309) (lf 11879686309)) (lf 1794243) (lf 8389566557)) (node (node (lf 2080579607) (lf 6641602571436743295004) (lf 2080579607) (lf 2080579607)) (node (lf 319511) (lf 8191246159524894654478) (lf 319511) (lf 319511)) (lf 15101255881) (lf 3359023)) (node (node (lf 52229017165847) (lf 12013600776) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570745373) (lf 846773497975242788) (lf 68723570745373) (lf 68723570745373)) (lf 9371954918370892693662) (lf 3178861)) (node (node (lf 55528894275619) (lf 14764925020) (lf 55528894275619) (lf 55528894275619)) (lf 12953460897) (lf 200119438573612) (lf 864776894858919964))))) (node (node (node (node (node (lf 155655) (lf 107212853674012) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 846764694902824992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 811075) (lf 1648386739695894574)) (node (node (lf 6198790635083801870468) (lf 139651063988344) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992653) (lf 90169349013516) (lf 12684992653) (lf 12684992653)) (lf 14832771277) (lf 139105067049149)) (node (node (lf 14429659287) (lf 9297933718055750565916) (lf 14429659287) (lf 14429659287)) (node (lf 1515671) (lf 90170288537626) (lf 1515671) (lf 1515671)) (lf 14295834777) (lf 3522869)) (node (node (lf 52228882882575) (lf 1112479277041090568) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557187757) (lf 990906278237405220) (lf 106115557187757) (lf 106115557187757)) (lf 193520556802080) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 107213658980392) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 999907980940656710) (lf 1368103) (lf 1368103)) (lf 1630279) (lf 1728691)) (node (node (lf 918820095555379332) (lf 1134993977180651550) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226767) (lf 8191075021639542636556) (lf 12819226767) (lf 12819226767)) (lf 13893165199) (lf 17047716064)) (node (node (lf 828750302635278472) (lf 9371900838335818137628) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8120639541) (lf 11812503588) (lf 8120639541) (lf 8120639541)) (lf 14832853203) (lf 3522881)) (node (node (lf 7010483411371519295630) (lf 16577052686) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808194401697964) (lf 15101206689) (lf 3342715))) (node (node (node (lf 1006706695) (lf 878304193998700596) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824421) (lf 90169080578056) (lf 97318121824421) (lf 97318121824421)) (lf 13490512069) (lf 16443547829)) (node (node (lf 97316511015053) (lf 1026930675867746376) (lf 97316511015053) (lf 97316511015053)) (node (lf 864788446912512144) (lf 90169483231246) (lf 864788446912512144) (lf 864788446912512144)) (lf 14430134419) (lf 3244301)) (node (node (lf 51129505521691) (lf 8264916051025648255006) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 122058407919676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12839366271999406669852) (lf 3195211)) (node (node (lf 87046201075363972919820312) (lf 999877190588547086) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 17114341567) (lf 125909316706469) (lf 107213927612460))) (node (node (node (lf 7305658333200028598407) (lf 954870336271843392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115117) (lf 936836692550352904) (lf 15772115117) (lf 15772115117)) (lf 14027399305) (lf 8389615675)) (node (node (lf 114910844690577) (lf 7822131141761518780444) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702859460773) (lf 8117306060842591354894) (lf 134702859460773) (lf 134702859460773)) (lf 12618104422856248672278) (lf 3277083)) (node (node (lf 121508719763613) (lf 9298167914032467279916) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860077) (lf 999913476821073946) (lf 68723570860077) (lf 68723570860077)) (lf 69825498701855) (lf 3342685)) (node (node (lf 8265006124671624773776) (lf 12616958003) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691323553) (lf 15436906664) (lf 878296495538143256)))) (node (node (node (node (lf 548883) (lf 878300893987373086) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 114360215560228) (lf 99517413499043) (lf 99517413499043)) (lf 1859779) (lf 2023669)) (node (node (lf 7379454317793767399558) (lf 837755302262030364) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 108861046964236) (lf 103915460010125) (lf 103915460010125)) (lf 14832738445) (lf 139104664395965)) (node (node (lf 14429708439) (lf 7895990175650529263644) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 108861986488346) (lf 1466519) (lf 1466519)) (lf 123159665344664) (lf 3506487)) (node (node (lf 122606352326811) (lf 12013633548) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021045) (lf 999906881227702340) (lf 139100906021045) (lf 139100906021045)) (lf 1843423) (lf 3473779))) (node (node (node (lf 4630585349) (lf 878304193461829676) (lf 4630585349) (lf 4630585349)) (node (lf 11745435815) (lf 76974940848136) (lf 11745435815) (lf 11745435815)) (lf 98531217821735768159698950) (lf 8121131109)) (node (node (lf 1171471) (lf 864785696119324716) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 891809492638416908) (lf 97318524526737) (lf 97318524526737)) (lf 1008921229322191048) (lf 3162371)) (node (node (lf 85232590957989897477251082) (lf 9298167905236374257692) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 120957285662756) (lf 3825541145) (lf 3825541145)) (lf 16846151899) (lf 3227973)) (node (node (lf 8191210140627843072142) (lf 96766553677838) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1564735) (lf 13060754226330580041762) (lf 3441021))) (node (node (node (lf 1543626759) (lf 1035935128759353396) (lf 1543626759) (lf 1543626759)) (node (lf 101716705222821) (lf 108860778528776) (lf 101716705222821) (lf 101716705222821)) (lf 114912455614601) (lf 1040503)) (node (node (lf 97317584773263) (lf 1135023663994601556) (lf 97317584773263) (lf 97317584773263)) (node (lf 483379) (lf 108861181181966) (lf 483379) (lf 483379)) (lf 64327672045637) (lf 3162383)) (node (node (lf 33537319477261) (lf 8412580075608140677150) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107355) (lf 122058944790596) (lf 12685107355) (lf 12685107355)) (lf 123709890928797) (lf 3391829)) (node (node (lf 88521357598865) (lf 10737836064) (lf 88521357598865) (lf 88521357598865)) (lf 12819226783) (lf 134705543946405) (lf 105562780491840))) (node (node (node (lf 9740061028098481635332) (lf 107215269593152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128655344107682) (lf 936838891573641224) (lf 128655344107682) (lf 128655344107682)) (lf 1695949) (lf 16980599019)) (node (node (lf 7674638256168252850312) (lf 711654511084814364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1098979476296319140) (lf 990888684574965774) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14430134471) (lf 3277089)) (node (node (lf 990895282651873420) (lf 8412724220483030745172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 990888685782925344) (lf 68723839311925) (lf 68723839311925)) (lf 105785658228184424664121374) (lf 3342687)) (node (node (lf 6644080675) (lf 13288529990) (lf 6644080675) (lf 6644080675)) (lf 12953559225) (lf 15302459560) (lf 107212585238552)))) (node (node (node (node (lf 1335429) (lf 1008893184392585246) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 135802840809540) (lf 125906229469349) (lf 125906229469349)) (lf 11953940559313576148996) (lf 2007219)) (node (node (lf 221195) (lf 1008892088102420508) (lf 221195) (lf 221195)) (node (lf 4228243471) (lf 5903651734897633214476) (lf 4228243471) (lf 4228243471)) (lf 5302181903) (lf 17114816735)) (node (node (lf 31338296188937) (lf 9297942725255005323292) (lf 31338296188937) (lf 31338296188937)) (node (lf 1368215) (lf 90170691190816) (lf 1368215) (lf 1368215)) (lf 1794139) (lf 3440955)) (node (node (lf 122606352326799) (lf 806234502648332300) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557138605) (lf 999920075367235676) (lf 106115557138605) (lf 106115557138605)) (lf 15101321377) (lf 3408249))) (node (node (node (lf 9463472261) (lf 107213927415852) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 78074452492296) (lf 15503581351) (lf 15503581351)) (lf 8486430125394151096454) (lf 8389566549)) (node (node (lf 81605370723245044522893318) (lf 1135001673762045996) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 106114751766697) (lf 7231970430594467725324) (lf 106114751766697) (lf 106114751766697)) (lf 1008921229322158224) (lf 3547567)) (node (node (lf 837756402579759250) (lf 9371972895929856196636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 13288996934) (lf 12416622761) (lf 12416622761)) (lf 1810525) (lf 3227975)) (node (node (lf 35736342749209) (lf 1112496869630050318) (lf 35736342749209) (lf 35736342749209)) (lf 8523358271) (lf 8634112179769926238370) (lf 3441023))) (node (node (node (lf 10134560903) (lf 878307492936286266) (lf 10134560903) (lf 10134560903)) (node (lf 12416524453) (lf 5903651732698609958920) (lf 12416524453) (lf 12416524453)) (lf 14027399365) (lf 2023655)) (node (node (lf 97316510998665) (lf 1135032460087623780) (lf 97316510998665) (lf 97316510998665)) (node (lf 1532083) (lf 6051252710184853962766) (lf 1532083) (lf 1532083)) (lf 14832804051) (lf 3293455)) (node (node (lf 88521223397517) (lf 9297969755648862617644) (lf 88521223397517) (lf 88521223397517)) (node (lf 1548349) (lf 14899871838) (lf 1548349) (lf 1548349)) (lf 8265136760400524181660) (lf 3359063)) (node (node (lf 106113677893785) (lf 11006271524) (lf 106113677893785) (lf 106113677893785)) (lf 35738222010401) (lf 15504007367) (lf 117660831580246))) (node (node (node (lf 9740205152083657170948) (lf 117660831383638) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094009381) (lf 990888684172312584) (lf 4094009381) (lf 4094009381)) (lf 1695939) (lf 9372081034554964132026)) (node (node (lf 10403111059) (lf 6420223628153316507676) (lf 10403111059) (lf 10403111059)) (node (lf 466967) (lf 8191237152325639897102) (lf 466967) (lf 466967)) (lf 122609976631447) (lf 3424553)) (node (node (lf 18144022454287) (lf 13960110199) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 990906277968969760) (lf 33538661785629) (lf 33538661785629)) (lf 8265145767599913156766) (lf 3342691)) (node (node (lf 1859747) (lf 2023632) (lf 1859747) (lf 1859747)) (lf 106115288670369) (lf 827437) (lf 878297595318222876)))) (node (node (node (node (lf 1597575) (lf 878297596123529256) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 114362497818694) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 7822338331541218279556) (lf 2056403)) (node (node (lf 1206988891270258698) (lf 1144000076923781148) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702671) (lf 792721504742932492) (lf 11879702671) (lf 11879702671)) (lf 14027448519) (lf 17114833121)) (node (node (lf 10268893321) (lf 9297996768450533867548) (lf 10268893321) (lf 10268893321)) (node (lf 1515577) (lf 108862389141536) (lf 1515577) (lf 1515577)) (lf 6241869851) (lf 3350935)) (node (node (lf 105014032031887) (lf 990890333708189708) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971885) (lf 990906280519106630) (lf 139100905971885) (lf 139100905971885)) (lf 15101305041) (lf 3506553))) (node (node (node (lf 13221601413) (lf 878307492130979886) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 8117206978352254140424) (lf 31338833158153) (lf 31338833158153)) (lf 40136939708425) (lf 16980549861)) (node (node (lf 927837190414786694) (lf 1026922979286351930) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7084346957107568115856) (lf 990906276626792460) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6107603027) (lf 3227913)) (node (node (lf 981886983952621714) (lf 7084306415907579953182) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 107764756545596) (lf 12416524441) (lf 12416524441)) (lf 68725987057749) (lf 3424585)) (node (node (lf 53330676293661) (lf 114361222938638) (lf 53330676293661) (lf 53330676293661)) (lf 8523341871) (lf 6778560549) (lf 107212853870620))) (node (node (node (lf 11208351879) (lf 1026927929907249210) (lf 11208351879) (lf 11208351879)) (node (lf 11879653513) (lf 936833394015420424) (lf 11879653513) (lf 11879653513)) (lf 13490495625) (lf 206716307161144)) (node (node (lf 114910844559501) (lf 6420178592157042720796) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337380) (lf 8191075022739054264334) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16443416773) (lf 3375385)) (node (node (lf 121506572230797) (lf 9298113870836938735660) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 882802294323183642) (lf 68723839311931) (lf 68723839311931)) (lf 9298167940976408625308) (lf 3359067)) (node (node (lf 106113677861009) (lf 1441843) (lf 106113677861009) (lf 106113677861009)) (lf 1441187619047669792) (lf 15504023721) (lf 13087408248))) (node (node (node (lf 110511187370117) (lf 125357412778084) (lf 110511187370117) (lf 110511187370117)) (node (lf 12685025453) (lf 8191345235418162102280) (lf 12685025453) (lf 12685025453)) (lf 1925315) (lf 8389369917)) (node (node (lf 5838675991) (lf 7084324429206577840156) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 990906276761010190) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 15101255833) (lf 3375413)) (node (node (lf 34636831121423) (lf 16577003528) (lf 34636831121423) (lf 34636831121423)) (node (lf 95507501207548606221221916) (lf 114361021792292) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1843297) (lf 3195245)) (node (node (lf 29140078370853) (lf 16577691740) (lf 29140078370853) (lf 29140078370853)) (lf 7121298999747529801888) (lf 1040487) (lf 878307490923020316))))))
set_option maxRecDepth 524288 in
private def p20205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a357c7a30d5d1d1e3d187688cd71e9c335460d8f2218323a2c78f0c1916be3bb85ae8a471d7c291470f8ec2148a261c74d098511b63a3846c8e1b1d24236470b8e8a11b217fc70f05fd1b7638682fe8db71c2c17f40f58db603d2358c6dd01e9004635880108d5f1abc0084bc3892e02545e14cbd80761082617c409185d15f6204857c8877102c21d4433881610ca34ec6550d39132620684c8883f102420f40fb85b603ea176c2d505d92eae32b8baa8bb7195c2ed4439881610e221ac40b086916de20785b6883b102420e442588121092211c40908451086204842089f3196427c4baf88122eba65dc0cf053e062c060847b17d932e62658556996f033c65ac061094e2f32659c27d17d932c613e8220995f175c3144cad84a60882655c59d18b1149e2948526810f097c0434c5989163162654c4a51831329e23784790aad3296150831c8f0f1db43c34ca38b8617243144ca184fa0a7c0f9826917da11ec2f983550181024607084690121327e01982790b7e1aca64ec67104dd326e06d848f02ca0a0405540d581aa326a627c0db091e313a5e3cc4700e20cbc5e34c9b891e05945f5c037014d1b0638f86c08243056c5f540918242097c047c08f0026024264cc4090916136c020841e8b3f121c2cf84b4992f19fc2a44c9588c6144a112c2570639087e1128017043d324e31f86909923066c18e45278a4e18a2388c2ff0e521c42372c7a50dc9323e19d83fe98db17c46364c218bde17b42d885da96e310242458461007630825b1c409090a107a5adc59f0ab52a6e5ad8aa11536051c55c4b5b96b6050c0a88b6296b72dc40a58b5a991b1af4362c7a50d89322e2cf84ae991316342574bb1881201042104aa585ae2ec254ec5ab18f50a9e153831c86ab0b5c1e58354952f2a5c0a7814502a62a7254bcaa502aa053454b4aa5954a05245ae4c8785ae0d52642c5f30c51320e1428c8183e609ba63fca9102aa2d5263ec4c50c511e363c6860c80ef0074110407580ee000403a4c7b88c612da63cc48508ae12ba63bc6c90dde072a39fc79b0e7d1dc63cc877098eb103c2f8848298e717cc638c5f10c5131be298813a98db07dc1384c6b88ce12da62bc03d18ad31a6207862898cf07cc1344c6583e60872630c15718c2029a631c33d07fd3186239813898bf005409e4c5d890209c262ac03d03e6315262dc531027d1e1602a80cd09711c6e3c2871a8d9b1c7c3664c5989b6155a62bc28501591bbe3c286ee988709c4621826c98ab0a1410e4c538812123401f85cd084131462988138989f05940534c4d80560272625c47308de312632c86550ae9311e0158072988b0d3c09d46e78f0a1b9a621c1f3052131060f98270987f1a143458628987b048c2894c3b850630e60f9822087d70fac1fd831c986f0b6c16c8026986b2f8c3564c1f8066307a0c8c191032a0c723c1c76d0f0530ce24680ac8afb010421145798afa11e42bc4c3188f612042bb4c2f8076117c2114c1385aa0ce417646cf80e21b3c3d186ba83630c1c18181b08e971d2c23646bf8f261afa3d9cc130f651dfe3d2877e97f72fec1704347859e04ac1a34c2d859e0d1a615c3070606069a614c7b50f65309e29081850259309660e809c98471b44396c7a50e59308626d841e983f026c20a8c1d8d9a1c7c39847138f6a1c4a52bc14b14ad2ffe5ff82e09837118c2574c1989e215da60bc4d70c510b7e326832705bd2f1e12182ff178e1bd2383c229180d1ade35b870685c30b34170474f8f5a1d3a08dcc090235305616a839b066a190c1764c138f6a1e52603c3310c9a301a608c6f90489303e2a0812b1625303639287998f361e62605c6431809302635a879e85e30b541784c07848a197437cc6f90f121e72602c2d5066a0bb2601c14316153006198864d059a18cc0ff82df8cba0b7c5ffc7010f2d06b61e981a6835306a418981ac97fb2c2c0a58b448e4f1adc393478b8b32155236fc6df02311ae635c878b0c192fee39187018f5a1c02384c6b90e120bfa37bc79b0ded1dee3da877a97f3046417f8bc70dbd2fde0a88b0497eb191c17746e18296050c59146b58d6a1b825f9c2d70caa19cc31442eb85aa0baa177c2d505dd2fc63338345859e0d125f7c46901151d5e3da875697db07cc135423983e208e25f5c52b02710ba616a82e897d319043484be787660f7c5f2c2ff178e1c825f1c3f907d20c725f0c49109322be4580840b17bf13c421a47818f021cbe3c9872e89d7194c2754baf807e2eba21bc40b086d2f7601f848d01512f6e14580a88d67027436386b30e5e105a5ecc6c90ecb1e143b24bd7880216fc01a84168de71db43794bd5894612ca103c031040e02725e9c67f0bf90276049809c97a3037c5e740b3812a02ca5e7c2810de12f3614f80be9797007400b8bc984be022a399c7a30e652f1e3da8708978b09440454bbb804a005c5dd4bc380a602ca5e0c25901152efe3618bbd8f461b3a371c7a30dc52eee242842097731e0c3b686ca8de312240544207840e1b1c3c986f08973128c05f44b7896e11bc25c47738eea1dca5dbc3b1059e0d6c1a24bb5897a139a5d9c65704620c725d8c3cd0ce60d525d7c48d084106ee1da81bb07bd2eb632a8bab846e176a5d4c4f9020e14525d3c2b901460a4212ec25d049a0c725d2c32106b20f6232dc64d0cb5) (ReplayFast.packedGroup 6 0x123420f4d6382be358a6f1c081067e049a6f0c7610d85377e24f84a109f1377629284a50ae9376e0a48760884b00fc2124dd98eee142a6ebc04b0e1110a624a84289bab094c10f4dd38486374637c865c9b9f12f42694dcd856a09aa6e5c1431b19372603084a70869371e25084b09b8b11442f74dc3892e364a6e0c1850f4d36fe245841c9127224c44a8413113136f625180bc9b7718c432e4db9891e05a405641f183e211f401c8059004d36de2e780410849355e0238d5700e536d634486ac9b67059c1d546cf808e1b3c0594db182ce36be34685588ec31b8c5de849b0ec130261998c089467011c0298a3299ef00cc67b4dad8c920bba5bec27b04f22df25f3c22917cd36ae0298497016d34be3198d2e9b531c4c3d44da788d2144a6d2c033184a10526d1c04700e536862408473015a005c13746b388021aca088c01500260442218c4310a29330e0238cc30d85367e0b985769b3b01843a84bd997b2151a37ec6fd0de9157e029842a8ab31564239855e9b3712242594d998066356a044c089011608bc0924d97894612c26cac169051a02aa6c9c053085136460158047188f1e940588c4700e20ef407e82290f19363e23a8473069e04f4010826e9b1b00cc04d42678026006c295815f090604f413380ac9b170d3c09e4d898c5e196a6c3c06d180d36160e780b9035d360e24781650aad321e1e08c869b0318dc2a286809aff18dc195836f05c130263188119181219721edc3b507b532f62428cbc9afb0e846094d7b8c62357a6bcc13306a935de2d4850e9aeb037c0554d4b812a06142908d4b016135ce06d80aa995b01040f985cd195935c60188d6f84f20272650c00101351dd63ba8ca09adb09f40f984810a5614a45f6826f053a321a6b5c28b015935a61e9869c9acf19e42aa4bdb807a2f6a6b2c15b1ac714ac2ab4d618902155a6afc65d181a0f626aec02b1ab7054404d4d598246047418e4d5799861aea6aac18f03cd354e0bb80b08d631ac436d4d51895215da6a7c51f08d9342e68584e69a9b14c40d74d4b8db21d2a6a4c02f092e10fc3d38d479846105a69bc6471a6d35163388c869a83031c1408d408d831b040394d438b1e143a6a0c29f015202fc23a801d04d5349e2978d268e1b1e0c3864d3f8a5e120a01ac0350b7e106a69ec053092e02c269dc4f5086934e6234808e9a6f08641754d358ada139421a4d3388f609ba698c05b0816114c3a84d1f806e347a697c3270cb919be2ad85570c8219bc3144d2d80c234ae20584510ea12f965f283d8999f17cc6674d29999a340c36c87669a4f17cc2414d2582ee1e9a691c4db088a107a690c2810159347e06b82810151347601f848d09b6117420f4d1b8b12155268cc0551a310496092811f0639329624c870a854f02f465280be854b0a941534ca5879e32925e2c03900aa032c5e24ccd8b02333268cc0cb1799345e1088026986b166c61a4d1582f214840964d138b361552688c05d00be0c72648c19f1921343e27884a50a62163c2bb46e78a3e05dc373812c9a1b132c3c44d0b8e221d72684c1730161341e01c8089011a09440764d0580ca0c72681c49b030202c2680c4ed099133fe029849702ee050c67ec0b1177e026a658c1f3196133ee023807099ef33dc04d45b78bb210e20fbc1f70b6d33e614d826a99ef307420b4cf58da233ce362809c99e3191c1784cef8d9a1d2a676c5b9082d33ae24d87a499d308ec0394ce780420882672c2530bdd338e09181ea99c314cc3144cdf8b521ab266ec6c30141336e35686ab19b319b434e4cd7879a19cc34e4cd5817a017418e4cd383ee09ba668c33705d9333e26c84df0c5104c628f8130999b14642a34ccb8d9a026a664c6c301350f261e48c86998f00f414580a4998b16a428a410d821204340134cc3977a02c2373c6e70daa02c2660c6790bf932fe32284e28843108420f84d90c8a170c3144cbb852602ca64fc4f10865307e01e8c1e984f036c60d4c1f850a029260dc28117b92f862d4851297bf1c543914bc78a321d2a5dac51f025d2ea600b826a8b9f171c2e78628974b0ff40f347b58dc6147c096800f0e151eb6015809a8f570a6c18e47a7808e02c23d2c04701651e8e23d826a8f37129c03080c28f2709640464761830a1d8400380b084b7114421b424b8496096c18e4791808e1b0c5de80b28f1f12942928c188f1b00ac5e347898126307a3bcc49d17c11ace01986b28eef19645d442df8c660b7a3bac27d19751db62008c9e8ed3169460d4761812e309a3a8c4a517bd175632885d4882b100420a44198802106220dc4010835105e200841686970b3c1a544e78ca6139a34ac6531769197e326865e8cbb193432e44e98ca613a2327c64f0d2910be201842e86930b3c1a44131812e04c2097c097025d10b6201842c8857100c215412d812e04b205ac095016902de04a80b6816302540584429880610a2394c3b11749026e049809a813f024c04f40a18126028238cc7290e311bee39486fa8dbb1e6c36e471f8f361d42374c71f0dd11b6638f86d888db1e94236475b8eea1d6a3a9c7750ea51d7e3c487788e831e243a0474d8f5a1e32387c7ad0e1d1ac63d686b08e931eb43d547158f5a1c52291c7b50a4503d63da80f48dfb1ed437e46eb8f6a1baa38ec76d0e3900463c980108e6f1e4c39b470b8f46)) (q (ReplayFast.packedGroup 6 0x1ab41ea81ca9dc70f9474ec69b0d5532162d28e9c944b3aac5124c6d84e231b46424ee18eda29ba2a4c5810a913b7e2348bc0998333043564edd96ae3b245884edb8b521aaa74fc76d1659124e2498e9e9db332443cd451189f2144276bc1431621369e2c784f31b4d3b560a18b5703422c42088c4f302213b4e31f85d09d3b145474e85ee9da317cc1354ecf866a0c72766c5b90bdd3b2e2dc86b2978300e45e04c6189963312147c03d051d17562ea8c609d93126474f4ec79bea0d3c735c159090204ea2eac013002a03140c581571cd50a3e14785d48af3196432a857884b7129c12d4ec59c9e0bb432185589d87105c3c0c7810bf93b0624a870a9d7f12542364ebd8d12155261cc03d050a30e2171c25705c638a410f802919d9317e2658c5e8f2700e423487929d7703dc0134eb98a12141c2aa4eb78df2197a09ac10902693ad6010821c9d57129c7554e31844a339a6d7c48f1c61317e0b0859b1b5d09260f98c5e844b09241124da182be14ac2ae4c5f869e0a0c1344287850e0d3c0ae8d8f1b42317c0564e9f812e3a7a759c34f07553ac61e581aa826b0f2c09a81aa9d5f053c5904bf78dc22fdc5894d178436345a756c21f182a0b22673c01519cd33a60228ce900ed300e0a78c02854f017c1534eab8cae1964030843a9d53062c09d4ea7829e2d12752cb2302aa2c6a0cac0cf0546065405d4ea38ae215cc2874ea18cae10ea666c15119993a7e290870a9d3b044c11d807496cf147c28c8b6682f314840bc812e9d370b6c16b813c9d3316a40f24e978afe1ab274ac5a5095d3a4e2c6857a99c3191c60945358a6a33821e4c26f079209aa748c021026d3a3e254819701813a3600c802504393a2e32382ea99ab064466a4e8989ae15724fcc15113f13a1e32b85e69d0b128c68c4e79820a0a9a5f3c32917cd352e24d8d4a9af70cb46bd442188ba1082373c1470dcd1ed604b87b49ca318f47284267891e099a3bcc4950ef12f262338bc89c6b09ec73c4d93892e364a702c5971c6937f60158dfc8eeb033c3ba4d85879e361207ac2d301e916be20385ae8987101426142df859a0b7a6fdc4671bf531860628c608cd3036c702455f892e157a1ddc3bb0cd137d61418df49b63168c6d84d95891e3652656c27d195935d62448d749a0314b46804e37873238da6f2c03f1bc91096246842483ef17c40fb4dad867236b26bec6431af93a0e23485ee9d0319e42ae4e7f87860aa273ec5190ad937ee0728bca979303945e4475188161d42331c0390cc50b4616882cd0062082265ccdfb1972363273dc4010f1130ce01f8c32997b116c65e4e79859e0b340aa867f0705365e2438d969a37149468d4e778a5605842ae4e7584fe0d3414e82689ce70d341364e718942322a230c03b08c22f22737c49f086939b6012826a9bcf03646f34e6b827211e405e4e69808e340a2a4c5190a91399e0698cb498d310346344c5388ba314a732c457175d333e204848318ea333a5d8c4590b9a2ec2731c4030a32124c3854cab8a56056c6554e618a32152a691c48b1a45358e2478d629b2710fc6c94e5f807e136c6f24e0d8302126c2c085191c193976278850c8e63126c05846c18d821cc272dc4a1096939662d384b6994b146465245958942165272bc0d908ce386a72ac4f30aed2a6e3338680952f2a5c54d4e538aca1a52728c5411b9d393e3248c129c9b18bc725c3310cb939261998dba9c8f0cc432f4e39877638e25f8c71317e1357e3198d5e9c8b18b432e4e438452090a720c63905c138fe32182ea8cc70944110464f8cc6193a661ccc30f5935be3a48796983b00cc6b78c1d006938f6346855a8cd319a43274e3b866e191c10b82ee9c7319a42b3864e8e371c6c3644e378c9230123ecc7d9004d31860c5815718c2029c00d846f017902261e780888de303643784e358d3606642bd4e0d9c1a15b23b7c6d90edd38ce0a8809e84ab00e41718255043938c60af80ac9c5f092411cc5d9047138b62958d8a9c571a3c3144c458a5605846224d978b32365a6ebc0491bad38a617182570439370624d8dc09c4f0374712c2870155388e14380ac9c43122406e80a69c3f169c2584e1d862e098a2cac5950961386e2448dc69c330ce41744c9f894a327a70bc35104d1385623a826e9c2711fc0134ba985022ea26cec40b1b39013e027817b016101de00980769c2300e46584bcf81ca00dc5e74e0f893e113c02d84369c1b1dbc36c80b09c1709a4704c02102791bc601b86f09c0f04fc01082689c0b058c14680a497d7123c0af8bea9c070cdc17445d582c60292070c25101c20b222d6c5ad0ba905fe0bf87a69bef0d3c1364d41892e37da5d8c48517612ea6063829f175202a400980170f4602fa5d4c29f08de11d45d48d409c03122406f8bda9b8f16346e34dff8a3e051c0964c9782a6160428c8c969bfb053c0504dfb806610526fcc45d09b636fa69ac5190e8e2ef42c08d030302011469a4df78e662ef40298d93016213946cf4c8b890e322a6fac1f3069e09ba6f9c04d085532e60a08cb89be3121c3b44def817a07a402e805f07d537b62d284b68c27184c2714deb8b4a1452665c54919961d9a6f4c0e7096d111620584450ea10fb61f6824f05912f660a88bd9013d046619281188d2b040c34a4de789122faa2dbc0650b6d34160318d049bcb) (q (ReplayFast.packedGroup 6 0x14ac129821f19ce04f41c78b5a81ef09cc12980f701a63bd207bcc8d071609ec139876d006605040a18151071a03dc4f489e718062d1424e8a0681ef07cc73a82730716094c0a881410eda038424e85ab17ee27e44fd89fd13fe09246fa834f19820a6c240813d0e5a03dc171831c8b571274139838b028605043b680330f1a27344e581f70b551e360198249069e14ac149813d0f4a339c3c686d08b57121c24e876d012610044e689cb0b550e360f98acb134e2b0c56989a51cea0e3225cc13504e6275c25180d3053e12e400e826b08ea277623184b293b7113425749d7871609ec139876d01c200cc5638b2913ae276c77089d993ba27640a0814302a22c1c597834f1b1e3114295813d004203dc07c8e7504de06bc2f8858b0cdd281e295848703ee33b22d5ccc10e5a11b428b8ce88a5b118c2f7438b84e616ac1c580d304a63bd21c5c0e10eda09ec2d580330a5a32341c58a0714123a9424e81f7090e35b4676ccc10e5a33a62cc8cb8991b17dc67b4431889a322a1c5c5ab04a605042d581f304e60384218829304920b04659826917ee11d4240838b16b514b60708ac4871b09241a7852b053604f400a80f71c520c7209ac13514a10d561298cec826b00cc2968a671a1a1acc2dc809d0d8e1afc74f8135053e32cc23d827d053e33a4061413586aa094c019809d0d961c746d284cb0d6616e4070827d053e32cc0f98269043e11d424085f306860b7409a8b431af2053c1c186790cfe15745aa413584fa094c09a435584a600cc04e86c30dc6369426586b30b7206842b0817304fa0a7c65981f304d2087c24085f306860d5476a838d162232345da8b549a1b1db46868253165934366a3852c826b32cc0f9824908ea12042f885f31cea09a40d581350636043c686821f0b723b5c67b4d0d85ae1004173838d071e18a474484c917ee34326a3c27b168609cc676c29f143929be14f879a94cf03845904a5f81c21db45304a3d8286292c1248a42943b0fcc16045ab8eda038458b452d8b56038404c80eb0a5a1db45378253143916ae04c80e101d614b45688e8f0b5600cc0238c4d0d8e1afc039823b14391e363968cec8a5b026407080eb147a2944149803315a21db4747852d189a1b0c5de8bc30f1928f604c80e101d600cc6a38a3d14ce1db45378ef7013a1b0c5de8dc502e606040bb8a7d1a1e297a77dc58f19513716149849d0169351e04c80e101d600cc6a380471df6313435986c70b721afc039823b1b893bee04c80e101d63a3e77b8e9e9a8f351c1298e8f1def09cc13d8ef907e62d0a747c6b30b723712367c105024d065624e86ce81c3038477b85a907fa1aac356866d019e3a3c66d8cd71ad20654060801d08f609c277cc25305913bde14f80e09ba70cc46e94ef5853e0b0a779c29f19653bc6067829f1d1d3bbe067877507e20a7c15f418f831e32a2773c289058117ae2e885ea9c2309447084ee183ee026a6dac24705360afa6c8cd590a25330635e86d11b2132360f98bed04d211d41c7855c988f0b5416b83a4943b09f41614a1384fa09ba507c5251a81261e20b85b9196116ae0198c4d0eda283c50981f68a5b31346468cfa89ef063c0ac834f18dd07de24e80470d861b1c5de86bf188d0486682875081c30244070812107fa2874139827904f6261c4c28a6f14d6039c2d58db5058a0b2414e85e10bc6097435586ad03ee19b461f869d09ee128429681930aed28762d48a1d087a36d453785bf07fa00cc04e86cb0f06330250eca1d1dc236d60738e58943b1db42318a6e8aa729b42268a6e8a6b35dc356442d8a6a04fa070c25302420ff421683fd01c22942216c0e71dcd038613e80e082433bac090842d0aa628746da8ee984f22cb26daca1d008e10f41fe80330822313436386bf0b521ab46bb823b00de044c28a8be10c8213142714d77943e18fc2f74a1d887a0ff41298a1d04e60b042d486ab0d5a17bc2f686550cda0f4434e85b1046e176c6958d770026007416a821c943b0ff462686cb0f0616a450e4d7787fa16a435686ab0cda094c2f785ed0b62172c2ec86290d2213bc1448be105820f446ac442d9dd610b474f4d478eda2b92216c25307fa154c216827305820a4c218c033093a10c2216c553008e07e47758033189a1acc6d286c70b72132c35f807100e616a421645539dd62b42218c7a50bee351a090c12104f6168c77583fd0d5a1a345a141218b460ff47758033013a1b2c3c18121087a10c4023843d0066027436386bf0d961e0c2d183fd1b6a104450e86ab0d5a19b450f823b00de044c28a8be10aa607942b98d68943f17bc2f685b10ba1287621e82530d5a17bc33c85b90bf910c635686790bfa16e42df85ef04a62b92090c033013a1acc6d285b902421b1c35f8033008e01c403984cb0eda168c775842d8476044c02386c30e6635dc2f384e50ba610b4218878d808e1b1c35f86c3177a287450f849d01621e9407e83bd052a1e32090c76d1dd62b9435985b904a617bc12983fd024236c613e82c082431acc2dc82531d0e3ba46d284cb1b62168c1fe82af043e339c16a84510d561ab42f3866d07a21a745d582371ab23a8c2da85b302420f22774c76d1dd62b941fe8ee89ddb16fc2fe4eeb8b56039c63d4ee984a63b9e13e82c8982f137460b443580c210d2772c52b02c2156a0e5c6790a7e) (ReplayFast.packedGroup 6 0x8e402a8043013a2d2c0158a6701361b0c0498401063d027607b8b4b005610045968279013a1b0c36382e50e5e317c01a40f78816018461b8b4b168609ec01583e301361b2c3c18061094e3aac02a80f7087a10d421b85d9165a16fc2fe867909ea30d211cc23905120d5218fcb55194a34b45ab42e59a5a3b7211cc13516a208e4129829f03e632cc13e859f058108e65a1823904f62a4211ccb43077e094c14f81f304fa300c11c8268853313bc264421f85ca172c10f423985ae07e40578eab00c21e6c11c8d790342324466b831f05310efe7578a90853323d447d890904520efc14c86fd048530665f18cda826b2ea409a8a9098070a7c0f9835304d1132607c84c893fb0ce4762413580aa29444fe8055026927f64fe8cad16952ff629881a11aa12f1607c8d0096b7149c6b34ac38b9a37e24fecac3165a2c844fe8a909597030c15980bc820f149c2cd85550a2a142c34181070c52049c6808303067a336a4fecb5b005a2d2c24a840301262f144fb89f316aa357422e86cb0d861b1c36487830e661afc3b289fd1d82329428b851f16ae2c441f9858f0952068435586ad1dc62b2c72a86970d16136412e86290b8617ba4fec45d16aa27cc4fb809308062d0c0b889fd1d82325c5fe85170a3e2d5c588858f095206846378e550af60f3412e4bfd96aa19fc76685fc978b00b4201848b09b62ff45a189f713e611746fc85c3083e16e400a8279178a027436586c30f063b742fe86791ced2ff626d802d092a09d46fe86c30d8e1ccc35f845d0b362b2a5fccc3f0d592f262c786ac978b346c68085ea96b7015452845af83de16ba565c04d0a1614542728113085e01bc2e9823b0bd92b0e1918ba900aa2a445288135887e04d2539c27f1bed1a3e146815d1ae91536198824288c319fc2a641c78a56058434740cb84fa3bba05fc479027d0156065805508c2071c05f8b4a94e31a4c2ba40bf97523a1405f8a9094db00e40d545058a0a023a535ce19011d1e162328d96838f119c0e345a387fa168c0f5468797fa05240aa8b128543054475341798dca05e205fc0871d0a02fa0e3c7850542032c2518bc504be023c0e384b7184213fc21a45eb8d0e38aa05fc29f017d071e32b860f0c3617aa05fc0cb087a071c02a8bcb017e11ec2084a69963e050c5874a6782a22d52208c27f04d50b0e1b78906838f032c21e8091178a015414f80bf017611ec25483e302e610f412f808f02262f2c019841105860b1c13983d504e2335c6bb86a70afe028436486ef038e2c822afc55f1489298e6a6813c94c30a745254a5f890e1e2c2c586c30e5632e2264c4d70991295e670821c9497093c123831c947b0a7470b444f80b6113c7374a0f8b3228260728c6a940f2eac2f649fd968609d459649f981f204f24f4c15116891a3e1a78e0a82cf14ac0b3834f1b6604f4343868f004203e4638826e93cf32741e449db893e276a4eccbab0bcd1e2e250858b141d0cbe19780470f4a02c4114878a930f174c2f6497f890215721c6cbbd0e660e324adc58d093e30623c5c0fd077a2fe2359c1f504e1167e13485f3190d0fb62dc852c869b05dc6ff4087826a097c1a68039010e03942338bc90f12016402b83ed04e63b2c2f743ed83562f8c1644087826a0d3401c825f010e038401983e3168609ec05086c70e5e261a1f1ceaf16850d361f186b30b720d3409a43e3810e09e413d8b28810f04d404386b30b720d3205ac28901690d3612f8e8283570b5416c821c816b0fcc77c4087826a02d402a80cb04e6038468c829f08f612a405d8df704d609b400b834d0356041404340b584e604d405a859f04a200e407284671bf62f2416483ed043a016402b83e305aa0c743c4c6570bd9167e09a80b501ca1044233825f1aee17e446440b59dd2299c5688135006638442dc841719ee1cac0a18151177a12745888b55049231140b982930169157e0a78a4a8aa739e405e441582c238b21c6cbc30c06157a171c49f086104d62cf8415026a00cc17180a10d8e1cbc1c6841685c7105407b80e10972154c171814f147912e64ad8a4485c7050420a827d04a604d407b8553029e050c35984b914960ad4171459f8b3e1e2420a827b01ee0384646895b14c629a41248a568f13038409a80f7082a09cc13d8a45090e094c16084011966120451e8cf70f1216e4265821f182a1e2a2cfc55301ee167c646895b82a2294a2cfc135082a03dc4ad8c8d04f6050c2cf847b149637d4521495b882a04d407b82b5191a09ec13981410286292c171cc4712fe0b8c521455381c203dc52242e385c637d4295834f0b9617142f9813d01f218a220ac135082a0c8e06989a4848b0c8c122441593d2279c07b803313b20284363872f17ae28e407b803301421b1c3978bd7082e16e420a86c3026a024c200849d0e16145c4fc855312b637b415c85ee93f32ef40298d0314e612842c98d4092b729b42a9849f191629c429c85a512b5276607b813501c2053c3b68a6b04fe27624f4c0f714bd279e07b813501c209cc13c827b14d632344ecc9d914c1275e1a78df704d2120470449a784ba17ba4d2c4631bd912ce226849f09651e3623185ab8b1a12da25cc5b91d5a17d445b438d88c616e4672438b85aa3b3a07bc13501ee00cc04e86c70d7e369426586b30b72118c64240f7826a03dc25c42e3890e)))) (q (q (ReplayFast.packedGroup 6 0x1ee70c8339024e00e40a089fd00f631bc70680a70cc501ee70c8339024e00e40a082ed0c2a393c2e780a7014a11c4239820f027603ec6de807b00b637622e7c1410b9e1a1a1bfc14107160f146e8802903be0dfc2e7c1370276008462e437f828227f470c8663007a173a0cac14106fe065270bcb43029a2c42706c46f08e615ea1c5c3390715374619c83c307170e2c30782ec9b7b0ce40138e190072049a2dac5b508a2176a07dc33901f5339e3fb82290fe530be14d81f51c2609c2474c33911d1240e4818a6386720ff45314b0398ce3a2a343c14113fa198e34386631515298e234812692ff08a46e949298452153419886311ba1241623a897e9207304c323860f05aa17bc1f4825c91d719541e3838a84830cc46e88240846f0f0c32b8237071523a60eb81268e3730bc09346638d0e2a0c0a68a9281f70bb430a80fa8acb298c09b4563926a246c1b38904805300a470c437f8a8a150c46542478a9a18b437c865a80530ce41e0802907fe07cc13e866283e309ec33f8c70813f027c0f889290ad224c20f8c5670aca24aa04fc8eb11d2158c479405f80be36f2014c1d703be07841a18e4f07aa0b744fe8c15183e00a4139827d03e22ccc04f81551675027e1bf871b013d07c60f88b32846b065444b853f112907c6549867f032b2274467854111a500a61e0833905da183c32382d51c6207440eb833905da191c1e0860f07161844643824703be307c30a8c1503c227f40f98e4f02260b5409c8479090207c42988bed19ae0a4c1178237054a08d4110802919ce142c21e819512062cca4a2cd6b0e55240e13d8a88832b25145a381951202055454a49019206241c29f8900832b29fc0ca8b0299cf140421b84f8848f091c14d8ce717da120409c466386720bb409386470cc5382e19f8de30102387247ac3b311e9382601e8e20997311442db476799721d9a6ffc6090689378625187688b6f13c465481990b6d37760238e0c9b6f12243b44d9f812a2ef438580b10a2e367a6b0c6d91cd133d60198cf51a0531de2508df094bf149452f4bdf8a5637825dbcd5d02a231da2dbc5b71b210f8610983e091eb2edc5ef83d88b9f0a1447a420b8b9e36dc3148649044506b62c4852509e21d446548ddd00c606b2102c4751ac100161058005040919d633a83c89bfb184430e85d09bc3102c24f8482898f164c2634dc786220c0c1314da988c6371a650c49b02a232823b0c1430ec21b0c6e54d3f8a6232a20c7c5910a62063a5ffc48508ae371a5bec4a1095d17ae2f885ea8b2b12242ca496b88e625524acc08f0116255e02c812492ab102469f8420880f101c0f786ae86fb317c0a58de086e30dc44aa837d06ee25aa4aac37112b20dec4aa437186e20dd41b6895692d336a461649638c3a187c27c83170bb50f8619b8e3e87a30f4466c43dd87c20bcc1ee496183c60ffa4a4c35318d9251e3198bff1a5d25164a28961128e15a44b4494592c625142b1894892c715942b3896295572df455544498076112402d808c99c716a46714db584fa36d26f5c4631bd5124e201849284cf007c133421f84ae087a14cc5330531284e0f98a1284b7018412d4dfb866239126c2c1051b0919be240866e9933115c64c4df781ca1e326e2c4a11911333e2988cce9a6b12843b44ca19a6a38343618ca09b67132c6604d9789ba287a6c7c0df13492efe5df8d5c9af7113425b4d6d893602545de870b0016340a671c3fb19c535ae2018ec08f6b112c6ce4001829612740bb87b50d86356c00080030dcd359e0f98a569aa311a42f64d4d8cf2351e1fe8cde9a530acc2f64d23893e1da268cc087087a37b268ac4591bd933962428ce49a1b039c2d38457096d279e0f989e699db115c72f4beb81b22faa2b5c2790ad635c2071c0e308ce3962640c28319010f3e00e801701150aa61e782a899d30edc6bd45b38816057c29585990532120c133866f0b6610da672c4571c3d0cbe039832f19f51e160668784998333340a88d290ece000465cc6cd1ab532460b88c6e991b00cc20080930a3e1c2c3618c5e990b058c7124c83834215ea5dccbb91c6531c62b5809e98d72ef465d4c5f8296026a263c4891cb5042e263810b01f5316e01e8d6a988f166c71e44b5894612d2398c0470e6130de16c82d704fa09a261ac061094e10da1aac15b06a9300e27c8be09597015459c4a6d9bae1c822e6c98d02ee17324c9c69d0d4d262e5d685ec91eb02a43a3c47519051cbe62e813e8dfb123c68f45cd82e60b5c16d898d1326060409f8531134510d621a898a8b3f09f41288a6c8ad72ee42fe44c982be0d52230c32106b22fec394443582e6316a1dfc2f306890d562958e9a8683028c0b8431f82861b8c764800f1a290b960a98460820f3294361404380aa2944021813516a22a440308445026a2d4403084a7088e10d4272802b13e627dc5ab849901ee299c5aa809b0b02146436186c90e8e1d9473e856b192e05cc3498b430f362b2c1f982a3020d03de02a813516a201842538447086e175c4f989f701ed071e3238628820f01842538447086e175c2ec843509ea13bc0e384ff020d08e612e8c20838f0c742f786a9068217342e48c3f05e1041e7558be319b61aac15183d30f3503de2238d23091637e426d80150b92041a021c13516a2015452880431521027613f81c68087) (ReplayFast.packedGroup 6 0xe141cd8357014e08d403f40a780520e641cd80a7042505d61288174842700a40c1807b042609e419c82a707e62e32153c57d0e360fc45c042918f3a1e5c3af874f0b82182c268421380f600a41cc838507360d5c44981d10bf6235446688bf0c5a199c10787af0f521e6438983bf1b7502162dd86b881070ce40be82ee80f7298c03d407f916622dc45a82130c6a1ebc3cc865a80f7090403f80290736060c1cb83990672020c148807b00d2049a041c24100fe00a419c8127010a30ea03dc50900f6020a03fc33900fe049a041c50908ba29d45c68083014d01ee21e85bf00f62e4c3b68ab3091202b2148c46316fd09061fa802880f70dfc03d42359202090411a8966848315142a1895c846b15044af4213916e22b445a862d1535083623e8026832b06542f741d1919e235c20988c88307166c0c14195976617920c1c02907320e6c2ac8dad07320e6c1c281830ab611d464041838902320203cc0ed00f2030a0bec25902eb01dc5e0413786320a9a095ca671641029e0ca823480f724d4491853f125900a6014807b014e08bc1068e18814f305419c890300f60c441ff81df0052060c09588c30672240c03d831107fe077c01488c1014e0ce4481807b06220ffc0ef802911520ce4481807b06220ffc0ef81e1005222f4481833900f60c441ff81b30a8a05f43a3412b83060ce4481807b06220ffc05381d103be04dc2a2863706d2199c10787af0f521e6438981750256240c19c807b06220ffc0e881df114905d61dc834682571d1c6dd82f3185a04ac45041378672240c03d831107fe077c0f088d30672240c03d831107fe07440ef88a7014e060c1678339120601ec18883ff03be0ee4455802912060ce403d831107fe077c0e881d703c2393c2ac81b3044e3864176862b0c8e04dc60f8686826f150409b813b003611e405e88d711b23934326817506621e54384818715a5060e19c890300f60c441ff81df1c9e233c19c890300f60c441ff81e11c9e077c46580a70672240c03d831107fe07440148e4f0a86060c4a8896d077204ac1b48667185a1c643d882ed0c56083a0c1c0a70a860ce4481807b06220ffc0e880291c9e18b40c181df0a8618b472587970e9222ec107c3691535060e4a08953077204ac1b4866712d22a6a053c339120601ec18883ff03ae077c72788950672240c03d831107fe075c0f080a70cf2077c0d9820f112e226c29f865b02fb1e7c3b9858682eb196c3b88584814f240c03d802906720c441ff81df03a2075c0f08e4f113a1a8405385ce81f7201401340a7912a18c444d407b982a01ea04fce0d16f901ee727802911d60e2c1e2807b0af6029c07d83390ac634dc2b4809f123623b449b8923126624b42b3820f0775027e727807b0af6029c07d809f0c5e18ec492409f9c9e00a448188eb07160ebc1e2807b0af6029c07d85630ad2374419c8d370eee1ecc3db809f04260a4204fce4f013e05d40c1817d11dd060e727817d123a24e430a8e3882fb196c1dd8795123e30a432741759276249c490893d11e623e4326865b066214fc167866704521e543cf87130e121dcc2c281750695027e72785590482027c28087b9045222242b3893b124e2484326865b066214fc16787950e1205f40c18b5c9113393c47388ef11ca14fc32d84130f3a1e5c3af874f09a2182c70c81f90b811ee647c856711b91ede01488eb07160f1403d857b014e03ec2b481df0b9f223c2e7889b0776227a3d9c60512611dde48688df1216246448989110c76159c1dd89148ad30ce42b18d370af6029c07d807b07160f141d78dd111d6240c0148e4f0eee1ecc48688df12322454489863b0f6e23dc72587951852193c2b484ff121d1ede1098dc7010222323d9c3391a6e1ecc30289368f671ddc3d9860512411ece31a83af059e181449d88f30c9a1ecc47c82290662392c3ca8709020613fc49547b38426371c040889e8eef24f430289168ac715ec05380fb00f6374447589030052158c3d987770f6e17dc48347b78bf6181448447b38f6617d448347b398ce2aaa2b1c903166615ec05380fb00f6374401483391606158a3bbc90b122e0d9c47d420f8c6218dc49c40fb83ae05aa053c20f091e029c0eb8c1311d2191c70c80390eed029e10780a703c227f2053c20f1ba201ec2bd80fb091e029a3a3c3311b750836106821304d118563db87b90f321dcc32d85830a7e2492120c92f11e2159c49e420f8af60b541c5831507d605b407d807b1ba200a470c8747014f0ce4093806905da18ac70c803d03f2185405680a7041e01e46de87f7100e1fcc11482408af70e2c1e280291c9e15ec23a8481027604fc0eb8d7d182600543238e191a2605c43bbcc390c2b084c6f180a88b9f225c4448567113d0eee32d87b3077515ee6e880291882386203dc38b078a3744014814100f604ec70c8481188101ee03d890303c21a940a08dd10052393c07d857b0c2a11fc23a85cf015a004c00b8dbc8c2b00a46e8826d0b9f386419c8d3700f6084c28485ee8af7050454b890518850dfe1bf85410a8625c21bfc96f0a8a25ca03dc90306fe0e2c1e28dd111d600a419c82ed1c32049c01c86470c2a393c03d808300f2378c285857b0eee1e6c2e7852d01d9173e19c82ed0c8e30e470c457b828227f470c8c6f1c1a03ec33180ad041e009c23b847d0af5)) (q (ReplayFast.packedGroup 6 0x9ba382c6550cda31a2370c17319f91ade0c08cfc8d0f014c67a46818462176a329c7dd0bfe1f8a328c6470f95193e424836310ad1936326835b06be20e2326c83106ce21c22b4c47f0ad118ee31d882f06f2218a31dc36106c620e231bc4710032388a313c7d10fc20dbc3e545f390e2214c1ac88628667058c710411b81fe0ccc08d865c858723f416188fe8ad3009413741538be615a40a781531525117e20b8c230f4900ee01d845f12b11896606857c8c2b0f0c15a860b83be318a12ac1f3050609522f9cea51509173e33886908b9b0ce410e45698b9a27a42b48ab88b9b3a94550405780ae3aea2e0c5310952320a2dbcbfb07b9167e07e83b50e110f6e1cc8c0485630ac41ed43cb97e21e521bfc13307960dfa1f0c39f07c1075e0eb8c628b0b0cec15b83fe8afb0ecc1ec457b866a0e5c1ff443b9a0a10ea17fc65305fe1d6c275456f9a22030a116c7f30ff2080440241d18ca208b40e8456982a62a2a2b3c28d0de115963b7856e8ac700ec5b145598cb2144a258c47908e612c20d6cd9d035912d606884b48a8f0fd466f45418cb2142a297c6590cae10ca282cca31bf113462ce85250b6d12ce1838303035d088e14281f3044630e2233c3c1078609c222cc47108ee1da221bcc9d0c5110d66e38c8e883b08a42a643cf890a1072133c1ad1a561294133417584a205d41e78a57011d104e02d845501190d461a8829d0e5d0f6e19d822f04c5088e6688222877f03a44d243bd84a630e21ddc2791899022604480bc877319fc66541b5865a06d41ed407980f203c21cdc52f0ae90e56190863d1ca20db43aa86b705c10e2e70581f905bd0d060ed8340837304cc05c81a8823303f40dc811886ff0e546a243498c6e0b8438286b70ea61ec426986090d010c3e1a382cf13d90c0621f8df285b7037c6cd42d9889610da167c9f313c2363c4f982a713c20b3c1bf82db010e25e44ca802f05b2113418084170e562ef4187839b1b910c3e4c685cd008e1274058430185aa16e42df8dd5132d0b661bf89e105b6021c4ca82a712f20b3c16a899b05b226342e6838b1a9216e46ea42d993e6128c4f080d313ba0b3c16c82d71c290b6e1bf82cf13e60a9c4f082d905ae10f418083b90776262416d8e1506910b6e4c1803306160c3c16b82db12f633fc02989810aca05046c686c3177a340c21a8d3c877710f421f8a0b0776034c68c43bb85b20b5c1dd8a231a6637c21ddc9b905b20b5c6ae86c3177a39a45138e151b890ee64bc843f13350e6e171899f09ca13c44d18ddd1cce2632180c9f305c60dfc15383470c2e0c04313830f024e138c6f5437f93c23bac4f942cf93c20d1c3128617059e09f42e842cf93c209f44f082cf05720dfa1c5c979132e26544cd898d0b7e17346a4437f8a5a27ca1a5c49d0e950b3e4f982a713c20b3c68c8979132e266c2df843f08c6231a167c9f30966121c23a8273054e2784310861705b20b5c16a82cf0d2232d41388293055a0d2c2df88bf1172231446b863908c10d2e4cb89851356313424e8790859f09fc4f042cb808e352a153c9e105b20b5c1658281054d0b2e1a386250c2e27842cf85d106960dfc200805500d20c34165838b0126021c21e8977137e28441678d71093a16fc12f821b0d961b0c36685e90f061c2c2e985db0bfa12fc2d784270c6e19943a6873d08850e2e4ce837f86fe167c4f0437f868e185c4f0846704be287a1a5c9ed068f27841a389f30076116c5b180e5096e097c282434792fa27cc4f08d0d06960d1c4e8434b86020c3c093434793c20d1c4f9834b061e0c2c1b481af06fe0c3c4f089f306960c2c1a38369035e116424282d705b615fc257849108f204fc1c58d5d0b021b0c4e28a05177a34921c5c38b13e50dfe1bf838b93f61164313830f0b3237c426d8ddf0a190dfe6ae86c90eca0dfc2658dea86ff054416b82db199a151c28b851f027e28121b4c459090a37121a5c48508ae0d260698bd4868f263c01f8bd113e50c6614f8c36859f284413c899c854f385468f429181b62f72120c791189908de0b18e26846b0c9c4a341d1877a03f4384402980520ce4120812680f711d42f98420805300a40e8807b072e0e1410b846918ce08dc2f6421b8066309420d4211881a1024238855b09c5083610d82110c8e0b5468b8e13041a078633b8c6883a30ce45fa807a830710242e8417d9ade083a0a3cdfb06623042041c6310cb501f65fb8147152501ee014833902fa00a41cb807b00fa1924283808282fb0fd4093407d80f636b4014833903be378c093807d187501fe0668aca80f700a41cc839702fa0ce41208127014a060c03f8a9302fa00a41cc8397073608d403d8339048205f4093802907320e5c052871b00fe0e6c2fc81d11519051e54281471505029601b80a482fb077c6f1807b0bdd01fe03d807f03be378c2f740a781e22b2c076407f8672029c0f0812700520e6c1cc839700fe08d405381e100f605f4148815104f22c5a148c89d0bf6226211ac8b7111615144584213887e021a03fc0a703c2060c0148399070a0e6c1ab807f1132235446688bf11ae18b433384ff0dc223441a487170e3e373a03fc02906ae0e6c1c2839700fe084c2fd88d8842700a41ab839b070a0e5c03d807f0c5e362411a82130bf6232211ac5fb119d084e20982790521029e01483970732) (q (ReplayFast.packedGroup 6 0xd9432a8391028e21240e3867310ae0cdc1fc864d048d0cde2058336828f0e441b2837310a20d941c8814706e7102c1b98337866e34da1b9c655038e19cc1fc824706e60d7c4174337860a0cdc3ad414786ca0e443568089081e1024206801f08ee134c2a983750c9e1fe43398bf3079a09946bc81db0146172c41d80c3174e2084114814700d203ac2c9869c8aa702242f982b91665134e2fc882c87230d942f1884910a217dc196865d0f2e1d243a787950e260d5c207840d0be60e44333884717e6191442586090cf6134a1c8c357081e10242fc882d042a1744322884b1b021fe41c88553108d17ce428840f081617b45d683991075178e1ab83f9048f19540e385fb0816103c5d68673048e20fc421883d103e1dc46fd42478816103c32a81c70bb6089c2fd86970d3219cc33084090bc621bc412824703f21a722f1c39910c2209c19488f503ae20da1ccc62d065a189432e4365881e102c442885306ca21c4196839906ae0fe45d685fb108a20a42be8c0d1c8d0e661cc83f98c8e103c0c182170bd90e6632a81c70ce6218c207840b175a176c2fd83051a6e0b043268b3286cb19540e3867310c6191c442840f08160cd41cc835705d634dc0fc8217107220a42f68365175a20244228e37125221d21ccc08908e2006423b86a3095e2d0c1cbc3f307ea0e5c1cc83f8842319141084105820a144a2eec63f0e09173e05c826a8b0734bc3d087270e510fe605680a683a3074404443dd856a1d2a0e8c2b503a10f062578b3883a31d4c04441bb8bf61792044c1d10ba606ec044869f0ca50dfe16a86430c5107463ee81bb01121a7c207840b0fc618145d587c8837f2194302883c837700940118019003e1f640e8808903761f2c16a86430e0a1aaa0ddc1d10fa21f7c19680891a5e1e8439381bb0e521f043e6837f0f7e06fc1b683dc859b2154207840b0c0a20ec2ff8bab109d0b1e1ac8b428557173c13741ff881e103461f81ff0c5108ae33188008433102420684e283ff11f401186710d0604f454b41d181121a843f186050f92103c20583f8811302240e887c30fc21f4419486a90d5a1f7c2c7865f0f421c9c3af82c683af086438d40fb81f620220e8c1d103ae0e5c2f141d783a207fc19a82e905da075c0fc862b0f9225fc3ef41ff83a20cd415583c307fe0744044840f08161f0c3f085a90d4e1f7c2c18bad048e179c0fc8e8a83af02243e141d181120aac31a865103f21f0c3f087df0f9617dc0ff81d10f7608ac1ab85f30c4e0d8c0eb83c10f9908ae3ef82350f95074604487c30fc237ec3ca822b0f8e0cc43e58d870fa6177411a87dd0f960b343f083570be60d8c3e684091bfa35e413287c103a21f2234ecdfd0d39194604487c30fc21f7c11582468be71f843e5837b0f7d07860f088288797193c2f940898fc202241e585e38e3e1f821e5c2150d9d02263f0840f0812022430b85d10d9d02261e58651056208bc155840f0812006400f84770c6a17442f1860f011239fa31ac6cf0fc10f2e3a387e10c6a0f2a3a3c6510fc2099438fc5f90f8d03ee0128019003e008c2fa80fa8e37103c204871e838f103c20682d5038d1a06418836f1059193e3b7864e87970f2c3e846518f9219442fdc40f08161a022fbc6390c5a21422f0c22f1cfd154e33383b106be0d121e5c7df0f9a0cb432e83b106be0f2a154c22f05510ade19683df0e4a1e6432e862d0c5e2202156c2ad0e3620e2156c5f90bee2202155c2ad081e10243f08253049a1f7c316865b0f421c9c2a985e10bf217443e38647056e0aac3e587d10f920c841b7857c8bc3103c20585db0bc9154e15687e10bc617843ed87dd0c061f2415585fb0f8d0b1e66b87cc8457103c205822904561f245d587dc855b1f84207840b055a0b1c3f186050f920fe65d58652858f1f0c3ef8dfb0f421c9c3cb8701081e103420586a30fa20b1c3af8bad0f9a17b42f38bf30a12140c32387bb0faa35fc3e542ad8fc21f7c31686a707f21eec2a987d3055a1774367c5f50fb50ab63f086ad0d4e1f7c31687c30b06374c15687c90ca3180c3ee42ad83f21f0c207840908160ab45d687c70bce07fc32885d08b07103c205822904561f245d687dc8aa71f7c3e1843d1b0e1d1c11487c887f31f8435386550d5a0ff41fc83f3004a008c00c801f0fb21f0c3ef8dfb0f2a1d5c238847713ba0c3c3c885530d9e1d1c3e482291bf61e7c3b9862d180e374c0fc878f0b051b3e28385010faa1f5c72986cf0f81160e204840b168617d433f8aff16ee2e6c5cf85830302352231ac40f081218ac31a862d0ba221fa3c8c019003e2fba3c7c47d08e210246898eb91b2d1dde4218605110d1dc63d087270ebd1dbe1b7835f108d1186430846110a11d7e19483b106be0f620f0c82106de20920e6c3c703c106e60e681b88b6b0ca47214325864a0b8216cc49f05b108ce11985b48b6716243c7459581ba16522b1c0651c5d116e22d856286ab112c2d941f7805607da0b3c35502cd19be23a866e8eb71e2461040438366010a3aac4031d7d1d4e23f80250e95154e00f8477067a154a3a5c2bb04d51d1e207840b13150e160c28b0483bb0e140ee81e30f7d0e160128019003e008c40181d90fb108361c2820c83c311fc23e831507820782397c47d0046362a38fc6470ba11c6e2fa88348e3311fc736471797e6) (ReplayFast.packedGroup 6 0x2ce406382b9055e054c11687f30fee25fc403408d8112023407741ab86da0d643fd410f8046022423e810f0a02073c09c8aa5035606d4428887710f621bc1ca8806836b020c3ca87a10eae1c9c0dd81bf0ff22124407835d036906fe23e80230272160c40a886b181e1ffa0ddc81110ba394c42d41ab909621cc42c858310cd043e206840b0a1e07940878ea309f105f6167870482671954207840d059e30fa046c28101d5020623f80250e2d01fe044847f004a19c405382af04e100a6014817d00fe0764353407f811a009423f807f0f1204cc31f840f081a006404081ab086d020603f84091aed01fe0e68261011202040be807f026600a4206840b037e1a9c0dd81c70b1e19141898510837f04cc20781bf03bb102476941cd837e04cc0be807f0052022420784091b8e3b4c0e3c6a90d4e0cec4b041bf82fa01fc09980290b96095c0dd81bf03b21aaa0dfc47108ee1a941e041bb81121aa43538961061607320bec08d026600a4207840b037617b40de8133037e05f4207802903761c6c0fc85ed0112102c15a85db044e1ddc1988eb70a9906fe01481330376023441585ed011206fc15a8605103d06fe207840b037b2eac16041bb8112103c20482bd0d5218fc0c1c2530ba105f60468029011211fc2048025003208ec10e8d771b9a1aa2046c133081e1024206808d0c7e174410a8789059e18a434184e30266023431f840f081200a40be81b90816174410a85ed01120abc2ed82270f12103416786290ce207e40eb807f0d5616940c18823104a0b1c4104183830621bc4338929107d060e19482430dee1c940df8729059905f6099840f011a18fc20485d1042a1e2403f840b0eb6022415d840f081a0c3418283110c52182c1ff868304323312046c07f0052022423f80250d521a9c0f1808d08ce1612046c08900fe00a435486a705760234205875a811b0c14188896080ff04cc01481bb0d521a9c046807f0112078c10a83f307ca15ec1c3802308fa0e7409e840f081207742e8407f8d520fcc1ab808902fa172c38c85e100fe0ac20bec40f030607e410b85df02fa0b7c44385ff110505f642a85ff109d023601481bb0d4e1aa4099840f00321e240e38617011a06ac0c1408d85aa02240f1847d073a3a6c04681bd02fa18b43188874838f00a40dd86a907e60f94353808903c604cc23f847d081e103401181c7073a15ec1c3813d0cee18a40eec62b0c8a05f40dec47d08e21574403863700f905f61c3839d037a212c42988470ff2020c2a2817c838f00a40dd86a90d4e02240f18357026611f4238840f0032071c38d81830c8a15a41c4855d015a0774397807d100e1fcc60087f883bb20dc11a882c83b3169459c41c7803e008c1068e8c837704cc2078409081618fc2e881b904a60a245038a1c837311c423b8769167104ce0dd85ee805300a40dd80290bdd023630b8409081a071a03cc40f081a0dfa014c029059e1772014c40f0812103401482dd00f21a8c0468133037221cc3228bf30752153c27141c78b36138a0dcc029037a0232099c08d06ae00a403c86a3026608d44374133805201e4046813306ae08d4190863d06ae06e43f78bfb011215f41ec8843076a206c2b88d8483730c8431e82dd011235fc38083490b6e11843918545036e15f4403881b108615c40dc41bd86ae08d2099c357046a2212046c02900f21a8c207840d011a04cc4428871064e08d4697835906da1e543d0886310121d5c393867317e609946bc8645108a207443a83b307be06dc3f881bd0d2a13fc43c41bd8ac2335a099c6a3026621bc1b785a5168504ce31c82dd0112007c23b823506de0dec32787ff0ce609946bc81db0146030c41f85a501da03ac15c80690e0e0782046c02900f21a8c04681bd042216a409941bd85ba0de43404133805201e4351808d08fe103c012840b026617b40a3cbad04d504ce69787970e0217e431c808908fe009419287e707160466159826a811b0224442887110720cb41b58c011abe2ccc41483b30566211203cc02908e211dc25786ad00f2221431983271a5e1e5c3cf87010d6a071c43e83c7011211fc0128b43011a20e431d83770ce6321c404813304d6207430a81190fe1023604482bb0c1602340de8514811b022415d860b0032007c12340798d5a0f1c23b8471095e00a40448019003e01e443d83271a5e1e5c380808d028e0aec3058e4106f6200c0ee820e828f17e4419408d9a5e1e5c38083270c72071a03cc6ad078e11dc23884af0052022400c801f028e0cd45a1837b06c60de44038861106e0764051867304ca0aec2c280f11af201e404643358d5a11f42388211073a156c403854316a908462fc8836828f00a431c8d2f0f2e1c04193879f0d6a051c0e3c35705c106f623e8210828f1ab41e3847708e212bc01480890032007c5a1837b06c60de40a382bb0c1606f412387fa837b103c2068bf30c8a14520a3c08908fe009431d87f50ce635e4135880d0c2a04643f3402988e211dc1b28147078e1a8c25780290bee2134428865b0f2e1e7c3a48773038e134c0448019003e0aec30587e9037a1fe4123c1d9041f028c2c2808d01e106f62a181bd0b0d071e269839d070e1fe44238543041d00a623b8471028e1a8c2578655011200640e38697072e0cd4323840b05d6085c1fc875b12c60c5c0148512828f))))) (q (q (q (ReplayFast.packedGroup 6 0x6b2193cdf908ba172420f8015002e340463686710a09006e00d8414864b32c45308cb284df311420a829d021106be32c826e821304240d7431583ba1cc2188c3f5187e0eaa186c53709710c2e022844485df01146cf42eb808a342216ec1591d6502fe22384a5088a13c42c8852f00ca0b740cc8d90817702ec060801b017d0a46145829085bf007405d42dd894a164422284f11952004c618896a85af13c42c7850a85a701ec2528954859b14646b642c782ba120403e42b782e6343a159c67f0b7e1e0401a42ad855a370a158cbd71a821caa157c26713250ab639c86d91b550aae28c8c971ada1d8a144c763199909be32b843882cf0fd4141816681630774058425984b2104a133c6ad078e1a9a0ffc49b005607fa132c6ad07a21aaa091c3070246300a130c6d9044d085e24e8d24804310b40108228836f11440db8216849f05644fc42479d563b6203fc52500fd08ae228822a8453187c11441938a52064a08fc11f1b4d043e240810e826f0c3409b420b8082082a121c2d30d6108d624f8354845b11442684175807205d2115cd9d04cd08a630c8948844700f41114227812a0d2a09bc317026d086629782179a0a34ec18e4215802a3ad2108cc7f168506de32c8ea0810306dc040420f87fa3a62106c23b00dd07fe023801e83cb16e420c41e398261e4a0f0c0311659028e4a180a3114507760c0838483b7317c6ad8b0483b3146c3a641d7805e1b0420b41d384f62cca065c3f103e60a7c73a80cb1b6a1044127847b19a9064e3418d12822304740c9811083a32fa428541cd83de08220e3c68d0a8d06fe06d8157198d06f606b8bda83770bc426f81b98c8e10920dac46912b10096247802483570c6c18a81a70af105f61d186ac82bb09fc1a78e06814b035c146815d0149051e1f48e9c8273132c17241338a36139a04bc0971a9d015e1448a1c8033006402b410d8032043208dc0191a4d046600c8482804f0064013407784a200e476f8119003a295c03b411984be34e2047ce0314d5022e12f8bcb0116023c51e8956821f19d413740ff851a36e207dc38d0e55031e28a80c70a2503c609a8b1e81df05641a78ea8818f191463e40a7889e383c65e845b0bbe13ec224408d805e106a001c053092e1b9c0018cfe81130af421a40818656167c36f407f8032121c250858b090631d4624866e80fb0d3c0ac80799d2209c2014c44b1b91006622c8018804b05a46234023824e378c182875a803f054435b4019803210245a54019803e008c00c808903720ae4156401f8046006400f840f081600a435686a90bce14245d6807d10da220443f87ed10820ecc1cc82b706ae0dd41af81b700f2217c012881880fb17d4205840f0032007c35480230bce2eb44148885108a18bc11485bf1ba501e6011801901f500963398d78804711c423b87690046075c2078019003e1aa420680230c8e0202011c019003e1aa40118cd70032007c5e440238032007c356808908fe00940118b43074e0ea405181db014e0abc2084023803e00641e5401f83a206e200cc01908c600a200cc019011a022423f80250d560f7459c40198b52006400f807d073e190c178847118ae11f40118019003e00a403e839f0c86140c176830900f219c409e868307c20bc416a81f9011207fc053822b100e1fcc157863119ce374a00cc01f00fa02240ed80a300320c2403f80788033022400f807d01460e7c0ed83e10c8600641758d371962029a03ec029011a007c06380ef004600642818471015a190c23e807d05da0c2403c86710d0604f4115866310161fd440387fb06b633a203ec01f0046031c014801901e211c405682d5087a11f4207840d071e1a3461f813d01fe16e42d4807d19ee264207fc089004a006411085a904a6029a078c64305aa103c20682f105de0c2461f40ef803e031c014801908e202b42848503182a21bc07784fd10d103be3f580ff0112219c3188e49097a302408d8795036601a43ab80f101d604d427440c7803e190c2a883a108fe0094155401f8112007c063855107460d02063c6a5011211fc01280c702322ce2063c409081e3a34769840b081e179c0de8b38803f00a428486a5003e031c338850310021fe43ff87e50c7a06ac19287010f2e34bc40340c7803e03bc23880190d0a1a0c33180ad05022c24599814d1675007e0638019003e008c0878c2f1671043e207840b0bb6031c07786a50b3604cc09c83a5021d04e604482b9167104ce2f38c930c7e02242078409074a2ce42e882af1dcd043e23f80250791031e59c80ef05ae022423f840f004a10342d4810f055e0acc1e48e8d187e031c743410f88fe00941358411021d03be011808908fa04e40e9813d01de09941c98b39021f022423f847100320ae46598d21018e043c2cd8152821f1fe440387f3045a1fdc69786f9083903be23e8e9b004604f433880890272074c23f840f004a102c077810f18d218fc13582b313b1043e044847d004604e40e980ef08e200640568029087a021c4c840ef88e20064056847d004604e4044847f004a173c076408d811a03bc59c808908fe009408c40ef811a195433680791d1a031c23f840f004a102c0a385e6818f103c0ee408d805210f4044808d01462ce40438a90811b04cc350869f0caa19b403c802902fa18ac320863f0d120224234810f011a) (ReplayFast.packedGroup 6 0x17c460b8204830b011c3d287a71a060a4c0b9832c8163007c0448129093a02bc58a8b25166202c413d8b47049202741498b59177e1e92058c01f01122cc413e8041093a09041498bed08f611d43b440898252010400f849d03f2061477580b1162a280c50083bb04f2090436586c305261e0c5de84630f4e05cc010815d0b4a37b415786790bfa16e42df85ef01122d3a058c01f0082061477581f9008e12744d283bb04f2090436586c305261e0c5de87a70162340c0b9830f13aa00840ae84630b4a0abc33c85fd0b7216fc2f78b1d01130ae40448bbb147a336a0c2c01f03f204a40208047093a2c244f089e5167a0eec13c86cb0d8609043c18bbd0526118c3d38d0302e62c6401085a7055e19e42fe85b90a5a179411882631b8e0fec66d41498056011c35e86d1065d04be66d82bd0eb504a60978129167904be09481ad003e370436886c5066104a60d681290082007c24e80af038e06a40978b47164a05240bb8cc2825f04a404c816b005637041be86d10d8a04bc58d8b451b96166459f845709b6329c645412f9b821b443728521030a00ac0a48349025e0d9c1b0835b11e2238460588e2838f3bac02041ad8082007c0158047093a06b436186c7177a1afc3d28dc10f4e085c1498173038e2c9413f85a701ce0fc415f820d03d1071e00f81ad0d862ef46e08b3c835b01040e38eeb0082083c00f81ad164a370429086d907762c5c64c8b1d0802089a0d6c1ad003d09860438255887a322a107c1c7003e00ac62f81290082083c5a68bb107762cba107c0411dd60db20e3c01f0056317c59d81c7015e026407489a50083083c5968b57003e01046e086d10d8a0eea020c0411621083e5ab8041003e083c0158b1106fa2d52107cac316ae010400f8b1116963704290840104c101060208b56830f16fc1cc40418082061c00f849d015e2c840c08b39198602741f1418799562d2c0708b3880832d5400f81ff00822d0c590801f03fe12740aa8cc30056026c3618bbd0d921d9459c8ceb0d8e1afc36681870a3202541fe820f04aa055428c80e10cfe35ac5a58e6116a2111c630425593e227d4023811303aa01bc5f387cf044d083e1fe802b01361b1c35f86cd093a330c0b98047041e044c03789f513e22f9c3fe822680832ce400f81ff04aa05cc1878b21003e1274020824105260b1a020c9f702b209cc0204255803e095424e812b1985095600f849d0e621b443628c4d04e6330c0a0830f13ee010612a834f0d16093c1888c7319a5007e52880410066007c52a8a4f0896127c52480e1148a0b346458a528083007c52a8a4d149e127c0208a4519ca039c524404188ae0dac523804119322d8c6d98a5286d700c416682e314a5007e00f8a55149a0dac1cf8a4486d7014c04a8d030da21b143aa8d710a32291c64c8a52803f014c24e80af00660e7c5248a5506d629140c0801f19fa294c04e855e873f3bac524439d9dd62912166cd5b059a1b0a1cdc51b0a3a1d121c9c173177a0e4c3d2439984f62f4a1cbc4571ce10e5607284651bd90b7616e8d068617148c387873b0eb2110c34a842e856f0adc3d340b38f4a02cc5e1830b14f90e4e149815c87230a74739438f968619fc24e8537013202bc03487a501d6227430287bd113e089c34f866d112e2fa429c8894871b13645e2438b88ba122c2ce8df909b616e42e185c90a822d6c2fe40218c2218741a98020845318441144389822637aa1c3c43f14bd01f61a78e6b00f90e160488b3886ff16846f4437b8b220c746ac84f30a250de60218aa28297052c588436f893606041b78e68841b044c106430b861629e21bbc095093635841b9437581c62ce2091c4f9024638720ebc5b90476075a1b2c43f092e00bc3d38d491aae1b4c2dc823b0e6e0d942f4437388022f1a1b8c5a50d590dbe2c0856486db2d64591876116250dae52a8a450ec2290a0cec19d1ca90d962e9830086c70594704435f85c62a3a1aecc9b16410d6602984971676007c59e4355967a328458c434b94f6035c55f4237891208da1a4cddb19b90d065a88cff162109be0a88a8882c30a4c0b9815c80ff058420a809d01f201fa04ec26f01390cde07c85ea8237128408d4097812e1b446a9433582c60a346ba4319850e2d9a07ec5bf006a09dc3c0401b88a2006a040c0fd010102c624d80b0856709dc15942c386e20b0a11ac4c904690bbe2cd82ee81970c6406542298c4208a20fac1f519f1093e299824e826f0c1409b40c78ab2031a11ac48f04690cc60e98c4c865b2c6c0aeca7309020572178c27b01410b6e06f8d9484b3123c17886430c923682128c2cf1331078e24f844d05b5041e04981071b3106be01b866880b3016c22a81af00720964128827d1c2231940928ce080af094401c827d1c2231942e585c504a235443ad8bab00b2015c0f14329891e14ac19441258072096415381f31cea049414d856282eb035c14581748653057c2ad42ef89ba3af216ec2510072384413e8d6684ab0fc413f82dc8217092412a87aa804f00f414281f3004e36bc085422f845e15ba175cbbd1a1e0bac3a842ad8ea213c4177423384fa07cc237847514262fb41e48aa505260e6c70684e502e60ab2116c48f02ca35ca086c2330219055e0ab8d54845708b411540cb819e032c3ba41b985e213840dc41ad82861eb200dcd2b0036)) (q (ReplayFast.packedGroup 6 0x12742b0848b09b6316468d814101361b0c5de80b305260c9a01cc0010006007c25083970072014459a838708622cda028c02b0006007c00083970a4a162c2508c49090e127402889ed023631d408c8c17040a0504661809b02e61b0c2d98b4904aa1e2a028c4a104c100e6001801f00020e5c2508a4904c22932000c001000629240008b3b0072127464680330002000c00f8b391612015c028818f02a22c6202bc0010072000c00f8b39094216342318057164e277c4f189e513c202bc0948b3702b210fc0fb833080af10046b8876d0d8610fc02d8b368073000c00f803906d2000459a403980022ce2010c24d03ea0aec29a40018006007c000802100720da40d9858d094202bc5298b4d0802021c109843d16a634d4278875100b611cc23a85770aea018c36183d3077636340d38b2f1bea0a8201cc00100423bac591402196aa0006001802114a21274001801f0942163401c805700b2000452d8401010e366421e86c3177a1ccc02d8a5d00a602c202dc49d00060ab400f40599dd600e402b849d00062c146468a6480af000c00f8bff1486039c0008a4480a3000c00f858d093a112c3a88d3f008a1b8201cc003003e1274775846306d20c3402b8051013600e417586c280af00cc526405180a6100c001801f0b1a128424e8109013500e60018a4e804300e477580390056000c00f80990042026c10884f702950086001801f00720c3c0708b4b017e2d444fb89f113ea16440d98047093a025436186c5177a1ccc6b581490f4a1e9c28f843d052605cc588807d0042180c2178d4709ca074201cc003003e01442c684a1005600e41ab827f00ae14c40ce834f18920164187805b0da21b1404d83bb028206b458b813d053a0a6c6fa80f9063a087c639405b893a1e940b087a680b312740a88d5d19860e4c36140578006007c2c684a10056011c24e81db0d86015c0008369161a10041098d9f09e22c3a02bc003003e127402c8b0480730144015849d0006007c04c815301361b0c5de80570072085c02ccc8d06d22c7201cc49d0056026c3618bbd0f4a0a5c14a82930d8e1afc365871d1986000c00f84a1008e272c58289cd161605ec00c867f04f616e401c8463134a1da42f7834308ea0ae41364057893a00ac04c815301361b0c5de87a5052e0a543998cc302e6000c00f80510b1a128402385311a7e32442bb834309ca0da402c8603085e2c7c0bd805680b32cfc1098b4080af00ac04d86c70d7e1b0c39986cb0e3a19fc13d80191c6a180c01c842f13dd014624e8099164204ac6ae800119861b0c3668b1102e62ef43d2829302ba05c41c740418a7e17f201cc38107060f5c040870900de1bd410085b48007000c02881670082026404a8b5503c22cb401c812b16420b3404d8b570d961b0c3638d310f061c745de8b51068234f45e1840300a605cc149815d168605c4648827518a20d0c07980110cfe0e640fe838280730244020400380820244028816716aa059c0018b20803309ec5dc8398800705440208e110b72000c0b389f7162200640f88b42803307cc13e8a3d00720064153810a80070104028816716aa02440b389f7008202640578b2100062d4402d8453024a0b72028c16700ae34c45ab842716e22d2c019849d008201a405780870122110c59087430ec2060437d8b11013a01641f18b43165a363467e827b0b7e1b2c00480510de6081c122820880af059c5b88b4b00822d440488b21010e14dc0348057165a16fc0198cff00a6127404a8279183a35c434386cb0d861e0c5de87331ad617f40c28d3c80af11a402b4185978612fc33286030615059e1ca80408277169435540419672038c020844f09ca34c424f846502760d5459d413b9672038c02082e316710106020803308ca04ec2cc8487054e279458c8b3719fe014c584816704f2074c59384151dca0cdc6fa416799ea39c459e413b808204a6019840116762c6459b849d02a2014c1ac8d8d09421634084c6c3177a1ccc058cd9f17861394301842e8083010459c80e3166a2dc422d8485054e2cf458c8b3b13ca12846988b370006333c584404196721584071801f16322cd422d8b710996330459d401f81620104775801e811309f40f98a1306a6082a00fc01f01620c3c02085a7011204a424e8095015e2c244f28b3d164e042459d8159066204ec366848506e62cd20acc1591d8e09241a782831bea0aa4127848118e604f4173821482770cc436186cd1cc60dcc5d889db171104264f2830f0b4e121c6558d6502ce2cd426584dd09ae074c6d28c73087e2f7c59b40b18252010400f849d01622c2459e8b1903fe06046618b3b0282053c2cc84870a56156c3468b32816302240948041003e12740588109160e2c140ee81ff19862c4c64c8b0d04260b8c53441098162007c0448041008e12740848c4d04821b0c3628293177a340c4e789d3162e052413e8bed087a11ec23a8e94821302c400f8089008200ac24e80af04e609ec0c286d10d8a026c0a0830f035a0a7409d8b17163637d41a7810882770104044827304f6007c015849d0162061436886c501360c3c0d6829d028202bc0ff81c7069e02745978df50213120409d81090279071e0a08b2913d60a842cc84870a5632642ab8b3f09ba135c1098c7317be2d020d6c14113ae2ca458d89eb054207cc5f685990452) (q (ReplayFast.packedGroup 6 0x2d5406f8277050222ba092c27702322ce468e8b4b08021bf452880471cd2352c368828116221dfc0af80b30cf20b0a08ccced0b32046459a812381be31ea08cc181080216fc4d280df01b22924010c0471a92352c59b80211611027e06f805b8b3231ea029c31b0612049c2ac4021846a127c225852e803f1b4c39b8053092e10fc2158d930ba6139401786d10da61cb435f8cfb00e6044c286823b099607942f4400f803e00846c78119167a016c00782ab1665003e00f85a50042027c06c805b0302160428c8561036602bc14381a9102e089c00786d91cd22962090c0df17fd046600f84a11b6e0082084c4891a6902c606f84c6813f269400f405b8042016c00f807981ba269202dc01f0042269406f8b188043007c010839500022a22010c05b003e3bac0008a850042000454a805b003e042403c80010a320ddc155836f01622ada010c109000201e402d8251003e14dc24e8021023a04643be402180b6007c231858d1b8a312c000807904a202242508473020a09742f689a70b6211d43c68eeb015e069c4ad809f0aee1d6c34b84ed0c52172c010410589e6041472a411d811216342318dc5189611cc2508eeb033a09744d385b9023a049c19e83050d5a1aac3ad86791aee18fc34b87510bfa1a44009801d04e638a208ec58d192a37ac2768cbe823302242c684631b8a312c23984a11dd62ef43d3817312b6027c72a869704ba269c2f6875b0b620c1409380c68213000451740b18d260fcc09d405b800228c403c8001155a007c058810b0896127c297807900022784031805b156a0ddc0848a9e80b7016c00f4063860e0c4c03181b6821701942ec82d88213169c3b483eb19be099466d84751db60f346208dc71aed02c600f8463000228c408e81190ba6007c017810b092e10fc18087350e660424396823b07da02c208ec00100f22ab208cc00114620004519810b087e17940eb85ec8217000455741098d7600bc6d1405b88c602bc02d80e90b5501e600f8369003e0434000811d155e04740008a3302321464084801f153e169c04a87550e6a100c24e845700022ec463c89a5021611ec0ea81df039e352c76d82651532335c03c411d8212007c000811b9dd62a1208cc109003e00045538eeb156904362428d228213042428c801f090a000404a8a2f1cd21b443aa8d23151d042e1ba8be11bd61394262842f0246261a084c001152902ae2d483fd04c9025e66b804e811b09fc22e85a907fa013c66d866d031a2fa46498423002a005c1a8401f803e0142027c3fd1db5007e0558b2d003e025c5a1831902122ce402780db012e2d0c14681631ae611d423781af011a0c3c24e80950e161cac5eb8a51087a10fc1c881f519c608645a8401f803e013a04bc04f003e0424055849d012a19fc5ab8b2d0a32025a084cb39009e036c60d8b4a81572ce402780db051e06fc5ed8475051600f40f983c90c22094c10e8c050591023659c804f184e10045a5408b88d2097c4ac80898b1e051a027c04f1642003c588404f9672013c18789f70115013e1438b4316420aac5ab8b21008e0a1c5a1804f16720a0424e89f716960234017845116a2042401e81f304a6088410e85b90b96301405880ab1b61013e1438b4316420aac5ab8b3916420c3c22e804f0111025e200870d0165003e04b800b093a003c04bc51f093a025c11380070dd20d3207cc04714a102fe1438b10801f003c3734081985613c404081a7021a10ea052c0370496035c4ac408d809e0c3c0288089050212745a88b4b1a621d44528801d00c628f40528b2d149630e42dc808c814b34c4528849d0b7e023604686d1056d02264fb80f316a1013e028828101f22d0c187867f093a014c4fb804f091a2ebc6f2838d0b72137c6398089165a09dc2fe8ca30efa0d4c05f40898b8e0222027c9f513e2100c07c849d00a2158404a810b16960294528802f04a630e42dc80b1011a1cac027851b0e15042e5a189f7021301442b0830f0cfe27c44fa8b4b165a0acc05984cd0efe013c045c08b14a103e61438050811b1cb4017808d0162132c16b8b50814b02940ba40f3891a00fc169408b88d200dc14080d7011502fe5de8cbb04d902de396804e816310fc20b404f887e00bc023849d0d7a1b4439a8071009e2f0c0bf8d93022e0a5468540ab98d61caa02dc05b00a2007e02d8b390b22016c01c801f1621027605581e7016207aa00fc0db003e0b3c02d8591013a2d0c0b183f1051a02ac0f381eb13ee02c623a819903ea356204ec51f0b22036c24e801f059e016c200809506ae053404e89f7044e19fc38586d90dd21df414080b102e607a408e80b3165a2f6c01e825318ca11d46708324816709dc77640b1850204b400380b705260b1204ec51f003e0b3c02d809d0122294204ec3e707ee02740588b5108a20202058c02f012a02c44a28416816316e42df83bd165902764fb843d087e04845a84081894a14bc090407d8a2e29c4303405b8036000402cceeb1511015e07385911af5007e00f8369003e01446138b3880a30004548403981b60ff40ab401f9696007c00084891dd62ab200fcb4b08c637145a5401b88c61652001c44b193d00060008003003e00e459c8a510b1200ac0288b4b0802021c0708213087a2d44252805b00361b0c1f1809a80a3000c528802b003e16244f989f70a4a) (ReplayFast.packedGroup 6 0x2af400184f10ba601f201bc00f00022afc00a8df71581006e00a800f16b2042400d8059001e0c3c5c9800f145a00545d18001007229ec1a58037011500e60078a2d002a2e8c1408039173e12942788d2b08a203cc2198013003a2e6c2e9803f052609a41358ed108ea12040568d791df500fe200800f002a2e8c24e80950f4a1b4436b846d0f0e163c03e4039801e00e45c38281145a06cc213805b1736123401f8c3317ba108422e807b0c3a05b40fa83530bb634a4136405b805a16fc21f80fb082d00e60078a2d145228ac24e8015007a0a2c01c8b9f18a62e6c129805b005e10fc65880650b72172c6398417097602da032c02f19622fb42dc829308bd016e007800114f60d2c03b4039851600f40078015174613c4516858f04a634ac2288089003a34142e685128037016400a800f061e006c5c98ba3145a2ddc2c880db0072016c53d8065170e2f6c1488473173601e465c8b9e80f3003c00a8ba3087e08ca032c00f00362e4c02c8b4316ee016c53d827700ca2e7c03c8c27173501e601685bf087e35347614065801e006c1878b9300b22ddc00a8ba30b2200e45168d2b09e2114400e8065187a0dec0cc8ca90502043a02dc00f00362e4c0488b768037006c00a800f01623bac5bd401b802a003c5b7801b172d0166007805900b601e411b8b6e80f3122400a800f066a037c6d48b7a80b701641878015001e2e4c5d18a2d16ee0a342c880db02c60fc404e4059801e000402c8069006e0a9c02d8b93145a0d2c14680a908ea0e4412f81b480b700540078e570ace2e5a02cc287002a003c02c8b6916ca02c45b0405982520054007805914ee29fc0588a7a80b3085c3688015001e016402d8b59167604845aa405b801e2d3202cc72d17ae10f400a800f16b22cec5aa80df1c3500ee0b285a30a0e360a01acd630652132c33c80fc80430b8c1ca8599090e118c7758c7b0ed2005c0118deb0a26135c6ef401786260c5c09740158042000400a8a8d00762a4402d8034802b00ec01a800100422a442438599002e0f542b084db08ae0dfc20f80150326322c23c8ca70aaa1a34355816b19ae35a409f403b80022a24010c021006b003c59d800f16aa00045498e0101be00d45978a531dd62c8c73486d10e5a306c5a68bd7087e078c5a94017801e000400b8a9316aa2cec06f803514a63bac59181811cd21b5437782811aea05040e4857f18f500d6007800115262f3c5aa4017807600040108a890002005c546805b1521005e0008a91090e166426d8457083e005c5448c7b095e0aec15a87a2804300840518021006a326c59c40358042123c02c8079165a1bf45908401091e29440238e691a961b44588877f0e5a057c2958287006a2d0c2658e81016501e620081bd01f2046202ccb39004304ac676812d013e01642df8401134a037406c8b19149206040104059813e2cd201dc07f00b201e401d808f03f203545a5803f037203fc59c408f80b200ec03c808f014734745a5408f807601e402c808f1c02035a047cced165500ee02c803b03f204a201dc07f001e2d5402c8079169a399471d84571bca00fc4ff82d50ac202bc0dd8bf51b5a0ccc18184b31646060449f88db129a01b452980d9007501e602c807f0ac2003c05780a300f2380406f808f165e16fc7758b230302231445184b317e9023e03f8059014601e470082db19e2380c29640798146023c200805914a2011c08c8b2d0b7e01e46a580be80f3003c5aa805900fe1584057825919e20ba403c81b10302253a08cc00f16aa123c62d815f1a962c42051cb390146035e02c80d502562c9a06ac059023201e2051c00f1675023e02c807f001e023c0518b3b00b203642b080af01aa2fac09240a380fe016459c808f801e023c37e8b54811f035c700856708ca023a02cc00100b2049c5174059800204f4000807f001e2a4c54880a3151a01642df81811a920d7a051c5991932136c22b8dbf0a2a0ce45fa407f8ac2003c00080af0146048c5498a91131e2a240a48a2f008e046c546845706fe01640c0807f03522a0c4098d4a8237011c000898f1522003c54980af0802046c0d98d4b00fe2a0a0a4c1230002049e0938a888247028c2b0800f015e048c5aa8b3b01be0cd434781258352077445141238146048c59c8ced166a10040b48de71492011c6a582871611048e0b4828d0d1a0eb2051c00f0002028c5a18a8b168a16640918b328147000409280a3027b2a1c54480011522003c5498c99151a016e08d818100b60394517846306ca0d7a02dc0011522003c02d8a928237000408d8a908147049409480a3027a052459c8b2d16420a2c11641498292037c593413d891e04f40a48b271dd62c5a0a4ce0106c62c6209ecb3917b62cb2051c1250252028c095812d813e2c9a095c2851c0233b459a8401007a1bc46d78a4905962c22051c181036604a42478561015e2ce4596828b037a316c01e8daf14a2050405181a916220c544a586d106c205e2051c15f0352028a094c00f16aa2cbc7008b3a824b003c092807916462d547758b3a80f301640948b3900f22c62094c059013e0d7202cc001152201645424125801e00040c0812515122a4c54884870b3204a45178e690daa1bbc23184af06be11e400f8a8d09b631640a08389038504a60008127801e2a4c5078a90824b04940078b3b001e)))) (q (q (ReplayFast.packedGroup 6 0x11c2c680fe808f011c2788d4281b302545a380d9014503fe07780fd008e117472e40ef88c6049a076c02b1ab61b243b286c70d7e1b2c3c1815104f2024c66585fd0a9607042de85bb00de1ae40fd840501cf130400840db8cf6147433540b18056356c36486ef0d8e1afc36586f30f061b0c0a882790126039c076806f00e208fc1ec87250e421c8c39f86dd010a071408080b10cf6147466540b18126356c361873f02a2036c13c809308d6146c35781ef03f61d3433e8c70810b11046b5851d0a3614ec2fe85bd010902b60568095013a023c68680a2815b017c0568369016103b600480ed047e0c8410140ed94da0f62073c32b022a2f9206dcd6b0881035e088811b06d203fa05fc07d00ce0da406b408189822f62012c03302ae048c00d80250102009a048ceeb016102066ae8148804b048c04080270246024436184990a32024c01285a5025e276a048c123012614643618d6b021a0392040c49901260dcc3668d5d0122038404080ac812300fc040c9a501ce3632019c033149101fe0d18e54807712840d2869b1d2500ce001832314a1000e0408033149a1004001812300fe291401d8107012100ce001812300fe29140a88033004e00ec0488bb1017e09e401880a10d921d942a4867901b30fcc1b8407f804e000c0918d0d01dd00ce01d80910006048c01380d9006602fc018807f01b614640aa83b90b020e72019c0030246036401d8091004e2ec401980ef148a053c17886c90eca325c040c0db00ff00ec0108026807700ec03f40138942322423985931ce2017c0a3875112b604740098080807700ec069878c80072944001814d14a1017e02f80ed0035049e0978b7c81df038452640ed9dd6017c0134033806600ac52640eb845e0c7202fc1970b2e15e425480eb01da034400a8def01de381402f40ef8a0212c202fc0d1032e017c6ac40ed9de22ce2075cef10b2e065c254857708e612d459c40c59522052c5aa409b81da05640754097890a378200ac5a5068e2784167801501f5023604981511b1a1b341b9403d827e37aa016c02d007a3bac01684a3003500f601684a302ba03e401684a30b0203ca016c15d005a2d5c2c08b20805b057423d857f004e00b459c80cf1de60c3c50a8b7f07fa336c181829f012e1acc138819105bd00b6013846f005a00f406285d5190a385a01ec53708f200f40a58a90807b03bc108402d805a009c5488ba9167100b61c28a51005a009c253815d0922026c361812d019e0a7c0af80930a6e0e14528802d01361b0c0708519007a09e404c8ca5024e1f1413f8d47011a05ba0afc0e1012614dc5d08b9d07fa35ac5b38d47011a0b12096c15d172a009c1c28a51005a026c36184a70a32024c096415d89521284013415980aa009a0abc027029b363c00d41499dd603ca04fc01b013e003a09fc6230c2504f62d08487134a1da46f581d5194d039e0a880f301ce006a097c485015d04b66b58b5082571d9c66641299d56288201dc03b14a1049e049809b0f7a33ba092c099008603f2000c001136d048e0008a80824300044e1411f8002271208dc001138d046600089ae822300044e0410f80020622084c00115dd03fe00089b481fb000457a40fb800226ca07cc00115a903ce0008ac481cb000456740df80022bea06ec0011375036e0008a3e81b3000451d40d780022b8206ac001135502fe0008a38816f000456340b3800226b2058c00115b102be0008acc815b000456e40a980022baa052c00115f9028e0008af0813b000456f409580022c02048c0011481023e0008af681170004579408980022b6a03fc001146d01f60008ae480f7000456b407980022b8a03bc00115cd019e0008ae880cb00044d4405b800225d202cc0011391015e00089b080a300044de404780022be201fc00115d900f66b58b9880772b2c01340398b76073201bc5b9010e10f42f7403580862de2013c00115a1007e25b80e5003d00960008d6b0e161004579401f8f0a006e0008ac8802b034c63d400f80022b4a001c4891bc1000600a800f167a0004001809f001e00545ab400f801e2ce40018525000200945a18589091e02bc68e801b0caa286c02781ab02be00d462d8a14803700041878039003e006c528401f811200040018d1d091e14941778036803700040018d1d0036007c5b9802700b62daa013c0030a4a0004012848f05de006c2138589015e00f41458c5b04a636bc62a83db05da1ab418383051856279c03380271861007e00080031a3a1494012848f05de006c00f803d051636bc5a58b1102ee35242dc8222803f00040018d1d00362d2c02d8b2c8037000c000801b003e027c5a84039811211a408f80a4806f162462780db007a044401d825d143d007e00185250b1200042528c49061e08aa00dc003000227840078a1904562e42000c0010036000c558801518ee2ad200dc051001e0084001400f98ee000e0078001093a006c559803700062af40078001002a2b0455f805708961d4400984f1146a011c2c684a11342267c0578b7d06d211cc55d8ca90aea10041e98d9f01021df408e4003801e00040018aa9006e28d455f801515821634250846316fa0da42398abb087e0ac2001c00f000200dc51a8abf002a2b042c684a1093a025413e846317622df455d847508022fb414987a50da21b5c00f846d0f0e) (ReplayFast.packedGroup 6 0x24008801316a100460048a90801f000400480110016003c696804301e1004e0008055042600ca007c00f00020024008800b008632d4078400f8002004c0cf819b02e60024005801106f202e401a800f0a32000401a800d061e097402a80330056010c24c80f104b611442ec8dc917c6306427282c10afe15b41398cf30ed5004e00080090022002c0218a6f01e10046000805f019e062c02780ab19ae02ea007c00100862dda006c001026a04a2005cba90001002600080d3196a000406984a30016002400080d31a2a0054251813708c608e4184860f0c361e240c181948017000402e819b0179002600080d309460a8c0cf80c0800b0004231858d0f6a12a402f8deb0ed211cc082802280070e240e540018036009c0008df700090006001800f000203e40048027015e1264071814d01e60234091400981f2000c004800b004e043406f400b8012009c00080a701c900260048011004e000c00680e30015003601384cb176203cc001800f0006100c006803102550036049807700f63294144400b8002003a004c427004e000c22d800108ae04247758deb0b4a37b400b8022800700340048003004e121c00a8599193233b426d845700a6048c6df85b90b92170c29385550cf215ac05b4009804e000c26d813c8007004c00d80090a6e009c001809f0245000e00580270b32007c0448a090426000a00fc087087a37a401340138036002404880268023055c091400d804e11942cc801e80170b8c0134009801206cc01385370b32118c04f800b096e0084074400b803e009a004cc77004d001e18f8cc8800b009c25080011be2003a000c03302ae048c01580250002192c02d81110232046c02f80651ab61b2c3c180d706d2084c043800901b90006000802502ae048c019800500be03cc019815702460094002805f000e0efc01f40078066055c091802b004a00146ad86cb0f06017c003807d013632b412980b5024a2d0c01b8398800f00cc0ab8123005600940028d5b0d961e0c00380b301aa02fc1b48213010e01e4004c43d0025001e003859301dd001e0198157024600ac6ad86cb0f060b3c1098087087a094c3c48bb100260392002c059012a047c03380a31762094c04780e1042602742d280a50a5a127c08585b900c600645f18b4704ca3b9a000c157004a00040138123000a028c02f80e90f19001613c85bf0802024c04385a5087a12dc6b8821b0d961b0c36684cf099a1e0c37985fd05a219e433d853f0a7a1c2c30085af0e9a1e5c04186ad05762592000c0250066055c091802b015a356c3658783000a00041cc85b9004e00ac0568d5b0d921d9423180070afe0b9426583cf0b26023a003c127000e023c0168139079d0016028812106d2015a000c03302ae048c01280ad02a206cc13c804701da000400283af0012025401f8b430136163c1f988af02fa2242004c025015a06cc0ab85a501b212dc09380e907e62d1a003c12f095d0006019815702460094056802b1ab61b1c35f80ed04f21b2c3c180810d921d9436686c302a2024c17b8117047e01bc03a8009008a001c005804d0882081c39d873d0e8216e42dd8757073602c4275870b09861de426583cf015203ec04780010026022a002c093005609e40a88d5b0d861b2c3c186f30d8e1afc36486ef009602043b286e3000a001c0248dd70db61b7437f87150dda00340e1810f0262147c6ff82e1007202c2006c00900d60b841014005812600ac13c81511ab61b0c36587830de61b1c35f86c90dde012c04087650d9a00145db81c300de01c4006804108d6147429d85fd0b7607ec3a6801102021b6a020c0811ad6110439d873d0e12040420380b0801b101428d8d6b08821cec384810102061abc26181fb00810016049802b04f205446ad86c30d961e0c37986c70d7e1b24377804b01021d9408a86db0e221b7438087150e861d7437682e1000a01b403982ff010a00e40588405001a17f42a581fb01cd00363048d5b0d921bbc36186e30d9a1b2c0a88279001a130c1a2853f0262043c0e4400d8de600342fa820881631d3c26a874d0cf6152a042c7110a3e147428d8243080e1832039c7331ad604cc2144005800a01cc2dd84411ad614740ec404b81020bd417e823d03da012c101807305c21bfc38186eb0e8211040428d6b0392147c0874047824609e401580ad1ab61b2c3c180810de6011c17c82f5047a07b41ec8bfb0405011e1ea8123015a06cc13c80b1075e0bcc07680470f2a197c06c803f1686026c13f88b481b316940938cda808f048c056802b1ab6054405883b501da1b341d883b701b60ecc17d83d504f21b2c3c180810d921bbc3c3877b0eae011c0228007009a13ac06c85fd0b7216ec2d686b90c0e146c2618ccb099615fc3bc83cf024e023a076c46308ba03f206cc009024602b413c86790bea081c03580d8808f048c01580ad1ab61b3405883b1076e036c0a886c30dc60ed45da82fb04f21b2c3c180810126011c28d86b901ea101a040c67d0b7a17f2023c757024600ac0568d5b0d9a02c41d883b701b605441da82fb07aa1b2437786c304f2024c6b584eb01da19e433e80470102036674b81c4810305440158d5b0d861b8c1da83b1176a0bec0e0808101e9011e33c8123015a05440158d5b0d921bbc36686c30126101c35c84c3099614fc0e2811301b2)) (q (ReplayFast.packedGroup 5 0xae01c83d5134a00ac03c401580c213bc2d2801517f200b62eb8064805712b435584ab004e001403084ad005615cc1e98cd90d5900ae0138005095a11cc02c86ad19520f42013c0270065005e00b82188043005c031401f8072000c01080408037001401c802909de0504001802100360174187806d02a605140a784870b3219bc5ef8030800b000c00e800b0072008400d8069000200b40208047087e01d473d84cb003e001401f401f9aba1b0c0498e62803b00e400d801c801701ec01c4003934a00e2000c001001600e2000c001008601ec029400180a62694029801b00a2009c019809300fe1ccc29b804b061e000c0158d6b009a125473185170a3e01142c6803700d6139421785d3003e1634037801300ee118c01d86970bda1794000833f007a031a001c05300360144010804f004e00cc6ae86c90eca1bbc03380030089019e033805280070544666854909961694001407f80a61b0c03f804f0102006c01380511aba00ca040c9a500a501fe0298021134901f6244807880f7121c03cc0130ed10006075800080ef01fc000403b80760002004c009066101d6004826e80e7091c00040718012074a014c029000101be2e0800080db0024599406b97fa0002033c7b50001019661a800080c33724000405f944a000202eceab0001016e696800080b31e6c00040578186000202ac009172d014e0048b8a80a30024556404f80122db2025c009142d01260048ab2808f002459d404580122e3a021c009171901060048b18807f002459e403980122ce201bc00916bd00d60048b608063002454c402d80122cda015c0091711009e0668000804b00245c1402380122e02010c0d10001007e0d08000803b0024544401b8192000200bc4a70001004e251800080230184000400f854a0002005c097000100260048eeb001d0026000800f196e0024000800f001603840088b851436032a008ccad165900265a88011001609e400780e11696002458880010016003c1878055006600ac04c800909261df4361838b018a0282008c00f00be2d5a007c011001e2c82008c001001e002c04c8042800f050c003400b8002004400580d315390046005800f8002034c251878d13ba11d400080d30946002414f8bcd0182007402e8eb104e1002e0058a90801b00ac09540098002003c2cd800b0012033c0c5815b174900260078009001a2d2c07b8000801b003c00686890d060024187801715462834009801116e9005e0048043000100460008299195e096a006c009001e166c187800d00220004253825b1a5a1764031826718310046004800f0a56005c0088b4a802f136c2458d128023) (q (ReplayFast.packedGroup 3 0x2c00a801700b6008400d800900e200dc36480070dde00cc009803f0996086c2dc803d04ae00ec02083c304c90116002802b005a00440188035000200e40058c1d1ae2132c36486ef002a005c02d801b002600fa01cc4270009009e013803880430c3c0104043827600e2020c30f00e500a60148038807f37ac01c403d8a5a00e2005c00b00bd00ee1878224801f0c3c00740378016015201ac00b009100ce00580348047002c011402b889600e200bc5a50071004e01580130226070c0b980570c2a0992006c039005600342c084cb07122eda00ac039061e042c225801507ca0fbc00b403180fa00e2009c0130071) (ReplayFast.packedGroup 2 0xc0138005003e000400380091b321b2c3c1805d0052016c27a8017001600540368019030e16e4012803d001a00ec02c83d3078a010a006c2650676003a005c01f000e0034004c01d0005001e001801f008a008c002802b00ca17640168011006200d4000802f0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20205 : (runProg 6 (evenMask 217) (s20205,get4 s20205 0) p20205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h55 h56 h74 h85 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u56 Z2859 56)
  have u64 := (R u56 (R u55 (R u54 Z2861 54) 55) 56)
  have u40 := (R u56 (R u55 (R u54 Z2862 54) 55) 56)
  have u24 := (R u56 (R u55 (R u54 Z2863 54) 55) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s20205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4156,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z898,(R (R Z6214 u10 10) u74 74),Z898,Z898⟩,(R u37 (R u1 Z1666 1) 37),(R u56 (R u55 Z2812 55) 56)⟩,⟨⟨Z184,Z4688,Z184,Z184⟩,⟨(R u85 Z1124 85),(R (R Z6884 u10 10) u74 74),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u101 Z1901 101),(R Z3181 u64 64)⟩,⟨⟨(R u27 Z524 27),Z5093,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1378 91),(R Z7147 u40 40),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2258 108),Z3564⟩,⟨⟨Z733,Z5966,Z733,Z733⟩,⟨Z1524,(R Z7506 u24 24),Z1524,Z1524⟩,Z2439,Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4264,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z6572 u40 40),Z932,Z932⟩,Z1761,(R u121 Z2941 121)⟩,⟨⟨(R Z272 u38 38),(R Z4768 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1180,Z6935,Z1180,Z1180⟩,(R u101 Z1986 101),(R u128 Z3294 128)⟩,⟨⟨(R u108 Z609 108),Z5137,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1395 27),(R (R (R Z7194 u10 10) u40 40) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 Z2291 37),Z3614⟩,⟨⟨Z765,Z6080,Z765,Z765⟩,⟨Z1545,(R Z7771 u40 40),Z1545,Z1545⟩,Z2476,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4400,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u24 24),Z6743,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u121 Z2978 121)⟩,⟨⟨(R Z350 u69 69),(R (R Z4846 u8 8) u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1249 u120 120),Z7022,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u57 Z2074 57),Z3359⟩,⟨⟨Z671,Z5199,Z671,Z671⟩,⟨(R Z1446 u124 124),(R (R Z7239 u10 10) u74 74),(R Z1446 u124 124),(R Z1446 u124 124)⟩,Z2342,Z3656⟩,⟨⟨Z796,(R Z6139 u40 40),Z796,Z796⟩,(R u91 Z1580 91),(R Z2565 u52 52),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4504 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1035 116),Z6779,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u116 Z1860 116),Z3105⟩,⟨⟨Z396,Z5060,Z396,Z396⟩,⟨(R Z1330 u10 10),Z7085,(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2160,Z3437⟩,⟨⟨Z707,Z5481,Z707,Z707⟩,⟨Z1505,(R Z7337 u24 24),Z1505,Z1505⟩,Z2382,Z3735⟩,⟨⟨Z822,(R (R (R Z6186 u10 10) u24 24) u74 74),Z822,Z822⟩,(R (R Z1632 u24 24) u64 64),(R u116 Z2683 116),(R Z4044 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4184,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z908,Z6307,Z908,Z908⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57)⟩,⟨⟨Z189,(R Z4751 u8 8),Z189,Z189⟩,⟨Z1132,(R (R (R Z6905 u10 10) u24 24) u74 74),Z1132,Z1132⟩,(R u101 Z1935 101),(R u128 Z3196 128)⟩,⟨⟨(R u91 Z550 91),Z5101,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),(R (R (R Z7176 u10 10) u24 24) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2267 108),Z3572⟩,⟨⟨Z750,Z5994,Z750,Z750⟩,⟨Z1529,(R Z7643 u24 24),Z1529,Z1529⟩,(R u108 Z2462 108),Z3830⟩⟩,⟨⟨⟨Z35,Z4308,Z35,Z35⟩,⟨(R u27 Z941 27),(R Z6605 u40 40),(R u27 Z941 27),(R u27 Z941 27)⟩,Z1787,(R u121 Z2945 121)⟩,⟨⟨(R Z296 u69 69),(R Z4787 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1199 u119 119),Z6953,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u101 Z1999 101),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z618,Z5165,Z618,Z618⟩,⟨(R u27 Z1399 27),(R (R Z7204 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u101 Z2310 101),Z3620⟩,⟨⟨Z772,Z6111,Z772,Z772⟩,Z1549,(R u128 (R u108 Z2480 108) 128),Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4428,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1019 116),(R (R (R Z6752 u10 10) u24 24) u74 74),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1848,(R u121 Z2982 121)⟩,⟨⟨Z383,(R Z4866 u8 8),Z383,Z383⟩,⟨(R Z1253 u120 120),(R (R (R Z7041 u10 10) u24 24) u74 74),(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2112,Z3376⟩,⟨⟨Z679,Z5221,Z679,Z679⟩,⟨(R Z1472 u21 21),(R (R Z7248 u10 10) u74 74),(R Z1472 u21 21),(R Z1472 u21 21)⟩,(R Z2353 u38 38),Z3668⟩,⟨⟨(R Z801 u8 8),Z6152,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u91 Z1590 91),(R u116 Z2581 116),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z141,Z4524,Z141,Z141⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6787,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u116 (R u108 Z1864 108) 116),(R u57 Z3118 57)⟩,⟨⟨Z400,Z5065,Z400,Z400⟩,⟨(R Z1354 u74 74),Z7090,(R Z1354 u74 74),(R Z1354 u74 74)⟩,(R Z2194 u44 44),Z3449⟩,⟨⟨Z717,Z5493,Z717,Z717⟩,⟨Z1510,Z7383,Z1510,Z1510⟩,Z2401,Z3750⟩,⟨⟨Z828,(R (R Z6191 u10 10) u74 74),Z828,Z828⟩,(R u128 Z1641 128),(R (R u116 Z2696 116) u120 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4208,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z918,(R Z6370 u40 40),Z918,Z918⟩,Z1712,(R u121 Z2931 121)⟩,⟨⟨Z193,(R Z4757 u8 8),Z193,Z193⟩,⟨(R Z1147 u118 118),(R (R (R Z6909 u10 10) u40 40) u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1958,(R Z3209 u118 118)⟩,⟨⟨Z560,Z5108,Z560,Z560⟩,⟨(R u91 Z1387 91),(R (R (R Z7180 u10 10) u40 40) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R u108 Z2273 108) u124 124),Z3579⟩,⟨⟨Z755,(R (R Z6036 u10 10) u74 74),Z755,Z755⟩,⟨Z1534,(R (R Z7652 u24 24) u40 40),Z1534,Z1534⟩,(R u108 Z2468 108),Z3841⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),(R Z6719 u24 24),(R u91 Z971 91),(R u91 Z971 91)⟩,Z1799,(R u57 Z2949 57)⟩,⟨⟨(R Z322 u8 8),(R Z4804 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1232,(R (R Z6974 u24 24) u40 40),Z1232,Z1232⟩,Z2059,Z3321⟩,⟨⟨Z643,Z5177,Z643,Z643⟩,⟨(R u27 Z1403 27),(R (R Z7210 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u101 Z2317 101),Z3641⟩,⟨⟨Z776,Z6129,Z776,Z776⟩,(R u27 Z1554 27),(R u121 Z2516 121),Z3879⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4460 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,(R (R (R Z6756 u10 10) u40 40) u74 74),Z1027,Z1027⟩,(R u116 (R u108 Z1852 108) 116),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z388,(R Z4877 u8 8),Z388,Z388⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7045 u10 10) u40 40) u74 74),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R Z2138 u44 44),Z3384⟩,⟨⟨Z686,(R Z5282 u124 124),Z686,Z686⟩,⟨(R u85 Z1487 85),(R (R (R Z7257 u10 10) u40 40) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2371,Z3710⟩,⟨⟨Z809,(R (R Z6174 u10 10) u74 74),Z809,Z809⟩,(R u91 Z1597 91),(R Z2592 u118 118),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4548,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6800,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u101 Z1890 101),(R u121 Z3138 121)⟩,⟨⟨Z405,Z5071,Z405,Z405⟩,⟨(R Z1358 u74 74),(R Z7113 u24 24),(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u108 Z2201 108),Z3491⟩,⟨⟨(R Z723 u74 74),Z5805,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1514,Z7438,Z1514,Z1514⟩,Z2418,Z3760⟩,⟨⟨(R u65 Z859 65),(R (R (R Z6201 u10 10) u40 40) u74 74),(R u65 Z859 65),(R u65 Z859 65)⟩,Z1646,(R u101 (R u85 Z2745 85) 101),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z927,(R (R Z6464 u24 24) u40 40),Z927,Z927⟩,Z1736,(R u121 Z2935 121)⟩,⟨⟨Z247,(R Z4762 u8 8),Z247,Z247⟩,⟨(R (R Z1169 u21 21) u24 24),(R Z6920 u24 24),(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,(R u55 (R u37 Z1972 37) 55),(R u128 Z3241 128)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5114,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1391 91),(R (R (R Z7190 u10 10) u24 24) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2278 37),Z3596⟩,⟨⟨Z760,Z6062,Z760,Z760⟩,⟨Z1538,(R Z7733 u40 40),Z1538,Z1538⟩,(R u108 Z2472 108),Z3860⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z6734,Z985,Z985⟩,Z1815,(R u57 Z2953 57)⟩,⟨⟨Z334,(R Z4832 u8 8),Z334,Z334⟩,⟨Z1239,Z6986,Z1239,Z1239⟩,(R Z2063 u120 120),Z3341⟩,⟨⟨(R Z666 u69 69),(R Z5190 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z7230 u10 10) u24 24) u40 40) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2330,Z3651⟩,⟨⟨Z784,Z6134,Z784,Z784⟩,(R u27 Z1565 27),Z2541,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4480,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1031 116),(R Z6767 u24 24),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u116 Z1856 116),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z392,(R (R Z4901 u8 8) u124 124),Z392,Z392⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7072,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2145 108),Z3390⟩,⟨⟨Z700,Z5462,Z700,Z700⟩,⟨Z1501,(R (R Z7278 u10 10) u74 74),Z1501,Z1501⟩,Z2378,Z3718⟩,⟨⟨Z817,(R (R Z6178 u10 10) u74 74),Z817,Z817⟩,(R (R Z1628 u24 24) u64 64),(R u116 Z2630 116),(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z172,Z4644,Z172,Z172⟩,⟨(R u54 Z1114 54),(R Z6848 u40 40),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u101 Z1895 101),Z3158⟩,⟨⟨(R u65 Z450 65),Z5087,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1371 27),(R Z7137 u40 40),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2222,Z3512⟩,⟨⟨Z728,Z5954,Z728,Z728⟩,⟨Z1518,(R Z7463 u40 40),Z1518,Z1518⟩,Z2431,Z3780⟩,⟨⟨Z883,(R (R Z6209 u10 10) u74 74),Z883,Z883⟩,(R u128 Z1650 128),(R u56 (R u54 Z2768 54) 56),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z904,(R (R Z6216 u10 10) u74 74),Z904,Z904⟩,(R u37 (R u1 Z1672 1) 37),(R u56 (R u55 Z2813 55) 56)⟩,⟨⟨Z185,(R Z4700 u124 124),Z185,Z185⟩,⟨(R u85 Z1126 85),(R (R Z6901 u10 10) u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u128 Z3187 128)⟩,⟨⟨(R u27 Z531 27),Z5095,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1379 91),Z7158,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2260 108),Z3568⟩,⟨⟨Z737,Z5970,Z737,Z737⟩,⟨Z1525,(R Z7507 u24 24),Z1525,Z1525⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4268,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,Z6578,Z934,Z934⟩,Z1762,(R u121 Z2942 121)⟩,⟨⟨Z287,(R Z4773 u8 8),Z287,Z287⟩,⟨Z1182,(R Z6938 u40 40),Z1182,Z1182⟩,(R u101 Z1988 101),(R u128 Z3300 128)⟩,⟨⟨(R u108 Z610 108),Z5159,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1396 27),(R (R Z7196 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2299,Z3615⟩,⟨⟨Z768,Z6082,Z768,Z768⟩,⟨Z1546,(R Z7803 u40 40),Z1546,Z1546⟩,(R u128 Z2477 128),Z3866⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4412 u124 124),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1011 u24 24) u52 52),(R (R Z6748 u10 10) u74 74),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R (R (R Z1843 u40 40) u44 44) u52 52),(R u121 Z2979 121)⟩,⟨⟨(R Z352 u69 69),(R Z4847 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1250 u120 120),(R (R Z7037 u10 10) u74 74),(R Z1250 u120 120),(R Z1250 u120 120)⟩,Z2086,Z3372⟩,⟨⟨Z673,Z5211,Z673,Z673⟩,⟨Z1447,(R (R (R Z7240 u10 10) u40 40) u74 74),Z1447,Z1447⟩,Z2345,Z3660⟩,⟨⟨(R Z798 u8 8),Z6149,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u91 Z1584 91),(R u116 Z2570 116),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4508,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,Z6782,Z1036,Z1036⟩,(R u116 (R u108 Z1861 108) 116),(R u57 Z3106 57)⟩,⟨⟨Z397,Z5062,Z397,Z397⟩,⟨Z1344,Z7086,Z1344,Z1344⟩,(R Z2168 u74 74),Z3441⟩,⟨⟨Z711,Z5487,Z711,Z711⟩,⟨Z1507,Z7347,Z1507,Z1507⟩,Z2388,Z3742⟩,⟨⟨Z823,(R (R (R Z6187 u10 10) u24 24) u74 74),Z823,Z823⟩,Z1634,(R u116 Z2689 116),(R Z4048 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4188,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,Z6314,Z909,Z909⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57)⟩,⟨⟨Z190,(R Z4753 u8 8),Z190,Z190⟩,⟨Z1133,(R (R Z6906 u10 10) u74 74),Z1133,Z1133⟩,(R u101 Z1936 101),(R u128 Z3197 128)⟩,⟨⟨(R u91 Z554 91),Z5103,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),(R (R Z7177 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R u108 Z2270 108) u124 124),Z3574⟩,⟨⟨Z752,Z6010,Z752,Z752⟩,⟨Z1530,(R (R Z7644 u24 24) u40 40),Z1530,Z1530⟩,Z2463,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4312,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z945 27),(R Z6607 u40 40),(R u27 Z945 27),(R u27 Z945 27)⟩,Z1788,Z2946⟩,⟨⟨(R Z297 u69 69),(R Z4797 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1228,(R Z6971 u24 24),Z1228,Z1228⟩,Z2050,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z621,Z5171,Z621,Z621⟩,⟨(R u27 Z1400 27),(R (R Z7205 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2311 101),Z3632⟩,⟨⟨Z773,Z6114,Z773,Z773⟩,Z1550,(R u128 Z2481 128),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4436,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,(R (R Z6753 u10 10) u74 74),Z1021,Z1021⟩,(R u108 Z1849 108),Z2999⟩,⟨⟨Z385,(R Z4869 u8 8),Z385,Z385⟩,⟨Z1254,(R (R Z7042 u10 10) u74 74),Z1254,Z1254⟩,Z2117,Z3378⟩,⟨⟨Z680,Z5236,Z680,Z680⟩,⟨(R Z1473 u21 21),(R (R (R Z7249 u10 10) u40 40) u74 74),(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R Z2354 u38 38),Z3670⟩,⟨⟨(R Z803 u8 8),(R (R Z6169 u10 10) u74 74),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u91 Z1591 91),(R u116 Z2582 116),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z149,Z4528,Z149,Z149⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6795,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u37 Z1882 37),(R Z3129 u53 53)⟩,⟨⟨Z401,Z5066,Z401,Z401⟩,⟨Z1355,(R Z7108 u24 24),Z1355,Z1355⟩,(R Z2195 u44 44),Z3460⟩,⟨⟨(R Z718 u74 74),Z5606,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1511,(R Z7403 u40 40),Z1511,Z1511⟩,Z2403,Z3752⟩,⟨⟨Z829,(R (R Z6192 u10 10) u74 74),Z829,Z829⟩,(R u128 Z1642 128),(R (R u116 Z2697 116) u124 124),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R Z6371 u40 40),Z920,Z920⟩,Z1726,(R u121 Z2932 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4758 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1148,(R (R Z6911 u10 10) u74 74),Z1148,Z1148⟩,(R u37 Z1969 37),Z3211⟩,⟨⟨Z565,Z5109,Z565,Z565⟩,⟨(R u91 Z1388 91),(R (R Z7182 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R u108 Z2274 108) u124 124),Z3589⟩,⟨⟨Z757,Z6038,Z757,Z757⟩,⟨Z1535,(R (R Z7661 u24 24) u40 40),Z1535,Z1535⟩,(R u128 Z2469 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4344,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z977 91),Z6722,(R u91 Z977 91),(R u91 Z977 91)⟩,Z1812,(R u57 Z2950 57)⟩,⟨⟨(R Z323 u8 8),(R Z4807 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1233,(R Z6976 u24 24),Z1233,Z1233⟩,(R Z2060 u120 120),Z3322⟩,⟨⟨Z647,(R Z5180 u124 124),Z647,Z647⟩,⟨(R u27 Z1404 27),(R (R (R Z7227 u10 10) u24 24) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u101 Z2320 101),Z3642⟩,⟨⟨Z777,Z6130,Z777,Z777⟩,(R u27 Z1558 27),(R u121 Z2525 121),Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4464,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1028 116),(R (R Z6758 u10 10) u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u108 Z1853 108),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z389,(R Z4887 u8 8),Z389,Z389⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7047 u10 10) u74 74),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2140 u10 10) u44 44),Z3385⟩,⟨⟨Z687,Z5354,Z687,Z687⟩,⟨(R u85 Z1493 85),(R (R Z7259 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2374,Z3713⟩,⟨⟨Z812,(R (R Z6175 u10 10) u74 74),Z812,Z812⟩,(R u91 Z1598 91),Z2594,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4612 u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1095,Z6801,Z1095,Z1095⟩,(R u101 Z1891 101),(R u121 Z3144 121)⟩,⟨⟨Z406,Z5072,Z406,Z406⟩,⟨(R u27 Z1363 27),Z7128,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2203 108),Z3495⟩,⟨⟨Z724,Z5841,Z724,Z724⟩,⟨Z1515,(R Z7445 u40 40),Z1515,Z1515⟩,Z2427,Z3762⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z6202 u10 10) u40 40) u74 74),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u128 Z1647 128),(R u101 (R u85 Z2746 85) 101),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4244 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z6540 u40 40),Z929,Z929⟩,(R Z1737 u38 38),(R u121 Z2936 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4765 u8 8) u124 124),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z6921,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u37 Z1973 37),(R u128 Z3247 128)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5132,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z7191 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u37 Z2281 37),Z3602⟩,⟨⟨Z761,Z6066,Z761,Z761⟩,⟨Z1539,(R Z7742 u40 40),Z1539,Z1539⟩,(R u128 (R u108 Z2473 108) 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4372,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z6737,Z989,Z989⟩,Z1817,(R u57 Z2954 57)⟩,⟨⟨(R Z347 u69 69),(R Z4840 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1241,Z6995,Z1241,Z1241⟩,Z2064,Z3351⟩,⟨⟨(R Z668 u69 69),(R Z5191 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1425 91),(R (R (R Z7232 u10 10) u24 24) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2332,Z3652⟩,⟨⟨Z787,Z6135,Z787,Z787⟩,(R u27 Z1566 27),(R u54 Z2548 54),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4484,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,Z6769,Z1032,Z1032⟩,Z1857,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z393,Z4926,Z393,Z393⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7073,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2154 108),Z3401⟩,⟨⟨Z701,Z5466,Z701,Z701⟩,⟨Z1502,Z7296,Z1502,Z1502⟩,Z2379,Z3722⟩,⟨⟨Z818,(R (R Z6179 u10 10) u74 74),Z818,Z818⟩,(R Z1629 u64 64),(R Z2646 u119 119),(R Z4028 u8 8)⟩⟩,⟨⟨⟨Z176,(R Z4664 u124 124),Z176,Z176⟩,⟨(R u54 Z1115 54),(R Z6857 u40 40),(R u54 Z1115 54),(R u54 Z1115 54)⟩,(R u101 Z1896 101),(R u54 Z3166 54)⟩,⟨⟨(R Z455 u74 74),Z5088,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1372 27),Z7139,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u108 Z2253 108),Z3515⟩,⟨⟨Z729,Z5958,Z729,Z729⟩,⟨Z1519,Z7474,Z1519,Z1519⟩,Z2432,Z3784⟩,⟨⟨Z887,(R (R Z6210 u10 10) u74 74),Z887,Z887⟩,(R u128 Z1651 128),(R u54 Z2771 54),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4168,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z6274,Z905,Z905⟩,(R u37 (R u1 Z1677 1) 37),(R u56 (R u55 Z2815 55) 56)⟩,⟨⟨Z187,(R Z4724 u124 124),Z187,Z187⟩,⟨(R u85 Z1127 85),(R (R Z6902 u10 10) u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u101 Z1932 101),(R u128 Z3188 128)⟩,⟨⟨(R u91 Z544 91),Z5096,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R (R Z7173 u10 10) u74 74),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2262 108),Z3569⟩,⟨⟨Z739,Z5974,Z739,Z739⟩,⟨Z1527,(R Z7523 u40 40),Z1527,Z1527⟩,(R (R Z2458 u44 44) u64 64),Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z935,Z6580,Z935,Z935⟩,Z1763,(R u121 Z2943 121)⟩,⟨⟨(R Z294 u69 69),(R (R Z4781 u8 8) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1186 85),Z6940,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u101 Z1995 101),(R u128 Z3306 128)⟩,⟨⟨(R u108 Z611 108),(R Z5162 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1397 27),(R (R Z7197 u10 10) u74 74),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u101 Z2304 101),Z3616⟩,⟨⟨Z770,(R (R Z6102 u10 10) u74 74),Z770,Z770⟩,Z1547,(R u128 (R u108 Z2478 108) 128),Z3868⟩⟩,⟨⟨⟨Z88,Z4416,Z88,Z88⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R Z6749 u10 10) u74 74),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u108 Z1846 108),(R u121 Z2980 121)⟩,⟨⟨Z381,(R Z4853 u8 8),Z381,Z381⟩,⟨(R Z1251 u120 120),(R (R Z7038 u10 10) u74 74),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u121 Z2093 121),Z3373⟩,⟨⟨Z674,Z5214,Z674,Z674⟩,⟨(R Z1469 u21 21),(R (R Z7242 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2348,Z3661⟩,⟨⟨(R Z799 u8 8),Z6150,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u91 Z1585 91),(R u116 Z2571 116),(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1070 85),Z6783,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u108 Z1862 108),(R u57 Z3111 57)⟩,⟨⟨Z398,Z5063,Z398,Z398⟩,⟨Z1348,(R Z7087 u40 40),Z1348,Z1348⟩,Z2170,Z3443⟩,⟨⟨Z712,(R Z5491 u124 124),Z712,Z712⟩,⟨Z1508,(R Z7371 u40 40),Z1508,Z1508⟩,Z2389,Z3746⟩,⟨⟨Z826,(R (R (R Z6188 u10 10) u24 24) u74 74),Z826,Z826⟩,(R u128 Z1636 128),(R (R (R u116 Z2694 116) u120 120) u124 124),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,(R Z6320 u40 40),Z911,Z911⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2929 57)⟩,⟨⟨Z191,(R Z4754 u8 8),Z191,Z191⟩,⟨Z1135,(R (R Z6907 u10 10) u74 74),Z1135,Z1135⟩,(R u101 Z1938 101),(R u128 Z3200 128)⟩,⟨⟨(R u91 Z555 91),Z5106,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R (R Z7178 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2271 108),Z3575⟩,⟨⟨Z753,Z6030,Z753,Z753⟩,⟨Z1532,(R Z7646 u24 24),Z1532,Z1532⟩,(R u108 Z2466 108),Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4320,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z954 27),(R Z6608 u40 40),(R u27 Z954 27),(R u27 Z954 27)⟩,Z1789,(R u57 Z2947 57)⟩,⟨⟨(R Z298 u69 69),(R Z4801 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1229,(R Z6972 u24 24),Z1229,Z1229⟩,Z2052,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z640,Z5172,Z640,Z640⟩,⟨(R u27 Z1401 27),(R (R (R Z7207 u10 10) u40 40) u74 74),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2313 101),Z3633⟩,⟨⟨Z774,Z6116,Z774,Z774⟩,Z1552,(R u57 Z2490 57),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4444,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1022 116),(R (R Z6754 u10 10) u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u116 Z1850 116),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z386,(R Z4870 u8 8),Z386,Z386⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7043 u10 10) u74 74),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2122,Z3380⟩,⟨⟨Z681,Z5258,Z681,Z681⟩,⟨(R u85 Z1475 85),(R (R Z7251 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R Z2355 u38 38),Z3706⟩,⟨⟨Z805,(R (R Z6171 u10 10) u74 74),Z805,Z805⟩,(R u91 Z1592 91),(R u116 Z2583 116),(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z161,Z4532,Z161,Z161⟩,⟨(R u85 (R Z1092 u69 69) 85),Z6797,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R (R (R u37 Z1888 37) u38 38) u53 53),(R u121 Z3132 121)⟩,⟨⟨Z403,Z5067,Z403,Z403⟩,⟨(R Z1356 u74 74),(R (R Z7110 u24 24) u40 40),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u108 Z2197 108),Z3463⟩,⟨⟨(R Z720 u74 74),(R Z5677 u124 124),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1512,(R Z7424 u24 24),Z1512,Z1512⟩,Z2404,Z3756⟩,⟨⟨(R u1 Z833 1),(R (R Z6194 u10 10) u74 74),(R u1 Z833 1),(R u1 Z833 1)⟩,Z1643,(R (R (R u116 Z2698 116) u120 120) u124 124),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z6372 u40 40),Z922,Z922⟩,(R Z1734 u38 38),(R u121 Z2933 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4759 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u55 Z1167 55),(R (R Z6912 u10 10) u74 74),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u55 (R u37 Z1970 37) 55),(R Z3234 u64 64)⟩,⟨⟨Z570,(R Z5112 u124 124),Z570,Z570⟩,⟨(R u91 Z1389 91),(R (R Z7183 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R u108 Z2275 108) u124 124),Z3591⟩,⟨⟨Z758,Z6042,Z758,Z758⟩,⟨Z1536,(R (R Z7662 u24 24) u40 40),Z1536,Z1536⟩,Z2470,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4348,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z6725,(R u91 Z979 91),(R u91 Z979 91)⟩,Z1813,(R u57 Z2951 57)⟩,⟨⟨(R Z324 u8 8),(R (R Z4810 u8 8) u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1235,(R Z6977 u24 24),Z1235,Z1235⟩,(R Z2061 u120 120),Z3337⟩,⟨⟨Z656,Z5181,Z656,Z656⟩,⟨(R u91 Z1421 91),(R (R (R Z7228 u10 10) u24 24) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u101 Z2322 101),Z3644⟩,⟨⟨Z780,Z6131,Z780,Z780⟩,(R u27 Z1559 27),(R u121 Z2529 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4468,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,(R (R Z6759 u10 10) u74 74),Z1029,Z1029⟩,(R u116 Z1854 116),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z390,(R (R Z4891 u8 8) u124 124),Z390,Z390⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7048 u10 10) u74 74),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R (R Z2141 u10 10) u44 44),Z3386⟩,⟨⟨Z691,Z5432,Z691,Z691⟩,⟨Z1496,(R (R (R Z7266 u10 10) u40 40) u74 74),Z1496,Z1496⟩,Z2376,Z3715⟩,⟨⟨Z814,(R (R Z6176 u10 10) u74 74),Z814,Z814⟩,Z1606,(R Z2618 u52 52),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4616,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1112,(R Z6819 u24 24),Z1112,Z1112⟩,(R u101 Z1892 101),(R u121 Z3150 121)⟩,⟨⟨(R Z429 u10 10),Z5073,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u27 Z1364 27),(R Z7129 u40 40),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u108 Z2205 108),Z3508⟩,⟨⟨Z725,Z5883,Z725,Z725⟩,⟨Z1516,(R Z7453 u40 40),Z1516,Z1516⟩,Z2429,Z3763⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z6203 u10 10) u40 40) u74 74),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u128 Z1648 128),(R u56 (R u54 Z2764 54) 56),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4248,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z6569 u40 40),Z930,Z930⟩,Z1759,(R u121 Z2939 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4766 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),Z6926,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u55 (R u37 Z1974 37) 55),(R Z3263 u119 119)⟩,⟨⟨(R u108 Z598 108),(R Z5135 u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1393 91),(R (R Z7192 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2284 37),Z3603⟩,⟨⟨Z763,(R Z6070 u40 40),Z763,Z763⟩,⟨Z1540,(R Z7743 u40 40),Z1540,Z1540⟩,(R u108 Z2474 108),Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4376,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,(R Z6740 u40 40),Z992,Z992⟩,Z1818,(R u57 Z2956 57)⟩,⟨⟨(R Z348 u69 69),(R Z4842 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1244,Z7003,Z1244,Z1244⟩,(R u57 Z2067 57),Z3352⟩,⟨⟨(R Z669 u69 69),Z5192,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1426 91),(R (R (R Z7233 u10 10) u24 24) u74 74),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2335,Z3653⟩,⟨⟨Z790,(R Z6137 u40 40),Z790,Z790⟩,(R u27 Z1570 27),(R u54 Z2559 54),(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4488,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1033 116),Z6770,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u116 (R u108 Z1858 108) 116),(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z394,Z5057,Z394,Z394⟩,⟨Z1307,(R Z7074 u40 40),Z1307,Z1307⟩,(R u108 Z2155 108),Z3403⟩,⟨⟨Z705,Z5474,Z705,Z705⟩,⟨Z1503,Z7301,Z1503,Z1503⟩,Z2380,Z3724⟩,⟨⟨Z819,(R (R Z6180 u10 10) u74 74),Z819,Z819⟩,(R (R Z1630 u24 24) u64 64),(R u116 Z2676 116),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z178,Z4668,Z178,Z178⟩,⟨(R u85 Z1122 85),(R Z6858 u40 40),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u101 Z1898 101),(R u54 Z3175 54)⟩,⟨⟨(R u27 Z518 27),Z5089,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1374 27),Z7140,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u108 Z2254 108),Z3536⟩,⟨⟨Z731,(R (R Z5962 u10 10) u74 74),Z731,Z731⟩,⟨Z1520,(R Z7501 u24 24),Z1520,Z1520⟩,Z2433,Z3810⟩,⟨⟨Z892,(R (R Z6211 u10 10) u74 74),Z892,Z892⟩,(R u128 Z1652 128),(R u54 (R (R Z2778 u38 38) u53 53) 54),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4180 u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z906,Z6305,Z906,Z906⟩,(R u37 (R u1 Z1678 1) 37),(R u55 (R Z2832 u53 53) 55)⟩,⟨⟨Z188,(R Z4728 u124 124),Z188,Z188⟩,⟨(R u85 Z1129 85),(R (R Z6903 u10 10) u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u101 Z1933 101),Z3194⟩,⟨⟨(R u91 Z548 91),Z5100,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1381 91),(R (R Z7174 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2264 108),Z3570⟩,⟨⟨Z742,Z5976,Z742,Z742⟩,⟨Z1528,(R Z7540 u40 40),Z1528,Z1528⟩,(R (R (R Z2461 u40 40) u44 44) u64 64),Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4304 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z936,Z6582,Z936,Z936⟩,Z1765,(R u121 Z2944 121)⟩,⟨⟨(R Z295 u69 69),(R Z4782 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1188 85),Z6941,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u101 Z1997 101),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R Z612 u74 74),Z5164,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1398 27),(R (R (R Z7203 u10 10) u24 24) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u101 Z2307 101),Z3619⟩,⟨⟨Z771,(R (R Z6104 u10 10) u74 74),Z771,Z771⟩,Z1548,(R u108 Z2479 108),Z3872⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4424,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R (R Z6750 u10 10) u74 74),Z1016,Z1016⟩,(R u116 Z1847 116),(R u121 Z2981 121)⟩,⟨⟨Z382,(R Z4862 u8 8),Z382,Z382⟩,⟨(R Z1252 u120 120),(R (R Z7039 u10 10) u74 74),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u121 Z2106 121),Z3375⟩,⟨⟨Z675,Z5215,Z675,Z675⟩,⟨Z1470,(R (R Z7243 u10 10) u74 74),Z1470,Z1470⟩,(R Z2351 u38 38),Z3663⟩,⟨⟨Z800,Z6151,Z800,Z800⟩,(R u91 Z1586 91),Z2577,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z139,Z4520,Z139,Z139⟩,⟨(R u85 Z1077 85),(R Z6785 u40 40),(R u85 Z1077 85),(R u85 Z1077 85)⟩,(R u116 Z1863 116),(R u57 Z3112 57)⟩,⟨⟨Z399,Z5064,Z399,Z399⟩,⟨Z1351,Z7089,Z1351,Z1351⟩,(R Z2193 u44 44),Z3446⟩,⟨⟨Z713,Z5492,Z713,Z713⟩,⟨Z1509,(R Z7372 u40 40),Z1509,Z1509⟩,Z2392,Z3749⟩,⟨⟨Z827,(R (R Z6189 u10 10) u74 74),Z827,Z827⟩,Z1640,(R (R (R u116 Z2695 116) u120 120) u124 124),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4204,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z914,(R Z6369 u40 40),Z914,Z914⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2930 121)⟩,⟨⟨Z192,(R Z4756 u8 8),Z192,Z192⟩,⟨Z1138,(R (R Z6908 u10 10) u74 74),Z1138,Z1138⟩,(R u101 Z1940 101),Z3203⟩,⟨⟨(R u91 Z557 91),Z5107,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R (R Z7179 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R u108 Z2272 108) u124 124),Z3578⟩,⟨⟨Z754,(R (R Z6034 u10 10) u74 74),Z754,Z754⟩,⟨Z1533,(R Z7647 u24 24),Z1533,Z1533⟩,(R u128 (R u108 Z2467 108) 128),Z3839⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z967 91),(R (R Z6714 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,Z1791,(R u57 Z2948 57)⟩,⟨⟨Z300,(R Z4802 u8 8),Z300,Z300⟩,⟨Z1230,(R Z6973 u24 24),Z1230,Z1230⟩,(R Z2058 u120 120),Z3317⟩,⟨⟨Z642,Z5176,Z642,Z642⟩,⟨(R u27 Z1402 27),(R (R Z7209 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u101 Z2316 101),Z3635⟩,⟨⟨Z775,(R Z6123 u24 24),Z775,Z775⟩,Z1553,(R Z2511 u53 53),Z3876⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4452,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1026,(R (R Z6755 u10 10) u74 74),Z1026,Z1026⟩,Z1851,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z387,(R Z4874 u8 8),Z387,Z387⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z7044 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2134,Z3382⟩,⟨⟨Z685,Z5262,Z685,Z685⟩,⟨(R u85 Z1481 85),(R (R Z7252 u10 10) u74 74),(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2368,Z3708⟩,⟨⟨Z808,(R (R Z6173 u10 10) u74 74),Z808,Z808⟩,(R u91 Z1596 91),Z2587,(R Z4007 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4544 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z6798 u40 40),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u101 Z1889 101),(R u121 Z3136 121)⟩,⟨⟨Z404,(R Z5070 u124 124),Z404,Z404⟩,⟨(R Z1357 u74 74),(R Z7112 u24 24),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u108 Z2198 108),Z3472⟩,⟨⟨(R Z722 u74 74),Z5796,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1513,(R Z7428 u24 24),Z1513,Z1513⟩,Z2406,Z3757⟩,⟨⟨(R u1 Z840 1),(R (R Z6199 u10 10) u74 74),(R u1 Z840 1),(R u1 Z840 1)⟩,(R u128 Z1645 128),(R (R (R u116 Z2699 116) u120 120) u124 124),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R Z6456 u24 24),Z924,Z924⟩,(R Z1735 u38 38),(R u121 Z2934 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4761 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u55 Z1168 55),Z6917,(R u55 Z1168 55),(R u55 Z1168 55)⟩,(R u37 Z1971 37),(R u128 Z3240 128)⟩,⟨⟨Z582,Z5113,Z582,Z582⟩,⟨(R u91 Z1390 91),(R (R Z7188 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2276,Z3593⟩,⟨⟨Z759,Z6046,Z759,Z759⟩,⟨Z1537,(R Z7673 u24 24),Z1537,Z1537⟩,(R u128 Z2471 128),Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4360 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z980 91),(R (R Z6731 u10 10) u74 74),(R u91 Z980 91),(R u91 Z980 91)⟩,Z1814,(R u57 Z2952 57)⟩,⟨⟨Z326,(R Z4811 u8 8),Z326,Z326⟩,⟨Z1238,Z6982,Z1238,Z1238⟩,(R Z2062 u120 120),Z3339⟩,⟨⟨(R Z665 u69 69),Z5182,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),(R (R (R Z7229 u10 10) u24 24) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2329,Z3645⟩,⟨⟨Z783,Z6132,Z783,Z783⟩,(R u27 Z1560 27),Z2537,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4472,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1030 116),Z6764,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u108 Z1855 108),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z391,(R Z4892 u8 8),Z391,Z391⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7068,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2144 108),Z3388⟩,⟨⟨Z699,Z5441,Z699,Z699⟩,⟨Z1500,(R (R (R Z7267 u10 10) u40 40) u74 74),Z1500,Z1500⟩,Z2377,Z3716⟩,⟨⟨Z815,(R (R Z6177 u10 10) u74 74),Z815,Z815⟩,Z1618,(R u116 Z2623 116),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4640 u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u54 Z1113 54),(R Z6823 u24 24),(R u54 Z1113 54),(R u54 Z1113 54)⟩,(R u101 Z1894 101),Z3155⟩,⟨⟨(R u65 Z443 65),Z5074,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1365 27),Z7132,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2209,Z3510⟩,⟨⟨Z726,(R Z5923 u40 40),Z726,Z726⟩,⟨Z1517,(R Z7462 u40 40),Z1517,Z1517⟩,Z2430,Z3774⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z6204 u10 10) u40 40) u74 74),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1649,(R u56 (R u54 Z2766 54) 56),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z6571 u40 40),Z931,Z931⟩,Z1760,(R u121 Z2940 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4767 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1177 85),(R Z6934 u24 24),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z1985 101),(R u128 Z3293 128)⟩,⟨⟨(R u108 Z600 108),Z5136,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1394,(R (R Z7193 u10 10) u74 74),Z1394,Z1394⟩,(R u37 Z2285 37),Z3613⟩,⟨⟨Z764,Z6078,Z764,Z764⟩,⟨Z1544,(R Z7770 u40 40),Z1544,Z1544⟩,(R u128 Z2475 128),Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4380,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z6742,Z1003,Z1003⟩,Z1822,(R u121 Z2977 121)⟩,⟨⟨(R Z349 u69 69),(R Z4843 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1248,(R Z7010 u40 40),Z1248,Z1248⟩,(R u57 Z2070 57),Z3353⟩,⟨⟨(R Z670 u69 69),Z5197,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),(R (R Z7238 u10 10) u74 74),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2341,Z3654⟩,⟨⟨Z793,(R Z6138 u40 40),Z793,Z793⟩,(R u27 Z1571 27),(R u54 Z2560 54),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1034 116),(R Z6771 u40 40),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u108 Z1859 108),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z395,Z5059,Z395,Z395⟩,⟨Z1329,Z7077,Z1329,Z1329⟩,(R u108 Z2157 108),Z3432⟩,⟨⟨Z706,Z5479,Z706,Z706⟩,⟨Z1504,(R Z7333 u24 24),Z1504,Z1504⟩,Z2381,Z3733⟩,⟨⟨Z820,(R (R (R Z6185 u10 10) u24 24) u74 74),Z820,Z820⟩,(R (R Z1631 u24 24) u64 64),(R u116 Z2677 116),(R (R Z4040 u8 8) u124 124)⟩⟩,⟨⟨⟨Z182,(R Z4684 u124 124),Z182,Z182⟩,⟨(R u85 Z1123 85),Z6869,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R u101 Z1899 101),(R u54 Z3178 54)⟩,⟨⟨(R u27 Z522 27),Z5091,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R Z7146 u40 40),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2256 108),Z3563⟩,⟨⟨Z732,(R (R Z5964 u10 10) u74 74),Z732,Z732⟩,⟨Z1521,(R (R Z7504 u24 24) u40 40),Z1521,Z1521⟩,Z2435,Z3811⟩,⟨⟨Z894,(R (R Z6212 u10 10) u74 74),Z894,Z894⟩,Z1653,(R u56 (R u55 Z2811 55) 56),Z4148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20205 ok20205)
