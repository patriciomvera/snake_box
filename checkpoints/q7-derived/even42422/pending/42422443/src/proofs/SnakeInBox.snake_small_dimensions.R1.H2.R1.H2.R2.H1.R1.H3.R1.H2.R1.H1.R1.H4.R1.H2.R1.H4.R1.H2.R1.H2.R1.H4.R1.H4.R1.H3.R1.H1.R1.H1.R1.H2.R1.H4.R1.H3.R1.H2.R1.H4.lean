import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s38381 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244349) (lf 155655) (lf 155655)) (node (lf 335881) (lf 139654083887216) (lf 335881) (lf 335881)) (node (lf 663625) (lf 999913472794427443) (lf 663625) (lf 663625)) (node (lf 1639378441600868396) (lf 8191291214212866113584) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9298113868637915480104) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118984) (lf 8117414143935113560072) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8121131093)) (node (node (lf 1261038683667218452) (lf 878304193461829676) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622761) (lf 806222407751811080) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 8191291194421656813580) (lf 6241869851) (lf 6241869851)) (lf 9445872513900345131196)) (node (node (lf 121508719730829) (lf 1144050657881211000) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 1153019920830693396) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212113) (lf 8117360107336654782484) (lf 123710025212113) (lf 123710025212113)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 401453) (lf 1026913084486516764) (lf 401453) (lf 401453)) (node (lf 1925325) (lf 1153057310131617900) (lf 1925325) (lf 1925325)) (node (lf 17114734799) (lf 8707800054874742849596) (lf 17114734799) (lf 17114734799))) (node (node (lf 7600842271574514024582) (lf 13087703092) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 864788446912544936) (lf 9298023798844391161900) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241820693) (lf 8707863076682223829000) (lf 6241820693) (lf 6241820693)) (lf 974951)) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 1112518859460280328) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725987057749) (lf 8707529813608332689422) (lf 68725987057749) (lf 68725987057749)) (lf 2105473)) (node (node (lf 14966579343) (lf 109962437656616) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 1112492473865175088) (lf 1581121) (lf 1581121)) (node (lf 1843409) (lf 8191291198819703324692) (lf 1843409) (lf 1843409)) (lf 3162383))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 7305550239107557474312) (lf 14832738445) (lf 14832738445)) (node (lf 62129722499121) (lf 9445732873716808532038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801122323) (lf 16644595832) (lf 46732801122323) (lf 46732801122323)) (node (lf 846777897163571348) (lf 1026937275353301044) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967038103) (lf 7305577262904345001996) (lf 14967038103) (lf 14967038103)) (lf 17114833147)) (node (node (lf 8043618171440365453450) (lf 1080973874818842696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 1062926485121556492) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976811278492) (lf 9445525677347623534606) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889394241)) (node (node (lf 105563720745112) (lf 138550143057966) (lf 105563720745112) (lf 105563720745112)) (node (lf 141300197728433) (lf 1153057306105086000) (lf 141300197728433) (lf 141300197728433)) (node (lf 15504007335) (lf 7674692296060883664922) (lf 15504007335) (lf 15504007335)) (lf 3244315))) (node (node (node (lf 900812294652502150) (lf 3195245) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189316623) (lf 7379472340983537303592) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 6936669400828223897608) (lf 13893165199) (lf 13893165199)) (lf 111830139851395718072385586)) (node (node (lf 7822230218758660702340) (lf 878304192388087836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466519) (lf 1026937276695478344) (lf 1466519) (lf 1466519)) (node (lf 15101239449) (lf 8117360102938608271372) (lf 15101239449) (lf 15101239449)) (lf 141304224768221)) (node (node (lf 14832345243) (lf 1080987068958376032) (lf 14832345243) (lf 14832345243)) (node (lf 106115557138605) (lf 1112518859862933518) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8191345238716696985614) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751809)) (node (node (lf 3154452519) (lf 15302459464) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 1153057306910392380) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 9445723842328297963546) (lf 1925227) (lf 1925227)) (lf 3326251)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 828759099802173576) (lf 9297861658262689251352) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399367) (lf 1062963873282097232) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091565) (lf 8707854091473201627184) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863536647) (lf 10201686040) (lf 43433863536647) (lf 43433863536647)) (node (lf 11216124835161333678120) (lf 1035953269895905320) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839167571) (lf 7674737322161552801800) (lf 5839167571) (lf 5839167571)) (lf 16980582645)) (node (node (lf 10268893333) (lf 1144021519279570988) (lf 10268893333) (lf 10268893333)) (node (lf 12953526425) (lf 806241099449761800) (lf 12953526425) (lf 12953526425)) (node (lf 14967087323) (lf 8707854071681992327180) (lf 14967087323) (lf 14967087323)) (lf 9445872510601273245884)) (node (node (lf 34636696870927) (lf 131951596797976) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 891811142845382682) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 7305757411287486660628) (lf 17248821471) (lf 17248821471)) (lf 3383707))) (node (node (node (lf 1006706695) (lf 3195211) (lf 1006706695) (lf 1006706695)) (node (lf 499757) (lf 6641602571436743295004) (lf 499757) (lf 499757)) (node (lf 1925327) (lf 6493884492663606050824) (lf 1925327) (lf 1925327)) (node (lf 1144046262452797646) (lf 9445723861019995635772) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (node (lf 1080969475564863656) (lf 9371909854331165917228) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 121510330785941) (lf 5682236762817187397644) (lf 121510330785941) (lf 121510330785941)) (lf 2023655)) (node (node (lf 50031738740763) (lf 1116999922454822970) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 806225706555179020) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 7305604285601620901902) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841345)) (node (node (lf 122606218043535) (lf 131952670539816) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806208975238779568176) (lf 1112503468981616688) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504007331) (lf 9445723839029763080212) (lf 15504007331) (lf 15504007331)) (lf 3326223))) (node (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511117) (lf 9298113862040845713436) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 8707502788712033533960) (lf 5436465223) (lf 5436465223)) (node (lf 70926083956785) (lf 9445723872015111913552) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801187861) (lf 878287699444989976) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574676) (lf 9298167921729048674362) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101255893) (lf 8707529812508821061644) (lf 15101255893) (lf 15101255893)) (lf 17114816747)) (node (node (lf 33537051025429) (lf 1008922877850550356) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 1153019920293822476) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701911) (lf 8191201123528620867598) (lf 69825498701911) (lf 69825498701911)) (lf 70926084087873)) (node (node (lf 123158188507288) (lf 116560312827956) (lf 123158188507288) (lf 123158188507288)) (node (lf 17248559289) (lf 1112503469786923068) (lf 17248559289) (lf 17248559289)) (node (lf 7584145481) (lf 9445579727140221845530) (lf 7584145481) (lf 7584145481)) (lf 3440927))) (node (node (node (lf 1269899) (lf 3342701) (lf 1269899) (lf 1269899)) (node (lf 105015240155279) (lf 1026919682361688104) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 8191047997842755108872) (lf 1712209) (lf 1712209)) (lf 2007251)) (node (node (lf 5838675991) (lf 1080949681804935196) (lf 5838675991) (lf 5838675991)) (node (lf 1368215) (lf 9150666047623862812768) (lf 1368215) (lf 1368215)) (node (lf 16711950537) (lf 7305757406889440149516) (lf 16711950537) (lf 16711950537)) (lf 139105067049149)) (node (node (lf 103914386186381) (lf 126459139612774) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 806241100255068180) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161129118) (lf 9445732842930482954254) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141303419248833)) (node (node (lf 11342766215) (lf 138552693194836) (lf 11342766215) (lf 11342766215)) (node (lf 127007083520135) (lf 1112510067527876678) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941739) (lf 7305757426680649449520) (lf 1941739) (lf 1941739)) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 828759099802173576) (lf 1026943870544117784) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114362699792520) (lf 1153035865829670992) (lf 114362699792520) (lf 114362699792520)) (node (lf 8855504637150434525356) (lf 9445795912016963928112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1216014783430647814) (lf 10604339230) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849709) (lf 6862999537914772619308) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 9445624753240890982408) (lf 14295916691) (lf 14295916691)) (lf 16980549861)) (node (node (lf 10268876937) (lf 1116999921649516590) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 891811141637423112) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 9445795892225754628108) (lf 14967070931) (lf 14967070931)) (lf 14093889002893308837950)) (node (node (lf 10551960982613777367054) (lf 102265050841116) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 990890334647713818) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 8707709960891962720276) (lf 17248821471) (lf 17248821471)) (lf 3293449))) (node (node (node (lf 4764852231) (lf 3342667) (lf 4764852231) (lf 4764852231)) (node (lf 7315365933) (lf 1026915283509805084) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 8117197971152999383048) (lf 1925339) (lf 1925339)) (node (lf 1144046262184165550) (lf 8117504250012521594950) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (node (lf 1532083) (lf 1080989266438127660) (lf 1532083) (lf 1532083)) (node (lf 134705007206549) (lf 7674485122781442850828) (lf 134705007206549) (lf 134705007206549)) (lf 17249018101)) (node (node (lf 10404369013426366930962) (lf 1035935129564659776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 1112485874379390988) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 8707556835206096961550) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023743073)) (node (node (lf 12953313437) (lf 109962706092076) (lf 12953313437) (lf 12953313437)) (node (lf 11806492703664705568816) (lf 1112511165563125808) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 134156258156770) (lf 6936768489915630878746) (lf 134156258156770) (lf 134156258156770)) (lf 3277077))) (node (node (node (lf 9740205152083657170950) (lf 3211615) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 103365905588364) (lf 9298239962830412316700) (lf 103365905588364) (lf 103365905588364)) (node (lf 5302181903) (lf 6936642379230459625480) (lf 5302181903) (lf 5302181903)) (node (lf 17248952529) (lf 8707863122861712195676) (lf 17248952529) (lf 17248952529))) (node (node (lf 10182981059645553180693) (lf 954870333587488792) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 93696104730989123072213014) (lf 8855446067257749012544) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255881) (lf 7305604284502109274124) (lf 15101255881) (lf 15101255881)) (lf 16846119099)) (node (node (lf 51131384569883) (lf 1135023667417153620) (lf 51131384569883) (lf 51131384569883)) (node (lf 95509714830349899919622172) (lf 846775145766289422) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 52232909938719) (lf 8117459183229922230286) (lf 52232909938719) (lf 52232909938719)) (lf 141304359002337)) (node (node (lf 3557138473) (lf 105565599039546) (lf 3557138473) (lf 3557138473)) (node (lf 1728707) (lf 999902483382517820) (lf 1728707) (lf 1728707)) (node (lf 6912811049) (lf 8707755000186771390490) (lf 6912811049) (lf 6912811049)) (lf 3227941))) (node (node (node (lf 147337511141389) (lf 3252619) (lf 147337511141389) (lf 147337511141389)) (node (lf 12819226767) (lf 1026926279431553064) (lf 12819226767) (lf 12819226767)) (node (lf 12396716473473078771784) (lf 7305703361494888349704) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2056419)) (node (node (lf 14429659287) (lf 125357413089310) (lf 14429659287) (lf 14429659287)) (node (lf 3825639449) (lf 1080990369707851878) (lf 3825639449) (lf 3825639449)) (node (lf 1008923978503880856) (lf 8707709956493916209164) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 141304224653533)) (node (node (lf 12684861589) (lf 139653279146110) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697964) (lf 936847138716516372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332690051153) (lf 7305604288900155785236) (lf 53332690051153) (lf 53332690051153)) (lf 9482770504547611443392)) (node (node (lf 15503581351) (lf 15436906598) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 1062958371697426502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 8707709976285125509168) (lf 2056427) (lf 2056427)) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 163834346455084) (lf 6862945485923151052828) (lf 163834346455084) (lf 163834346455084)) (node (lf 181426532859982) (lf 1112518865231642718) (lf 181426532859982) (lf 181426532859982)) (node (lf 17114734827) (lf 8707755018878469062716) (lf 17114734827) (lf 17114734827))) (node (node (lf 783713206178758790) (lf 11543863340) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766697) (lf 9297969755648862617644) (lf 106114751766697) (lf 106114751766697)) (node (lf 8043744303020015894674) (lf 9445669789237164769288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547829)) (node (node (lf 10268876937) (lf 1008913530995081268) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 999897532694511624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 7305577264003856629774) (lf 16846119067) (lf 16846119067)) (lf 141304358756543)) (node (node (lf 14966579355) (lf 138548935098396) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 1153057304628690970) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474257) (lf 8191246162823429537812) (lf 141302345474257) (lf 141302345474257)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3293521) (lf 13355786375) (lf 13355786375)) (node (lf 7315267629) (lf 7084360458003596869660) (lf 7315267629) (lf 7315267629)) (node (lf 14832771277) (lf 5460875831733246869512) (lf 14832771277) (lf 14832771277)) (node (lf 7584194641) (lf 8191345269503022563398) (lf 7584194641) (lf 7584194641))) (node (node (lf 7748434236364146507923) (lf 1867971) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074901) (lf 9372062976718496792620) (lf 4094074901) (lf 4094074901)) (node (lf 12618104419007622332438) (lf 9445372553860781031436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523849851)) (node (node (lf 120409073901723) (lf 954873085252239432) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 936847138179645452) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053652125) (lf 7674638246268285353998) (lf 139103053652125) (lf 139103053652125)) (lf 70926889590881)) (node (node (lf 12953297049) (lf 136350985551916) (lf 12953297049) (lf 12953297049)) (node (lf 141300197744817) (lf 1112518862144634928) (lf 141300197744817) (lf 141300197744817)) (node (lf 16376496357) (lf 8191147086930162090010) (lf 16376496357) (lf 16376496357)) (lf 3490073))) (node (node (node (lf 756688309476966532) (lf 3514795) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129754989961356) (lf 9371720695450234617886) (lf 129754989961356) (lf 129754989961356)) (node (lf 1712335) (lf 8191020976244990836744) (lf 1712335) (lf 1712335)) (lf 141303419347121)) (node (node (lf 117110136348821) (lf 1135014318682636312) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 9150666030031676768320) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 8707556834106585333772) (lf 14430052505) (lf 14430052505)) (lf 70926889492541)) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 990890333842407438) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664121374) (lf 8117504219226196017166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358904033)) (node (node (lf 19596214312) (lf 131953878499386) (lf 19596214312) (lf 19596214312)) (node (lf 2654280) (lf 1112518862949941308) (lf 2654280) (lf 2654280)) (node (lf 8120770601) (lf 8707800036183045177370) (lf 8120770601) (lf 8120770601)) (lf 3195179))) (node (node (node (lf 774704907278172292) (lf 3506553) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 9298059825442386935848) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756680) (lf 8707655911099364409352) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1859763)) (node (node (lf 14429708439) (lf 125357413171240) (lf 14429708439) (lf 14429708439)) (node (lf 8120705081) (lf 1135043460841046136) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867118911640) (lf 8191246158425383026700) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 139104664527037)) (node (node (lf 14832607389) (lf 1117024662070427760) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 990873289868673044) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585320401457348688) (lf 9445426601454356086804) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227907)) (node (node (lf 26940786663433) (lf 131956831289446) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528713) (lf 990906273405468723) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441600868458) (lf 8191246178216592326704) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359035))))) (node (node (node (node (node (lf 17314234374) (lf 3277117) (lf 17314234374) (lf 17314234374)) (node (lf 3288670217) (lf 6346382606463792283672) (lf 3288670217) (lf 3288670217)) (node (lf 5436416009) (lf 999913478498795600) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091627) (lf 8707800048277673082928) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 1026943871617859624) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1080987069898670284) (lf 8191201120230085984264) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8121131061)) (node (node (lf 10330428896601853558792) (lf 125357413204012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416622745) (lf 1112467182413004808) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 8707800028486463782924) (lf 6376087579) (lf 6376087579)) (lf 9445872513900345000124)) (node (node (lf 8117414155484147122316) (lf 1144052856904466556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228341791) (lf 1153057304226037780) (lf 4228341791) (lf 4228341791)) (node (lf 141302345490653) (lf 8191147083631627206676) (lf 141302345490653) (lf 141302345490653)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 4094042157) (lf 9150341751067296202780) (lf 4094042157) (lf 4094042157)) (node (lf 1679499) (lf 5239505895649074839560) (lf 1679499) (lf 1679499)) (node (lf 17114734767) (lf 9445669817824467091516) (lf 17114734767) (lf 17114734767))) (node (node (lf 1204243) (lf 12483387450) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 9371810775139363586092) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12544308438262509879316) (lf 9445732839631948070920) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 974935)) (node (node (lf 17044376608787) (lf 1144021519816441908) (lf 17044376608787) (lf 17044376608787)) (node (lf 9224227824150620029082) (lf 1153019920025387016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555767837) (lf 9445399576558056931342) (lf 53332555767837) (lf 53332555767837)) (lf 70927023841401)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (node (lf 35738356260913) (lf 891811144321777712) (lf 35738356260913) (lf 35738356260913)) (node (lf 2105569) (lf 8707800032884510294036) (lf 2105569) (lf 2105569)) (lf 3211535))) (node (node (node (lf 13356032135) (lf 3490135) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 8855301932278463594524) (lf 7315365933) (lf 7315365933)) (node (lf 15906480269) (lf 7674485120582419595272) (lf 15906480269) (lf 15906480269)) (node (lf 8657969233) (lf 9445795924111591833670) (lf 8657969233) (lf 8657969233))) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675520925874) (lf 1080989266974998580) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430036119) (lf 7674512144379207122956) (lf 14430036119) (lf 14430036119)) (lf 16980599019)) (node (node (lf 8043618172539877081226) (lf 1117002671837872200) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 1062947927746248716) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298154428528259072156) (lf 7305757407988951777294) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926621089889)) (node (node (lf 123155906789528) (lf 102266661453876) (lf 123155906789528) (lf 123155906789528)) (node (lf 17248559293) (lf 891816092325429308) (lf 17248559293) (lf 17248559293)) (node (lf 15503777959) (lf 8117414153830718210074) (lf 15503777959) (lf 15503777959)) (lf 3277083))) (node (node (node (lf 900812294652502148) (lf 3244397) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3154436111) (lf 1026915284315111464) (lf 3154436111) (lf 3154436111)) (node (lf 1827023) (lf 7305604282303086018568) (lf 1827023) (lf 1827023)) (lf 2023669)) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564839) (lf 1035953272043389000) (lf 1564839) (lf 1564839)) (node (lf 16711852233) (lf 8191147079233580695564) (lf 16711852233) (lf 16711852233)) (lf 141304224768189)) (node (node (lf 86322065875085) (lf 1117015865977405536) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472885) (lf 1153019920428040206) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194702) (lf 8707854072781503954958) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224686305)) (node (node (lf 6912598055) (lf 131954818023496) (lf 6912598055) (lf 6912598055)) (node (lf 12027664488512367419398) (lf 936857586157355078) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 893035) (lf 8707863086577828479002) (lf 893035) (lf 893035)) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 1335429) (lf 1335429)) (node (lf 101166882300070) (lf 8855211858086892765208) (lf 101166882300070) (lf 101166882300070)) (node (lf 114912455614601) (lf 1062963869255565392) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590573) (lf 9445723854422925869104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43433863667727) (lf 13087473688) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124835161333661736) (lf 1080989266169692200) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839151123) (lf 8117459179931387346952) (lf 5839151123) (lf 5839151123)) (lf 16712114405)) (node (node (lf 84122774184073) (lf 878307492130979886) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 1112485874110955528) (lf 16711688377) (lf 16711688377)) (node (lf 14832853203) (lf 9445723834631716569100) (lf 14832853203) (lf 14832853203)) (lf 2089087)) (node (node (lf 52228882915343) (lf 92369446043676) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 1112497969947000858) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 7674692292762348781588) (lf 1843423) (lf 1843423)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 368653) (lf 6862963500321660567580) (lf 368653) (lf 368653)) (node (lf 1695883) (lf 6936606350433440595976) (lf 1695883) (lf 1695883)) (node (lf 1144046262452797614) (lf 8707863105269526151228) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (node (lf 434227) (lf 8855446056262632734764) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 6493893502061884063756) (lf 16443482325) (lf 16443482325)) (lf 2023639)) (node (node (lf 10404224882845128286226) (lf 1144021520219095098) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 806229005090111500) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839366271999406669852) (lf 7674539167076483022862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023808625)) (node (node (lf 122608365592719) (lf 138549740404776) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268288241712) (lf 990890336124108848) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15772442787) (lf 8707863083279293595668) (lf 15772442787) (lf 15772442787)) (lf 3391763))) (node (node (node (lf 1188972293469052934) (lf 3293533) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 130304812916909) (lf 8855401011470265925660) (lf 130304812916909) (lf 130304812916909)) (node (lf 6376005711) (lf 9445372551661757775880) (lf 6376005711) (lf 6376005711)) (node (lf 17248952557) (lf 8707863116264642429008) (lf 17248952557) (lf 17248952557))) (node (node (lf 10182836931263069331474) (lf 878300893584719896) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516153) (lf 1080989267377651770) (lf 516153) (lf 516153)) (node (lf 14430150857) (lf 9445399575458545303564) (lf 14430150857) (lf 14430150857)) (lf 17114816731)) (node (node (lf 51129237069845) (lf 125358554243156) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810925) (lf 806225706689396750) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001951) (lf 8707709957593427836942) (lf 53332690001951) (lf 53332690001951)) (lf 116061638510497148659695680)) (node (node (lf 123158188490904) (lf 15302295604) (lf 123158188490904) (lf 123158188490904)) (node (lf 17248559281) (lf 990895284127760444) (lf 17248559281) (lf 17248559281)) (node (lf 7584145449) (lf 7674737332057157451802) (lf 7584145449) (lf 7584145449)) (lf 3522847))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 7379535391378320605224) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412361) (lf 8707556831907562078216) (lf 53331750412361) (lf 53331750412361)) (lf 2007219)) (node (node (lf 2080563219) (lf 1144021518205829148) (lf 2080563219) (lf 2080563219)) (node (lf 2023591) (lf 9298240000213807661152) (lf 2023591) (lf 2023591)) (node (lf 15101141145) (lf 7674692288364302270476) (lf 15101141145) (lf 15101141145)) (lf 141304224719085)) (node (node (lf 121506572230797) (lf 131956697751664) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 1112485874916261908) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918370892693662) (lf 9445795893325266255886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171700960)) (node (node (lf 15503532199) (lf 15302656096) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489772093634) (lf 999907980940656710) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726115) (lf 7674692308155511570480) (lf 15906726115) (lf 15906726115)) (lf 3326257)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 101166882300040) (lf 9298239960631389061144) (lf 101166882300040) (lf 101166882300040)) (node (lf 745551) (lf 1153035862407045200) (lf 745551) (lf 745551)) (node (lf 9298240007368015970476) (lf 7674737350748855124028) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1216014783430770703) (lf 13087522846) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783081) (lf 7084360466799689891884) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 8117504215927661133832) (lf 14698602707) (lf 14698602707)) (lf 16980549845)) (node (node (lf 12416393365) (lf 1135014320159031342) (lf 12416393365) (lf 12416393365)) (node (lf 9150449853405299277976) (lf 1112497968739041288) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846151899) (lf 5682263785514463297550) (lf 16846151899) (lf 16846151899)) (lf 17249067259)) (node (node (lf 10671579287) (lf 109961632350236) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 1062947928685772826) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 9445579723841686962196) (lf 15101305041) (lf 15101305041)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3178833) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 8855211860285916020764) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 8190984947447971807240) (lf 1794187) (lf 1794187)) (node (lf 1144042963649282222) (lf 8191291226307494019142) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 14161191059) (lf 15033524320) (lf 14161191059) (lf 14161191059)) (node (lf 1466531) (lf 1117018063457157164) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364884) (lf 8117206980551277395980) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249018041)) (node (node (lf 10404369013426501148690) (lf 1080971125838446656) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504365) (lf 846775145632071692) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455517) (lf 9445426598155821203470) (lf 121510733455517) (lf 121510733455517)) (lf 70927023743041)) (node (node (lf 15100797085) (lf 123156845821996) (lf 15100797085) (lf 15100797085)) (node (lf 11806492703664571351088) (lf 1062946276330856496) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15839568098) (lf 7305703371390492999706) (lf 15839568098) (lf 15839568098)) (lf 3375385))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (node (lf 129754989985965) (lf 9372026939125384740892) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989263) (lf 7305577260705321746440) (lf 6375989263) (lf 6375989263)) (node (lf 17248952497) (lf 9445732885811436437596) (lf 17248952497) (lf 17248952497))) (node (node (lf 99516339658901) (lf 125357413040152) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515699) (lf 9150593972437638709312) (lf 1515699) (lf 1515699)) (node (lf 16711950551) (lf 7674539165976971395084) (lf 16711950551) (lf 16711950551)) (lf 9372081034554964132026)) (node (node (lf 33537050976269) (lf 1144030866671910996) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714816837451367415836) (lf 891811142040076302) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 69825364418591) (lf 8191246159524894654478) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002305)) (node (node (lf 160532187676712) (lf 109963645616186) (lf 160532187676712) (lf 160532187676712)) (node (lf 1859779) (lf 999902479355985980) (lf 1859779) (lf 1859779)) (node (lf 8121098313) (lf 9445624763136495632410) (lf 8121098313) (lf 8121098313)) (lf 3309861))) (node (node (node (lf 147337511141389) (lf 3375481) (lf 147337511141389) (lf 147337511141389)) (node (lf 855780697969049742) (lf 1026930677478129704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513262256791076936) (lf 7674638242969750470664) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056403)) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 1117019166726881382) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227672) (lf 9445579719443640451084) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304224653501)) (node (node (lf 14832345237) (lf 1080990367493259366) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808194401697948) (lf 1112503467102568468) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329693) (lf 7674539170375017906196) (lf 70925010329693) (lf 70925010329693)) (lf 9482761497348356702400)) (node (node (lf 8486285992611741450374) (lf 16107995248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1112518863621029958) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 9445579739234849751088) (lf 1941613) (lf 1941613)) (lf 3359031)))) (node (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 1342130966965370924) (lf 7379454319987958022172) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695949) (lf 1153043562411065438) (lf 1695949) (lf 1695949)) (node (lf 16175161519) (lf 9445624781828193304636) (lf 16175161519) (lf 16175161519))) (node (node (lf 927828394254614662) (lf 13087637548) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030833321) (lf 7084387488397454164012) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 8191345235418162102280) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 12416393353) (lf 125357413269556) (lf 12416393353) (lf 12416393353)) (node (lf 105016045559963) (lf 1062924286098300936) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 7674512145478718750734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816735)) (node (node (lf 10671546511) (lf 138549069316126) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 846773490995847216) (lf 12819226783) (lf 12819226783)) (node (lf 15101305041) (lf 8707754996888236507156) (lf 15101305041) (lf 15101305041)) (lf 3260685))) (node (node (node (lf 10134610055) (lf 3342673) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350157) (lf 7379508363183486566428) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513101) (lf 5682236760618164142088) (lf 15906513101) (lf 15906513101)) (node (lf 7584194609) (lf 8707854103567829532742) (lf 7584194609) (lf 7584194609))) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9372080991117006307372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 5682263784414951669772) (lf 14967038163) (lf 14967038163)) (lf 8389615723)) (node (node (lf 6862900449933387776138) (lf 963880284506996808) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 1112503466565697548) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344076) (lf 8117360104038119899150) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926889590849)) (node (node (lf 15100780697) (lf 138550008840236) (lf 15100780697) (lf 15100780697)) (node (lf 17248559295) (lf 1153018270220443696) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 8707655920994969059354) (lf 1892455) (lf 1892455)) (lf 3522841))) (node (node (node (lf 900803497552822404) (lf 3539297) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877965025420) (lf 6641602578033813061672) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448463) (lf 8707529810309797806088) (lf 14027448463) (lf 14027448463)) (lf 132507057660081)) (node (node (lf 6641530511650192507012) (lf 878288799225069596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 9298239982621621616704) (lf 2023609) (lf 2023609)) (node (lf 16711868569) (lf 6936768482219049484300) (lf 16711868569) (lf 16711868569)) (lf 70926889361469)) (node (node (lf 10537361557) (lf 1135024766928781398) (lf 10537361557) (lf 10537361557)) (node (lf 139101174472891) (lf 1112510063769780238) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862875) (lf 8191291195521168441358) (lf 140202833862875) (lf 140202833862875)) (lf 141304358904001)) (node (node (lf 19596214316) (lf 138550948364346) (lf 19596214316) (lf 19596214316)) (node (lf 21743960136) (lf 1153024867290284083) (lf 21743960136) (lf 21743960136)) (node (lf 1621361844068073512) (lf 9445669799132769419290) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3244331))) (node (node (node (lf 918820095354028164) (lf 3539321) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62125695688745) (lf 9371846801737359360040) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353737) (lf 9445525674049088651272) (lf 132506252353737) (lf 132506252353737)) (lf 1728691)) (node (node (lf 7895918115861830975622) (lf 1080971124227833896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 9372063014101892137072) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 8707754992490189996044) (lf 1794139) (lf 1794139)) (lf 139104664395965)) (node (node (lf 103914386137229) (lf 1135039060579942512) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592315) (lf 999897533499818004) (lf 4362592315) (lf 4362592315)) (node (lf 1585337444088922204) (lf 6936768486617095995412) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3252619)) (node (node (lf 3288670217) (lf 136354877866086) (lf 3288670217) (lf 3288670217)) (node (lf 5436416071) (lf 990906279244038224) (lf 5436416071) (lf 5436416071)) (node (lf 1639371844329750572) (lf 8707755012281399296048) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3440955))))) (node (node (node (node (node (lf 1106053) (lf 3309885) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 7379400274593406222360) (lf 97318121824393) (lf 97318121824393)) (node (lf 598025) (lf 999913474472263760) (lf 598025) (lf 598025)) (node (lf 139104396091621) (lf 9445669811227397324848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (node (lf 11216124826914795126824) (lf 8855446054063609479208) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069898670280) (lf 8707709954294892953608) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389566549)) (node (node (lf 1261038683667218440) (lf 1035935128222482476) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622837) (lf 1112470480947937288) (lf 16711622837) (lf 16711622837)) (node (lf 6107586587) (lf 9445669791436188024844) (lf 6107586587) (lf 6107586587)) (lf 9445872513899808129212)) (node (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 806241100657721370) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 8707655917696434176020) (lf 15101321437) (lf 15101321437)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 9297915703657241051164) (lf 3288702989) (lf 3288702989)) (node (lf 1695939) (lf 5460866824533992112136) (lf 1695939) (lf 1695939)) (node (lf 17114685615) (lf 8191345264005464424508) (lf 17114685615) (lf 17114685615))) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880044) (lf 1026930677746565164) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804051) (lf 9445795890026731372552) (lf 14832804051) (lf 14832804051)) (lf 2040055)) (node (node (lf 32437673631771) (lf 900827140340645946) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 1153057303420731400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057693) (lf 6493947546356924235790) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841393)) (node (node (lf 105014032031887) (lf 123156577386536) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222010417) (lf 1112497971423395888) (lf 35738222010417) (lf 35738222010417)) (node (lf 17248821457) (lf 9445669795834234535956) (lf 17248821457) (lf 17248821457)) (lf 3244303))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 1026930676672823324) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472298815628) (lf 8117206978352254140424) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8657969201) (lf 8191345275000580702288) (lf 8657969201) (lf 8657969201))) (node (node (lf 46731190542357) (lf 17046790270) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 1135032462503542836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 8117234002149041668108) (lf 122609976631495) (lf 122609976631495)) (lf 16980599003)) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 1062926485860220940) (lf 35738221912093) (lf 35738221912093)) (node (lf 9298167940976408625308) (lf 7674692289463813898254) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926621089857)) (node (node (lf 1008911880251736216) (lf 105565196386356) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 12953526449) (lf 1112497972228702268) (lf 12953526449) (lf 12953526449)) (node (lf 1108012517094375590) (lf 8191201130125690634266) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293467))) (node (node (node (lf 1155211) (lf 3260781) (lf 1155211) (lf 1155211)) (node (lf 97318524477583) (lf 8855211866882985787432) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 7674539163777948139528) (lf 14966972559) (lf 14966972559)) (lf 2056437)) (node (node (lf 7822230220957885309060) (lf 963877533110681628) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564823) (lf 1080989268317175880) (lf 1564823) (lf 1564823)) (node (lf 14295834777) (lf 8707655913298387664908) (lf 14295834777) (lf 14295834777)) (lf 139105067180253)) (node (node (lf 103914386186389) (lf 1135030264486920288) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557073053) (lf 1153057303823384590) (lf 106115557073053) (lf 106115557073053)) (node (lf 8265145767599913156766) (lf 9445723835731228196878) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224686273)) (node (node (lf 11342766243) (lf 15302557780) (lf 11342766243) (lf 11342766243)) (node (lf 12027736546106405347334) (lf 1112503470458011718) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 876643) (lf 9445732849527552720922) (lf 876643) (lf 876643)) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 96768366002312) (lf 7379508360984463310872) (lf 96768366002312) (lf 96768366002312)) (node (lf 13490512009) (lf 1112518864292118608) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167116) (lf 8707863098672456384560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1215997190170861574) (lf 10470121500) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318524526761) (lf 1117018063188721704) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 8191246156226359771144) (lf 14430150867) (lf 14430150867)) (lf 16712114389)) (node (node (lf 10268893321) (lf 125357413220398) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 846775145363636232) (lf 12416524441) (lf 12416524441)) (node (lf 16846135515) (lf 8707863078881247084556) (lf 16846135515) (lf 16846135515)) (lf 14093889002893577470014)) (node (node (lf 52228882882575) (lf 94568469331996) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575611) (lf 936847139119169562) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490641) (lf 8117414150532183326740) (lf 141302345490641) (lf 141302345490641)) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3260747) (lf 1543626759) (lf 1543626759)) (node (lf 892973) (lf 7084324429206577840156) (lf 892973) (lf 892973)) (node (lf 1794243) (lf 7305541231908302716936) (lf 1794243) (lf 1794243)) (node (lf 1080992568866095278) (lf 9445732868219250393148) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 82814444134824463330082835) (lf 14228217940) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 483379) (lf 9298167914032467279916) (lf 483379) (lf 483379)) (node (lf 14832803989) (lf 6936615359831718608908) (lf 14832803989) (lf 14832803989)) (lf 2039929)) (node (node (lf 10404368998033204142098) (lf 900827140743299136) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 1112473779751305228) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 8117261024846317568014) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808609)) (node (node (lf 8191210140077751713934) (lf 95669054717996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 1112510066051481648) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8634112179769926238370) (lf 9445732846229017837588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3178773))) (node (node (node (lf 1188989885655097350) (lf 3342685) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 130304007577741) (lf 8855446047466539712540) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 5682263782215928414216) (lf 5436465167) (lf 5436465167)) (node (lf 16175177937) (lf 9445732879214366670928) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182981046451145187346) (lf 878307490654584856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 466967) (lf 1135032462906196026) (lf 466967) (lf 466967)) (node (lf 16711868629) (lf 6493947545257412608012) (lf 16711868629) (lf 16711868629)) (lf 17114816699)) (node (node (lf 33537051025421) (lf 1080980471888609364) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 806229005224329230) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689936415) (lf 9445579720543152078862) (lf 53332689936415) (lf 53332689936415)) (lf 141304359002361)) (node (node (lf 15235080355) (lf 131953475846196) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 1112510066856788028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121016393) (lf 8117459189826991996954) (lf 8121016393) (lf 8121016393)) (lf 3178789))) (node (node (node (lf 17985404941) (lf 3359091) (lf 17985404941) (lf 17985404941)) (node (lf 11879702671) (lf 1026922980896620584) (lf 11879702671) (lf 11879702671)) (node (lf 62128917192783) (lf 9445426594857286320136) (lf 62128917192783) (lf 62128917192783)) (lf 2056439)) (node (node (lf 5838725143) (lf 878300893987373086) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 9372026976508780085344) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950489) (lf 8117414146134136815628) (lf 16711950489) (lf 16711950489)) (lf 141304224719069)) (node (node (lf 121508719730843) (lf 136354744262776) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 846775146168942612) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371950412022486253726) (lf 6493947549655459119124) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171569856)) (node (node (lf 15503515811) (lf 131956428636256) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1062958370958917683) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 8117414165925346115632) (lf 16846266603) (lf 16846266603)) (lf 3375413)))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 1204363) (lf 1204363)) (node (lf 7181131823) (lf 9297870667660967264284) (lf 7181131823) (lf 7181131823)) (node (lf 876623) (lf 1062970470351863900) (lf 876623) (lf 876623)) (node (lf 9298226494919463764140) (lf 8117459208518689669180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9961593105864873598982) (lf 11275427880) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 1026919682630123564) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 8191291192222633558024) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 1253525) (lf 900827139937992756) (lf 1253525) (lf 1253525)) (node (lf 1531963) (lf 936847137911209992) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 6493920524759159963662) (lf 14967070875) (lf 14967070875)) (lf 17249067231)) (node (node (lf 10671579279) (lf 15302098972) (lf 10671579279) (lf 10671579279)) (node (lf 12819325103) (lf 1112518860668239898) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 7674737328758622568468) (lf 17248821469) (lf 17248821469)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3211601) (lf 10134560903) (lf 10134560903)) (node (lf 4094042157) (lf 9297933718055750565916) (lf 4094042157) (lf 4094042157)) (node (lf 1925259) (lf 8707493781512778776584) (lf 1925259) (lf 1925259)) (node (lf 1974385) (lf 8707800060372300988486) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (node (lf 1466515) (lf 9298239971626505338924) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 8190993956846249820172) (lf 1761367) (lf 1761367)) (lf 1153058410315284664)) (node (node (lf 102815008792731) (lf 1116999922857476160) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 891811141905858572) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 6936768483318561112078) (lf 139103053766813) (lf 139103053766813)) (lf 70927023611969)) (node (node (lf 12953313433) (lf 15302230060) (lf 12953313433) (lf 12953313433)) (node (lf 12953575613) (lf 1062947930162167856) (lf 12953575613) (lf 12953575613)) (node (lf 16376439010) (lf 7674638252865355120666) (lf 16376439010) (lf 16376439010)) (lf 3408153))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (node (lf 129754184654988) (lf 7895981169550786134046) (lf 129754184654988) (lf 129754184654988)) (node (lf 14027448519) (lf 7674512142180183867400) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 9445795936206219739228) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525703317) (lf 1080971123154092056) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 9371954901322555981888) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 8117261023746805940236) (lf 15101255833) (lf 15101255833)) (lf 2072701)) (node (node (lf 51129237020685) (lf 125358688460886) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899516968988) (lf 936847138313863182) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664186958) (lf 8707754993589701623822) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358969585)) (node (node (lf 160532187676712) (lf 123157785346106) (lf 160532187676712) (lf 160532187676712)) (node (lf 21743960136) (lf 1112511166368432188) (lf 21743960136) (lf 21743960136)) (node (lf 8121098281) (lf 8117504225823265783834) (lf 8121098281) (lf 8121098281)) (lf 3326245))) (node (node (node (lf 95118293049477) (lf 3424633) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8855337967672552390696) (lf 1450033) (lf 1450033)) (node (lf 1513271052884099144) (lf 8117360100739585015816) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2056371)) (node (node (lf 14429642899) (lf 1144021518340046878) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 1117024664285020272) (lf 4362543145) (lf 4362543145)) (node (lf 1117010369560772760) (lf 7674737324360576057356) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304224522429)) (node (node (lf 12684861581) (lf 1117019164512288870) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 990873288056397844) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329681) (lf 8117261028144852451348) (lf 70925010329681) (lf 70925010329681)) (lf 3162371)) (node (node (lf 1384489) (lf 16644866168) (lf 1384489) (lf 1384489)) (node (lf 5436416071) (lf 1153030368271532102) (lf 5436416071) (lf 5436416071)) (node (lf 68727060930667) (lf 7674737344151785357360) (lf 68727060930667) (lf 68727060930667)) (lf 3408183)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 163834346553388) (lf 7822176177757792567324) (lf 163834346553388) (lf 163834346553388)) (node (lf 1679555) (lf 1153057309192093790) (lf 1679555) (lf 1679555)) (node (lf 17114734823) (lf 8117504244514963456060) (lf 17114734823) (lf 17114734823))) (node (node (lf 927837190347636870) (lf 11678081070) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132504104607917) (lf 9297996777246626889772) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241820755) (lf 8707854069482969071624) (lf 6241820755) (lf 6241820755)) (lf 991351)) (node (node (lf 1253513) (lf 1080971125033140276) (lf 1253513) (lf 1253513)) (node (lf 138001394393243) (lf 1062947927477813256) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 8117234003248553295886) (lf 1810525) (lf 1810525)) (lf 17114587327)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 846775148047990832) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 9445624759837960749076) (lf 17248821469) (lf 17248821469)) (lf 3293453))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 59927477755949) (lf 7084387479601361141788) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027432077) (lf 6493893499862860808200) (lf 14027432077) (lf 14027432077)) (node (lf 70926084186193) (lf 9445723866517553774662) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 29138736029715) (lf 16107266160) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916265447573) (lf 7084387492795500675124) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134471) (lf 6493920523659648335884) (lf 14430134471) (lf 14430134471)) (lf 8389615675)) (node (node (lf 8043492070650799079562) (lf 1008916280780783688) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 990890333708189708) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265136760400524181660) (lf 8191147080333092323342) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926889525345)) (node (node (lf 15101075613) (lf 139649520484396) (lf 15101075613) (lf 15101075613)) (node (lf 12953559225) (lf 1153019922709741616) (lf 12953559225) (lf 12953559225)) (node (lf 6913024071) (lf 9445525683944693301274) (lf 6913024071) (lf 6913024071)) (lf 3162395))) (node (node (node (lf 900812293645844612) (lf 3309929) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 6862963506918730334248) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 9445399573259522048008) (lf 14966972615) (lf 14966972615)) (lf 141303419117745)) (node (node (lf 7822122132367603810436) (lf 878296495806578716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 9372026958916594040896) (lf 1564851) (lf 1564851)) (node (lf 15101239497) (lf 7305703363693911605260) (lf 15101239497) (lf 15101239497)) (lf 68726792364093)) (node (node (lf 10537361549) (lf 1144031966183538774) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 999897533097164814) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862863) (lf 8707800029585975410702) (lf 140202833862863) (lf 140202833862863)) (lf 141304358772929)) (node (node (lf 160532187676712) (lf 15302393920) (lf 160532187676712) (lf 160532187676712)) (node (lf 2654292) (lf 1153024870713393212) (lf 2654292) (lf 2654292)) (node (lf 1621357445350228008) (lf 8191345245313766752282) (lf 1621357445350228008) (lf 1621357445350228008)) (lf 3260715))) (node (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446959) (lf 8265096200508301541416) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855446076609906966728) (lf 7305757404690416893960) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 1135014319756378152) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 806221308240166920) (lf 8120639513) (lf 8120639513)) (node (lf 6376104027) (lf 9445624755439914237964) (lf 6376104027) (lf 6376104027)) (lf 139104127525053)) (node (node (lf 121506572181645) (lf 1144046259834699888) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 1062947928283119636) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088922192) (lf 7305703368091958116372) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3293443)) (node (node (lf 401449) (lf 136355548954736) (lf 401449) (lf 401449)) (node (lf 44535120453641) (lf 990906275217506384) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314407980) (lf 9445624775231123537968) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3178813))))) (node (node (node (node (node (lf 1138821) (lf 3326269) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 8855139800492854706200) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436416009) (lf 1062963868517138483) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823917) (lf 8191345257408394657840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789794823) (lf 3309953) (lf 43432789794823) (lf 43432789794823)) (node (lf 11216124835161333678124) (lf 9298167911833444024360) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069898653896) (lf 9445579717244617195528) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8389566517)) (node (node (lf 1261038683667202056) (lf 1116999921515298860) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526441) (lf 806229004821676040) (lf 12953526441) (lf 12953526441)) (node (lf 8255135771) (lf 8191345237617185357836) (lf 8255135771) (lf 8255135771)) (lf 9335178535360133824700)) (node (node (lf 17044242358287) (lf 109961363914776) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 1112485875318915098) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 9445525680646158417940) (lf 15101321425) (lf 15101321425)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 9371702679952213475356) (lf 7315267629) (lf 7315267629)) (node (lf 1794255) (lf 5682227753418909384712) (lf 1794255) (lf 1794255)) (node (lf 17114652847) (lf 8707854098070271393852) (lf 17114652847) (lf 17114652847))) (node (node (lf 1812111379) (lf 12886040640) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880040) (lf 8265105209906579554348) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295916693) (lf 5460875833932270125068) (lf 14295916693) (lf 14295916693)) (lf 2089207)) (node (node (lf 32437673615379) (lf 1080971125435793466) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126004372998078618) (lf 806222408020246540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718556701) (lf 6936669404126758780942) (lf 68725718556701) (lf 68725718556701)) (lf 70927023841377)) (node (node (lf 122606218076303) (lf 15302197288) (lf 122606218076303) (lf 122606218076303)) (node (lf 70922862567473) (lf 936847140595564592) (lf 70922862567473) (lf 70922862567473)) (node (lf 15504023779) (lf 8707854076080038838292) (lf 15504023779) (lf 15504023779)) (lf 3260687))) (node (node (node (lf 22541666164743) (lf 3195229) (lf 22541666164743) (lf 22541666164743)) (node (lf 59927477723149) (lf 8855392004271011168284) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 8190993954647226564616) (lf 1695823) (lf 1695823)) (node (lf 7583965233) (lf 8707854109065387671632) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 9298239976024551850036) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 8191020978444014092300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980598971)) (node (node (lf 15944730714125) (lf 963886881576763476) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 1112518859728715788) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 8117414147233648443406) (lf 1826911) (lf 1826911)) (lf 70926620958785)) (node (node (lf 123158188507292) (lf 109963242962996) (lf 123158188507292) (lf 123158188507292)) (node (lf 141300197695665) (lf 936852088599216188) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121098343) (lf 8707709964190497603610) (lf 8121098343) (lf 8121098343)) (lf 3326235))) (node (node (node (lf 1171595) (lf 3309933) (lf 1171595) (lf 1171595)) (node (lf 11879702695) (lf 9297933724652820332584) (lf 11879702695) (lf 11879702695)) (node (lf 1695887) (lf 8117261021547782684680) (lf 1695887) (lf 1695887)) (lf 2007267)) (node (node (lf 2080579607) (lf 125357413072924) (lf 2080579607) (lf 2080579607)) (node (lf 2023615) (lf 1117018065336205384) (lf 2023615) (lf 2023615)) (node (lf 16711852185) (lf 9445525676248111906828) (lf 16711852185) (lf 16711852185)) (lf 139105067180221)) (node (node (lf 121506572230805) (lf 1144037463741677664) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472877) (lf 806229005626982420) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194654) (lf 8707863079980758712334) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956250817)) (node (node (lf 11745435815) (lf 131955623329876) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504854511622) (lf 990900781685899334) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1007723) (lf 9445795899922336022554) (lf 1007723) (lf 1007723)) (lf 3244337)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 101166412513416) (lf 8265042148516679974936) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027399305) (lf 1153035862406725683) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368016167084) (lf 9445732861622180626480) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1216014782356905990) (lf 13087506460) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783085) (lf 9298239969427482083368) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 8707754990291166740488) (lf 14698586323) (lf 14698586323)) (lf 16712114357)) (node (node (lf 1253527) (lf 1080971124630487086) (lf 1253527) (lf 1253527)) (node (lf 16711622825) (lf 1112492471180820488) (lf 16711622825) (lf 16711622825)) (node (lf 14832853147) (lf 9445732841830971326476) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 52231030431759) (lf 98966515908636) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575599) (lf 1112503467505221658) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 8191201126827155750932) (lf 15101321425) (lf 15101321425)) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3293515) (lf 2617368583) (lf 2617368583)) (node (lf 4094009357) (lf 8264916049926136627228) (lf 4094009357) (lf 4094009357)) (node (lf 1925315) (lf 7674476113383164837896) (lf 1925315) (lf 1925315)) (node (lf 1144046262452601006) (lf 9445795918614033694780) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 9371954890327439704108) (lf 1482931) (lf 1482931)) (node (lf 16443416725) (lf 7305550241306580729868) (lf 16443416725) (lf 16443416725)) (lf 13872528070710259515448)) (node (node (lf 10404369013426501156891) (lf 125357413367872) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 806241099718197260) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 8191048001141289992206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023808577)) (node (node (lf 10671595673) (lf 102266124582956) (lf 10671595673) (lf 10671595673)) (node (lf 11806492703664705601584) (lf 999897535378866224) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 134156258156770) (lf 9445795896623801139220) (lf 134156258156770) (lf 134156258156770)) (lf 3227925))) (node (node (node (lf 1188989886728839174) (lf 3162463) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 130304812884109) (lf 1080989265364385820) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989319) (lf 6493920521460625080328) (lf 6375989319) (lf 6375989319)) (node (lf 16175177905) (lf 9445795929609149972560) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182981059645553156114) (lf 900827138058944536) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 516119) (lf 1026943873228472384) (lf 516119) (lf 516119)) (node (lf 14430150809) (lf 6936669403027247153164) (lf 14430150809) (lf 14430150809)) (lf 16846250171)) (node (node (lf 51129237069837) (lf 1117009268907638868) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 1112485874513608718) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701855) (lf 7674737325460087685134) (lf 69825498701855) (lf 69825498701855)) (lf 141304359002353)) (node (node (lf 124256760676515) (lf 138550545711156) (lf 124256760676515) (lf 124256760676515)) (node (lf 1630403) (lf 999902477677985843) (lf 1630403) (lf 1630403)) (node (lf 8121016361) (lf 8191246166121964421146) (lf 8121016361) (lf 8121016361)) (lf 3195173))) (node (node (node (lf 17985536013) (lf 3506547) (lf 17985536013) (lf 17985536013)) (node (lf 11745419407) (lf 7379562412976084877352) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192777) (lf 6936768480020026228744) (lf 62128917192777) (lf 62128917192777)) (lf 2023635)) (node (node (lf 10671562903) (lf 954870333990141982) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 9372063005305799114848) (lf 4362543157) (lf 4362543157)) (node (lf 16711753881) (lf 8191201122429109239820) (lf 16711753881) (lf 16711753881)) (lf 141304224719037)) (node (node (lf 10537312397) (lf 138553767518332) (lf 10537312397) (lf 10537312397)) (node (lf 7084401006900703232156) (lf 891811142442729492) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 6936669407425293664276) (lf 1843297) (lf 1843297)) (lf 9482770506746634698944)) (node (node (lf 11745419399) (lf 138553498501216) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 1062958375723958342) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925347) (lf 8191201142220318539824) (lf 1925347) (lf 1925347)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 163831125229612) (lf 6346436651858344083484) (lf 163831125229612) (lf 163831125229612)) (node (lf 876635) (lf 1153042462899437660) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 8191246184813662093372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911367) (lf 13087604776) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607919) (lf 8855247897879028072492) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 8707800026287440527368) (lf 14698569875) (lf 14698569875)) (lf 16443547861)) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124059) (lf 1112503466297262088) (lf 4094124059) (lf 4094124059)) (node (lf 14698569883) (lf 6936642382528994508814) (lf 14698569883) (lf 14698569883)) (lf 17249067199)) (node (node (lf 12819095707) (lf 131951865233436) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 1153019921233346586) (lf 12819325087) (lf 12819325087)) (node (lf 1843421) (lf 8117459186528457113620) (lf 1843421) (lf 1843421)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3244369) (lf 11208302727) (lf 11208302727)) (node (lf 3288702989) (lf 6862999529118679597084) (lf 3288702989) (lf 3288702989)) (node (lf 8634058124478226382986) (lf 9445363544462503018504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657969261) (lf 9445669823322025230406) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161240211) (lf 1867915) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8707502790911056789516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056315)) (node (node (lf 120407194837147) (lf 1135014321366990912) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 1112497969007476748) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 7305703364793423233038) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590897)) (node (node (lf 15101075615) (lf 131952938975276) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 1062946277069520944) (lf 12953575601) (lf 12953575601)) (node (lf 134156258156770) (lf 8117360110635189665818) (lf 134156258156770) (lf 134156258156770)) (lf 3424537))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 8264916051025648255006) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14966989007) (lf 8117233999950018412552) (lf 14966989007) (lf 14966989007)) (node (lf 141303419347153) (lf 9445795937305731367006) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 117110136316053) (lf 1116999920173121560) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 1135032463308849216) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 8191048000041778364428) (lf 16711868617) (lf 16711868617)) (lf 70926889492573)) (node (node (lf 51131384569877) (lf 1080981571400237142) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187765) (lf 1112503466699915278) (lf 106115557187765) (lf 106115557187765)) (node (lf 105784551419033653416149022) (lf 9445624756539425865742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358969537)) (node (node (lf 19596148776) (lf 15302344762) (lf 19596148776) (lf 19596148776)) (node (lf 21743960136) (lf 1062952878165819452) (lf 21743960136) (lf 21743960136)) (node (lf 7583899689) (lf 8191291202118238208026) (lf 7583899689) (lf 7583899689)) (lf 3162411))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688749) (lf 9150485872852442087464) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756686) (lf 8191147077034557440008) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795)) (node (node (lf 10671546503) (lf 878296496611885096) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 1135039062794535024) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253129368) (lf 8117459182130410602508) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 139104664527069)) (node (node (lf 14832345229) (lf 1135033563021803622) (lf 14832345229) (lf 14832345229)) (node (lf 9298010295745849426076) (lf 990890334245060628) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 70925010313297) (lf 8707556838504631844884) (lf 70925010313297) (lf 70925010313297)) (lf 3195139)) (node (node (lf 2751782921) (lf 16913301628) (lf 2751782921) (lf 2751782921)) (node (lf 598087) (lf 1153057307581481030) (lf 598087) (lf 598087)) (node (lf 68726792478765) (lf 8117459201921619902512) (lf 68726792478765) (lf 68726792478765)) (lf 3424567)))) (node (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 8264898035527627112476) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 1153051258992459884) (lf 1794253) (lf 1794253)) (node (lf 16175128751) (lf 8191291220809935880252) (lf 16175128751) (lf 16175128751))) (node (node (lf 927837191354310794) (lf 13087653934) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 132504104607913) (lf 9150449846254446313516) (lf 132504104607913) (lf 132504104607913)) (node (lf 7852499029) (lf 9445723832432693313544) (lf 7852499029) (lf 7852499029)) (lf 1040503)) (node (node (lf 1515673) (lf 1116999922052169780) (lf 1515673) (lf 1515673)) (node (lf 855787295844221082) (lf 1062924286836965384) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057755) (lf 8191020979543525720078) (lf 68725987057755) (lf 68725987057755)) (lf 9445881521099733975230)) (node (node (lf 12819095695) (lf 102265856147496) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 846773494955343920) (lf 17114325151) (lf 17114325151)) (node (lf 17248821457) (lf 8117504222524730900500) (lf 17248821457) (lf 17248821457)) (lf 3326221))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 1026922980091314204) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 6936615357632695353352) (lf 15906611405) (lf 15906611405)) (node (lf 70926084186161) (lf 8707863110767084290118) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 46730922074131) (lf 16107724912) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460757) (lf 8265042163909842763828) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038151) (lf 6936642381429482881036) (lf 14967038151) (lf 14967038151)) (lf 8523833403)) (node (node (lf 8043618172539944263818) (lf 125357748936776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977645) (lf 999897532962947084) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811344028) (lf 8707655914397899292686) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889525313)) (node (node (lf 15101075609) (lf 109962840309806) (lf 15101075609) (lf 15101075609)) (node (lf 12953559217) (lf 1153018270221000752) (lf 12953559217) (lf 12953559217)) (node (lf 15504007367) (lf 7305757414586021543962) (lf 15504007367) (lf 15504007367)) (lf 3195163))) (node (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719375) (lf 7084324435803647606824) (lf 3288719375) (lf 3288719375)) (node (lf 1695943) (lf 6493947543058389352456) (lf 1695943) (lf 1695943)) (lf 1153054011597390000)) (node (node (lf 7822230220957885309074) (lf 878300893853155356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 9372062987713613070400) (lf 1466535) (lf 1466535)) (node (lf 16711950549) (lf 7674638245168773726220) (lf 16711950549) (lf 16711950549)) (lf 141304224768237)) (node (node (lf 12684861595) (lf 125359359549536) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 1062947927880466446) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862815) (lf 9445669792535699652622) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751857)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1153024867290767420) (lf 1630279) (lf 1630279)) (node (lf 1621361844067827752) (lf 8707854079378573721626) (lf 1621361844067827752) (lf 1621361844067827752)) (lf 3309867))) (node (node (node (lf 918828892453707914) (lf 3219847) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695672361) (lf 1026937274547994664) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229322191048) (lf 7674692286165279014920) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389599349)) (node (node (lf 1261021641035644936) (lf 878300894926897196) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526453) (lf 1112466082901360648) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 8117504218126684389388) (lf 8255152219) (lf 8255152219)) (lf 9445872513900345131228)) (node (node (lf 121508719730837) (lf 1135043458626453624) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592287) (lf 1112518860265586708) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 7674638249566820237332) (lf 15101321437) (lf 15101321437)) (lf 3318163)) (node (node (lf 3825541129) (lf 138554572243056) (lf 3825541129) (lf 3825541129)) (node (lf 4899528713) (lf 1112510068198965328) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441399517228) (lf 8117504237917893689392) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3195197))))))
set_option maxRecDepth 524288 in
private def p38381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a7c2c0710f2a3e0e43e87bd1f030c5c0974f7f8342066469647c98ca618ba075c12f026203ac3e481909efb1c542b446e38dc61bbc33e4f7b84e618ca764c1fd1d913de643388530f3a01b27b5cf6b00dd3dd636e8f749eef108c20d809a9eeb091c0ac8f6c9ce339c40384f738ad6212a7b8c3bb07920bb27b7c2b50566007a7b6c06d1ed739c42fe4f699d9a187c4f14ec784063b1a7b3c1f505153d9618b89ae9ec71acc2794f6190a61fa27afc1a10ac93d7623984130a553d6e0cd819f05d93d660398f579ce217ea2b5c85310cd159e2b584270acd18863108619086d1fbe35383990fdd1c7e353871e81a70abc069830305890c7e158831e9eab19442414f538b46072a7a8c7a110fa1e2a7a5c11503953d2616c82d503593d062c285409e271e7c2f18809106320c420c4f11830e20d2462c06f114f11cc451c79f101220ea44ec5970a810c7e1cb831e91230e4c1e6488d90e21e3a444c6570905220e7898882910b21fc430480d89ee13c43aa87118d1a1ad218cc2ad024a0c62219c2ad063110ae442888284c7140c0c5812c842b029c0964129805e01ba016c129112200b410a81b3111908560948891005a01a46de806519ce053c2cb8e0a83131e8c0c3c87f102904a60348dbd00ce35040c58e0f030e06245df806519ce2eec09485851c16053c44681bb037a222445382f7076220344058877110a1fdc44182d103be098c44e8273073a1c44462412980d236f40338d410316383c0c2806519ce10cc211842b1e9215a42b28f11114601b43cf8795101221f441887a10252227431184831c0a11347418f408253022c0948214805b3d240c280671a822efc0348dbd00ca339c5dd8f4b035e06c4453888905ee3d4463d8007081a37f4018802c9ea33d2c0d788890362229c17b8f49030a019c6a08bbf00d236f40328ce7177600a4016c02d10fa16e63ca806c805b1e843de802d011a104c131812d015616e27a7c12d1cea1e527a6cf4500d93d2e4468f4980d236f40328ce70866108c0a28147029e361c7058f47895a14f27a2c3d7005f1e7c404881c805b023c049802f005a16e27a1c82310e21e927a0c4bf1bf9085610a84189e7f05e42a04f3d909e21f44194f3b9cf6023a79cc11900b53cde06382ba8ff322143fc4f1f85aa3c7a79ac39b04e53cce0f585c485270e3c14947838f060aea149c1e7052609ca003c00f000e3cc608e805a9e5f10ac2118f2d881e11fa795c4bf0ac93ca608e81c49e4f129433e42c3855e0c0434a82c29e4b05cc29e4ef98d4a0c3c77c4f23873a18b2790c30707260a7c1e64f1f85c6082a35ac6a5061e1ad278ec6a50d693c6e08a80da9e330cd429180c91b193b3e06b853c907f3c4c41f47c985a23b3c3e44f1782ae3352788c3991e210aee15582ba9e2b0abc1b182ff0d2a0b123f9c6a90fe53c4e44288729e2301a4787c2b10d9a0c9a786c2ff07993c2e304870490eb203443b88749e131a4438142c9855e0b223c3c60904ad15e63dd85790f0e216a6b7cd6f029e3632407c787101d3c1e08a80dc9e0b047402c4f038b2614f2780c6a50d161fcc16b86b49dff1a9434783050d6921b606381008f131e2443686609dfb3bb43d947f38b4e17123f7c6cd0e3d1ed63c487f305a11e0e3f787830f6a040277dc04907ee314a743c10105a23a1c3d947b78f6e21dc4064ef98d121ad23dcc699058d0ea640583a88f0b1e143dc4e5f8562397a77bc2b10d4e1b3433e4ef5855e0b0a163c2af058d3bce08c805e9de308ac1168ce49cbf1b3472f4eef8466178c2fe4eed910a20fa775cc2f07ea30b2774c597022a3b9e0b981ca8f6321ac3d847098a1e04f2160c2af05811c1638486650e093b9615886c706493b8e158831e9dc31a4c38345b986fa0ec41688e87101516ce2d986670b712bb656a8aed0e8a2bba76fc2d505c6083a76eccb51ac205646a44edb8d2e16ba3aec75d07261c7a76cc16f078f0194012807a87730f1c1dc82ec90bb12fc1f645dd87b2206c2ee877f8efe217276bc5fb07b23b564318ed390e2205a768c441004a05f403d4ecf90ee1fda1f7c3cf07dd084e183830d0391083610682d704253b36033809c9d97163c2b54ec9846e3b1e0378ec5850a3b0e3cb887f0fc93b06033809b013a017402d80f907360c347304ebf887a019422a803f08fe01ec0d9809a9d7b18ec2fd4e6f80ca39ba75dc87d0fad3ae610182849d6f01bc75ac7990ef71dec40b83d89d671e6c758c86b10913abe10081d69d5b08040274eab8efe1f7a754c5e9086d3a9e08880da9d4b196c2414ea387b2076c750c81b0fa7214c3e94e9f8c9a3a762f486108fb321fc3ec4e9b9cf21f3274cc515086d3a5e0fa8e959cda01ba749c1fb1d230fe4747c02b009d3a360fe81d6903f21f440f4e8b8f9e21fc3c64e898bc617ea3f6c2d10fda3a1e44287f29d0b1f5c43e87949d0700c40484e818876193473fc459090139961cf86c11cc939f60488415043139ee3ca8e7990fa1e8273bc10d05d939d643e87bc9ce71efc43f87a29ce3219c429879c9cdf10f403e4e6d83ae39ae3cc87d190e21f42734c45b0139121e210842908fd1216242841b090d399e24484b69ccb1a9c2af87510e3d398e23186309cc31aa40f582ec9cbf0e641934e5d88ce028272dc37f0761396626380f109f10eae177832b0755) (ReplayFast.packedGroup 6 0x3f1c2c78f9310fe1e8c803844707420e9c7e286512016120c0c28421011a09748085013a0260a1a80ac415185a323c7ba8c8aa027097c7d850078052401a808c651201f1c54317500d84ae28ca805c6510e2a3ea43b785690ee21b14804c6890e0d401e6168f6b191d3ec67d88d54a00b050409e8541072e400e3638320a0030f4c33e4fff84be0a1a7fec7bd1fe93fbe0ae8fef00f53fee7dd8fb70bf91ffe3f2887f0ffd3fc618b8fbb06a21f5c43e87fc9fcb15cc2964fe3856e07727ddc4151f753f3e7b881c89f6f3aec42f4f8380ce11ac13a8f831f6e384c21e8fe51f6e3e0c2358e13087a3b646c48e19082a3f3c0c281951b7e3fd47ce87c70bfa20244344fcf80ce111c20a809b000a39bc10f85fd10c221fc3f28fce9f6f3e0c033846b04ea111c7db81451fc6019c7f881951b9605440a48e311da236527f8c14500ce3f0c04d8e31002200140a8807b1b963fbe20f813c9f6f11ac7c18235088e10547db8185032a3fbc21e8ed91fe217f46e88d9b1fea1ef443e87e31fee390c7fcc5a51ea93fc67c1846b046a3edc0c281951fde10f476c886110fe1f947f88ff7887a019c39083a7050e097473480051f3201ec38281b113bd3fc642f887d0f7a111c7f88ff51fbe3fcc6e94ff5882608527f8cff11b3a3fce2d284829fe319446ce4fef882a104c71a8f791b953ede2358f83046a019c223841508263e8c7e1809b013e001412e8fb7087a01ec0b7815d1fde17f46e88d9b014e3ef43ef831710a61f140984fef88262184432887f10d61f9442482850406314c6458fed894214ba7dbc4471f8608d420a84131c6a3edc71885fd0742217c431886510fa21c443587bd0f5e2124296856f038e07240b7815d01fa36546e58fdb814e04c419580ca9f073e0c70c8ce91fb308fc7b54f8388d63f4c7c18fa51fb606547ec8cd11ed637427eccfd300ce111c20a8151029a33ec67b85fd0872166c42f8861090621f443f86510fae1f9467e8fbd074e39a414580331fb13f9e67c814d1b9d3f6e2358fd31f063e940a2806704ea111c7c98fe7013e21fc2cd825d0fca3f6c0e34feb84ba3f6e1d082869f4b38d47b58cf49f073f4c20a84131f4a06140ca8f830bfa33ec7c28dd09f07219c7c1885319a21e740384fa59fd611ac7e98fdb04ea111c7d28fe7074e166c24186511f893fae2358fd31fb609d421c8fe69fd3095c4db4fe784ae26dc4dd86510e093f960a28fe09fc710f47f0c25300fd3f7e3288dd29f6f08d40338447082a3edc71a4fdd84ba08627edc4151c6a3db467a4fa59fa6019c22384151f2621fc3f282870516097405080331f4a3f4c43388530f3a01c47ecc1fb18593e962fe8fa49f9f019c7d1809f1f9e31f27dbc5fd013e3edc4304eb98fca3ae27ebc86506a23f5643588029fa708f411d8cfa9fa30c5c1a849ef90121e7a235c415089a3e7423589ef1aaa350c2fe886710a61e7442f887d0f7a11342258d53033234a47e48caf00ca3f440a881491aa23b4468c4fd1889a112c6a981991a5206142098f809f93053403849ef88d6061422581a1032a385c7ca8dcf10be21f43de8fc913de33e27e4c06708260c5c0978151029238e47688d989ef33de42fe4fb790fe09743f282869f07104c7bccf8310bd27be0a68f78908f21fc423446b889a3e742258447082a104c4f78fb71aaa354c6ab8d431f521c542fe8d5110c62194438886b102e21242c885690a2a34a40a8846a9f6f3e744f7844b088e019c7db8e171c362f145e18f9b1f5216447e64fb780ce3e744f7844b088e3eac7e48c8d16222c4c6488fb70b221c547e6c5690ace144c04d809f007a00ec1388f711f953f260338f9d0896111c7e48fcd1f2a218443f87e5013e3f3e12e8eb89f93112c7ce89ef1f9211a413a87050cbe27fa7e6c44b1f3a27bc7e48067088e164404d809f007a00ec38a82710ad2159c28985150d563b8c7e58f710cd62e24383831713b53f2e35581c909b6047c3b682ed0cd61c1a235c52d08d60f627e4c4471f863f147d48fc79c7e3dac67c4fc59c863dac67e4fc380ce3e64002809a9f8321947dfceb10a593ef620a825d1f770c5c10d4fb98a1215a27dbcc8d19223ea628487150b0615a27cec223044e38624f7cfa91f3a27ba7dac5851f6927be226844b1aa61c84223858b1f6a354438289ee9f6b11040bb85090ad214f42a0871b1f671a4c3804fa380ca3e8a7cecfa900ca10547ce85fd10c221fc3f287210896111c04d809f000a09747cc82870e0a0e9c70b8e150b1627be2bb89ee9f533e742268fa91f633dac6574faf80d23eb27d4cf9d088e3ea47d58f6b18593eb605887089f57019c7d14fa9882a3e742fe886110fe1f947b58ce9074e3e9e0fd828a9f3b11342238d551c32019c1d38fa5013600147cc8e3b0aee3e727d2c067088e3e4c43f87e5050e0a2c12e80a1006607ec6474fa38066026a7cec44d1aaa019c70c844b1c7e3e740a2815102ae37446cd8fa181623e7e28a813c9f3b11346aa8067088e104c296884b10a61fa4143825d013d3e6e38a8e1a9f2b105471f8f951c2d3e6622080671f2f05dc03d4f95847a17f27c9c79710c210542fe806f19f53dae20a8f6a9f23107c20d8f8f8d561a9c2b14f8d80da1e543cb887d10fe1ef43c6812d0002013a7c5c17903953e260fd804e9f0f08cc03847c390d6)) (q (ReplayFast.packedGroup 6 0x2f1422381a11f993fae430887f10693e763b78feb0c5d3df613a8be9062233a47ce8fd91c311fa62c68f548fcf01a40cc8fa086230c4404687e71efa1fa281dc4150bf6409e42f887d0fae08627bed0271efa1b742cf8e429efb409c2cf8e3c8fd302343f390270622111c3f4843d08fe3ef4721843d1ef93ef61f982351097105476b47e9811a1f9c81383111fa6212c3f48e3b1c860564039879f10122074328848507e63e561eb852113d91fa604687e70622409c36e8e3d0ca23f4c20a848507e63b5a3f3d0210fd11e3e145878f10e21f9a3f4c7e9062202347e98f9520761b647de85991aae114c720503b9aaa114c71f4fbd8daa1b647de4fe780523e227ded03b1f7a143c81f8fe7029a114c694503f88d640ea7ded03b0872150429d814509363ef281dccaf08a633e27dec4472076114c7de8d56a077111c7208fbd8ca23d341f9847c9f2b0c442c98f9519f6019c7e983110872023436a844713320fcc81b850f1ba20534039879d0f3e1e54429880910fa1f7c40e87bd1f7a0f5c04f849b030a15147fa81731b3540de2a0853b028a126c7a2cf4500e53e561888593011a3f4c7ca83109fbf0e7c38f4f958db210e422384831f2a143c3288fdf19fa05342354f9588721b6436a84150a82051482084391efb111c7aa47e9862210e404686d50b0214242a081771f2a023436a83110b0210e4284853b093615047e990371aaa33ec0a28fd300e21e5443e87bd0f3a214c3f4817302c2366c6e880a71fea40ec7be4f8d84063e3281bc58108721b5428485410a761b640b0817309360514223903f030a266424183f30ca240da81fc5810a1210e436a85410db2051420a903f20833d6467e503f888e26b281dc331068640ec067903d90e21eba81dc4130f321f040388cd12073029c09850379ba636747fa903587ae40be3de8ffd90fa204a420c87710813e562238311011a1b542c084390a1214ec28485810342159426589989b330ac4190446b80e21e744298867082a17ea188c08d04ea11ac1888ffd17d311047ca431188d60234223844d089640bc6cc9035204e019436a81a1013e026c01e803b17d21b745f98bef0622390a5f4c1a117ce2fa471e83119ee209c42c887150eda072418882eca06b38e436e8e3ea067214c3f48fa6a06300cc766502f88d640860328275088240827a0c5091e8140b62ca8540a02b10dc7e3c5f10bde19f27e2c027009911ae0468447082a3f4c235884b1ffa11342258d9900ce409c7e28fc7034240ac7d58515202a01bc3ce879710a621fc3ef878d205e3dd48168dd0a05f019c2238dcd205b3ef40508027080e3e227e3c4151f8d40ae0d089aca04f1b6436d8e3a9ffb38d436e8e309b33355436e8d50909733ec36e8cf688d73f4c046846b1096366481347dd9f760c5c3ee87c3025d36667e986d5089633e471f86d91c8216747fe850f1fce373c038879510fa1ef48158d9902e612b42a2502b8826029c811c31702613ff636a84130a8214ec0a2817302c2126c0388d992046373a425cfd30daa104c28485850a8214ec0a2817302c2126c4258cf51b2a40ac6e5484b8a123f4c223844d109635546578d291a321b640388d570f2a26b443e81851ff9212e7e9841310961b6467d8d9b1ba240ae0389023814e1e543cc887d10e21ef43d790229097111c0d085090826212c03887950f3221f443887bd0f5e3ea46ce8dd32053029c811c131066e033a235cfd308d6408c813ce351fb233d2742c0731d0a3eea811cfd3082a112c67c8f831c7d11ae7e9841508d638d47c18cf49fb310547c1cf5700dd11ae2c2841f08463f4c13a8447089a11ac6aa81a1013e15a43118fe888d7113420f8fd3011a111c20a86d908d632bc6ab89ad033234a40a68f5888d7023436c8585083e108c22381a10136212c008846b028a05340a981c3027a04546b8484b935a33f2235c4151fa63d62046c275082a104c2358f83011a350c70c8e1308a6385c7ec8ce9087a3b646c48f951c2a1284811852f1096214c433901ea0473b646c48065028a052c03d8dbf1f3f00240cc8f9ea03f089c2fe408d846a02327cac0652041266621c859b08fd02367c18413011a266421e8ed9203e114c81190291f2a38e48138d98a0532664046843d088e163c241808d1332408c3288705137609d4129502782ae40964328fed90d621247f65023887a019413a902182ee3f8280fc43d1db210542098d551a3217f4431886510e221ac40b88492042407c6a85021887a111c2cd847f203b0fcc1ec4999811a3e0c2358275082a104c71a8d4f0bfa114c43188651c6621c443588171092407471889991db2365480fc1571fd9266671884470826107c80f8dcb02a214b4297856f093612846ca811502de009407281c3039626644cb82ff03461d941e6501f9c6201940cc815d135a04f438280b11332055c6ca501d888205dc2c285090a7a406e24d83dc9f63006c21b4fa581fa03727bec08b050d26b62c88f7c811b3e0c23584471f4a02347d8845313594066045899aa02f1c742b450138cce19c438349ad84ea095c4d689bb0e421c14805c439200f166c7964fc79c7e3dd471c4fc5882a33f47218f751c7926b613a82571132226c4db89bb0ca23904382825f0a1210e44d68f938c3610da046cf831f2621fc3f2901308d63e0c7d28fb108a6) (q (ReplayFast.packedGroup 6 0x37047d08d8a981f112422384511a8a113c70f81a11f5631fc2c285090a7e126c18841f9811a1124025844708a235142278e1f03423eac63f80671c422f245e38275082a104c0fc8ceb17d2026c04f8e1d007a00ec12e827105da089c1d18e230dae17f4430886510fe21ac3f288490a5a15bc08f81c90742080c14143a38342164460741f98892111c2288d45089e387c0d08fab18fe00ac11f80710f2e21fc3c683ff1f11012e0468451089e11240258d5b1aba0e8c0cc8d2b03f205140a6814902a232c468d8d59088216142848f46874b1c6c2b141f9889211442278d5b033234ac0c2823d082a104c0fc83a51ab107e62248451089e356c0fc8065033234ac0c2823d082a11040bb8f410daa17f442f887d0f7a3fd47688d1a83f306646958185047a07e465843a3811a1144224804b089e356c22383a3028a3dd46588065181635640a881571a563e8468d4f75828a05340a981591a56346c7d78d588747023422884490096357411e844f1ab6111c20a8413074632c46058d590dba17f442f886310ca21f4438886b0f7a1ebc40188491eea14b27bcc11d03913dd62248451088e113c6ad8f751a5615bc7bc8fd09efb05bc08a81c29ef3114422484130742071c0e4816f01fa3f6c68d4f7580ca057428a813f135a0c546af8eb9874e0d42605cfa91f690e8e11e841507463dd46ac43a3888e10547d480eb1abd012e046844f089209d40258c0b074606840ca8dd717d205447224c0b80960234227844904ea105420983a3030a06840ca8e4b1bae2fa41118e45074b1b747bc43a38096019c046844f0892111c20a8fc31f56026c04f8011000a09747f7822307462ffc1d28c971ff631921d1c4151c9639141d18dd6874b0e946054c0f80ce026c01d803d0e2a1f7c2b386ab1ee130167f88b8c97ff019c04f8271013600ec01e8bff1812303472382ed0db630141e48e4e98170234224822300ce012c223809b000a00447f7809f04ba3f0c20a82870fca21fc4308c0b17fe17f2605c223209a301e18b8dd897ff019c04d803b007a1b6436e8bff17f639247b887de874b019c0258447013600140088fef013e09c4046844904460e841d383a518091f7e033809f04e2026c01d803d0b221c5481585670a263f2a1d2cee304ba09d420a83a50fbe17f2602c067013e09c404d803b007a30246068e4f05da16443f5c11f03911f7e430887f1d710e961988253135d0e8e36e8ffa809702342278449009606140d081951bae088c680814d03f3104c7c2404b811a019c2278449088e3eac0258145074607e4617814d02a631947d68c5487470e8c72281591a010e8e0a283a319fe05440ab8cd31f42330a1d1c145029a054c0ac904483f307e40a28067074634040a681531bae3eb46d043a380ce1f7c2238fa9074a0e8a3efc1451a0605340a98dd91f5a368a1d2c223082a1b642fe8869074a20243f54309838e070c18483cc874b088c7d343a3828a34140a681531ef907e61a383a70446111c1d181f9074a3dac0ac8e46874b33fc68281512056145466943a39a023dac72541f9888e3ea46828f6b1c9d012e2238fab011a1124111844f082a012c6178c95192e07e47ba8c9283f3111c7d584151f523264075c6d91ed9012e025808d0892088c22780eb03f239146808e4b0dba3daa0fcc08d0096112411183a5011a012c0758223082a07e42248223088e105436c86dd19fe3924038902b0f3a145442990410fbe0872075c4490446113c07583a31a0103ae2248223088e3ea407583a59a060e8e03890330f3903ae111841501d607e62fe886110fe1f947d340eb8892088c36c8c051a09012e2238fab011a11241118067082a012c0758c2f19263dd464b40eb811a019c2248223088e3eac025844f082a3e5404680670892088c2238fab00960e8c1d283a708a2113c2098c0f20ae301c6058d031c9e40ac03885150f2a1e5c6ec887d10fe0c5c3de878d01d607e47485057811a415620a85fd10c6414e438881718270ffc1ec4c0f8892303c36e8c051a05303e2248cff180b01c4600c79710fe1e34749404b874e113c2248447009632547d48c9880970e8c1d283a70742113c2248c0f1a02392c7268f6b0b3a01c436a83310f2a1e5c3cc887d10fe21c43de878d0f5e012c6eb81610a1e14fc38481c50936028c05880fd019a3682025c449089e3014600802b08a2104c075813103f2029c02590531b41303e01583a3074a0e9c228844f0892111c20985850a123ea47278d051826303c7b580710daa0cc43cf87950f2e202443e887f103a1ef43c683f907ae013c24d81f90a7e03ac0b08ddaa0a703f40b981c4a0a315fc7a34fc19f8217f2827c6b30ed92f1618b84131789413620a825d050e1f943ec821aa09700940b180b101c5412618b8c64a08f07d414150459baa3e846cf5043862e376a820c3171ba93e567228d011eea392a7becda51f5a376a5e2c351025e1ff673a87fc86230fe41eb408d888e02341888e19178a3df470a86d71c3616947ca8ce9087a3d52808c7150ca2107c21089ad202218a40ce81f11ee13e5611f86d71c361694328848507e601bc0178f94a07f0fcc7e6c23f1d6d2f161888e19011a384c2258e171efa385436b8e1b0b122f127cdc84710692f161888e130896385c70c808d1efa385436b8f9b1c3611346a180671786) (ReplayFast.packedGroup 6 0x2ab47128ed91ff2363c71686d71d852ab681089b7889e38ac677823f08d5221e3c6886b90fe1e5a141c067009609d422382830342026c00290588fcf2f2c5e682ec8e970f4421b428381d6012c13a8447050640ac820870504ae1d2c6768cf119e6089c36b8ab48e9708944db42838096111c7ed40eb80960234228844f04ea03ac1418d670e9605147d3814516ba32d476e814d02a610e42cd8d2f1a3e01a428780b120091d2e11e844f08a2111c82e8d611f261b742b787e70e9632d23f3c4151ed90a0e0258275050605147d38283028a03ac025808d08a2111c1d2886b02b205440ab8ca90fce329a435c145196605340a98f7f1a5a34740348fa08f5b163c32887e9090a3e448088f94874b163c21c850913323d0429e87e90d26132c1d287008507012c2c780eb011a11442238283087a3b643f4848308fe0fcc3d68d6b1a421ebc6b186db10cf104c25088498a5e0f5c401c84910d620623d6c04b0f5a0a0a3d7c0650a1205dc03d853d001a132c31085628f5b111c2c7874b887a3ef423f4283811a114402580eb0b1e09d422388670f5a32dc6b5823b074e0a0c0cc8d310e961ebc40148618a1214f23d7c185196e104c21c87051ac601cc3ce879f0f2a214c404887d100a21343de83550a5e3fd409682b709363484051811501be06c43d7474b8476163c22386d50db6358c21c850913320fcc81b428381d6219c04684510f5a35ac1d38cb70476012c2c7844705061d2c401c47f155a103c624474b9ad6163c2238413083e10e42b48d630e1601cc3ce879f10a62024443881d109a1d2c29786ad093612846908115203a13e2141cd6b0b1e1b5436d8d63087214244cc82830ac91eb6433808d08a2012c075823d0f5a06140cc8861197232a41d386d917891ebe12d8aa08f5b163c13a84470f5a070c184871d202e3b2c20f84d908fd1eb611e858f08a209d4223841508261ebc65c83a70db217f4432886b100621241a887ad196614bc24d90551846103c08e847f09f2072420f830b202e0f323d6c1610f591ebe11e84150f5e303c7b64867811a114402580eb0b1e111c20a87150ca21fa4242841f08723e444d685631f2a132c0d89011148e29345af8b59164e148411e8f6c8f5f08f42c78415082610e4284817302c21ebc65c8ca9194e1b6405385fd10be21f43de90228f5f105420980710f3a1e543cc885310fa21c443387bd0f5e17f436a86d90a7634cc691849b20513b0e81285fc90c308f42354283899614ea075c04b011a113c13a844701d605141418ec31f4e3e340ca88611a1a05346f14861888e06544308fbd13313e360a28067013e026c13880110612166c430813b027a0ac4190c51906413b0e0a2806704ea111c7d38ff9083e10e443081951d0b04f4008809a90c32184683815119ad21860a681591bb91f5e0ca8fac8507019c2c781a1013e070c0e3838f06120a0c241847f0eb64132141c58f083e15a42b2875b09b21212075c04b00ce02342278275088e411407582831ca21f5c21e8fa7046a3fe40ae8e571bc60e9c36d8861013e06145e2486184ba3fc23ebc44f1ca209d4686823b0fae1c1472b86db04ae26ea3ebc44f0b4a194424280730f2e21fc3c6840f1d263282141c44f01d609d42238415047a3a1421e8ed91f4e05747fc8fd10bfa217c430887d10fe1ef43eb87e5050600cc7d18021206206140d7825d1d8601641d390468507111c21e8ff904ea3e9c0ae8ed900ce0a0c04f81851fee3b0a365c6cb0e3d3b0e6f28ff51b590a0e12e8ec3074e0a0c1018fbb18d13b0e7dd8de49d0b08f4742844700ce00cc04e825d20753a1611e844f1d0a08f420a83ff1dad3a162358c3281d7019c13a84470872166c5f484830ca203ac6868e5704760e9c5568ca100663eac04e819504ba3a146f14aad840614d60378ec3051503ae223859b0872120c328827517d2019c20a823d01d600cc7d5809d032a097429a83a70db217f47388aac8a6b11ac68740eb847a111c2cd8439090619444cc83f304ea2fa420a8535030a06547c68c3301d6328a7c6c23d1f1a0e9c36c8f6b178a335a7c6c4131a1e3e346f24aad9fe2335a29ac23d088e09d45f48067013e3dd412e82710c46095c1848535155a417c6514aad847a09d41d386d915422aec55683cd0e5a0c2c55b505f9d8e343a82ec23d20b7111c4cc83f310954116025806704ea111c0d0809b000a411482cc2531cdd3ff67fe87d6a0af047c176504d89b23b2a822c447009609d412b9041044626da820c58f00ce068404f827120560c247ed809b000a00447c28623083e1454765847f0306132c08a81c91e1a0382815d02b083e1fa2819c3a700de3b0c1434ffb8e0a095c55a4fe181c2060a7edc0670342163c21c85091f0a120a7e8c6d90dba394a7e5c0331f83008c02c4fb5a00615027bac0671ee90c8e158839706453e9e21e80651fc13e5632887150ede1dc434487070a26135c2b14f93882a104c36e8fc09f1319c42f885c50c653e1604f86230ad13dd604d809f00263e4a7a3c2b10645303e36c86dd1ac91eb618b8ca883f31ef4066887d0f59012e0468451089e112413a844700962f1c6a28e1f1c42019c0d081f9028a303c6758be9013e0e8c138858b0611303e0a2844908a235142278e1f0342019c11f8f6b00de1b543cf8809103a303c70e814f02aa)))) (q (q (ReplayFast.packedGroup 6 0x3ea23e5c8110f951eee40887ba85a321dc168478190121e02403c809100d1f8640487e08fab20243ea47c790121f1a3d4c8090f511fde43f87f6800721fc00147cf90fe1f3a416c859108520ae42c883c815b2204056480590a620123bcc8710ef1208e43888228f5721f43d5477590fa1dd2414c87d109d19864378660883320b420c4827905610623fbc82908311fd641784188f57209c20c42d18fee0b423bbc7f505a102b63d580ac80071ddc00147818f02000a3bec77d00051de63bc80028eeb1dd4001503b880a3b5a814c15d00f6107c09e4e8388a23a0a797c5a11e5d3cce3548f329e431d6c790475d8d4e1d72384c0690e1104fe034813e827701a409d414180d205020a1c0690285409620283d887e30f3c1f843eb879e0faa72ec0671cb9028603380a0864f0ac4193432585620c9209ec069027912661e8849880ff019403f408180ca020203cc06500f102e615a80b8858b0abc16245c58d5217121f6c3cf07d916b61e985ac839f0acc0e7409f80ce027a04dc067013539a60338e6880fb019403e407b80ca01ea263c6ab098d18962338624a047116c7d54ed18ebe3be240bc0651da11e5e710879719d60194220817700fe087c2f185fb10be218c43e88710b2e209c40b841907ba13ec40ac49b0a791e5e40a8e131bd61e5c7a7c03f180f1184527c26d1d991e860a380a71e9e01ca3cbc8151c2637ac5e48bc71a8a1e840a287971462362c0a38a4f1b8128c601c8111004626de206805a8f2f37ac40a8e131a8a1e840a28e2118fe00a44db80690f2e02c451887088f3f061c3c647978f4231fc6c580291f7a01bc202879710fe1e343cf8809103a301a7dec2331c41301e60383d6936f35146f588151c261e8471089b71b813d6622f8436835714340d549b7828e362c2cb8115095a31fc0148fa707e613c425f8e1f031626da518c185136f023c3decd1d0f451e865e48bc70f4226dc5188d8b0f7a293e2068597023a01840e18207040a065c0c982ec946300e47108111004601642d98245149e0a6c51847bd8f7a37024dbcc7f080a31fc014806d0f2e21fc2cb8f9e8f4305840b98dc11b161e843dec9b707e6029c7108597023a018412280731f7a3d643ca81c9082e21f40c287bd025926de710840d136d1e860b98d8b02c237040538c7f00da00a43ca887d0f421ef40478263030a387c810c5090b0a404622e8f2aa013046c1038058a00b02746c547d780ce1f5a04ec0670b2e3ba408a84ad078a070c7ad803d04ca02747fbc41b084e14f204cc067032a1c240e38011016a0edc1e280991fe309941764fd18bc608cc7ac4f5f88ca14242c28f5e9f77119c136862c9f4304740e54d1d90fe3e82603c0c5009920561ef8e21102a05146038ceb00ca1104607807f1a3a31fa603ce211bd63eec7e883f3180d3dfe0888f7e9fdf0f147c64fd187b2205c43887991f2d3ef614c829f0b662ac27ddce2118fe3eb61fc8fa7848a3ada7d0c7971f293e7e3c687a3009a023c07e818503853e3601a8f8c9f2f38847cac23300dd3b0e1db826b054d301610f8ca8936f04746028060902b26dc40a8ec29f1b00dc1764f7f9a5e037240ac3f308ea20d443f881520393dae03284411f2d3b7607e81c29d873b0c4db4ecb902e21c43cc8f869d873b0c6758c0f08213b0e1f98e859d6a01b26b0c4630a1216142b24d2f802201624dbcbff136d347610f83f91953178c76b4c0f80ca11040bb802100f526de4db8ceb00ca11040bb807b132600841fc8c7e980f047403083f7180b16cc572824505362a925ffc06d179b1e7c404881d178b0fdc1ec49b787f626ce2d989e08f2720243c947df90d601b2141c3fb08e903ae1fe847480c70804748406180c20014031408d81d602341418e208fbb16243b8408d811a11243208e188f7f104c3ee462580ce00f4137809c87471a4438343218602036a0d5c50b0cf903ae075808d03560c840d5863b1c690c86227863b1c9506ae224844b0c8238fa075c08d088e06840d580eb08920c843828bff00ce027c13882230136001400882751376095c7f78ee313b6410c31f8c068643111c0d081ab00ce027c13882230136004c13a850917d216142b482570612189421b8539137602340d580eb089209d45f482570b0a088c1418321136506ae22380670342027c12e81ab0f7e26b43ef822307462ffc28a83a1171a2fec0a88c0490cf144c3d647bf888e06847d441ab811a111c224864103562fbc1d147af843611b675587c48357160c0468447089219042368fa90356069c7718dd1062e27523d6c76f20121dc21d2c87f0f7d0c8639e8e4e850718ec04640eb81d638d43248e4281d718fc3208e36811b111c046844f08a2012c07582831a92352c1908d47074a32b4032843d0fd2353436b858f1db211fc68b87ad028a052c03d8f9f1a4d1eb61f98866874b023422880eb05060c846a38b511a96113c6a4804b088e08fc3d68d4d0dae3daa190c08d08a203ac141844f1a92012c22384390b02120c23f87af011a114407582830096111c2278d491a9632b411f83a5028a11aa141c0eb009602342278275088e019c4db8145050638ac5e88fa719de089c82d8e25029e05546e28d8f032a02c404f813d027609c41904aad80ce14540d38e84936f03ac025808d089e111c20a8413050638ac4db843d0472) (ReplayFast.packedGroup 6 0x26c76c8e13002200146c583f9205212841eb8dc11f7b3ef44094fd99c42178c84a821b19d6008476c807b1b1605747ec8dc0a12338842f19095043633ac84890a3001200946c5904110261eac27d8501027a3702851c21b19d6425471085e300f64246014815d02de37046c58501014e424274cc4631d31428612e8090a13f00e400f509d8862214a84dc6d70c7e17f284bc227212d426625f83ea90cf194c42983cb0b221c544335095a12a387284bc25f212e1e8c04850978fb23e2284ac21b19d6303c63f90891a8a00a46058e1f02ee1104710881700f6362c00487091b82140c05390938bc642463c08830a11f178c3fb508d8f3e0f62845c3031de942262338fc29817118c6055087823a0182842c7ab10bd204628084fd1b82204470f5083800a026a83ec50120f942067c68058a0ff17ec76a9040a0fb1eac83dc85f1d7941e610c87e11061417610d8ceb043e41e463f802120ba01e283cc029043633ac10f8aad20ba01fc03c841f0012009409e8d8b1b8241de0538780a0bb086c675815d02de37046c58fd98a021eac7abc81320812ab641884fb0a0237040ae813d001201e210dce21043638747ab8aad088e41dc7ec8d450342387c2278e13007e293c82e4fd9846610542298e1f033237040a78fd900e141de710823300de38847ab8aad0436387483c90771a8941e620a84531c3e3f6631d8deb0f3a15ac11990050bfd2ab6710823300de3f645565077a09a4172556ce21046601bc71085e315593fbe1e581c8955b388410d8e1d0f2a3d5c3d58fef155941d60ad8f2aa0e7162c2b250718f2a01c21f3c5bb096a0f9a837cfef1c4541b61348d98a0d721a4834c9ef00dd401636b90050b22388a7ecc21b1c423f643ca50678a0204ba7ecce1d0bc63f62831c3cb0ca60a9a7abce2104663d5c037505b82aa01ca7fac15b1fe9411628a8852a08312841ee4f579c4208cc2f18f56a00b1b5436b8e230796194c38a876e821b04347fc4fef89f613f44298e1e9fb33f647de8dc09fb3066470f84fd0f553f0634d8ef49f7b14043d54f978a0240e2795c0b1027911ae1db8fee84373884795905d1f2e086c223846b1a8a068470f844f1c2600fc527446b9c4208cc235806e8f2f04447e0446b8436114c70f85851c423e5c795846b0f323b4c3cb902518fd3e5e8208f2b9f7a38847ec821b8b2e3e5c822821b08d63884795905c9eeb178c3d54f2b8f2a39e47958d45032a37045e38bc904663dd48024f2b830a418c3cb8f2b1bd51e5e31a82330f2e2f1c5e481cb01de044408d8d8b20ce3fe482d5067830a068c0cb8e1f1b82419628187a0a0c731fc830c029011d41062358e2120821674556505f847e01ba820d04120bb18ec6f541098212044c17650458b2e411282dc2ed04ce0a9a82ac45f07d9411610d8e210c764112826c26d208f119c04f50459c4211ac10d8deb2083071c3cbc3cb15590a1e014809084373ef4037821b050e35140ca8dc10342387c2818f131c41086e2cb8fbd00de0a1c6a28fbd08d638843ce879513de3aac2338fab18fe1e5c384850f027e004418a8e5d04ba178c10d4797903e38843cb825d2057178c10c47979b82119c7108e5d004e00fc70987971c3e140c2f188308f2f14242b284b507f20f8a143cfbd00de0a1c0c287970f2a39e479542878b2e0a1a7fac0b101b90a1e7de90171f7a01bc8158fbd0f2e11ac3ce8f611fea0a1c1d08f28a0571e5c7608c7ea02f3f743d14ff584be1e5a7eec86b00dd3ed60c28f2b84be024a600c5690d9b1b341cc8d988fd7062c1318001011d11ae710846b0fd618ec0b08dc102e6362c0a28deb1e5630046a24f2b9b8239641198f749803111c22884531c26387c03685850a121e5473a8ff5030a3caa3f5c46b1c4218ec71081731b1608cc0b08dc10fd63ed46f587eb028a38840b98d8b08d608cc03987951cea1e74755863502c237040538bc71792098c70f85e31802068c0d8819d1ff23f741534c01980238827fcc205040e0bb23f5cdeb028a38840b98d8b046601cc4f781611b823fe46a28f750bc61faa801c461007e026a3f5cbc7179220c427d85031c3e161423285690136027c1ce803b007a0bb41e287ea9ff3051471081731b1611ac11980730f2a39e463f8029011e06140b08dc11cea029c1318e1f18032024556c6371c4511ae0a28e211f7a11ac0b98d8b1f7a05846e08c01155a3ed66a28f751f53119c7d54aad955a37ac0a28e211f7a01cc3ce8eab1f13178c12f82189f0b39e47b4c25f1d0530065568deb028a05cc6c58fbd00e61e540b08dc11ed235146008e1308c200fc04d8f75830a06843d085031c3d30060a28073180231fa7b4cc7f1cf23b060148e6784be0242556c14502e6362c7de80730f2a39d40b08dc104ea1e5c7fa81851cb22ab46a24e59888e09b404f4aad828a1e5473a81731b1605846e08ff5030a111c22884531c26387c2c285091e5526b61588fb49103119c7c2487f88ce3da243ec0331d8119b63368f8890ef1aac72c487188920a0a075c44901d521be2338f7490bb11647fc485988c640aa3f4c4630fd1214e23189ac909f118c80b484384423bc241ec45d10b912de35184b68e1f1a8c73346af8d3a1aba25cc6a309711a7e34f870e8e1b1a7c38643ab86f60eaa3ebc15b0fad20be158900290231194556480988c6)) (q (ReplayFast.packedGroup 6 0x2406f50e9846e07ec873c06f110e013a872c7a321c721ac870c22500dd435620883f318fe33ac86a8d451e9e437e6f590dd8406436e11b8e94a1b300fc23090031d9a09947ad83c521af047c0e550d598fe00a4869c20121a340943cf804ea19f08ac03750cd8a2e19f2865c43f0c1a1d2e37b86e503561d2c33e50c9832a41d2863c395105d431611b90c19d2642fe443806e9cb305542508f4c842b1e8c0c38c12824f062c04740c1810e030472c8127088605dc0b780211c3a362c03e824d1bd6085470980391e620fcc2508e8d1d420f5a10ac1271cb200848608d4500663cc48608d45042a049c0b78d8b02ee42fc70e4215824e39640bb8e1d02ba370428088131cea08540c290c388ce3e8a860c127010e3964221802100fa09346f5816f1b1605746e080a7018200c43ba87cd1d1942fe1f990bca1770c3c10541279cb2049c6a2803319d603040a280730f3a1f4c2338a4f1d1a37aa7b4cff900b1049e67580c1028a049c7098f691bd601cc3ce87d31d1942d6375867ca1631bc43064e6d9cda01ca7b4ce59018205140438bc71792193c039879d0f321f4c76990b11d863da4133899b081a01827b4c0871cb2193c15381b9203a0182093cceb1cb203040a28087178e2f240188f691bd601cc3ce87950f321f4c7558e791da6193c85a87751c3a42c476190bb054e0974133812713363704030815b07e642e285ec4a107ad42ee72c8bc717920f140dc8f8d00c201641f9802321730f5c2508d8aa16307d40eb4f69a1623da2093c03108a2085c0938094a16b00c4060814502e605846c58dc1014e42be3ba90709cb342bc72c8c7f02ee38740ae8dc10a02030485a8e1308c200fc8018185042a1f143e98a4f1bd642de0fd81d6a16b42bc63f816f1b1605dc70e815d1b82029c2508e209cb342bc0bb8e1d02de362c6a284a11cb231fa859c0a71b8142c673d8072a15f33ac060814518fe42ae03990a78f323b4c81250958e9a1c0a83fc41b0852184280cc09b00760bb2603c5e90c9e1842060c087043e03042218c07200b008403e4c07980e31fa73bc7b1019d301e060816f1b1605746e080a702ee38740438443043e08846f5807d000a12847108e131cee301c6a24e77818205dc70e816f1b16128472cc15d1b82029c3c0c0290f0220741ee4e2180560fe43c0881d07ad27a61018405009e1e7c1eb49c188ca15a24cdc11b1ced10664f7806c84370fcc79840c1845633aa044c6930e05021e20c8e1d0182111c209821b19d6021c0448d451cb206140d081951c3e37042278e13007e293c0458d8b004a214e1298078811741748564089811237ac12f8e21045a030420a90271d790226710821b19d6021c11680c108a6387c04581991b82106470e8415200a219c2ff808910be218c3ba87d11da6028c05381db07ba362c15b849b004a038a045c0c108a6387c10d8ceb010e106470e84151c4208b40458d8b078e107c4298e230e0a1b5c80c8867a04e17fa045ce21045a030420c8e1d082a022c6f5863b20fd022e20c8e1d010e128406084531c3e388480288670e0a266c04589bb138227a414781c709c2070272cce590181021e10d8ceb02de362c20c8e1d0182104c04381852129021e06080871a8a396672c9003011a37aa043c21b19d605bc6c584191c3a03042098087212b417410a4087843633ac0b78d8b02ba370405384191c3a03040439041130b1e0440e48458e2a158a20cce21043633ac220817700f6001403f821f102e362c0608419181e31fc223841504a6293c6a284530052387c0cc8f411b821b5405385ff104f15ac3be44198182111c10d8ceb1f8635142298c0b1c3d03068558e1d1c42086c67580c11a8a425442281a11c3e06546e08503030a178c11684191062209c3fa87c30faa3b4c2b590ad1b16009485383dd07b217fc0eb8c7f0a4e012408a8984a15b029c0a5812ca157388410d8ceb0182351484a88450342387c0ca8dc10a060614220881700fe362c10f90a9814e178c20c8831104e1f0c3ea8ed3025a076c06483dca12b21140608d450342387c0ca8dc10a06086c67581851c4208543e185e3083103ce07980f7003d41f673c808e8183086c6758845030a030483e8e210bc620c43e38215104e3b4c3ea822d212a31fc01090a7a0820f740ed8d8b09360adc08880e4a12b21140c280c120fa38842f187f70f46418210ac14502ba05bc6e082151b1541f628084fd1b82066470f40c19c3a41f410f821b19d6303c63f8029108a061440b8d8b01821e8c047489d832e0504417889c81831f3c0c3800303b603041ee507d843633ac7ecc177088201fa422c21b19d6388484a8fd9083621146a2904d013637ac0088005205237042f1822720f9429634b84b2a1471b5c31f86008bef12842fb90918a5e41be4019040a0bb40bc82048459c4242542f190a318fe417442290911bd6097c10c8ebb1d56217c3fa909b20dd424610d8ceb0042388484a909120820f741ec8d8b09360fcc08880dd155b004402d4845843633ac71085e31fb2107c84a814502ba05bc03b8dc11b162ab428080a709421f1c3d58263108a387c29788530dae388a851ce210bc6425c8518deaa12f00a484b50a39c42425482e90252123206c409856b0f5617fc27e90051c3d3f667109095043633ac2f18fd918fe42446a284672006) (q (ReplayFast.packedGroup 6 0x471e0cf809ea38b0fd423951c3888205dc29e51c18872166c24144338d7e10ca8dfc03f08c23b3279bc68505ee0d0c79b51bd80720fb426a805a81a70dac06951bb94e62b9c2e78ae290eb1cec17c86af075b21d41d651b9a04a40ec7698415106e11d28dbc64101d546d62268475107602428d9c5e90c2546c6360871ea35f10ec23e4fe589fa3f928a6c18b0a06453404751ad8a12118c21b51ab8c9e119c31651a990763a0a8d3c57108e1398e38a8e62a34b11c428f85f8a30f05748c351a38a7a151427d86d523431eac42f85fca33f17a43064fa5911a3e9288fd11f1e5546760d081c88133058404c519b886218428ccc161232f143c29e5195886214f28c9c03b077146462c18844a31f00940be8080a31b058c795518b82ee43628c4c11f021e0bb28c3c199038521162318844a0fb41f43c551859d6214a28c1c15b23030664795517f832a070a87dc51521f545f6013917aa15f08ac857517b88ca068404d517984ba027a8bbc3cb039545d61e582a8a2e741f4419483b8f5220ea8b8c7ab106545be0538501212545b611686390bc617ec8b5c1d70fab1f5443447778f2620ea056c003015a1dda8b4c1852099459e38a85669d2b08041158e94a2c74594438515b889a456a7eec44922c23f748b150f38bd2193c13684670c4a43cc3085165a0a620da8b1c02b1d1f1e3441083e50b963a3a8b0c87122bf228c037515d906a2214744515b8892112c6f48d431c2e45660d0904c938306844e047e39cf21f8a80ac3cf2029455e7468ea107b1455631d8ed6a2a739e489a51518022017a8a7c5e90c5d45363d48830a2971a6477a4e8b84023a2a8a4c0af05d944fe89f83d8a28f178c8a1514587f244ea8a1c63b20753d1e3638f469d17018c74581d69f9704647e551418bc641e289fcea103ad44661139118a27b07d415141a98352026a89dd08d1d2544e62d3867ca26f178c11390850bf544d60188451011d44ce26183ec9f4b0f5c026849b1f4944c61f98060a25f3bfc27950518a1205f4828501588be4052896c5e3044e0862043c141010e04f2895c40d08c200e41f7887d07d944a601c83cf081a20f2893c44102d601ea892cbc51d423a327fecffd07b13d0e7a18708a2470334000804ca2430614830511f872e050288ec24d00f9446e2bf853aa233178c75e4ff181363fc476651179d6a01ca88ac509221715fc29e4ff187363fc285cc25d1d9942ce0b39035816205027a1c1a5086e05043678d988fbf1f7c3c64ef3846641a274cc2b703b5141e281812c8a0b141428384a3105720ac3304e7b8bd610da70ec1171f19384e1e7910a9bd7008c7794dc180860bb26c5c0b1004612b408c80dc893312ec24c4d45811e39ec03644b1887e1bdc258854298ff17a4522c0691d3103062a18141010f0e5c417405180a2445470e40518182291404384431c3e31fc2028050902315cc294405181822914043844300a2384c6f58d451022400c76c8185032a362c6e084a1206a42b26f5c0870182291486c8deb0886387c63f81fb0052013c3c6878b0fb2061c73c8f430102009485c4f43810e030452290d91bd6110c70f8c7f0052087c73ec25f1cf901460608a45010e110c70f8c7f00563d0c6a280511db201ec6c58009000a128404d84271c4204f48594f438182291404384431c3e31fc01590d91bd607ec7a1804e9c3f008403d4051810e0304522844300fe3b646c5821f21b237ac0fd81850342065470f8dc1014e140c3be80030ef21f4c3c687c103a60144061812ca22b021c0608a4521b237ac6078c7f088601fc889c21f1d1a44463e9910f90364092885c5e91eb14366221824d00fd405e0c587a0978f405c7414a45948a04745e34ceb88a6062c0494bc799d62f1c8848dea978f436452280c1178e008c885805b0022443606d869b01b92f1e6758d8b178e38745e4d041103a27bc86a4bc7948a43640608bc71792018410385970386072c1db83cb1ff203e427b84f10d1a3c72885c06100b6081c0088ef501b5442611b910783fa3a52882c1a108ca3eaa881c4670c4a3d6c7d550d999d643646f5910187e643f286cca4521b243fe0198a4f88ce293a86cca45081a436287ec2371d6d17ae2f685eb0cf943666a28ceb21b237ac70990e584be43947414fc181b63f0406e50fb833204f286cc3f319d643641ec881d13de387452280c1023a08ac82d80731b16053c6e080b10046036c06e84dd095e072c1e28ef4a1b329146a2840d21b143e6053814704c543de3788612a1b30fcc06080871c261144018811d0b2e070c0e58185076e0f2c86c8bc5102617a43278e79103e025487ac3e521e3097486fc5bb0c5943660188451010e10fc06084270852150429e86e509360f5c4098e79103e02541f2825d0b76193c231871f0c554356115905a9fc71dfc2ef4a6189363f8c06f4a45a1e2435463f8ceb14c2437c7a78e1d0182021c70983ff0bd2119c826826d0c9e18940ca862d1b821fcc0a78a4494c331fc67590d521e243646f58203080a083411b825114c143660608bc7179243d42cb90d8a1eb31fc20280871c2600ac8128813103e17a4233904d04da193c0d0862d1c3e16ec22783e4a1e71fcc31650f198fe3514877c02921db101486950eb89ce072a093c453024d3e1610689a09e873e143c540e587ca3d0c74140df81ca) (ReplayFast.packedGroup 6 0x4c6e0c582631ce6025298cc1eb041546a612f91a8a62f065486152db80424b6a8d4d1a910e1438e8718834a5db1134014820325d94c163769304a62b1bec33e53118a12115c98840ab8156039c0965313807e007a7e2c0fd1f894c462c08568a61f130c2e182ec878f058c1e3527588a649d23f1ce670fc60a12986c67d1f8e0f4c8d6530b887a3b62984c50122f30c5c8bc5307885e18ca4d6c9ad02810d461d38350a60b1b8433e477780560ff43bb530388c200fc80183ed030a12d42ab5301887a4a123bbc77701d54bf623292fca5ff1d940e552fd83423f0a97dc25f0509426618182c088bb117484c52f9a37e10427cdcf9b0a594bde0e084eb038d3a1e14381e10052023c02680e7070e3a1a8b8d17108e141f683e804ca5eb115420592f380720fba95ec45525794bc607e856f03914bbe20392eb889a00a497552ed880e4bae23a87778eee013a974c0331cd14b9e0108e6e9d8b3b1403843518db60d427c5c3bf1f154b960cb81c0a5c7137403052e19d56087296fc175049201e20c9c44102d6387a05ac0b5032604f296ec30105814b6e0ba80789d673acc03852d98ae2112c23b519b883e466a96bc467007e16fc1f752d5906a4b4e0c383d89f6301a428c831d1f614b0e22892c2a5a316847bc52cf8bd210fc8d686cb086d4b3620091d3a3a6495287ac0311cf2207c87a8090a597178c11883170fea4b2675591d6a58f0f6440d8eab0ad608b42f18ea323ae17fc15b83150daa0dda952c443049e01fa942c587250946f6207802108aa46f495251799cea3aec0978217030a45e2962c40307ad4b0e40f8e79006247dc047921f896a487a960c4390b2611f295fc4550b264af6204847ea57700ac1f252b9844a4ade12f8ec6a56b160423f4815828a2052959c3d7100614a2958c09b039200ec01e8f70a55f1e34956c18720494aae40d856b0bf14aa62cf8484a54f065480152a5887a102c23f44198a5a106442652a38cee199c25952a1883e11fa41ec3cf107921b6379860e8e1f068480142cd85e221b2083c0ed0e1d03fe08382cd01fd0bce17986ae9b8310f470f40418082370294fc0df253b1a3c94dc3051de9465e0b59196a5331fac3ca529788aa115c2635295880600a422687950f3239e44468091011e013c93380e7070e0784743c2fb1d0d4a4e0a687eaa523103c08c84f8a51f00ac1fc804c8947122425148a7914e01b27acc3cf1eb13d46014844d20c23d44933528d807e11841f6528b8c8611e27d8cfb102814a262018472a50f0ae41008a68a50b115c23f52839d76085a93ec44d24f94a06287859723850a46148820ca4ff11448fb527d880211d293dc44d08e549e60538262a4ef143c83a527583164182939c24100dd49c60bb807aa4df09040394abd82ee01fa548c17f01bd0d2634086ae85a31a7417e80e705a10d16320863d1be50ce61a2834906722af2516ca91152628a41958a2c95272a441978335152549b6014907d009d497e117823119b1491e053924702612a6e59f8b3924be2c9c225808e952328ac5488341153549ae15c8b68a4bf2cac59f818b164d496e15882af24bd48fe935925b247d49ae9348233248549a69208ce4953b08a454cd26915422a641958a9ca4d349a454d8337152549a619883431521491607781aca11b423493340d781ae4912933c403009949962268090a4c705e4930c6f50a7d497e0bc83c30dea0dca92ec1fd1515496e11f92408fd739d473c84530fd54966435883508e9495e0fe81dd8572077292ac40107b1494e32591b2a4a300bc039524f8fa21f02926c3d91d420772925c029006230b2924c5bf07e1491e3e1879b00e5491634d82c6a487090c66d5241846e09046f8523f847208d4678523d8a921c3a04ac03108a2025291dc23b025148e62268474a3a73c4423a4ae7a3a611d22e9c5d315cd48de11f8128a46b10c420f864b0c1904a609483d6a467112423a5231889a34da917c431084e48b635486a70c5148ae014804ea36b101c01491b4a373054c7a64af79d6e32aa565c40323712b0e57b8acb066e2b0a675cceb245339cc131522796be3a0c5f745d38ba6489c2eb8a8ca44f2bd42e9c5d30bb22a2a573ca7315ca175457352258012001407d52238f2a01ba910c4590ca211f23e4c7150f91487e0c28564a43b053c280812ca43700e408e92198042016a90bc15521aa4856759852aa42720d40c390bca42313f422587f69f430f2c7d0520f899a0fb2906c79910d63b4c41a83d708e6126c2b7853e8a8b00c41f2453f8a7e107c2a2520b887a01ea904c05b00ba079c4cd520780424472902c2331ed9480e22d847ea4030604124807ea3ff002403d51fd861a083a8fdc3bf054947e60b08708a3ef00c41f151f58a2a06642b2429188b639a414891c0a3e71b7429750ad8a0242b28f8c8030a5d201e403884ca3df168c1e181ca8f8f1f1c42651ed822647ae1e281caa3d30f5c8f3c8030a5547960888023076e0efc1e28fc11f1a02bc7b451e3832a026a8f0c443078d477e4518476913b227409e51dd822e476e15e80daa3b31e7403751d78bc608728eac02b07c5474e78883d6a3a3053c03651cf80da47363cc8ed307b94476221911c8c2f119c818460f8c1e108430b51cb83ce082a3ddc7bb10b51b1628a813e8d871b0c362843687130e2438651c984e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4f428fc42701350a463e887da810b0214679851f1c5e110c76c8d930bea35340148bdf028a05746e480a7052238b4914936885230a4471185f51a9a115c2c7936285230214679851f1c5e110c76c8d930bea35345ef815d1b92029c1488e29005212845edc985258917d60428cf30a3e38bc2218ed91b260a4471484a10bea014420192c5103a3b4c3c98837157a38b4387917b1c360014749937b00f917d620282911c52021467985f502ba372422d851f1c5e110c76c8d93217a204c40e8e750f2642b40c2809b000a3afa2fac51f1c5e0214679844321b201fc8898df285230214679851f1c5e110c022817723164dc46f98d4d03f63e647ec80050bea388c2cd845b0522120c30389a68beb0214679851f1c5e3f6410f918b1be6100c8ab451f810a33cc8be80510806147c6a685f51c522f6c97e80051c5a112c1ec8ed3106e11d452783448beb0214679851f1a9a4e045f08bdd0bea126c2508d93004a3b640b781150836070c0e580df01ba066c0cf82ff00223fc41e645f58a3e35349c0917d00a2100c962881d1da61e4c41b85f5157a38b40d0917b1f8a070a2fad17d00a24b147698837102639d40428cf30a3e35340a2815d02de3d746e48d930ae242b471681850e1e386c82691b71be5147e8be805108060214679844d0a3e05140bb815d02de38a46e48d930a0242f4250881310323b4c3d58eb1106e14bc2fa8474a70345f40288403010a33cc2b793811a9a147c0a2817702de38a46c984a11eb94e062b7917d00a2100c9c090031c364e5e22492d508e54e062b7917d00a2100c0d081951c5a3724225850326db11cc8c1d08f106945f62d08459010a33cc21e847f22fa00ac8c1517d810a33cc22c917d20494d8e0428cf3087a11fc1f9930b1b2600a49b18e29217a45f640e879326d9021620280849d4b10ec7524085810a388c2d0917ca307102470d517d810a388c8be843b21de353422d84830cb6460687e8df2a2fb3e9c7174faf80523e7a042d2d5010a009c0148d4d1f5e38b422584750c8e293c6f94faf810a00a48be8d4c957b112c2b8847282474a54037408587b220744f7806f010a364c72c8e290246113422584491a9a38b470d84bf1ebd048e72c8e2908ea2af404ec6391c5d02161ec881d0f26013c4f7806f102639e4742814517c22f740918e2d089611cc23a857104fe38a46f9809d1a9a02140478dc9030a3eba091c3d9103a27bc7428145024638a48e893811b92107c8c04123a11a0f6407e8e85028a204c2c28509230637240428d4d0342070a042ce79089a0a1c047812301094e561128ec6a72710147e65391886e40061e89000a71f08cc9c6d0a700dd3d0e2028f42a71710147f34ebf9d7e018c70d4f438406434275fc4091d7d05f60b5850f087a019422d920b001200347a140c1888205f4058850f01824632506c0c914193d7620192c510323b4c75888371eb92f6e7cc817717b6353289ec25d22794e2632a8e7e910f3a4c443905ea70f13f422787aaa0db146404f906d26ad4e162af871ea70708048b653819db233cc036814f1b924dfe28a9182a6fb39e4733537b849a37ca9bcc45509014dde32d8480a5df0804977537597be35328cbc441232d2f7e5ef9371190d2f7e5ef805117b60fcc01083f51c364dce01c8f30a6e32f7c028840717b52f7e5ed8dc1080a321a5edc51f1c464c2c9058dc11b260024643802926c638a485e88131cf21dd45ed80a71c5a43ec6e4451f889a147c6f98bdf1c5e110c70f8c871cfb07ec11080291cfa013a5efc25f089a0d1423a88350fb244b228fd0d91c5e178c11683d91036204c769856b0f5620dc2ff84fb08e61b542b7851f1c5211042a04bdb8052151c9b48dc917b61e34435818707ae42f424d8d9302b6045405880dd004a433c6794bdb89fa114c0148091011e06341c3854726d237245ed8bdf009e013417d81e10f6a1ecc9b88813103a1eac4f7810121aa33cc0ae85e31cce38bc86c8df2a6e342f4080536f8146000a8fbc3f923ed4db621e847f07e63ab29b5c4bf09e14da60418e2d267e4d9e229808e957b087c55e822b19e52af621f8abca6cb00940404e7d8f1639e43c687d91cf94d8e60790ef190d4d8622b8482a6bf1684242535d8c7221c298dcdf3028a10f470d930b02ba364c6e480a7250a38b412f931aa41300cc811920925d14d6e1fb91bd1c3518c61ae90c68c5718c4214862aa6b3110c0405083a416116c8415357816204ea9aac147029634229a9c54b020d4d4617e8348a69f03e40d6534d8b42120a9a5c4e701b54d266b6814f19794d1e3e9877c85771a1c15d534585fe4d0e34a8ef4904f178c41385fa8d0705e499a42f38d060bca9a0c6b90d3d4cfe6a6818b1c594cf61ca862e9ed306740d18f688e1b10ac38647b78f6e03fa99dd1cd1f2939ae73581da90eb19fc43a53398b0a0712042c0850ee94cde1f98128a66b1bd42a046bf8d7e1a7a3efc0290fbe013a999c3010f714ca6994812ca663191c23a532f860a0b1287ac45121e94cb61b485429fab053418b807306a63f543cd532b8caa4702994c413011d4c9e12e82a6a64b19643798612a6471bf430953218bc63db2459c8b51166007a448c30b0eae22427bbc19502ba40a403d80111eed4c7e2048484a4130e6c9044f3980463ce238cc719034615a298ec68b0d69) (ReplayFast.packedGroup 6 0x39d4250814b014e14049eb8f97019a14ac29780ab07061b5c0c8857d0f96216aa11c23903f644fa253c4a7284550be769883725114c3637086ed26194c260a89308a85b204c8124acb8c722b2a908c833106a48449e38c75224e317aa15c6cf064950a629d84cd0ed5509e2e183f0a84b112c80e52ada55a20d2a11c0b3093150861b480de8a0b2de45ba85051ae9407e2f1901e905712ec42245fd874e17f2251c4891056128aa0fc71b0da502fe05f8774a06b058c81a541d88924072a0dc50325953ff67fe8218a833501430b5417a7f60f62a0ac22122ad504e40d87af8ad61802095c7af0255504611c8ed6a81f11242258df89cef206415c80a71ced27f681e80ca8fbb1c543ee49f982f601e2085c9fd0b9e27e2057c023021602bc06e540d8c8e21c6438940b9e222f12a04c5e3278d05960b2814081df03bc1765407a79220caa02c25d225908662f1822d0431212e320823910964072a01c501259544b688c8fb79f6e44b29efc46127bd4ef620083f717c9069e23281a7277a050a85bc227216d50062028c96a7ff101463953fd844e3a229cdc40127354fee40d93f98ad64462996c3f717c53f5e2f181d70adb1f542ff44d58ada13542b44801a07a20022fec23d0c7e1b647eb85fc84f7140c13d91368183412c0b184410a1e463c99680c0a7e312b406050278472178c813427b8472140c2f193c70f9a41e413d81d6a04f409c9f853f78ad617fa3f2c8850fc94fd6287813ea7e716549f553f1847217ea9f7c3f7080a32229cdc3f719e93af611685e31d7a1f54746487d88824e6a37dc03f07de0fb443e825483574fac29e86fb03554fb69f586ed03554fae2a0853f095606aa859c50f21654fa60a78eb327d106a601d81a8a7d314040a7852ca7cf1a9c35581a10ad94f961e7841111554f8e1df8378a7c3107c21886129fe300f47f853df8d521aac01f83f0a3cf12848f390bca7bb05340a98c4ca7b709a40cf8e5ca7b3140427e8c68a7af42f481790aca7ab15c42bb8ca2a7a711242258c8c81ef09b49d591c90bd2119c327862f01ee0a9433a83cb0e3d183e12586fd0c1d00be01790bca7a3457c23a53cf8abe158427953cd8d520fc29e5c24b264510a620d8428a793112c9e3c5030f554f1628084fd1bad4f0e15a82b102814f064178140a663100499853bf8aea11ca384c161032a1c249dec01101354eee1f993b98b42480a9dac6fd087605b428793b4a76f097497453b58b261502866c51921994ece0198f38a7630f5c9d7cf1108f14eb620f84310c294eae23281a1013d0dc61b8815f064d406633286710b692f867ad901881ef09b423385e917c2293c31782a3054a027c07b839f060e39829d4c6ab01f20bb29d3c6f323614e9615182a5060e083a976c43f0dfa05e47a0514d8d2216d26f9c40f1be53f561178fd49527114c8a6487d804221f2433c22d10cd2206033888086730ce4549508d8806423280bc503202d491e0a392469f0709147c145f7882e17da8fbc45123ed3fce21e8ff2a3bb191c97647198b221c628a3c227228d3f261238fc8a357008c8ee4fdd87fe3f725f0c26d23551afe2218be08a8b11442a24385870a1afa924c45f2491498e2ce9262a403110490053a3887a01fa219c3850865472623391c88933144424c505188824142822c19920893e5e0a58f96a31f11048c7534586c64d1206bc30301ad034e34a80d2885310a430953a180521dd2991c43f26454e7e1df82a8a73b1dd43c5804ea4fb191c93e539b8a1e3d626c5c1671b154e6622b858f1d494e0628781610a814dee3e1879b00d94de642f85fea6ef10249bc535782b6065c9ab838d03894dd61de81ca8d331a642d7537188163ce29b4c40126c54b960118f390222056c086846b25c94d8e96a8abca6b7008c0888ff49e473c8c314533f90260f6298dc197076e071a966c455081626628c0d1cd00dd45f608491daa237165c08e8f8a9bd710346f5501d8c724b327e2c57708ed20561eb881500d938be01080789c5300940b780789c4700ac9334d9388920ff495d4cf38872164c901499b8a12446a18dc15f0636065c09d410d9336016c086805c933700dc01a899b1ff20182643c1990a2a057c09e4be1849e01f25eec439257d02762c08482810b2f747118085190e02746798be10072115420589991c523ce46c984a102aa168423f843b1c5e386e76583dc9be710ec9bb4be197ba388c0428c87081e386c1fb809d19e62f848c04dc9904235360c38bc497c32f747118bdf8caa4d7a017c02f20b52f76200809d19e626fe75a90ce8fb7008c7bf409d8fb60214643809d081e388a04ec7db010a321c04e844917bd027604e8835030e40743ed409d8fb60fcc23a8085190e26fc6f99207013926fe1f993308fb72f745f087db1c46021464380211b8248246a691bd25ce04742d08061090a0a6c98d47db9f8a1f6c6e48085190e00845f08bdd26b635348be8185267e162c08e81c900c2016c183846b1f1a37cc1c7825f137d4d6e0428c87236f0084798c0331e6145f60428c8700423f1422693731c3600c48be808f1be639e490388331c5e18e423a517d889a3f14018808f1cf220cc9984fc59f8a444e20080509f8b02149ad8c868fb705743ed93749ebb0fd41ec4ebf906a38b63ec825f22592f7e2068e1a8fb7021498b8c868beb)) (q (ReplayFast.packedGroup 6 0x50040c281a1080a014411e8c951926140c0a892cb04f60232138c5f51eed04ce2c28509109d02ae099854d01563dcc7bb80a1026636d41388467280a027a055c13301561536002904681573dcc7cc813304e2028404184672186026c00887bf015627f408a816f00f2070406d836104a502ae05593d7230642f42a68b73a812204a3dfcc93284637fa099c2710142065409994171b6904ce0c282711ee602840998021004a1efc9eb89fd9f7e31523dfcf7301421efc5d38ba9260637fa3dfd41704e109ee8df825d0f7d04ce0c282711ee60284233862513fa4f5c818827b04ba2dcc7df8ed902de108403c8253026648b45d491a58c6a409a099c501033e06147ad9189057a0ef406d80df0396028c24d856f07ae204c40c8e751d6204cc29483150daa0dca7dfd4231afd2dce15a91a484f727f4280818527ae189423381a1033e46fc7668011234a2dcc7ad918904f605bc06e80db0936512c15e8fbf07ad09ee6bf8d951b42113c13d4b738d521a9c5b9863308423b628d2c2af16e245b608a816f01b540c64fe818527ae1894818825d012e45b48968c72a2db0474798805922da46947ad8301060e50d48968d7ea34b44b45d4516da25a2e9a818c5010c4a119c0cf90311d9a2c5458b8c5500222f848c4816f01ba036c24d944b057a0f747dfc1cb00a220642b781510dba3efa4fecf991bfe50648a38c9284e309c400289fd030a411e233809a93fb02847b982710bea37640128da3181a30249eb93031c8d20160538149057204b440287c101fa27f2138c0a11ee645b47bb8dd91f32391c8238c0d1812119c1388625013646245f0803b1f9e393c9e4856f230646946d153c9838605d40288ee30e0a0c5c36d89daa2db3dcc0508f771bb23e64723818527ae368c0b78079181a302470186251eb645b498b8c96a2db0454798943704a53dce0508d0319be506461780a119be451c68140a1880202823e3d4450f8e42b2564cf730c0102860508ac922d9460e85e880328892ebe27281ca8beb0014004819502ba17d2564c46715922ebc00291831d994c0e31291c908ce514a5d7cac926064f245d751a582de51525d7d43d007618948e491a517622ebc8c4940f0c7a383c7e781852891503ea1e803f281e00ec31291c928b151361ec8243289951667cc8e071eee36e42808bb1175e4624a24908f030a20d47e784710aee383a8d2c6390342162ca2b8467239218947bb8f99287a00ec9d5945904ba00fc2f191a523123f3c0e1817504a601f420f8565096a516c8ad86dd10cd516ea2d8821106a475423885771bf9516e3ec8218a34b2e8c22485e3204a206c4098ed30ad61eac41b91a4a8b32eb45d58db723123f3c0e18e0b02ea3b8c6f68705062e1b644ed543d8c4a4724233917b013606140cd9449279350f47cc8f771b6e178c9e4942ca8933e647bb8bb1175e381c6dc918927ae178c6c1816f00f2087c81d863d1c1e168ca21cf7103954c0e8a38ac98c4a47242338ac9000a009404d8185032a4c5c5dc8bb51b7636148c48be127ae51247044ac98c4a47242338f771f324c5c5dc8bb51c1236ec8c48be10a022b24706844b0ae2510c40988191da6207c41487ab1d6220dc2f084710c6a51146c2816f00f2515410f81850ab21c2c31485bb1b2637ec9819437261237c2a2ac09b0022036c17f81c0a88b1404250814b0a553f3e2d18fcea88718942338bb523922ee45f08f991c124b1485e849b1b0a05bc06f8079057a094a564c62508ce2ed48e48bb917c246246dd8e090342162c0e483c9077a38443828df11dc62b2298bc203287d460e12e8ffca2db02848c1916ca42316cc4f9516d88ce4724312931722da2c2c584918917c2512463a9211000a009404d8c4f030a06549eb8c5ea4234724312916d1eee317c2808b09161646242f1944518ee112c2b89211288551160d0870f0b16070c638817508924b2c63754438c7211c298bcc7917722ed4019811d0042303c861931722063cc402c8e09030a36ec183830127ae50d46c25183a88619042339183000a5046766825d204d460ea21864123061054a0851839f323ddca2194190c8251148c1945919355116a2194191f323ddc2a39454a88718948e4846728862c74590944517c246246509449193a191c96a91a6a8af1aac3538566a89718948e48467055e0bfc5f05183a306512c63354558c82515ca2a9459a7b244daa2bcc9b28ab50149d5545397c24624a24545183fa29caa27c23d0dba1802a26c6dd2825512e2819136a2db00cc08e802100b207d48b648058292029c0e181cb030a0e8409687c50f82201481e8355019e1b5424d853ea8933f642cb817703960ef4129543582de50d2a23c4dd0395511697e8c9d0b1606845908b1d08ce47243128be1231206a40e481c31ee20ef40ae8ca50e0a32147718c6b159315dc36d83171591510e019811d004201640fa943f844244fa050c401287e339480e84470892112c66e8ce3007e0282a20c44b23a511e62bb84788c4f05cc06e40a1897e06842c5856707e2189c050543f9086455a8c1c4fd2306469aa1ec44b287713f48c18abca34f112c8d35439832a47e2a1bc171077a0af4a1ac1cb09ba037a7f5cfeb0c0150ce35284f6a86316cc32f89f29dab4d0c06f485b87b21f2e76a85fe83231b5429f40aba17a206475887b11026) (q (ReplayFast.packedGroup 6 0x206475887b109424f5c0539445030a4bc4066460f82f20efc12586fd06f2183c999939ea96311248e240cb8b423a92023c1d30002011c06554a1887e4f84a508540a95f08bc02854ada252390a9b8c03926e152ae2d0840f090952a635a84f88cdf1154337508b81c6422c06e546b88ae1604a3554a78162056c0a053d5a7aa326c2ba8c9ea94b105410e54a38b421164752510b8a1205cc8854eb382b23acc93b536b82e20efc0e552778db63f92417c58b26d517b621f90b324ee0e5c3078d99105e17b4306486d849621b2a34c02328d15166226927b28b2023a298c6db0a6152860a28e8490c31604430549f816252760ad80daa5c70efca3d4f7f8222008c9718f7ea9371e8c73c818710660f5c291927aa43b028c90e53afa75e0f62143c813103a39e43c98286a8b315bca2c513d8dfa10fc30a4287a45644f41435153830a454aa4cc715010937ae01c8dea9c3b008c02e8e1d00c1525e1c9862e9803099c6005047856a411a240c40f0901524e0c2813aa91f0f0415453db830a44d272ec40f2509300613582ec956720d491c47bf9802069a27ac4f501c1027621c809c8cdf102423e44f5855e1efa18dc31b1f4e0fcca4791bf156600cc79c92e927b639740cd932d023a421c7fc86ab0cc619bc35284f509ee165c2594ab38636523c8df8fa707e62acc20093ef0cba524aa4ad4951c6e0fe464c549587ea100c648532d88024cb2a49c40529230fdc648548f84ba08cc815548d84320a440eb5251829a49425efc159029a375257cc51b086d2ace57c8ab307e62f7a8cec40907dd2ace11983d9103615ac5594f118bc640ea608cf11182145ae9d582690b160684a2b917b007a11948c48be1078a4672608c57508e10c6e7d383f317be0c6a58bc19920212b0636b8a608fa31b5453043ed88a61eaa18dc2331f4e0fcc58b85f31de616cc3e8938f15f2304464c8d5f07ee04741038e3708be00e48948a3107da0fbc02d8e4d1b4a130c00490171cc2376c1db8197063607248fc80510582132472482b909422b02744c29903952be611987d103ea45ac1198ab38c6e3a223e8cef31f4e0fcc58b938f210e326477982330c6e1f4402886d914c341ac30047d19de618dc2f985b304663e9c58b87d107ba206c2b58e888fa318dc24d948d0c02218c43487d113de01cc0a28a6118aa03240ed4a618936045406f8a611dfe1764559836915f1523636a86d728de324a068c8190f620342a45c7af0f39522615c81daa90f029c3ba529fa53e13e2a42c1850115520e758852ea90319cc37f547f89361b54a37547d84ba02527decfbd217951ee2d08f4aa8f3166c21c8540a0fb00a483e54778d4e18aaa3ac65508b24d32a39cd2b028e346aa38c459265534be088802303960f1414c8d2f1f8151be2cb88a29dab04540b984ad1daa5062a36c4fd19054f0600493c0a8d71424961546982e63dfaa33c58f0909504ea0983d89edb1b640a98f6ca8cb054c039546389363fd258bc2451f4e2c5c1f983cb0b46047403081cb03ea051473654618d4a1a9c3b8545f889a4f4258bcb170c6a51762f18f82a61f178c1198ed6962f3bcc1e58fa707e610141fb865d1912178c11985a320d62c5c58a85ff0daa1c5e22f87730ede1acc38b804107da4c3c1f7465d8cba4aa2a2dc44d20393bce92a8ef3103940ae037879d1d5640aa773c1111dcd51660c281c4a8a70c5c0a6928320e15126435818710294c9e0fa9326a87b109420e84829fbf0f3c7ac862f235a14347ef54358942473482d4f2789563c9a9ffc50f02da1502930c023241117d62c293c883d70c5c941417f82fe4982046c08d0bea07ac7018233286a17d40f5808d287a35fc01f8eb707e63ce49ff543da86a17d40f5808d08c200fc75b83f327fe20f47d58e01030a06548328db4a86b17d40f58e03011a08cc2fa81eb1bea42dc04641eb811a406c0f554238b461dba9fac16127e947ce25084fd23e550061e1815f038907ae2fa808d03d6500487e54198b2e12b429f540f871a0d6c41753c982e614fa9e3c1150b2e05cc29f81c5268a037a313c115095a189a912c1550dae3db205fc0bf00991bee22793c683d717d48829225146210348018195023a0184230803307de07ac10582d30b66400c0c28461011a1bec9e4823f13694f267258da31bb20894832530387ee3652912c08d244a08fc2d9806b246709544da52258bea38d4046916787ee43f28afc86921c727bc82f50b787ee3ada823c2af01c140c62c49166a037417c7dfd3f90f39130626092248beb10042fa4f778b2e070a7b9c119095a13e24fed15f2465228e0bc853e90cf438c23a47bf85fe0bb22fac08d00d6210c75b454d906a4cc2055c6391dad028687088a32661022e280808a811b02ac1f98f73236e09c4050854d011a4ffa2a6c40518c9023605080ab07e63dcc8db94010c4a4724233854d000a45ec04d8185011a119c7b9854d000a3b3412e80a101560fcc8db94010b2e05dc2f1886727f21b5440d901b0a7d15367b98f99014202ac1f991b7280218948e484670a9a026c04f803b04ba17d485b8291043117d658b8b151926178c43391891f9e1b5c64c454d9ee63e6405080ab07e646dca0086252392119c0c281a1011b02340ba8405192a2c5c58a93f91926140c5f0918910360f74045849b18aa09ee15e80de811b) (ReplayFast.packedGroup 6 0x187c1f742958b42103c08e8061090a0a540f392b504e547368e68072a397047420780610b42472c24252b5871e0e6c968527188a21f8a8e5c295239547ce22190dea27349c400491f8a05b00a4743804ea057143c0b3853c82cb14640b24d138de240b2676cee902e6211c9a29418999f055c8f94aef847e097c8154831843a20c256fc457256912ee2c18509108a1c5425d930d28512b5624d8115105d28f628885130862118c38a864b24a6184431486eb227128e612786f324a516a6326848283db07b42d485c4946f1d9c78e4a2d829a054c6894339945a0ce451e8a37065a28e251ec33f066628f2569cad515be2b4c3998aee95bf1cc43a48ade95ab1d143a1872b15a932fe6768cbf0296333a907c4e3241d54b631e8084aa574b54998455d9d9a0e6c04d455b8aba156c21b5529887e1bc492955278802455a9e0c16f1c3d125621e936081eb125407a80b8a63705ac28784410b2e3dac2a0931b27814cd62ca9334aa47116c241536780524d9a3f0c41f269908763f0821ca3af217c75d91d6a9c700fc23083ee908f05cc08a8846a93b0e940964ea780463a9a09dc2b1056a06540ad813a9d4f0abc15a811129392df615782b51e352cb60118ea6908f12b406f454d88022df42a689bf0cf219ac2da88469393057486c484785be0b7416982e129c60934125864f166617a44e48b2d108e2ca628a9522939309341258b3305620c5c4eb484785620abc15a8bcb167a272408a815b278604ec06d841f032a008c3068b2715fa1b542008029108d272659e866b0cf60abc59484b31391548e15882b52a45524e40f85449537118c8074847964e113423482b1056a2cfc2b88abd09fa20d441988471cf214b40478a9b028a524aa71d5272a52193c4da82a9077e538a4e4c4a105722722a93d5272a53110c603552785be0b4c2f4864f01ee41fc593820f08020f6440989e121ea103459a55098dfa228a8b6c2af056a00948b654518402549a989c4431db115362a686790cd60b7c16982110b6a489c5848201134d489e2009414982b05d495242b380ce0acc15a83cf262515365be95130a992f2e0b0946c969b17a421f91ac8a9b153459786790cd60b7c1698401169a10342da820b28a12d365a68b2e9727543c8704b69844a54a25a6d40d21fa2cd22a6cc0f0042110c84f86bf1db201ec03e815d043e2e4c1fa8c15169a2da42a68b91179654245bb4b69888600845b44c158042019416f82d300663dbc2128fab035e082c02c4b9397862dbca848b888a9b11242a687d9030e42f45b68b6704be0c5c10b4b7d88d20abc15a8b93163a3f9c5af95131686303c010909f182a2fbc1fa952b176a097c91387a3030e42f45be816f1d4d54ae5c98b1d2a262d0c60780210cf219d433582b1055e4b7c2db8bd70e0e275c4e5833713ed3f9e87f808c97272e4c5a18c1f880626fa5c9c2b11fce2ed460f8b5f04e22e4ca95836f17ae542418b8b7d1322205c0a88c1486df0ac4157824906dd54ae16f82dd05a60b840b781752a5653aa60fcfe7176a1134014952d102620747698e790f2620dc04792672512061407e856f0392070c1e58177183d54b620183d89fcf100c2348275011a2d7c226802904be02443d2888d1fcd54aea848bd6a1bf057470f4b699c3e1afc76c815d16d12d365a88b4b2a122d324fec44913fa0f9431a90deaa53191c4fe552783fa2c225b4cb9d16d254245c24c1f983e15dc60a436f877e0dbaa92c88d2a3d548e0cc8142aa4300a4a8fc4071d59542615882af2a1154761128b42aa37061c1eb520d9d0a01bc0a2920caa33191c7645517880e26824efc25f204d1dde32382030eed274615882af138b27144e8833713bd46a632391a8aa2b0cdc8eb5513880226fa84fc0650042427aa88c06f2a1f1e647699254aa1b10fc709550b8e2a16243b7550985720c5c4e1550784da119c2f4864f0c59427e15982b5079e427aa82c3cf05660ad4011909e834f14540d35047804604648235503849e4d62a36c50f27850c76a368c8082cb02c418e816483f307e485649f9804a27e2a80c229136153fe24d919681a303441eb50bfa17e013298ac43f262942be05390aea9fb266c24c86e8a9f70fdc7d3505380de414c3cc54f9829a49baa7bc22b20c948262079208a9eb4ccc1bc54f38bae075aa78c6730e0153be0a98e6b857239ac03949f9849227e2a76c22d03ad53ae5bf8b7d05d90a8e12482a2a9d310041fb8e34835311940d454e783ea5236116948c965b2cb459582eca29b0f4c20e842f0c26453430854e5845233a2a71c2291665426684c80609b87051c6e15261881e4982a70c40f19e5537e0a29116a4a349441ec4c1187b2190c60854dd8a16131aa6dc11d0b463fbaa6cc6ab09e5535e1e5859d039535be6b7814d02b235d2a47c24b291d535615c8ea2a9a707d489f548f8cb2523a98ac6fd27fd1ba6374931486b70d6c0a051dfa3be01baa68d43516e1533e0a18182895312a405980dc9e4b10fc79253dda7ba31840a38c50a99b4b4c3d154cb82e21bf4a0c54c9825e531e20b821ca98b168432a931ea987530c0a681591bbd530e6e3814f1c4d51ee0b8947aa98310e4a3585810f2a204c40a54bf8c860212a5ec509202152ee20789e0a97312b40bf54b78872143c781c4ad1e0552d6204882ea96705c497152f1a17a)))) (q (q (ReplayFast.packedGroup 6 0xfc98f863510fd04b61018e910f16207c3c68187074a21ac1ff8289017a113c8ea84b513660144605845b17b22f5c8e4862517c2462442c8c0b136601440e581c9028a06140ca8dc70a0604b40538d91261601b46784859861613cc24d83da85131e447b08203181626cc0288bd917ae06849d591c910b2189412e9189010a072432283a10511302e4d98051255a33c421e8c0b28ea37c2605c9b300a24ab4678930b1b2210f42d08d4b22b6102470c8451081e32141f982031d2249b43c6878b030a061c73c90bd1816389c89c8dc6a55b456c8e2c3f3137d456e8e28e19136601448ad84391c4e10f467892ad1d2a321297cc4051cb14ab64d9805126e22f246c851c5936601448ad843d238949f698f861d0ac548362d092bca38b33c48c6c3f7137d45ce2c990f2a2b726cc02885a121e7116423f4f9f82ba482a7aac02913d133ae053814b04be33aa697c4071579147e01981950a3e43224d9cd2f190a100c4d990f293fb14248e149b388d234bc6428f55080627f46a591731365302e0148c0b011d27f6226915b1a5e3214201918d08ea18d48e28d2f190a00a4226856f08d23d542018813103a061c73c87931f3e4c9c0bb83cb13fa389a8e2cd2f204a32128c6cd2f255a32128adcd2f190a100c96a915a981749d40c280bd1efa302c8c6517384da4be28adc4691a5e32147aa827508064a2493d844b22b6352c38780bca2834b548e24ff5804a3fd2697d173017a162c08e8d2f1b8e06648a0815d038534be20090f31a5e364405384691fce352c93e8e1900622614906527da2e648e689480bca2e745cc41a8187080226fc678920d880234bc607918d9b2242f4713517388022af47138c0f21e726fc6784d2f880226fc67890f31a5e37c28a0d51319e143ce9e0841f22e620cc8a08e791b8e43cc0c2918ca2e711a47f3927d1a9545060b7811108d23f9c6a588331cf243cc0c2818b0386162c05e50f388d23f9c6a5913514623862697c401137e34bc6784f7f889a00a48b992889a5f05bc0128079043e100469794d31efd435e2a580bca11b00c438a846301cb18bc314825d0b7603927aacdf100a202348ee8d4a9c57097c22991409c4b163c24a4def955a3f026a4c4670c4a47245f04cef8792435a5e7c5a1081210f490147c988c61f223c0cdb121fe349a13bc3cb284502f63c0805108022f3c67780bd04ee352487f90fd1bdd09de3c08051080209dc96a92389b8b1bc4a948d8f843e483213bc78100a22f3c67780bd0c8e37bc87f8d490c86021431c8e2b08023ad4037806d043e0514a948e251cb247446c782771b893cae20088669c2f0fcc8434bcf8f0201445e78e2b017a3f9ca2d8d489b271134641c4012a552f4e2008647275d2f3e3c08051017a481c6f78443004201f410f952693fb15dc04242878b96364a05ecc83017a0a1c6a489fd1c561e04a2d805093fb00a43c08051089a107c5e78bd3087e110c7128cef080639646c7929500da47440a28dc51e560614a4d808e850f1e040288287088633bc20189fd1bde423470b91bf04ba3d52846c7810eee01424fec9fd043e03da143ce2b0f0201440468a4f007e507470b40bd99064e546f79539017a087ca9e878100a242346a4844d0c9e0a1c1ec508d843e293c01f90f2817b54e49ca8c830f02014405e8cef080e1e04028806f0f3222346f789fd2a4235224fec78100a201bc3ca881f0bd2293c1368467004e00fc4fe8e16817b320c9ca8def2a72447400280251b1e1e040288403149e35241ec80291026423475180bd0ee94c9e226802901224c9c9155193949e18948c95539aa7238aaa9ec781080e0142a9ccc830f024e0c028539599061e04028931788064c5a7aac6472729224622c8f548f0322443c085a108b211fc204840f1c2e451464155379e4609ca948c6291e461b2a910d0b91d8d457e2d292209f3b103c7404bd587e63ada5e8c6570b3e46ba448c78104ea54e47128bd517a2106c210843d087633bc715823f0c7650d46c7915f2146180404286d50ca2417c75b879d0f320fcc20283f71ec23b4c6418e1707ba167c38b849b1f3a2244948515f8f0210f4677843b22be38aa7b3c3a11ecd1e066f7953d1a9254dc677930b1b1e54e471284a12a7e38ac86c815d1b8a481c0538781190554fea9b8cef2616363ca9c8e2509420f7440d856b0fa63aac2f1822d29da08642ff81f504ba418ca99553daa6e33bc9858d8f2a72389413890ff1b8a320c05384a11c42385ca429002aa6f11642d09536aa7354e46418c0f19de166c21c845928e216a44cc8def207e38aaa9cd5391a921164a3889991bde0fcc73e553ba55e48aaa9cc4390b36116ca3885a91bde451c715537da1c24df43ca553786363a94715553587e615bc23f470988b61c22a2cc4c71da213da13bc44d26fe02ec088935b093654e45189537238a00c4a9a83f5050615dc4098129010a39e4741945904ee0f2c6f75539a6b6126c9bf8835030e54d45188e16aa6f36249bf8e16aa6b0fd41eb55338dae1b740425531828a3702556c009155948562508155242a416aa97c11102e20702a14c15924dd487e20f841b012a487c93f530d830a05140e15241848a4902922c39b24894ad61c7839b0391472e1cd93a8852b047420785a100c212148e582d9061e13e427b848d252e0a548828033098e) (q (ReplayFast.packedGroup 6 0xf5ca318dbc8faf0fd43eb8d410006361c5df8bbb252a01b40a2836326c6382a1b1c115108e30242cb8ee903860d8c17f839107991f5e58b8c7b07fa11a4227808d2282000c6c385711c16211c3eb8c0929960adc6de86d51faa021258bc0031b0e04640198023177a2f042338f3122063eac7669437032a0974042822b28a636f251dd31d09f1283687c8e7324e928162c58515162d0e966979525106d0d6e1008e18816f10c487a402d88ae11f2001c35b18f610141d28e0521e6382c05b8ce706b631ec0168d41005228146de80a702ee166c0018faf08a22f746fe4a05816e339c1ad913918f50e9605b8ce706b631ec8798e0b08060e946de8a0507ae126c9404a05816e339c8798e0b074a36f40b5835b18f600b46a088058052100c2268813103a3b4c73c8793106e023c933927b030a03f42b781c2874b0d6c63d802d1a8200a40538bdb06b631ec201802d1a82029c22680b719ce43cc705849b13fa383c0c5927520fa1e8c06283a504c502de1ad8c7b005a350401490f31c1602dc6de80a7028e01b43ca8e791cea1fac9948e0f030a14242c290111bfa0fe474240b786b631ec0168d4121e6382c0b080b70936165c8cc843f087238447028403089a34747d740b7a1e6382c0b0835b18f600b46a08597016e381420183d7089a061c7d740b7a1e6382c1ad8c7b02c2143ca3c84051e9a04a40a980850dfa456a016c35b18f643cc7058597005a10e42d4911e805b43cc705859706b631ec046843f140a383c0168ce702ee09c46de807f254a140c10f8085100a0614844402d88ce38141ad8c7b21e6382c0468403177a00b45e080b71b7a051c74240b7887e165c28794392332006c05b84ab1cf52816046843f1c0a100c2cb802d0a123d7c97e8e13096a339c6fe94490056112441083e28a0f141c0628a0c8a0f28140638a3a86b743cc70585071b7a05841ad8d41032a3dde08e8f7686b70d6c702840121e6382c6078ce706b638142838dbd0b2e516c708843f262a4664042849b237149be80e8e108a0f43cc7058c0f19ce0d6c70281470a0e350403687950fd6383c9568eb48a0f0d6c7028401220a383c8798e0b014e303c673814724de0614283877b0f8149be2cb811d181e339c0e18179010a448e75a926e86b743cc705912306b6383c22b900aa24743cc9668e0a86b70d6c8918e750a8e43cc70594e11a824d9493c8dbca6cb43cc7058593081e10e42878161023a46642428541016a0184252945886b743cc7058439028a37046738153028e166c0428dbd27fe143c207811d03962ab41ad521b87ee0f5a891c81321e6382c9668bc51bf943ce25091231c1e4d9467390f30042486c7028dc1028a3e7c0ba8dbd010a029c9d087c1207a0ae406753a1814e42b413181852046350290dd1231c1e15c487993c726ca339c9d083f5243637f29d0d0f32246383c9b28ce709fa128485e91e92846204a879d1231c1e128463d90f31c0a112c2b8942f258943ce8918e0f278e4d94673843d18f64e8485e88191d6243cca2291391b7943ce2b790f2a7430fe49068dfca247526c8918e05087a4a149d0953127dd448e8918403255a31ea891d0bd102650642b794d3224631eaa69d3ef023a05140a581c3033236f2a0cd0bd1da620dc40c8eb1288a36f4138927b1a814fbea4d941926023814956949b0042162c08e8aad27de36f40cc9028a833526c1f9858b023a5062a4dd36519cd4f1e1f990bd102612849e38c7b29360554a118ce6a93713f41f991e90ae2103c702542389fa051470f8dc108863814708844b1ee94f1e1f984fd217a204c9e394230296055c6de808504e2350422987ab0bc630547085423a78e13f41f990bd1026207c25091e90ae238142048dfd227200ac22783e31b7a152c9eb53a198f64f1c1f990bd1026448e8918145029636f40cc851504e204f46a080a32741448e85e881d0f2620643d884a1224603f42c59419a7de461c6de53efa17a206475887b1102639d42508501014e4f5c81c852f019e061419b93e7838605d404253c787e63964673539d9c224e5621d85a8a55b0fd4956536582aa128472c840107ee38146fe85a1257a10ec70d8e10a64f12ac4cd531b806245ba956d1291bf91246248848f0281419e221824f26c939de0a8846da17a128473b4217a0ce11b410b51cba11e38428dad1d1029e4a628adc2331c2144e61009139080a110c21e8e11011a38146a0863925d544e6202815d00fe44ae10f913ea23f3844557d0251553206c553c7d314b30804a764a578c46159a1d9c1e723950ebe157830105d90b2e1d982cb075d295652a8aa714ae154c5574a55955229542a48a589553152c2a78aa8a1ef08b409650ed825a08e49208cda9c4f18d487b94be9c3300ac1fe939c99df168c6774df1887e344a6e3d201263516a622c85a885670acc8954d91895a4f1a6a5c40127dd21f6034887c99e318e48da49fd8b0a27f251bc30b146d0dbe0ba836e990b10f49c44c0b8162447a56fc43915bd28e62218a38813b115c04e486d8cb221b2099c1a3026530260b9941897b311949f349b38a9a3022096c9b300a2456c605812d1be243fc2048c851c322f5e01590ec90ff087c42cc201227d1b263648436825b302c4d98051025a3214144c29525d104b64d980510b42302c4d98051025a3864202840929c6) (ReplayFast.packedGroup 6 0x15d455f93b1018e283a77cc597081a30246f58f730de23be28d7c597181e336c3728d7b1b16425a8cad1291bd21b9409691952039229e4538571220a02f2453c155114e4656224844b247237a2372cba1173a0fd472c8ded087e46540a281471b62143c2a094491be21bdc3728835010a4004a58857518fe02f28cac3f51d09425e9ca805107ea4e540288db1232a126c7a6814f212d46566d891951d6b3ad46f65195887e4f2488586f1017a02142ba9396a283336c2028d35228202f499f80291cf249d49b38db122b706148fc80a30ee9450669a8e25227344bc6f44e919a6a2e7c5cd91d1029e1e543cc87eb1cf2223405e912f1bd20fe42288e911cb23a1a897d139087244bc6f6513988124a12897c5a108aa12fc8fa8db1225231bc21e8cdb223f429c8e850f388b6470243fc44310fe01fa867c201080a44fa756c4051d59425e2568deca0fb114493f908d096a10c4422506793fa336c56f83f3081237a47128d35205b068498893ab0c460272712c50929811fa62cd939482fb01343d5804d18de04b40be80bd1c4a18d41fc930b1af604b41ec881b0ad610f43f48be91bda54cc30085f91d1f087c2fb814500fd05f6026930b1af610f4637885d010a05f48128ded1032128427e95330ae646123d5c43d0b4216a2026c05118de0134075805108920fe40158e8e809b31bc3d5805108920fe401583df106a20cc41b8187103e22341eb91d5009a165c24d84b501fa10442784e8fa5a63a3a7cac57501091eae02883f91bda1eac66d936307f239646bd80bd26fe3ad46d847ab80a211246f683f900561eac3c68821106a013c95d85cb01d51eae0c383d7217a126c6bd816f022a00949b780dc82fb31bc3d5817d02591eae3d58f95043e3aba7cac7d30f22018a3d5c3ff1f2a17a43d54f95904a1e4c03147ab8872113c2a392bb0b7611643269529236618a479191b082fb31bc1ff844f0bc64094409881d1cf2207c9c386fb0f5627bc8ea8ded1b623e542a88cdb226a05f469a4fa5a03a01427a1c5e90c4a09b4a8387f3013e18bc732860c81cb00c422880e49d53116c75247f5889a204c7698e79103e20dc89a927f0a9611ca1eac7f522e21eac2b588130bf214841ea41e583ca007a70cc4a1242d384632691ae9c1f056488b4e0b80ce119c7544b0f961e04b4702d11d1bfb00145274b0f9bfa178c5e2881b0ad61f4c7558b0f087a116c116821929da17ec12e81f50c6a027c15381b709052c3e5e2881b1d56178c5878b0d00a20fd4116913f04323b5c0fa825d0c6a18f41539193010937f67a78c7c9b0f052c9784d418b3a1bc429f4d2f88064b147698837157a11cc23a80bd0aee02146978639025934be38a846308064b14769883708ea18d44098e790bd218bc12e809113d234d2235c11d210e081c102846b034606749d494331ff111ae843811d28ae072423583b700b613047fc4ce78842465263dc1fd040231d257cc6770ce2146a060c5e3018217fa2d5c01d039e19dc33885ab15f12f6e2e58a8c97832f0454585cf15e12f062ea85c715112efe0bd90669777114c84b4b17831649b210ec0291e85030610e88688007000c6c380c11c32030458b8bdb1a812c5e0018d87018205bc22680c10006361c80e91e11c2103060608e0f00062efc5dd8ce71a5e38147d28e0b162e2f0463d8dfc9783339c7d28bc11c153ad675a91d098f744a463d806d205a4a546a0502d81821c3c7074fa59a5e38147d2843f011a3504226926e9f4b030470780031b0e3e948854fd5830a15bc41dd135107652c27d2c003095a361a301c6e50c061bdc9c84d2f8006361c6978e0b087203047078f31895a442a697c0c11c1e339c0018d87162e34bc6fe9129081231ec08a882f093636f62028f4c9a5f339c5e0cbff162f030470780031b0e053c9bf8dbc87fb18bc31481f10b8903065e08e0b07fa38142b88b171a8234bc6de818b1faa03046fe80031462361a697c0031b0e02c4697816f004a2c5c6a08bc11c160ff4702857108963cc420f93c118f600a49448403106a20dc0c38fa49fab3dfc63d4f318006361c83a8185162e35045e08e0b07fa38142b880c11bfa3dfc5188c7a9a5f0ff47028bc11c16339c867879d10d61f4c41a8abd25b208aca794b179a5e000c6c38f3118f6008c1fe8e051782382c08893b307e62c5a798c3fd1c0a2f0470585711cf7112c2018e73a5aa4a221fec0031b0e03046fe937118f64c2c67383fd271e38421fec0c11bfa0ff46a0843b0faf10249dc43fd818237f40018d8707fa4dc463d43fd8006361c1fe930b19cd0ff62298003177e2eeca168e79219e1e644468405205903063eb8ce70006361c1fe84fd0a06382c6de84ad01810ff63eb8ce70006361c9858e73106a20843d18e0507fa31ec41a87d719ce000c6c3816f181e47847058e1107ea18e48d343fd8fae339c22783fd23aa11cc2a58bdb26ce3502739c0031b0e1f5c673844f02de47848e54e19a6163812697cce717b7000c6c3930b262602323ebc7d710262f123ebc7d71c0a2f047058bdb270d34760ad81c297b716842f1939c89eb072404d809f002200140f7803b256a13d25e0c0031b0e2ef60b983628faf0f7c2a380031b0e04541fa87d718f6008c58b8e0b0953211c25681730b2e02bc25484c7225d2c5e0018d87157a20d4435818723a2))) (q (ReplayFast.packedGroup 6 0x2e865b18b5113a30e9c4e841918f3a46042b5849b03221802339c561073e03e438f8673098d0e1e1c380e70f692e7e63a8c2902aa313a5cdc3d1083a15042594af58da64002579ca47149a14845284a8782963332540c2271de128961108e02943b369c9aa8dde810310f40404889944a22242928521143928965408a870a462892578c23704723422444c889143d2b961128ef095c716b49f54abf88763cb2544c2eb1fe129f61008c28949329240a7814b1995292668581471b5128d620e842f0c2900f601e809a941f100c9e8431987060c621c5c54f07164d02473c8e7116e007a4fdc425260d220e096822319c90d8e8de840f0b8a0d8a1c2c8830709271e221860c930f319c618814d1901229e01a815902a23332444ca7d0a4e2a1a43fc41b083e15a2406c22f28a51efe021845f284d181608a84b1896218146b781551b8518162588cbe820f154c08345eb9ff238722ecc12d2a5a01422e4c6050b5d13d62e589fa896312c427a8cbb02a2331227ac1491e2d12c60a98d6e86c746ec1b185cd0ba22a321b1ca890bb22bca141cbc115ea2f6c57941ef8a4e14944a441e983ca2a2c57285d115e107960f285cb0bae2b8a0f2ca730b922a220d4c2470dba28d20bec38d1b31014e36e815709422922026c4d907de131a01bc1e903c900d601a8053006e02f40268ded00a215c473d8c6e80a700d46378405006a1684029817d087a4af46f440538b4201346f6803518de00dc05e8b9f1736336c02981231a6a116c0d4808507b220744f7807321da10ec44441a98b42336c029804d1bda00dc05e803518de1efc81288031821048e22987df1cb20a0c0364053809a37b401a8c6f006e02f40a2814f02aa36c46bd8115038606140ca8d35299a4d9a026c035009a336c0be84411bd2014c95f805080a700dc05e80531a6a114c0268cdb02ee00d463784030b2e4b4c7d74053809a336c01a817718de014c028808d080621fa029c035009a336c0be8bcf1bd1013601a8c6f006e02f40298051009a112c2018de9024634d40469003096206140ca89871af5048e0298051024604b401b80bd08963e92091c03500a601346f4843f024636c4034850f1c25048e01a8c6f00a6014401b80bd141a062c6bd8f7f0bd63e52029c06b006a31bc8a087091b6243cc31a87e9025a014c6bd81471fa1014e0b98c091dd21d941b140378246014422b803700a6048c028930b19b64dfc6d8803518de3a448a08dec824700d4637805326fe36c405d8b9f173611a40268de90e1e34d422681231bda4a548e88cdb1f4a3b64221812c824700d4234804d1bd21c3c69a844d18de100c02980bb173e2e6c2c28509102e05cc66d8faf0246512421f9240806f00dc7ed8dec806f45ec9d581ef03520684029930b19b600dc2c7845726fe36c45d08b9d0a02053c08a84f51f9e126c04283d710323ac429786d70f7f4e5409642838f3222343ca8e791d0d014e6bd805300a20a0c69a844d006a31bc014858b009a100c6f487bf1bda52f40c294cd011d1efe69a844d006a31bc01484a11a5d0a0e01a8d7b00a61c3c0268de880a700d401b912f1bd205f466d828300a634d47128e591bd90a0e24d84a120ce37b2029c035225e37a4637802b006e0f5c40e805320ee36c2029c1a10b1e115c28a87be806f00d463783f9227100d601a91291bd2162c08e803700a2103c22b8e5d090a018420f8053096a0fdc01a91051a6a372493f4053901a158a01bc28319b600d48828d35225237a422883f5006e35ec9bf8f731d6a36c201bc0350506336c2c59194806b0a0c66d8035138e34d47e58d7b023a01841f9840f081a01440468de9114e014c01b49c7806a02f408e806107e6103c20680511ebe37a24dbc039023a26da01ac03507e60a0c66d86e583ea0d161ec881b0fa608ac0eb403785061b9466d4035806a3ce496e8d7b006e0d140284987a9ee36c21a2c28319b6047420089c7157e261a029c5971bd900de20780351e7235ec207828319b600dc6f492cd179237b201bc2831d020fdc12d90ed0b662a9201ac0331a6a00e46f4805500a600dc00280bd006a283c02883451ebf1fd45e24a0f8b4242ec27b403580aa014c01b8035007202f425a84c7091a283c02885a1217613e2507c0331a6a00e46f480050506336c1a28fa724fe04b44118a0f106e2af46f64defa68e075a141c2831a6a441405e91b71c4e103c6f48051089237ba141cc0f1bda0084141843d1b824c2c7cf81451af636c40538e5d017a4174131428380a2113414180bd1bdf303c6f6857100420d147af943b02590c860308aad064237ba7afcc0f1bda47cc2218db12782460c6bd4e27823a00e42069218868b0fcc1fa93731bd10a0e028828307ea389a141c051181e37b4713844d1ebe35ec76c937f0842110c6d8812d0a02423c41a8283089a18d484683449ebf42f44098ed31cf2207c41b913524fe49ec2c58185096a15dca4c856698231b5c7f244b197422e7425880bd0bd6304404245eb8de23022258c43f02e611841e780670a123d7c2588437098a17aa7b9d37f0b0a425c77cd01d0259389e8948de8941f46bc6f4840d0802113421f8ba1173a04742cb8c0f1df2336c50784f9093612ac25283d7025217ac769821f106e389c23a4a0f9af6283c2008dc4957f031c0618f4c941f10040428eff0c86) (q (ReplayFast.packedGroup 6 0x19ac16f82d30b6a17149968629227e1c540fa8f1d050508264e882850412103ca33420993a22ca410480ab13e908260f2831b21fe008484f916d06de3dac1048b550fca2e345b88ad717f50826335867b096619e42f985b703ca43fc996820916de2e245e18e7717cd08263f38b4b16ee2d9c01882088fcf0b7c16e82d305c2276c3f3822d29a9276e25089e493a31eb40f290ff13b627dc18d854d18062d5411589d116e20ad48238145093647324e8d017286a27424edc67503ca0dbc335920700423dac38386790b6e26cc8b682af13b601445b88bfb05721b7456249db83ca481c4d9867506de19ac0108f6b0e0e45b433c85b7213e0a1415882af265a276c1ec881b0fa629a4538844b05be0b7416982e128761f9a538c639158529a65bd9489017927de59c854d0157178c11680aa93eb079418d8b388fcb2ce484f8be28f5b0a14a5545d78b1e4d822d8c1952099120638a87ac8817138c26e877284131404224854d22de4b2c5b641e58902079410f8209174e543c4fa420988b21f9410482850cf219ac16f82d3041616d42eb85d2841317a421d845904120a1433c866b05be0b4c2da840b041617142d8860c8fcb120412a81e48903082414287e5174e116421e84808fcb082484f8ba303ca087c2a683f5181e17cc2f18bab04a6216c36b81750daa1f9400149f580de2cba104c6790cd616d410445d78cd60b4c5e88f1c8b630a1433582d3050618a43a68f1c841316c45da854d174e10eca28828505be0b4c10481e50bae09448cf8285151619ac16986f306ce3c740018a710e8a2a322ebc2af14d20ac453681e5049e2e7418b926b066a2e140b18a208b635144584911129d9079633c866b05be0b4c10589f5176a16c40f29451045a298a0f2c9f5176a19ac33c85b105a60b7c105828513ee4b9c0f28b2f0b8a09142058ab114c6175c55249f793ea2ed433586790b620a145d38639045a2ac20f2c66b05a60b7c105867913ea16c41428bb525ce103c59781e5048a2ac24fac5f30a9a2e9c21d82850cf219ac2da8e9c93e305d496349dd836e026a142c285045627c44ee8285044208a45ce49f193e230544ee828504422cba4f8c9dd050a27c41108bb493e308b414249dd8caa0a144ee85f30a9a08ac1148b3906de01424eec28513b708b44d949d7848a08c459949d1971a2f2c5fd49cb8812538a4dacdc113b64b9a15ac2af056a2cb23f2c2b1055e0f0c1b943638f1a1f3c757428597b60a1432685f30a9a0d8c3278ba703fa0b4c16f8211134d0a16169866b13a2194c78e82850cf219d41b787010b620ac415789cb13ae26d44fb89f5053a0cdc3f289dc93a30d8c16982df042219e433585b128a2269a3f2c73b01090d8e14286790cd6427c1b187e50caa19345d185af07ee52ea3f2c363050a18d45a887e513e20d8c5a8867905be0a1484f85c50cd60b4c5d386531e3a16c44e849f1936645749ae49d193e226d44fa829b0b9e269a3f2cb51213e008433c86750cd62e8c3298bf50b62303c96f8be70dfe2f0c36d89f686c70a1484f86350fca020c1b189d10be615345f18bc103fa00c493849d18cf219ac2d781fd04ea0b4c16f820b134d0d8e142866b05a619343288f1d04ea0b4c16f820b0cd619e42d7867905be0d8a3f2c2850fca274432686511b820a245af82750cf219ac2d781751599274613a802100ca0b7c1698b5500663dbc0fe820b112d1f96234854d0be63f9c53f42858c6a2b8414287e513a22c9c5838b5522c22d4c59a844b22522d7259ad01d0a992c1e3f2863515c20a145838b2796722c9c2a68b19889a3afc99849d18fca0a1457089d116722bf4593854d04be33c24e8c7e5050a2b8431a89d10a9a31bc5e08ec693a318d459a87e5850a2d443f289b31672178c05547e5850a26cc2f18285136618d47c142858c6a19543268b190fca1944326865515c218d40fe845917d627445d0900b050a2d8c60b8b8102aa32ea142c459201647642b58f61050a32fc12f8b58997f1b5c7774ba1a0162d24169866b0cea0b7c37f8b3d0dae082c4d549d18cea19ac16e82d3055e0ad4011811101b605140b981710dfe0f345d08cbb169227445994cbb84be3b125f5cb4316be2c1e12f8ec88fcb19345708635160e1f945a18c6f256e2d7a3f2c7e5166a2bf23f2c7e5164e2cd682f879d165715ac9fe47e58406097c9fe87e505092c1e32a864d0c6a2c62570c63515c22c1c32a864d16332ed4a2e8b2e960f2b845a88fe715c22d444d98cbb160e4e0c5844b0788ce18d433c867505be0b74329826d22b241348df871f032a171431985e1160e2bf459a8b3f1656501c0754b0797d62c4458c8b07280e4d725f5cfdd080e2fac22593d099772b845a889b30c6a517459c4b518be6193c2a68ba695c3119c31a8ae10be619342a68b3916a231bc65d803f218a2f8a65dc5f30a9a2ce4233922096a318d401990e10f3a3d840fe90b905092b8633586790b5e09d49194acd959a2d8a055c40101552b365668b5094ff303c84f802100ca19e4335867b16a62d641fd85af22da2d2c25984a112962b847b7805503fa29fa56bc45126352b3633a866b05ba0b4c15882af06521b641e6870115ae2b141958acc98df153458a864d16392f6e33c866b0b692f3e225857508ee3cf42ab4bc184be2d524edc17504a5273e4e7832b13b5) (ReplayFast.packedGroup 6 0x8ec225857523bd051e16381470a6a1e0405d93dd110e0514596843f0dfa28741258aa0943b2cb450e8c64965b319455ccc6b14fe2db240ac24514c11e064438535028e054c3c08051102a36d45968dd9157208fc31d879d0f3215ac7698b68965b14d43c08147028a221c0a98051102a165c5c78b8d087e1bf45a58541035651bc213849b17162cb46e54b8b881a16fc9794b2d87ee04a255ccdb520be376240ac1530a6a1e04028911b110d1e0640a8147110e054c0a2827522361e042268b2d010a10045a44815957229fc0a38815157214d40468d311713191c2008867889a219a5c2c44d15cd2da61ee947f0c012d4e30e876c9573205429a81471b763f9c55c4abb8786542a40ac887028e054c0a28815143a00d240aca1d10292ace24d9180943b100455d48158802191c40a8b530179205688288151566349a283c0bb0936141c24484f8910f05540a38145017601ac25885351baa221c32386390c8636dc6ef8de1077e21b412586f329ea523a443c155058e051c63388871b9a14d46ea8401225251046ee488782aa14d40a38dd5028a01ac05d84b1058e319c4438401143a2da46db4a1d88022e4487f846b1a5a3d7c6ee4887823a10346e688871b6e43fc1df8d2d03963f540e0488787e62da229ac2c7028e055405d806b028a221c2588c67023a103c2d08061039612140fa83a1077e18d46db82370a69221e50e8887207e11644cc4b7b8c4a2dda443ca1d0872051c163888716db0c6c62f4a1d828e166c16380bb028a28749ee8c6b0dfa51e4451842709363a9462f8b63846e460250ec439110f116480342c7828e054c0a28a1d058e2d8c2cd843916da4af46df88870b5204b2443c887063600d25b6c7e916da34c49c9831b1a492db621c859b08b643cc95e828528e247243128b7716da2e525bbcbe123124dd25b6cb8b110e2e1a5b1c2c7143a307c0a3815301760514a3980510b2e2d8c37e88a309362db45a58b6f880a04a25b6c5970dfa228c12593e301ae3e2a5b1cdd9156f0c6c04642c7943a307c0a38153017605145b18051058e36d455b8dd920be1e742b58b6d28de498c36a8ddb0c7e3bba5b6c49b1ea92ade01492ed1bae114c9be42c78b2e2e3c5c68083077e0c6c6ec843f0dfa092c97681ab11464f8c33382c701ae2ada0d5d3eb035612943744b63943a051c5b18029045604a406290be96cf00a48744b6396c62d9ca3883ff1b652d9e95c863508b247025b1c3f308aa26621f5c6ab0d520faa5aec31b025928760aa8147143a307c6ea85a116ba4e546ef4b5da72636da50ec155183e051c6ea806b01762d7432d831b14392d7603580bb0962051c1df8155183e37540a2831b1bbe4e6412582a50b42072c0e38ea924892d4e225886696a308dc32393d095774bb437e843f0b2e228c2a0849b086204a4078863515ce112c11b8db89573516c6924ab79e920712550c64f236520560c3886b087e16142848814953f2adc5508723153d2ade3978729156d2a8e55d8aa30e762ae25a5c2371b692d2632191d2967f178c11685fa967b0fdca0b46f98dbe1bac80046e78dce1be48004b3590323ac440d856b02ae1b7429784170bf1204627e86d710212cce201913e858b1a541624b2f8d863eca078d323043e3ada026c0f1009921d61be8874965b0474a6b4b29864e0dca341c5090d0514ae250906f0a552c9e27e83ec962b145409e428780560a1c0274ac98dae2b24608446b8b1611aa05bc463102602dc5664b0d847200d2584c6f11b1e5282583d0c9032a056c213906c95c3088c0964ad7a4ea062c28180a7293a1e8a566c3f510263b4c96188370ade52c2562d05d1f2d1dee20180290ef61e949324ac3a0d64462558c43b1d3d2a9612f912c951b010c2e183ee94ff10047e64a7189fa428c36b8573230a2192534c6dd282528ae201885893eb17a432793ca93b7116432d843b1d5209b48df8f4293af15dc945483f88c6192c8074681873a1b048d88703169a1c02083c681020e20fc35743498e8e0d221d6c30b1e390d2617c83ad069103be1cd80ee8fcf03a408244898d1e4cba182c68f060a0b1a081c0e90912031c25c8efd02050d7e1af8f468cf70f2ca8545d3945643cc0c145b78b6a18321b7c3f925750b862db82e1136615341b78b3903ca093422186790cd616d4603436f9d2a174a170c5d30b6e0a142d0848507e60b844df939516850b860f285b704120a1433c866b05be0b7416982e1055e4c2c21e836f0b6a083c241867b29d64a1c096467b849a41fa2e9c6790cd616d416982df0412083c10485b7163a153458a82df08760a1433c93770b8a0a0c33d84e90b5116de10487e713ae10f416f82d3041e19e433585f30b6e0a149bb85c50ba60a0c27484590905174e142867b0ba5275e4ed81e5063619ac2f986790b5e082457e81e5050a0b7c169820f273e08044eb8a6293b7087c10481e50636433c57e47e793b61f9c02881e506de27d23f3c9db0486082458a84050fcd27de11887e693b7276c0f2831b0bc6082457e8403050a08b41ec87e71dae216c7698b330c7a1b5441b83bf1692542c92d8b3f157a2cf24edc1e506de08244e893831619274611684010fcf178c1ec885b1d46206c19b92c88cf70a1433582d325523c72104c9d103ca08242a687ad1366481c2f48b39045644a423182850cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5141e78155029e06246e9846f218a000a0c4c49b085e10b420e8013084a006c1e793c3027a478c7d88185042a367469183f9226a06241eb42158036321c1e784af20022fdc60e8b650056113c10a808e97070514217841d084a327c5928b2302aa053c62e8c6d095e3ec48004697893636f45e88f4c8a5f14bc5c180848a5f126c1e881450a5e12cc34b8693010a00dc6de8bdb194a091c8e64bdb885e1074326860c8a5f05142d0849b084a056c29787051d4a1edc03987991da636f45e883d68a5f02142d0849b07a6109429791cd0f6e3a9476d452f806e36f464f8c6d0a022f441eb8819103a3ac44f7852f00e61b7410f8a3519492f4601b83cf29212e662368084972f1a442d74b83911e26b6194842d084a006c1e78153029a05645cb89ad173204f40c28b831c7a00c42288bd100060c6c0658e5497a308ec79d806e9707006c2168153029a05645cc81412786107400694790b361b1c29e86932002189c5c14b99801a006c6f086271af12e5e0ac814d085a107400b8013084a478c5cc8de1172e51e44cc91c10b360fcc301853d1bce126c18d923b000526b6216841d003635946918d330b36302c4d64bcf845a3f5a389c7130ee12f366698cc3029633fa5e1c0690a1e54325e0c66929e12ed62bd87bb8f7603fa5d5ced3106e52c2362c1990d8914c62bb8530974f1e8c0c383dc974710ec32b8ba28fbf080c3ef4ba38b4a548a5d0c4fd0ae64aca5cec44b277d2e466d285731b412e3e6228a4f18e92db6321800296d31164143c4870fe618a2075c407050e03aa24ccf2709311ede042823b00050ec617b87b707612d2e13587c8965b05746824a878c121d7c38240ef861a03ba489c6c10d121d3438042cf8a9210ac7769341059e48f2443c887150e3382488c0c715091e0e36387068d5f1a2c2d7468792261cec488437f81ce0dfc3da467f8cfe1ce4357434d85e2030c343834d0f052b966bf81731bfd0e8e3b083ac859b03a416643978c160e8a1afc5371dc104d609a839706bd2afe1b482c28643008c1904a378d1628da55cc5090a8101c692c807095471a341d64a99840649b2547cd75028e3352542c2f105752a062938d7494cb032406288ca8f5f1a840f183868f030bfc1b083cc8ce71aa40f882ec890f18a40f8862e852b1c54329884509ae1dc20f6c1ed0b8a0f4c00f416782ce52da109c4391e0500de243811d0b42103c3c08061006e084c24282850ce629947c6921903920a7c7ce82951de22b9467d871187ee505214ac11d081e01842d08037042612140e4829f0f020a143398a651f1a486414a4487823a1684207878100c200dc1098485050a19cc5328f8d2432072414f85f31502121a339c5a1081e121408e8061006e072414f821326324bd2243c5a1023a00dc207848500c2072414f8213050a1e045328f8d243217cc14ac5b3246500de207811d00c2168401b84850ca21c4201bc5a1081e121c08e8061052a03e401b86690cce4a5c3d7811d081e018407c85a1090a0a1401b866915463c7c94b8abf08fe10f412a8a851332199497a8a31151e398496e923f0ce604b432883070e0a2a62551c5a1081e2a7e32a8484950b1684207811d00c200dc33480f9252e199c24382951e3e2a143d78a8f81f216842078485050a0474030828925ea44a4730934f060e057c0e54a85806e199408e85a1081e03e43349297157e11fc21e8061090a0a1433982551502266454292f51462187473092dd0ca20c3c1838705153a2a3a542c5a101f200dc3349297081e04740308295090e199c3d7c4c71e66158431946738f5e366201bc5a1081e12143288036875f140c7154323979a01ca01bc0f90b42103c2428285023a01845568781052a3cbc35a84f9091a4a5c55f8a85133211fc33984c70966107421e846b0332068c0118f39006e3e341d783070cda036c37f81710646096c54e923f151f021454f8aa2950b4b3451884b294cb168432d82e305ba0b9c17281c91f9e0e4c3888a650cd21234a544a65898e4a5c2b4471189e21c4427b47af871a0e5c96847818d5650ca32dc427254111be0a3846f0cb60c6c6768d768cb7051c0a2831b1aee4b8ca61446f937e196c1f9935e858f051c0a28c4d058e31946768c6702b23184971846f058e31943c0864d18d51e060a38c4d19da319c119878118bd11be62f8147189a33b463387af18da11bc6358a1d846618fc560446f8f5e31b462f8a1d08de182c106864524b911be62f823718be0834322846e943b0b1c63287af18da051c6268ced18be319c106864503fa2a3c29285a115091ebe62f8145028e31341638c6519da319c0ac8c610b4a1ebc63586f3041a08dc0fe9181093622223d7c147189a33b463382330f0318ec82f91810f3a149c3d740ef83ce03ba237c1fd14c90b1e1638c6702b2318455c846f043e092c8838c5e88df2ae4237840107b220744f790e101ee317a237c2c718ce30ec2378a1d18da15dc1158780943b08ac1638c6702b231841e1846f1876051c62681450f0215bc7a5446f858e319c1158a1d08de148c0944a1d9876113403788c50f3a1f4ca794781889a477a163c147189a1e0463582c716d91e0621f81150b2e211c60484ad1e623c943788c6909f631b477f864309e612d45e781851b210b1e6048a7f18d61bc46368649087e532c7988c6118d2) (ReplayFast.packedGroup 6 0x1edc48d84e909be003400d80e109be252c46980c705e224fc269895500be24d41f084050205017e0068013079e07d402f8efa83c31a94217842d001a006c276868f20021b4c1ab81bd01ba12220ddc1010f6e24ba080c18902021c2c39489630f6e25ba080c8c302022c943db81bb0c4625c20ddc7b703121cfc4b54101964a04040dd81e104f21edc4b8427983121cfc27487b7127e25ac30e88f90ba225a20f0d31d12e20b3433286b4837706243a081ba82032c940c48741020206ee3db895e82032c941e983cf0f6e137c0808eff1e6613b44a5890d11e225a448d88d306fa1a840f182ab05de3cdc07387ec820306ec0808b250f6e3bfc48588f883772c940c4873f07a60f44399890f11e6134c1be89570d4625ac98e868b11f613b477b82f503c209e446a8927055a0cc41bf83a882030404592801d001a004c00d81bb11ba239c30386ae83772c94274800d002606ec02d83cf115616846a541ef85ee0f4c1e7837f0f5e078445d8f33112d04060f78145001a006c15d81011dfe4d2a080c2bb0176062439d83a107a60f44499894312c6187447b86a1095e13842648ef711ae256449482f701d20ab41bd81010f661ed40f186230d0d0b361cf938485770514006801b1e0d07be0a281890e821cec39f83a1085a10741e788cd03de24cc4a189630abe0aec2a1894f0a4e1a1430e8b751b2e2de447b83f70b7a24b423d8d9f09a21124282895922e21aec25142bb83121cec4a185970d36132448f84e112b2235c074834c83df1fc44668eff028a2e641e781ef09d20aec1fb8405080233046298dc11b2907be77f814513062e641a381890e820e840f78d8d059a0dca3f8c8cd1dfe05144c18b99068e06243a083a1079e24646cb8d8d06e60fdc15d84e9059b06241e983d112f23bdc345895e85770d1c0c48741127a245449c84ed05de0aec26988cf0fe224ec3c282cc923305141e781ef0a4e053c4a984e90abe24e41fb8d70919b233477f8b248d370f4434d84b2919b05140c48741119a2e6453284ed123203244a448cd8e760e844a1891f0186032446684e1129d29965328917018623425ccc4df0e852e0e9a580e2930710b420e854109be150a2afc42d003605042af813c92c7258c39d872f13052e062f19085203d2d9635386c1050a4002596c8ed019223ba34cc3d30d312c960c4873b11811abe1e986ae8e8710b43468b9a81b70624006801b01b6038c0df84e70e852c8e2178425071f0e3ca4b4ac5883a003403d49dd883a003403e455f8abe1fba47fc8ff117516a678285a89303004c21289dc92ff1a4c259497992f2260c39a896492f31d04394896692eb397c1b94943928625fc3a3896492c72604394897e92871cec3a08962919b235c39d88cc926b0f4c1e789691e6623e2498c6a70d824002485c1d11235241e461872311811a1e343890a91ff23fc44b47b787a61eda482c4ef00b11d762c5875c91ef24c44bb45cf920e24142e788f6926325d439d8930925b24b44a1873b128924ce49a897b12f21cec49947438e86258c4b2873712c106be216801b035e533a3a1cac512f61d0c4bf4ac58e7a1ce44bc497d927a251439e8940926f04540704733926e1ccc39f8982926f25f4394897a926b2b1449b873712692b163a2873f12fd292618b94c8935b3ccc45d48ff8b9e230226ac42d084a13523dbc68b0b6911be4b588f90baa25b2175c32d065623fa14dc5d51181086e35482e705d61a9c7bd4215883a003403e836500f5062610a8003031210bc20e83d3001a004c21283cf043611bc03e911d0f6e10447828f33051a0a6c31647b78b6624fa237c7b7043611bc1ec47b7843626fa237c2150006004c2378a4f197111be237821b079e33f421684250fea2b34687446f8312085400187b71a0a0c6c72783cf085e0f4c0068013084a11bc7828f330c9e26b4316446f831211ba4d6c28d22991ede10a800303121074006806b1ed63b6403d92df1c923694596808520862b146ed4697a5061f3210dc189079e52540068013043514d61e785a8842b06241e782150a6a16a66a593e48a6b062420e83cf0a6a341471b8c0f21be387c9e083f71c92376c0a281751732369229ac00d00263c140fa8401287d11be1e7949527c908560c483cf1726459c71b41898312168420e8425238a11fa0c4c037083a10942d0848308fe0fcc0c4800d0caa000c237930b1f3e3dac737852f010a3c2c10a801d001a004c00d83cf115e22cc4618521228a38f20c4c5a1083a0624a3a8002842b31746368e77193d06260c48037001a0854042846f0a5f05d490542158652062401b841d07a6109423f84830b520fcc31a8edb042a11bc006930b1ed636a46d787052a6625ba10ac189093600dc006846f1f3e3dac10a90bd1cee2cd46f3446f879e33f48a28c36842b0f3c71e8c9f005627a20c4c49b0312006c0068627042a02142378037079e51c43db8dbd00e632443cc8ed3243511be0a289ac842b10b41e983d102f251e437e821500060b8418d8c210dd10856216817928f21bf401b83d307a20f3c10a86e917ee2c9461083f9246d08560bc803728da2c8c5c085351b790626297806b093600dc2168013084a006c1e78697028a2e0c0c48e3d07f20f5c4098e79042a29246f0813d23c6061489a8d64842b0f3c71e85a1022a43149b580028313)) (q (ReplayFast.packedGroup 6 0xa4e49888c681ab0354349821484ff0fe464a421587a214dc25941df8d12230202bc1df00ae07d410a88bf0632187447f42158092077c1c982150d821a9c02b81f507a60f4431a827f0cfa1a44344846e84ff012416982e104ea09fc1e683671135077e10a81890092231c14988bf0e56077a149c04907a622e434885c883bf077c460421580ae01243b28761053622fa0f6c2cf03d9015e44b804907a60f3c10a82851e661d94768818911820a4c02b89308527231c4fd872d0526260445a4215912e005c5918049085e0f4c0098425079e1d4c8d8917b05260a5a02ec22f0069015e02486910cc60a7c1428f21042a0d9c37380e28093015c00680131e0a017446180490ca214d2167c5470a9203bc458405d917e0b3c02e88c0859f015c2ea889683db153c4494017885e003400b8013084a006c1e7848703da18a202ec8c300ae0124178805d0a690b06096823524d1015e02b83d3079e22e43db88bf1182171c4d642979e6618b202bc057118503be1e883cf01f2131a02dc42d084a06642b44057809219440248721003a0034009801b05821c2c02b805b0b461db427184d7116622bc45885490a420b3c42a857a80b70b041e983cf1e660a14385842f001a004c21288bb115614d402d829705fa03bc31942fd91761c2c1e88013084a0f3c44984d5009a22c41f08553080238ca14bc6a50675015e02483d3079e3ccc3b3834700921da43b3830705821ae439083cf050a007400680130036104402b8045118222cc44582fd0cfe21cc43c842b0f0a0a5c1c48893113e0ecc3f388b08583012419b82c080af0f3c02b84108583231c02483cf0eaa1d64311834b0822015c022801d001a004c00d88c1115222cc44f888b05f221d433f8329068621e4450878506020b0405d80fe869701243aa83d3079e3ccc1a3c8bb11560cee2e688c0866f1d6c46343198f6e22e217ac6590b6622e202ec00d0026241402e41d183a222848a588b885e3167ca1e42e7856a4792172c2471ed90b3e39382ce85a305e499a42cd8ca619ea15dc24b26490ab62c18682853343fc58742978e4e0e2a147c45f171509e622a919c83e7116c8f141e388b238420f0c43910c1077e34483a2837f117c54640498daa01220ddc407299906e622f8fde836f518438b41b5845a209a0a0c451211904f621387e08227044ca2a4103883e4fb2080c22d215103ee20f8a3c81cf0904a7740e1822a50da06dcea725c9026611a925680bf2f2c04c4049809204044544049820610b420e805f09be06f42a180db0092038433a875c8093012446340e1876a0ca40de801b09be06fc21681b7027a0c2c352801309a603ec17681df1e1e229477f801b001a0374216813d01c223b446588df122e04940628a8081c30ab400d800d01ba107403d842d027a050453281b50a4e2344477894705e2039c542838301c106d654781251125050615688e311b62324472838305e2039c48880e18d461fb206dc1bd003600340df80dd083a01ec21681b7027a15bc25881e080bf040c024842d07a210941e780db05ca0b741c98391071a017c1da8967125623d42b4868f098e248c4ae833721ad036e06d810306160f34006801b01c206e41b2878117060d9406d800d0282540c297865e82830d94081874300360d6421681410f6e078c06d801d001a004c0dd88e7043e18d420e8425079e149454781f308fe09e40a38a6519fe33dc0da83f5165a049449242799b2e33148b08d9e83e70f3c2778a651b2e44946c041e3885a107479f41b98206036c4ee87b7146a038e421890281c3040c0c483ad0d16257c39e896a81b706240068013079e0efc07180db13ba2b140bb911d053206e4a1e805901c210444be40db81c6040c217841d084a0f3c06d828f0c5a3c0430680db077e0962070c0e10db61b6464e83f91c75038609680510dae0fd42018c8a81b710bc20e80e30c260efc0818049085a006c94e82bb0d9a036c0dc81b102862a8c216841d001a006c07040db877e0124217841d01c6184c081929d05761b34216854101b6078a071c27505c20efc1db810306161a94024842d083a0074006801300361edc14e8297053e28d44ee929d01c609e40d882bb0c3a1b340f9814305da03ec26680e181c214ec0c142bb9212248c1a590f684f310b420e800d003615047e081e30d9a2424475834f21ed078e216801b0282078c13c40e382061edc1df829d253a277451a83b7036a06e4081842d083a003400d813d0386150477184e703c6038c13cd0f7096223720f1c1e311ba0cf448041e3869e0cec4704103820222a40c488c10e72012400e800d0026006c45981890e7207840a2842d003606dc0df813d1126231c44581e3020622920f1c1890e6e22fc15686bd067a0e0c18c87fb05a2187431188bb03c6227a0f0c1bb037a223a0ddc01d001a004c00d88b282070e4c787404983120124483405f885e10b4173838d15e9012638581890376017c13c84df057607840818921079e134c27484ed12b6251446c82f112de4c7478088fd009225da0f0c4df055e0782081c1890e4a017c13c84df05760f3c48e84d309d213b44ab894111aa25ac178931d1e0223ec4b9804980920f8408142bb92a21c944a6427984f21c94393896084f325ec398896480bf1edc4b787b7050a06ec38581890e4e257c26f81e109da) (q (ReplayFast.packedGroup 6 0xcfe00686208677003421b401f801a007a19bd0f510250cb696e909886570fd4438831987b244fc40985cb29250c1e31c85fa853f178c114829e860348a409341db83b620d2167c641059d040e9f981030dc23c9c29e42fd816e18d48e942f987ea460a17ac4a108022b9a179cee109f10bc608c8ff4859717a416542ef8db615dc7cd927a85d7190436e82cf9fd64cc2165c64b028101360c5804c82570c5c0954217862e085a0eac1fd03a904ae053812a8563003486184431c1604dc70f42af8da20c92155c4fd0ae214b214fc56d29110a6e3549476817f20d44198837030e223405f83d6852f052456b429384525222140c435084212ea13fc5092321085610f821484fb0e9c1454215aa52000a0f7c635016d07b631e847883b7178c44287cf0fb217fca8a81da83ab18040ea83430515077e334851a83a31b7c85a41af8d9a1dc20c4c18b08a6053c6a241358802275a083c08d1a7903be1b48a9081c700345a687ee81b3003436586c90e3d03560a3807281a72d4c3b9405784862c32026c571107501266b6803502a2360200ecd77025a05446d3401b80360fd42018c8c803709fc7194017802e0fe41fa8c96802f323c2018e3480270f0c3b9400d8632012400686911171003614d800d0026062402483d3002e1cbc2e4896c802f00341428293009100360098189001a015c02488a9117e005c3a288c10d1224c416e858b2361004e00680490ea21d8c00b400d80ae22a40268049003a0034009801b116603540c486f101a5035602482fd0e8e077a069c04d0092036429b88af07a60f440c486ed0dc2034c45082ef01aa0cac45282b1026a3bdc33e8893118e1aac35288b1020e230206ac049009a1b8437686f501a903660268049085a1074447853d0d260c040c486f50dc21bc406988a10682035614f812d050a0b84a1e88bf0c820142069c049009a1b8437686f507a60f44157867d05b60b1406984ad0d4a5362069c42d083a034c767405b8d821a2484a4059a17a128459a404d8092003420e804d00fa01ec1b68057085a00741e88013084a006c1e788a91166016c02c8609150e0c1c46087210e9e1a7406a88a101de0aac17986c7026a18c4439835f112615a444f8eed115e4d4c0f788b11116136443b40d5809a016c02c8049083a003403d807d060e1d3c463805711520db454388c10e42182400e801b002622cc34a80d301b21c1c44588af0d6e0cb49a84059803a006c00680131166015c454841d00fa01ec024943d117e1d240c4946101aa22840698abf00b214d206ac057115222fc3a481890092003420e807d00f60db407180d50d120742071c049001a107403e807b06da038c19581af00a1074602b88a900920f4c1e882e1006a19f419586c71149016e02b88a90092003420e804d00fa01ec1b68275223a074494e870512261a244508721118e1e0c3838381114a1adc02d404d80ae01241e983d1009a09d445481d10d4a1a2418081890e9a231c17083810cfa1b8c35b86c7114a016c94d88a083a3007400d800d002622cc02b88a904ea012446087470312035445082af0d2a24c417a877081ab015c45488c105f21d1c02482f310f6203c72d83ab1126229409a888f06820b2a02dc3ab0e1a202a026c0571152015c1678189009a5184a1e82970092016c1b680d5006a014445f81af8c8204b42a686f881ab0a5c02d80d500920db445286c7072e22e2071c049114a22fc318827d113d035602b82cf03120134a3080490656035437c82af1141035619588a10d3222e202dc057059e0624026946100920f4c1e8828105c21b8c37c805b0d2a1e0c178405b809a0a041e88057059e0624a30804907a60b8437180350df20bac06a86890d5e1e0c02d890081ab0a041e880570312518402483d305c21b8c01a877112621a44481805b867e246a026c2cf03120a5c02483d3079e1d7c3a7829b00b63ccc0718057009210b41e88013084a03bc09a81c90ad2035402688c1118e224c45781af116103be00e800d0026006c45988c1118e22940f688a1070a0bca071c04906d60b0a02dc337059e012414b805b06d6012434a8189050a3bd419d82db0df2038a02dc2cf066e0624024875f050a03bc02d86910dd6038a0d7c2f9020d03be0c483d307a21bcc37188430d52173a02dc297059e0cdc0e88215001a0624024874f0ebe004c1e7818300b603bc3c186570b5103be14b8183085a006c0d7814301de13ca10ac00d003624da0e8c18900921d7c02b8693042a03540b8831303a10cee1e985c883a3226c0e88896866f012414b836d0f0d036606c8214865b0e04439842b03da1a7a167c057065a22a416788b4865b01243448300860f0db4785430185fa22d2140c89b050222fa178c03511360cb4452429780ae0a5c0e5429b80ae22a214bc29b009210b400e800d0026006c44788b305e20bf40c486f3052e0a1417093c3117e50f44d98b7d0c822f340a38b70852f007400d800d002622cc17882fd0312015c454832900920f4c1e886e312621a9446388c107020d2445781150d360a5a17ec057115201243a48735117e2d9446342f180ae22a402486ef0d120624167c74711810a6e024842d0036021c14d429f803a006c00680131166012421683d307a21094498867d118e3e3c0f680bc853718144474297801a0f4400d8f1b0965) (ReplayFast.packedGroup 6 0x8a4a448c09194d138605b85f30a9a463402688710c8e190c6708b311956000c881811d079213822a1c6ad0ed910760c291351a9a1e8a05bc0b7231a0134a0e8c3521fe32dc5e288710c6a107205bd18d281a02da29ec1951f5104362d19176815f02bc26e810c8a6f168c7d04535a2a6536a08cc119078605c47a9405d844a0172260c83313ad043e087819d098114b6170916a8a0b46ac7c644ed82aa3512274c24b23f5138e12c82a4816f0fd40268469011a21c41ec8cab0c6a1fd405b8ce289c31674a9481cb02f20942264c3f5009a1fd405b8d0e883b0fd402687f5016e34321f3cd8b087e532c9d9847887c319247e2409188c600c473c881f012244d412e81850c5a0f9c6b043d382b249da1e8c5e9107d0d8e84e8a9a81d71324671404d86c603ac6e383f500990d8e1fd836287672ddc1294363a81a0d8c075804d02d6143c220844907660d5c1ac8d3d1a26000c2ba859708e614f441a849b2a350ece2348363281a507426a43a1910a407a0edd0ef18f105a60468d6281d70fec02680eb07420ecc1e8920721fe05a46b18d4726ba090c0ed43d1874203ac026827117ae31121d9c3a101d60134138940d1a750e861e980eb009a0ecc138815d074243640b485b3283a26541e88d20874301340ae90d904e20ecc1d08c491a4242f440e8ed30f2620dc71194b1157a03f42b7857707c10e86026815d04e23d74438881d1da618f43c9883729622af42b783e101fa4a3c1d043e18386072c0cc83cb1ad10f4e075804d07a6112413891f307c10f4e0268271283a013422483d31906110c61e835700c622343bb8837157a34f21e9cd3f0eee3122075c04d02ba0d8c86c941d07660f4c2d9846907be2f14769887113c2265441b8643082203ac0b483d182ae04b21b1d41d21de01341b191a918f20f4486f4363809a110c1ab91f323523d7c63b40eb9b4e36bc55e90451b550136a0e836309c203ac02683b3231635dc10080630f1a48043e7812d057208a40e9436381d610746dd84e1182a0d8c01a44e181d6107402684d3981e05dc62f90d918d503ae075804d08d20f7c607837d8be60df21d1c5ef1e4d0d6e2cb8b76860b17bc0d540eb809a0f7c0bb8c0f08d2104426980eb09c2137a075c04d181e107423484e3006a03ac1ad81770766458c8b286350c8652c4001856f0dea0f0c3b78773060a25d21adcc15074503ae20e84e3006a134c053804d181e1074075835b18f103ae0268c0f083a4bb41ec8813103a3b4c3fa881f0f2620dc0758c7689c7134c234804d181e0f7c208817709c305244c944d3883a01341d984d309c20d8e114836289c3107402684df006a0ecc60a8d8489bf48048c5812c89ab023469f44d3981e313c8c58c5a883b01342348c0f07be104413a841c8207165c08144cd80621332240c391090113361e784bb8efa105c97044b1853230fa026d41d00990b3e36e823d059d10be20889d2879f052405383170ef21f0481c43019a6645ac6f2404d97ae01320f7c411134101360f7804d079e0c0463343cfa40e43fc1e98d6286030ecc1e780a70a9a327488e90d9000a05141808c9b22d6311432780b707b10c0613a8b8f00620c021e7cda7240e315a026c1ef0a9a112402690bd0942204c7698ae71cf220dca588abd0ade15dc17e83cf22d610bc903811d1a62379c9ed8fee885f18d405b8c3a879f31a49038de285fb39dc6c383cb077e0212026c1ef0766013462692071aed01362a683b308921404026916b079e481c69082fd17890f3e1d98c5b1872436460a814518a20bbc1658c5c809b0ecc1e7920721fe34840268daa879f0ecc62d8c59223a01340028a4f097507be1d98449281a12c42179105079e13346b68d25217a12840f78ae6879f0f3c69d44cd899a0be473b8d870aee00d41e18002899b14041d98d851a2a305401a804905de13261658002885f0ecc63c8c75182a10ba258d40d076612c42668db71ada13246dc44cd80420ecc2668d811c12110c60a807d006a087ca6a44cd899a0be473b8571006a305470644cd8766360ca058abc8963317c63a8c4f096231da264d213157912ee61c8c45096315c417c44a38bc62a4a23dc21f15950da68c78441108e30241b484799e6211be6c88f491da910de984878a885f313c01a8e7718bd10b60ae90fa8857204c85e43b387f60eca212c06318910d8e01583632a3d107610681fd13410f4e5e288710fea18d405b8e50879f2f143fa844919062f1443881ef1c0d0ece1d983cf07a610740b7941d023211a47f38b6110e20b9c32181cb0b4635aa20ec3d307660f3c22484691fce0f86641901d1a7d0f4e1d9816f1c5e087c19543d1883e106c2248c83178a1fd4566901d1c190f3e1d983cd88864f021d9d31308d20f7c1be43aba82a31d21d4c9f71a8d0e8e0468c3c8743312c8228c468723118c1c843978b76194c73143918a2617c419d438b8bd242c21c4c9f701790e16284846506750e0e37b932682d309240b48e2e86fb16cc20889e086f7118c9178f8e84f7179c3fb411780124542057c0af05da045c13d4355846a0ae436d835486073fd4825830326850dce323840127a10d961228306801b003459740f3801a03ca1afc00d0d010d660068e0a86af003463f434f801a156a1a6c00d16990d2e00692ce869300343614347801a46b21a0c00d1489)))) (q (q (ReplayFast.packedGroup 6 0x17cc03b83f70dca4e7a2d4c04d1a720fdc5e28e85103a053c3c98db500c614f46394583809a35fc1fb8e58884b0134215842508c64f122b6c25f04421f8a2afd0190a69125e28d85ab092e007a27fc4ff0abd154e10689a68a6b2be428d86690b6902ce05980b10a3513fe01b817a89eb1b043a88702885743d4215435f8b8a02021a7c1fd02ae09f41d387ff06a90a260fe803108a2399c2e387a2810354dc316407780ee020465b804d1aba116421e8d63051219549858c85090634842d984a109ba2792144c04d1aba34fc1448c49005627a4250930b1a410a261fb804d1aba0084985852f1f3e34840968e771a610206144864f0102110c2f4824d0c2246cc348920700ca01dc1ef85830b6a11645b485a705c621741a7835f0c590a2604084430bd2019403b828908b214d419d4437938e077e1a481df0e050a260268552810301dc04082891d16308a144c04d006e32c203bc081009a0f7c23384f5051213fc87f85a92616391c64b89f907fe04b421b807702a215b221bc9f9025a4c2c02690ff192e0f1c6ec843700c501de20889b100ee264a2d4d0ff0b5113fe046930b011a13fc2d4459f88ce05c48e485a116f513fe5a1802309fd0a2627a8467051209b42cf86551cd2027c00285cd087a482c0d984828b9b09b4233809f21fe33246848c3507fe06149eb819519b1167e87f804d1a06325c82683ff030a391c6d193d70adb09c46ec428989ea0204046856d0512167a13ec64504f9167e21e846710ba09c42e6859f0259173613881752106061410685b307ee181c2e693d7134e07f46dd460798f6269a2eac1fd13511736a0a8d848b3f0fdc2cf8c9d1c12395474982030c8a0e9c3c7459f8b3e42f473b881d18d636ec3c98e928b3f316c6c28d77086e3a4a2b6c71119c913d6040859f0b9a15b2085c10b0baa13d2302c1fd006915b6989856c8ba30f7c2e7d39b2829167e040859f0b9b38144ed90ff009a3a2c61745c78f9e075a2cfc3df0ada171c2e693950c4a193422183590bd2119c033859f0b0e173c4e383490e06199c2e292908b9f2da480c82e30e3d173632685e908ce019c1278ab105c60d3a2e5c20103fa31ca2e3c44306b201341ef81370b7b10446a58f8504025054639413788ce019c01986171f46008470f826f026e44140cd80b98b56007c24b80b88adb153c0bd455f87ee171c2add4151851153e21d83590a6b193409e442589420fdc8f890bc82f701343888cde81030134212808102f614d465b930b1ab914d629a930b240e160a29ac04d196211645e2881d0f26018c6f98c2282f7087c1ef90ff01ee16cc2d4930b0b790206212821f009a14d42a78d3f196e3574012808102f62b822a7c4250a6a087c02683df0bd2153c22c864d08762ac4916828723661a442da86790b4e18b42ad8065004a2efc9ac833b06be058c07d8af88ab7109429a82211955153e6588bbf0a9d14d610f8535011a156c0128e6e8ab702341ef856d0abd14d6989821f07be14d42af855b005615ec2e4c20314f9171e01590d1227629f229ac04d0442337a212c21f0a6a01342e385c9196e35746908d6325ce41043cf84248b93087c1ef85e90c9e172403292070886301c55086910b6a169c2c1845916d23a94171862d0ea20d3c1af4583809a0f7c6218d4b0b05172632785e9043e01341ef8ca7196232cc250845908762ac455082e30d2216d433b84b3115a0d3c1148cac8b8f0f7c87f80f70b6616a452780051cde16f62088d4b13c116a65eb8c348a6b01345eb85348b0700ac869457b87f243422b6d14519c914d629a8553043e15b49738221187915b63888caa8aa71c4469c4535843e0f7c23385350abe10f4973807d000a026c2a9822118f1157e421821f0ab60884614455b88ce154c8114535843e088429a42e385c61fcc791454f8a9e34e22a9c64d08762ac42f49395050e39948d9454f8446014229ace0318e6337c2219004869f193421d8ab10bd24e5414391b3069e4e9a27fc40f24123a045a344e1858e053c4c344c9829e0b1a260c22518f112660138a4e885f439463a43fb8c8e31d21c5c59109010cae36c8eb8859712b4a34427b893219f2076c5e90c9618a2075c43f0c960e2a026cbd7009902de27f827a809b03b405b918d07f60134075832b184617a4264864f085e30cc23182cb21ea130461b44c9809a03ac8c684e08657463402680eb01da02dc2f9854d281a0cac614857122d630ca075c54f085e0cac05b80eb0c9e03b48c68577178a204c29a84c881d702dc075864310e103ae8c683fb009a5034075454f816e17a42f9854d231a0134217854f21fe193c65a88710656118c321856f197204743e487151fde2d2c1e58629033a1dc435986728a9f10bc8c6804d281a32ac8828ce2885f03b42b8832b97562f12076c0b7231a01340768c31085e17a42a7864f279630ac114832a8a9f30a4106864703fa22544d4834d0c9630cc61b85750b2e2692217c0b7231a01340768c31087e0fec1ef8c230bd20d64287850d184e153c32793cb18560c9418b8469085d153e8c680ed009a1386a068c28891715d44d240ed90e2190c270803107f611245e288131da61fd473c881f106e44d493f847301da15ec42b8841096e122c3ba44e1816e463402684e121fe32cc5e2881b10e217a432787d30c864f2c65c8cad0de2) (q (ReplayFast.packedGroup 6 0x19fa085c45f007217a4327824b273e48b4085461d859602bc33d868f0d0a1a1c115861d0d051a0622f922d00721a02347c5f30a9a00e4342840d051e19fe82a84c3097a074433f46858be6153422f80390bd2193c9168681823a1034518806120aa060c10384c31ff230041db862f073e070233dc2cb015e19ec51886850d021a1e5c98d3a8d0308ac20086808d0b00e420690550986117c1f5811d0be6153432790871ff20edc1358197043e07040a28683aa1e01ca340c02f1c1e345a33dc5f30a9a00e4226840d051e415426184bd03a219ec33fc22b0c1119ee01c840d20aa130c22f83eb023a17cc2a6864f210e3fe41db826b032e072410f856f08022312304c40106e2517a2dec401089a0904a5f91d286e3191c5b642cb8be61534057845f00720b2c206828f25e641542dd84c3097a07441b88cab080216f21f0c67b07c10dc6200837083a3117c1f581bf0c96168c7b881d1036d16f60fe86470bb90dc622683d919063b4c6708003106e16a2165c5f30a9a02bc22f80390bd2193c91682cb015e117c2f4864f245a17cc2a68039225226dc08e8a31081a00240309055040e12d42618c011ff218bc1db826b0e160e641cf821f1ef207041b8856f0306112c0a184fb0aaa2144274c18724a90b361668cb886e302f4663840129a90b2e125939f021709ac7fc840d09864152057c2cb00c602bc0858df519ea08dc87e806f23020fcc3ce849b07ce165c3e995091b2a0264028410b80c602bca89810a8597018c05782cb1bea442467a42cb80c602bc085806304cf100492a90fd1d0a3b4c6fb8155029e20dc6be8db3157a4dfc6fc410b995e364c66e40af8c9e17a405793cb00c6042c67a805101ce33b46ca410b8c9e17a405793cb00c6544c6748401045244fc75181f505720b2c66040af8c9e018c05786a90d4a2cdc9de810b068902be13a82e10c9e018c08e837119ea38c411594351b2a16f412584e926d609ac13380ae8b7b08ac0288e0f1d2e385a1b8c0632a26193c6578cf7089a100492a881b10263b4c3e988370b5233f429b85bd049621b4a47817104d64ccc1b845bd99d208a4149913f198207d430490630b7a334233dc8391ec2088497d4673889611346a9426b84d60edc15246658ae613f48f341f1823a47ba076c59108c617a43258a9b0e2a03b40f892b504e5195e66f8db51c0253dc6bf40e19f964ecc070820a8c630804926462390b23a8c15c8c4e8c4317a423180fb06750dc61df824b10da1bcc80c837127c517b661585ed18491826088802302b604dc1038608815f05c401180ae8c3b05640a78d268c131e5c00890870222008c3ed8fc109ba47aa171d01905c61c7c1434607828e28b468b43db82c20f6a2f6c2b904523a8a2d5c64b0de62aea2d4c5770c8611c22c1ccb119a634046618149014e02649278262899b10fc2878358897739dc01a4425862e08a41e780a709750f6e287889c86ab055c1d386db1fca201c1aa4063884a0f6c8c5806287b7109432785e907b64f2c03143db80c61334026843f0a1e0d642c18cb1087e0584018850f07be4e6c2cb91990a82126c04383db014626122c1c43f099a143c1ac804d00a2109432781610b062ffc0a98d1b0bda42cc60590191b31160e2c1879524e5160e0188e7922b644d2266c063009a01442668cd30482109432785e90b52456469580918122488a266c0630b52160c2f4843f0b520d1c033804d00a216ac6618cb1014e0c5c11484cc8b570134028814d17fd024622880908b5310fc0268051084a0f7c07585a919a652bc23c804d1ae6051c73545a9887e11e402680510b56013402880310b5200c40268051029a52bc2e890af1b4103ae327806704da119ca8386252392453c3f980eb069517463f590708b8f090480b45ab996252bc2d545bd84ba07aa2d5ccb11ab6346c09fc503027d16a66808cc30a060f3a2c1c43f1e61152e0a88cd286a349dc4038350884b018c8c6804d07be109466f8c0f0b7910a62088a6a884b10948c68c0f0ba1109602685cb041a0f7c0bd43cd9d42026215dc24f264509f60a3814d1ae509466d281fd04f907be128952882f7352c0f7413f862e491a09bc0b102b63f0203bc443026e0d62031c063009a04fc0bd85c71925018e026813f02f6324c1ff87111bfe193c2f485f300ee33fc228820100c649b43c590f508c639140c589c91ba905ee09f804d0e2237fc903918d19fd04fe15d813f0b5205ec989804d0a9505ee09f817b0c9e16a401885e9009a481c1fb8bc5102639e487a9135084e118c0c28d0120ea049c669413f827e0aee0bd864f0b5201346a687a31d06097427494af216d04fe0bd85a907be04fc6a5804d0576014432785e9009a0f3421581570a96093486c842902ba1b54212454ba1de30ba15dc2bb09ff05d486c43cda1de315215dc24b0c9e17a40268cc3094210ac20d846308520aec68086d51742341209fc64f006217a4026920719860fdc85e84a10856204c21384631cf2207c6808e83226a49fc2a284fd024e152c12e81850b76334c8f4862b29b605143f7813e82f716a4388804d02f643bc639417b89fe0f348c6817a89ff013438883f70b0635fc27f844300421afc0288e7721be36d22d4c5f300ee01342d4805102b22ffa2d4c5f300ee1c442d585a88b9b092c07b45c78456414a2d5c24b0c9e) (ReplayFast.packedGroup 6 0xd20c7cb5118bd063687e8c7681f703ec0318e9500ee080420390251da654ec41b8caf00ce0d3467c8b9d19fa44aca9440fb880e03ec2258e9500ee063c0c68c8321de32aa0c7c0fb08963a5403b80071e9e17248128ed3106e2e746418215166503ee20380fb1d2a01dc003818d041a172444a834d19c6477465a418d93ea0804812881b2a761f4c656822903ad03ee74a807700ce3d3c1a6931719c50386014808f030a408203bd513000e01dc61880e1196600a4957951e81c303ec22580e1007e01dc5278c8319c101de9b4807701f703847a7870f244e338a03bc00701f60634100820d00ee32ac32389a90c9632e42bb8bd280ef0804203844d00524bac91583a50c8e0dc43c5807719c506360038c23089a03ec614864703fa08344d4864b07c230da07dc0e1031a4da4201845f0bd2193c91685f30a9a08048779025196a3b4c89f90d1106e087c01389d7197203ec1148cad0782162414a883c831b001c9b48c3318461004226925510263b4c41b85a9186e0f442d5904504ba30ac613822903d503de0a887ea81c306340708063000e307c64540e1831a0384003806304ce063c203820101ee087c24c90e6831f018c9b491591919063603180e119ee001c616818d19ba07ec3238407041a10445e98a750aee192c67e418d80c633dc0c6915919f1063624c83a481c3001c031818d000e018c07081ab031e018c92a84011da63a1441b8159029e04d46df8dcf0b56374a0d5c18f00c60634031925508023b4c41b89d7035643bc6a990451aad06ae64690451921063e0319369031b322c8778d508237126c74c80de821700a41d240e1995e33dc0708c2c817f062c2b88f7e815b100c0148571157a3dfc41a8837017e06340c78187111a4b14915849d03fe07dc05640e180521134a8f92ef074a1e2c0858cf900ef39e485083d0800f018c003807701c2110c1588c0f1c3e401410f824f00a2185c12e90c3030a051401082b31b96085c71840e18356046c0038067069a133403b846700c63eac07081850fca08ac5c69505180641945b841ab823601dc00381ab2212119c67f94150a7a3eac1f98cd3030a4ecc0458cc2835743fc233853d220a3eac0c28a310cad046e03b806319ea046c03b8063000e10fc1ac84fb099a372c87f8df5046e119c7d5818522ae1e841f993b31b29046e03b8063000e43fc6fa8cf5046e38c45f28be30066119c29e91051f56440c7668dcb278a061412e814f0f4220340398d9500a21e540b88e75243a46aa070c0672a1a14349ef9103023606aa03bc00701c2110c6078ed900ed038600380e10066103482a84c3097a119c97985bb051e17cc2a690ff023a074403081f508020dc42ee41ab881a0a3c2cb80611e4e0c3c27c40e18596001c01990ff08ce018c76681ab04ba0d3ca8c803308ce3b3412e8fab030a189488290ff1bf236cc832880d1afa038401a434f80c6001c87f85cf19b90b2e29e800684970f348204207881a41520f7c14d253201b20dcc401089a371416541ab8456088466e41978452088401a410b8c8633f2076c22b29c9001e0038e270886008403e821f1c3e051435f93c1181e47cc903806301da042c6a88e311b2637da085c10b00a237d46ca834f1c6d042e913810a81db001c713811d0886008470f81450d7e4f0460791f3240e018c07681971a9e37d46e58e311b2a33ac71941978ce6065c6418df6832f19cc641810b806a36cc6be840108d902be32585e91eb2117c2af860d0dbe026624b851b09261efa003c5e9015e042c894840d051e065c21f8bc307ce001c04c86fd035619ac14285b6813301440f781b90132160a0dccd3919be38046bf85c71b69001e13a82e1000d065e0578039081a415425e84c3096a117c97985bb07d606fc14791290216018c0cb81b9040e0744518824b2212000c6ff8e011afe09ae2b984fd1c31092e6588cdf19fe34146808cc303fa19142b9845309fa1284820881b102620643bf88291d62176c2aa87230a5106e613a82e10c9e092c0dc939e832f02bc01c840d20aa12f426181bf051e042c0318051032e081c0e8826b225209041aa8a31013109466ac94351a35026612092730f3a3d843e9809904a10d560018dff1d663802135d12919be33fc6828d0106aa28c4661420785a62fec3f2822b041637aca68419780a200e42069055097a130c22f83eb051e04742f482750c9e421c1708f39155a07d410381d10d023fe460083b704d6065c8a7821f03820e640a2814309f639b467f8d0519861b6c299c4a1212106e61358ff8821702bc2f9854d021610fc0d58533015e042c5e1843f0be6153401c9129081a0a3c23c9055098612f40e8861d0c0e08ac3414007881a00e482a84bd051e130c0e8845f07d6165c21f85e90c9e421c00382071ff230041db81b91ef1187665a8cb90b7b100496a8b9c8a6702bc085843f0be6153429981ab82f2117c2cb840d051e0fac0d54533821614cc0f7844d08020dc48e94533821610fc2f9854d015e117c01c85e90c9e48b408e8597081a0a3c0309055000e1d2c9f584c3097a543486581d10a6628ea165c5bd2a21042e2f9854d015e0b2c30e867b021628c4343868588023964342468f82aa1992342d0fd1a29042e08580ae8cf7187416585f30a9a02bc085867a8cff4a648e8467b8be61534206828f0072))) (q (ReplayFast.packedGroup 6 0x15c40a8831706a20224648404980c600540078e05000e0122044c5a313a90126106804703f605ea023cdf726d237e200ac049097e1efc00380eb002a0224007844306ae02e40328e130a220e4427d845f0be615342f4821b02c6011c04c858b01924624a0a83f308ba20bc27b85bf0d1a19f204ccc5f187a1004001815105dd02263878048810331d401a8157189d012600380eb002a003c04080650886384c2af8163015e02e4044820d02c60124323809927aa03da04cc64b1515020600380eb002a026400380eb002a02bc05c800f01024f5407b83fb08024eba07bc049046a03dc1d3864905163d8441c847725b2113462340f7a6d2328a040c45f0bd2192c91685a302ba083403284431c26145c2f9854d010203dc0b1818d0c161bac07d90cc831b48d4852888882c710041d540f788be17a4325922d0a32494c37590cd059216fc79186291b321d4c19c40b9987e364c01a408188be48b40ae8025016204548868fc1219a0b5c2df8080815f001c07580150132016c00780650886384c2af800701d6083401f801508be17a405793d503be271c8df89a50c3e538c26883f0815f01942218e130abe0abc106803f08be192c05792352336009403a83490dd6146c16489a9133e26744c5848f07f60cd44d184a118a1026663d808983fa01269b48c76802b003c032844301d6012404c864b0bd2117c10d8015072217cc2a684bf0f7e162c05c870301121a240b140b9801e03ac02480150172026431a80650886384c10080f70b1612fc3df85e908be086c28885f30a9a185485280c9231220bc27983f30d5a1a2c2da9249004e013c7f1879082c713cc8c480c983461c742b340b9801e00940b780f726b102ce310818c8133003c03284431c2617a40758049002a0e4425f87bf008e03dc0c6404787a23cd481840438fa640f40234015802a003c03284431c26117c021864b03be157c07b93ac8087026422f85e900920054075800f00ca110c70980070abe271c8cd83491dca077c28d86eb091e0b24021820d00ea265410085a3133e268c4ce8f191349026600a800f00ca110c709845f0bd200940b780990abe271a04cc34903be146c05986eb091e422a021c0650886384c22f85e9041a157c4e383490132010c04083e90402545a04cc45f0131012638780490c96001c075800f00ca110c7098015007e083422f81df017208048e491bf13563b8c30f899f29c60fc419e84d1017a122c04240b9801e110c2f4801500ca384c01f855f08be012432581df0c2a063c00380eb041a4f7c2f9854d04023524312898b05b201d405c4049800e03ac0078015041a063c38780650886384c22f85e90abe058c4e3919b00ea0d2428d86690926123c164928d07e6265410089a3133a0324a0a8048831f4c4c007418d8c223c249f04163807e01942218e1308be17a42af80af086d005600a864b0c6a003c03284431c261454075800700b6100c515816318f64bac0c6416388064ebc8e985710aee11346b44139804a058c9ac411b82ae479a00ac00f0bd2110c08d80150d22063a00ac05b001e01942218e1308be17a491685f30a9a046c0758015028a145486685a71e4618a406c81ab0c161d4c27a9359000a009492483ef059213641f981c5030a04e419c80bd0c0a112c93693691a8d06ae22185e9031f03dc309411b801e01942218e1301ee466a02dc271001d005622f85e9245a003c03284431c26146428a80eb09f617cc2a6800701ee18449f086911e12083486685a71e4618b4314825d00b61d4c08d801514561dec0c6cd47046a34ea08dc03f25ae09bc92484cb09b2130c18182ed05920c4a07dc45f0b7e16b40e6808081ef087c51540eb801e17cc2a690d900ca117c2f4864f245a110c1268e1327c20d2430886910e0618840ae8534802b100c1ec88191d621b5442482ab0936128418190ef1a3d003e0318015001e33d40038c8901d643746fa40eb802a001c031800f191233d407b8e3101d603ea07bc063191203dc07dd0ef1a9d03de03180f70b9a014207bc22b191208040ac8e6c81e316fc314407782e245f2007c015000e01dc0078c2f01e2337c11090cf185d03c64fa805101db08a4867400f800e3a5400a807701da2f0c63289f51e9e01446218241029a53e488b879507e6003c3f58c94801f0d34007883c80ef00540038077185e1014078941519bd03c600a800700ee30bc7a790ef196101de00a80071d2a01dc076c5cb21b631ca03bc007002a3a546498007002a01dc11589bf07e62f2462a8ad5230101de00380151e9e310c64a822b137e0fcc5e48c5500de46043ce849b0fa6045403b8171023501de08a806f0f2a014475980f7193231942d1815b253d0056003806301f600546168077172631c203bc00701f6018c00a8c2d00ee27d40768d4b13ea03c40dc8c4081e327d463e84cd24a2318a00ac401000e03ec00a855b080203ec003801500ee3d3c611844d01e22d2461b40f1800e27d43788c090bd90056200807701f6001c078818f08be10fc2f9854d035606341a68509002a003c1c1857f097e3e3c2b192490e3609ea0d5c44b045623149e8856f0aea18d458486091895063e0788077178603ec00389f50372495461d8c3f103a27bca7c40f180ee001c7a780fb1786019c1a6818d0896063c2f490fd1d0a474c0a6863501e2) (q (ReplayFast.packedGroup 6 0x9be5778d1a8443088413780ab1c190a5602b8a6884df09bc1108647055509be110804d052a0ac4137429584420acc686864705290ace11082b18c824842155c20d0ba90a56046840110ce359a13dc49b24c604b2137ce271c7d093e2ca94b8849b08fca45905e846b407c12f8fb68443392c700808d154a356a10dc5212301085e1178a4880870ae41148503079e0c5c0a490390f8a010c3e042158806474a007cad3001e08543a3873515f508560078ad315ba1cb456c41ff931e2644199898c83ef34148728d5e809301247718069067507ae2c4882a831b063471885731c65077e1c991b081c750ac07141d1847a0caa0e6c06b09c105ee232817a83530b7c0d440b98be202e20dcc2850c0506b62c48294818308b406041ab85ee0dfa0d4c2e91511065e0ac81a881e703cc0d6418f8cce19c4381418d8aee15d471c418199d236fc0a78e1482f70684839416b8b1627020b1c14d02a635c209cc9b913761c8c4de410b9dfe0eb454e40fb871e022207ac45f037e0fac07a40f7a31213ca07ac04122660bb2075c1bb24e9011e0238050803f03d400f40e38d9a4cf477140bf873e036205cc513283d02ce25780de815f1aac9e64099a7524d3c2b084868113121c139862e80eb27144e783310686270a031c01500a1016e1cf839b0c5d011e0238cff02ae330a023c15902a6367a00acbdf0a9633fa007cad315da2ba43978ad0800f018c2f48007001e019400a804700ea016c5df824f14720aec0c089f50dfa44f471b8089041a172c6a5841101c629e453d87290e4629bc51b8a7680b700540318047001e01d40038c8900b6353c202918b1cfa37d203ac0b9002a018c0238e3100b6353c03a8047002a018c6e580071912353c0148051084a063c6ca4075802a001c0318047191200a402882290402003c22185e9068238cc22980751bea39f4733856d0f461f3ca794075802a018c023800f08860144114824d180e2a8409c86911b2a0b240ab82b902ba28a202dc01500a2018c023800719120804007844306b23814106805b0132372a023c00f008e01942218e130a1a17a443e8075177e093c0c086fd227a0224193808905aa0e343dc837881130ddc1ba82ff0f7101d600a8051000e01d40078047011217a443e8c650b96083403284431c260abc8248177143205240754075802a001c0078047011217a443e80650886384c03a82af00a203dc0598405015e02fc0a48e7d1a3503de02885cb041a05dc50c8317080a02fe6da8e7d1a5502ce221847880eb003c03284431c2617a4023887d055e005402880070112172c106807504522974059832f066a0cf452f8a5b268a299a059c177142d01d600780650886384c2f4804710fa0abc00a8051000e02242e5820d00ea19ac33c8b8d0b6a0c5c5364075831e101400780650886384c2f4804710fa0abc00a8051011201d4a0a80af9afe05246da4075801e18940239089033e05dc9ef8d49002a001c04485cb041a17a443e845f0886019403a8a190b2e46240578a1f0396410c1a5830b144e1cb451140afa7be00fc37893f31a82132c9244075807e01940df92d7251a286c0e780f500ea007a044c27505c20222023c0b3015e001c00a800f177e3154649904110361f4c02385cb18e608840eb40af802a014400380b301ee310c64980af0b9631cc11a824b18aa02fc824825f0d2e075a07bc00f182a001c00a80b3001e38146398051046a324c74687d310364104075d31318a902e660a800e81330abc04c40b3800e03ac05980150b961014a9d80b881d7003c03284431c2603ac00a80070166172c106870f0abe269a075c01500b602cc20290ef017102fe0078443078d02e6a0a8d388167003c27f80af801e09d41708065088609346038e13015e157c4e4800e802b003c60a80b3001e019400a834d000e018c8c580b927a6320c63840b980c6003c00a80b3231601941a680b90ce602fc1008407190619cc6fc8db3162e34da05fc0630166003c0328015069a02e4339918b0a1e05ac1008c83080e37e469b922b111a37c441b8b9d000502e60078015231602fc2258201080e320c007844306b2005426682af000e08340598063006a02e46d940bf801e110c1ac8015099a0abc003820d016601941a68063017a373c100840701730c5c21440b3801e30540078015000e10042f9854d0112505401a822908024c4c311408980ca110c709845f069a17a4327824d154248b4a94874b0b7e4a42024c6d11b31011e27f800e802b003c60a8049002a17cc2a6800f000e018c0238c8b188202240578d9318e10226031800726d23232023c00f00c6001c00a80490886011c1ab8065072217cc2a680af016602e419291dd011102e669b81fb046a2cca059cd4323ba00d2057c4430bd20194231833b0722193c126922d0165011e00a800700c602bc6a59415008d02be0318015009202bc007824d000e352c2089500815f38546a1810b017902b605f80ac8093003c221835900920d5c1578063002a381400380b918fa318c18b80af18e102e605c81fb001e00547028007041a05ea05cc063001e005470280490172110c1ac8357055e001c04440b99c0a4c5c01a40af841a07f44cf4099862e267a044cdb3062e0834100899e8093018c00a800f1c0a065c2218359000e016c1578049191632346388c7d18c6) (ReplayFast.packedGroup 6 0x8ec8948d55089a0dca139c6dd0a3a0bfa0ffd12919d106c66aa844d04f5014e00c805303fe000c0038591181e37fc1108d7f04e605d41e181b1038e52146da4273844201447018c0f1bfe1b746bf82731b6a140418542738b2204748c342218b2204440b781cb078607da0ffc00700a600640ff822084df1144a014221981e392472782211b4a093625081ae844344146af8e4f0222097ca468ffd03ea44c20ffc0530562014c6078019220a07dc0ff8e47154a35620ffce2700a207fc71a8d950c76128459a904083ff164408e918700a207fc1fb8e771bb218ec02c41ff9b4608f436e863b07ee504a0fbc02102de214a029c00700a506c60cc819782be071a0c1c63b0499014e00c858b220a118c1bd8053032e060c38a80fb02660a0404440fb9c8e0aac6ff40f390120d1c0d885392a15014e00c858b06f6118c894910501e6065c38a805307861f74a8586b10daa060c0f8808901f6016c427814509f607dc6588cf5273605020fbd0d51fda1e6a0f8c43103d707ac7e34183936608245aa8aef1671014e00c9105032e411407980bb0a3a060c02941978006393c6828aef1abd014e12b805101e6147400c80531c9e3414382819680a7162c88284630e2a03ec21881eb0be210d482280e304ae014405d851d008e0dec22284810792014c7e386b10ed60b140ff40fb811203ec02d8f2883df3dc4081c6b30fb9014e02880bb0a3a19ac4d984b30e0e014a079c019220a03cc6d18cc304de35fa079c51d003244a49bf80f319be37d46da814f17fd03ce00c84a70b160dec2319129023a4414081871501e60f0c0b88f29056a02cc0d181599f8e0222079c019220a44a4081844526fe008c2c5811d0a8e0114031805104ae056407982310476220a0acc58b06f604748828159256a09cc16f82d703ce42020acc363153606c421a8480820707dc71b40f3945e280c3dd857c81670afc05940eb88023962050ca310496330a00cc00700270884050800301e6004c00c8e0305c213540268dfb181e31e40bb84411772040c0ac803501d636140f782971b7507be3338677009a37ec22080651772143c80a40eb981e31e49f880eb1b7500667048019024731e47018bb3176e02b426a40199c06382426a80191c4e37ea00cc0830ae213f41fa802100ca168c08e81231b760be46c2816f1efa33bc0f881cb07760062091c11d0042057467781f1006a04dc08d8d84802703cc05080030442048c701859d19ca112c26a8083002631e416481ef1b760a245068d8483df33940b0833110d60b040374013809a37ec2ce80390802004c01a82ef03de36ea177c40d023a28c40b08d85006a141c8dc41238442028400180f31c0638242b884fd19ca2ecc5db84d51c32361408a85a305de31e42018f7f261a048a177ce0919ca13f42b88e191b0a01345188dfa840f00e410341598786168c17740f3844202840018159284a03ca190c16f02220c821a0c63924210bbe177926281e703cc639808d21de34e2079c08d01e50ce67ba881281e703cc158c17503e103ce7138df5004201941fb8c0f1bfe04742d18035064a35fc9e0816f1efa106c2108cef00b6006609b8fc1003203ca009d2630682004a0acc221284a02840ac800304420ac466f8c73011a34e40148339059237fa19cc5a308a60f0c0c48db502be47bc0e38115030a13b46bf42b181420564001822119be023469c82b124c6004c19c80390683483c20d842705a10ce66fa81790b3a0f0c20e8f288563023469c8dff067237d41e18ba905c2168c20682b0867300c40c48db50b460474a0081850f7a44d20acc0a10672056219ec149014e49548178262867300d412186391fd10cc62018fae82b308840508cdf0466000c0ac806f0f323b4c198902518e50cc601a808d1a72337c1988db502c208cc03787991da6167419c803917520b8475b918107e6126c82a853f097a0a3c9824339978a37d20c8c19100dd05660508221284a023401a8dff19be34e427e81590466114c789807286634a4c3ca8fc881430284198822084f701342008cfb0c8e0dcc11d827b15cd0bbe37a840b036d0a262ce8173181212b408a8ee90ec213cc0e183bb269d045e0b091f9038a3d9c08b417d949a292c2a48a5281df302425680ee8143088404682ef1aba114c0508289181e325c0be8dd903160ce20bec08d05de02841108e4f0512303c64b8177088216746ae84530a1e465c9c082d102fa061419cc405153105f6370859d27ea05f4a0784e703890cd6067880106a50a268848d02835f4fec1ee417d82fa06ba0eac63b03a90286177828902d2391c05091dd19390286226804d1c76389c0508d088663112c641428984424da41778331011a357414490ef192d0a260468d5d144a389c1448e3486670cdc5e2433185de340c0468d5d21c21e647699025192e439471a82bb807208dc87e83f3286a0aea197cb191aa10cae96c8835089613f484743278e0a27fa192cccf100642f2185c1570a65024e716825f0f46024a17fc63b05fd0c0e27e913685ff27fc8098b9713e50bde5e28e3085df18ec90842e999fe13f46588453226d0b565e4826e859718ec92e42b18072415414784bd0561075611e81d4859316740bc83c3002643ac93142bb9e72368a159c4fd0bc60fb2158c6e3036d004e2ce86f500250aae67f8aef1ab1))))) (q (q (q (ReplayFast.packedGroup 6 0x643249210801f00640078e03002a303c6ff86d700a64b6c10f85e3179e216c2ff81f507e6218c0308ed3022241046bf4053801e380c00c8637002a003c7018019181e37fc36b8052802b003c70180190c6e003c7018cdf0466003c7018071002a006466f8d7f0122018c6ff40918c6e1284119809081674aac820409182aa1b5c82d92250f36105ca414071801e006466f8e03046618dc5608dff0fa2302200ac00f0032380c31b8019001e380c02886d9102a337a007c00f002a024403892da8123003c60780151c8e006439080510db61914607832680e3087c71391251c69014e3908326802b006431f9210801f003c00a808d1ab900560078047003218fc11f801500a6298436a946f09362d8a031c1790b2e0642029c00f008e005411f844500a602341284053847e006431f811d02e202cc029808d0e42356469586d7029e4fa452888e90ae61bfc1c88d5a80a74dfc28f935b1ab2356c24d8a70808f023465840158032014436c823d0c7e003c00a804700a6023436c8d1b29165192029cdeb18120b0c423404780321c847fd40158032014436c823d074e18fc0078721002a011c029827d2641014e2cb811d0a1e058405a917f018e01446ad8d1b02a629445218bc103be131c0be404780a20064390805302e6362c8828d2b029a403200ac01900a21c843828071008e005403140718db22b6c52881bd15d601c488283231a9d01c6191818c802b4dfc28f8d5b1d663562007c019001e44a400a8d031c9628c40d88da31c8e19140388dd9028e4dec87c4071846e165c8948e4b08a6103408e806f0f3a1e547b08e791f6a045a00ac0190c7e277a007c125044e003c0488015018633d4228801901d6162c03886d528de126c0bc858b1572108420d81aa80e305e4661863f023a01c40e28185226a0e843d140eb8c7e33fc36b822719fe330c2c5811d01d6334c2808b8081d706640af807103890246061800f003218fc00a858b047e03ac0bc82350daa2ae4a37841b084203bc11d80911b2903be11f858b023a06648fa905f09961e747b0811681d7006431f8083046a1b5c07d40c78b1604740cc81610385030e00c863f00a21b6411a400f803218fc00a858b0a8e047402280bb001e030c28e80ef0472282c555857901fd030e00a937f003218fc0618cd319fe33d428086d708a22e02061c0830032287407d400fa6fe006431f858b0e42014436c80c31e623024423841b0d2a1c043608fb903463c3494e800e81870064390806303fd005600a812480e301c41b38f15141628cc0618a9680e3284c55a8a5101860d84563401580e2005400c80c70b2e059407586d50db201440bc946f0936088411d8cd31a0233d40c58ba7226908ee31f823f20be051c3ce8a4d1ec21d047ff4221998607c611f918082cb005406381650daa165c0b0853f0936143c2a0842108362bbc0d5ccf527360cdc1eb4165803203ae31f8234818f020c07d4071802a006439080531c8e18fc00a80190e42014c67f8e3117f22ff405d811d008a08fc82f8bc713121e743ca826101fe3d8473c87b3226a06ac1c382fb0515014e011811d0951005600c8015036218fc00a8083003201c40a2805280e3006436b80150a3a0474390898913fe01c40b2870506d603ac0f889cd018e279a0b2c51d0e4227fc038815f0e09005600c80150c7e049200ac015024b340c049d0e51c69005605d851d088a047400c8721008a1b5c0b28221028a018c00a80b3117a26244ff80ff0dfe1ecc1a486c10d8e1fe42238a0113b210cc092809284431b5c28e872103ff265c4ff81710e09059636b851d0e424d6c25789ff0e0a059437f41f19b42330c6b9823f0ba106c66818e4b04d6368a038c721036236846618b9109fa1062029c51d00a61b5c03881b102aa0ba468041b18a3a1c8452880eb0942291a075c97f0d265202038c2d51985014e6818e4b29d21a3c6d1401981d601c4607805300324414713811d0b16461c0d88d571aca34cc1fa81f11a464f5c73b818527cd07c68828c0f1aca162c08e91871a6614047138d570892000c76c84431ad6190489b41b19c4e1134026901d000e390a075c0070032441402980711c4e303c11080eb08020ac42c8811d230e01346948d511a3239dc6a140eb803201c4607822100a6164408e91871c4e03ac200804d1bee36cc6be8e771b0e0f0c01a40eb9b26014a038c00700a60064038823b03e201c6029801900e207fc02691052252390c0d88e3a80e301c4029801903fe01348948d9b01d633ea0ffc0192252014c882804d14fe516c657407180e2014c00c81ff047701348948dfa83ff01c40f8c01900a60134882912928b634da044c3bd076a0bb2038c07100a6013400c94ad00a601c400c804d220a44a467e8aef1aad01c60388019022216440b883c3038a068c15a80b3011106062268d44811316441e19461220a118c38a81f1011101c60c0801900a608ec03881fe84770134a5641ff80a600640c0804d03fe44a467e41ff8302014c00c937f0222151c0229129010a08f4037886b106a190402680bb1ba6012c71e814d08ee05cc5da8a06830301c400c859100a6151c3238111017601144c48bb513d901c600c937f00a608ec02681ff0a3a04b411f804d0c8244a40c0804b222601c211dc01900a609cc026823b225233ea11dc04d220a) (ReplayFast.packedGroup 6 0x10c064804d1bee1c3c69d844d01d703a480e8e088193032402180e90142407423481231c1903260218469009a03a404680c91bf6006480e40c9880612fc064844d01d6000c2bb8e7281d7113407890308193162c25f80c90f7e11a404682e109aa2d3c0ef901d204a18e42bb84151036000c2b58715206217e40ce86d505da3dc482740a188d21134225810680bf071c0ea81ca80870284021819101d2017a056c269238d017e02180a1015a3d3c67680eb02fa013471f8bf31b36165c02f8dd122d253da09ac17908c24f7c1ad40d3862e08c4a5240ad8a5a010e05080d3231606ec09a80d3014211042018fd9043e092476c8dc7015a079c56584df008634c20f3c3891acd02b60568d208377034c0508177080620141ec41358142034c170918b2402038622081771e8227f434985850a12019423183471f1e07ac00640d3983e038487780d3196e03a6234800681c3100c4df80ab08d203840038cb681c302ac050846901c203a2078c18503764182070c44d03760382074c00702f902de262867d1f8e03c2050c0a1080611a40268135000e41347a78a4f17da2fc40c28e3b004e456471f844b0ae213f455e8835106620dc0c380b70fee20a444683d70bca155c933849f093a1984074882d097104d605080eb880611a47a7837c8187194c8ba8cef01d60a92056c9f71a2d02862348007015a100c06190ef03ce07b469090bd1da620dc55e81351ace35ac17e9045014107b6714821f219d079e87780c303ce11a4003840307b24d8c76988370c7207b490886531ad1079e17080c321de079c2a38469000e100c2d983d913c23b4c2088837140a07b40fb8653068107de18082fd1a45079e056847b1c51031e0dd91212021030e05690ef08d2001c6b18403075209244f840ad880626fc056915901863d3c06341df880618e49d740c7809a11a4003840319f2112c27e8abd106a423c67d40c388d2001c68494251a0d02b62348007018e030c06980ad196d034e00a901c8187005423480c2818f031c234800701a643bc65b40d3a03a105422680d3204a18e495540c788d2031a056cb41168a02b468641d5830a03f47a841c59de631e20dec179222906c60268c8e8357091ca3241919bfa3daa0c6c17906b505f60268cfa82d706649fa40d7990e035a0b4c51d110e4d220b2c4690c6a18f400941539856309ca018c3481f711a40038c8f209a0654631814f0bc603ea092c85f1ddd045e31c8c3481df32840778c6a81f70914738836481df4a4c2dc40499b321b3c02440eb83ce083a06bc515034e1b340b540d38daa1b5c16640a1800e34c2038c0071aa9018618a8ed9083e40d202cc6dd07ba016440d841727ed01668f883dc80a73dd43ca8f86808f1ea49ed400f800e3f9c0074019889248c2007c00700e2014c030800f008e0064158805880e3014c030801900e2303c02c407180a6006401a800f0c6a10041ec8ed3106e11d422684d5052a34ea02cccab28b63392029c0070032018466f802100e2028401a8c0f1bfe003c31a8e0300b2014c6bf40a18042006400786350d7e4b6c6028e02812308cc26a407187ee26dc6fa4061801e011c00c807100c2024401a9263093601ac2008129000e210a048c22f2a2101860078635003201c40308401000e0242030c0710142003c0308046814301341334091806a4904a2f84d514d234ea038c00f008e08ac03880911566498a048c007001e011c00c80710a3a00d40738ae50b3a08ac31a81911c0501c600c800f0c6a02440388df481232f1440d856b000e2cfc7014071803237fc0388061001d01c601a822b286a383c6bf83f7146237d200cc019181e003c0388091244e18d465889df000e340a048cb9300e2003c31a800720363b2412f8d5c8097035c2868b28803301c40488e27000e0064025804d065e38ea025c0070122014c0078019008e18d4158804b05ea01346c482cf1b350246038809100320284063ccb3089a030e003901d1a1102860488019000e02842268af106e5024600380c30122006400780c701a632dc80e91290029034e31a844d05ea2c6466440c7809a32bca2d8cfa818700640488b890d0901861428060814329fc0b440918122003c08c80468123001c0118019136e028401189b7012102860268cf71aa22bbc71d40918032003c31a809081273dc43b6409180963be40268fd300963cac02682eb19f5006600c8071800e023200cc0070031018e3b192fe80a7003c02382b103ed006600780470032008431a8e2705620144129822300f205bc0298e4713be3562029c24b1b464c0c5344019801e00643908047800e197a00cc007011a00642c59129001e18d40238d051a0633fc38a82392736504c1ec81fd0daa1b7440d80510efe0f0c2a185de808f00642c59129001e18d42d980528033011c007865f050a01840288019014233fa00cc00f0c6a0062030c039081a415435584c3037e3dc42d184bd08be0fbc147811d0dc6034c359820b00c1006611b805100de1e742b58019289e0aea023c00f0c6a018c681804719ea33fc68084510605018e1128ac301263572029c0630472417c3cc8ed305ee014c4f54063a9d243f2029c21b14c100663e98f610ad60754723400f800e003a00ac44d089632d2007c00f002a014c0268dfb003244a42de8e0c80a702ac0074015801e)) (q (ReplayFast.packedGroup 6 0x162048c00902221f6c3cb84dd002247b47e0408784ea003a031c2750412008c031407b8472490a03cc3cb0359018e1df952f02e204440d18f6900221412021c7d5167d006e87f800e803311a40078008802b145419d4009802a364c004401581d211a40048275011a005462484011095005e04d80050225005698b801880130054021801908d2018c043824909fe480496f817513f200249e9807907ea005c00d8c8b18a613f4250833907b901e612484ff24024b7c0ba89f900124b1c0ba84ff04920efc03d400980120efc2c58c87038e061403c83f51916314c0458c6280f30efc9638078810f018c021801901d20134616831b191d01ee65085bd01863292031c01500860064170806308024b7c1248175240213fc1df800500fe106c0578f4f018616cc1ec89e11da64bdc41b807b27aa49ec239844b188d01ee2c584bf021e068c0e587bf20ad01e66358c9d1b0e316a031c01900f210042348007254e018a03cc401003211a41708043002a01e403d800700c501ee230803f237e1574132813480f3010c00c8469000e3d3c048840108d2001c4df8c27184630d4280844d211e20d408b847480c726fc611945b186900560218019002a018c6e3840101d226fc04c89f71869018e03180150086006403c881700f6318405e84df09623144281844b014101ee2008043002a01e47ec821f102e462c4fb801929aa316a03cc043003201e4031801900f6309c6198503089603a49658c3480f71004891814d058d018e00a858500f6018c0b0819902d61b3443f856723324e04267940f267101ee00a804305c201ec8c580e080f7010c00c807988d2001c04c4063802a0b8403185f301c2010c0318019063608c461383170bc617cc08b91d70bf5018e00a80430032018c8c58fd9088205dc4fe84d3102e087c7a0849b18b61b540a480a705720c5c19a4063803203a4a898c3480bf4f74613814918490056021801908d203a400a805f096204b42268063063a178c7ba822d10be1f3483c81d7167e09740fa90630bb1018e00c805f190203a4096801500c631840ae937f03321b146288b15062a002482080791036087c96440638086006400a805f0962113464080e9025a178c0318c5108023ef2031c0430032005402f84b1089a320428080e9025a178c7ba885f1c52087c183405f802a03a4021801900be018c03d80ab193901ee03d86dd010e02dc22580c989fa090c36e80c78bc63dd49bc40b7853e3162043ced9083e529c18a80c080f732842b884fd00f6316c0ab852a80f732840ae8ed90162107c04394a70d9a16f4652865304ed018e0318c9b18ce3274225941a80c727449ec8ca118d6112c2b8840102a22c6c58f8e7718b638a40b7821f062e47a4418849f093a179c2f281150f1204343d98705194a03fc36d8a0880bf005402f815d03321b1458a800900f61b342c5887e80bf100400c80e9002a017c4fb8c9c80bf27442008c6b02a239dc62d816f062e162c7be831f1321005607480430032024404c806300be02dca898c33002a15c427e840126da30d205bc0190086017c04c8469254e02dc61a8c331dd60c945838c24816f010c9538019063606c202fc469016e013402f40b7863626fc502801681332d7461540638032010c074809105c2018c05b80990636530c0778c48816f006402180e905c2024403180b71866112c0a940b78032010c07480911e9e013407d4099802a054a048cc3106363272031d16b080226fc611844d02a5017e5028c2c80870064021805f0122018c62f850f08820b440018c1518f218f459f88631da6165ca7f83dc8123010c02f801900c6317c220912700120f6a031c40100c6024404c40a18316040204cc01918ee112c04c8c7902ca474a04ccc1500850246031805f0a120064021844125da0b4497e89fd18f2000c61e849b0c7a2e12031c401003211a401a804300be205c62780e9011a30f40a480a705c20f6440980e11cea098c63b405f803231d423480e9011a31e402f8c7702ca0caa02fc401003230f40268c7100be281462f405f889a140431c85e307a9010e00c8c2901d2071400cc04301d2017c00c83710142085202fc46901d2010c06485090b0a0064001805f0c7a50c202fc04d08d213546fd844d018d0066390804308d203a4064801900be0284075801280bf110417082ad01c10066064859d0e42010c23480e9011a100c00c80a1002618d45738475093620d4931886b006a02643b280b700c6017c6558091141d018e234808d00c502de77480c8813311a404693c90a7e018e0a2816100da338c6558cbd067a333200cc46901d2010c04680c908060b84031849b04fe026431a8ae7097e006204cc27f091a14242ce84631f1e1c54404813301321bb40ac4099891a411438a84632a161dac1e4868d1f8e0262031c0c908d203a4021808d24c600d405b880904fe41140c280f301e205cc08a806281e7032402180e924c620240c2904504fe00d4234808d0bea03c625f8106816f010c0649263006a11a4074859d011a0b8407886ed0dc2118c404827f0e2a41141bd818501e602dc083c04d19ba34dc0b18029030103ce404819d0b3a0dec38a813308c6442c0b98421090e0424a2140f18a12167429f853b084610840794091812232aa075c63504290326064804301e2381c22580ea81e3) (q (ReplayFast.packedGroup 6 0x1f4c050829300a1033e06780eb07ee099a067c0a100a2016406783f713ed023e04781d48327178c1344039803e00e40ea81650302064c9008031050203fa01cc039181e043a01cc01f04ea0b842d988b70072118c284857f1f1e023c22082cf24020e442f780511e4e266c36a829e811f03449cd82668073303c068811d08a200c45e288131cf2023c0938185037605847bb401f839e081c00f803918b62f2464e4039803e073c1038039048a406c6274245848a50d480d8c74839f2f740e74207806e073e00f81cf040e0ba2120c5b30002154a103c1cf007206b20e7c5b3003e073c007840d02ca081c5e48134840f01ac88d8051065a090417741cf801e00e618d801f803e00dc01c82d7186900e600f82d7003e00dc61294c5185200e41268c30807330a4204845f258218d44ef401f803e07140898039035a02bc0008290807306b42d98039016e410440d856b0fa608b414694f3167d00e6220806508be371c900817701e201441578317029228fa00fc5b3003e003a010c23902b1007e00f8e2703a9007e00f8e27021d007e00f840d2252421c71381f5023a054c2f194ed164e1f3200fc40d037e0a3c0e788b7040e00e400f822d210e446c96e82ef00a1007e0108193003d0bbe12c82b915290bae32892a885d306b480d80ae85c7117432d927c85af10f490642d5964e3d5a157d42b055e0cea167c06508820d1a166c6350c7e004a165c6dd048d04ce36c86dd02650b2600186d7174101de32a85d680830014008807700810b1e0c28216858b003c05742c38c6e2b2215fcedf1d85081610290f10a890ad6210845105690aee2108cf707b211444098187103e0ad610282b1a1e20dba156c439068d0aae1658651186d0a8e0b891da852308e4a7682911f11011e32884590e2a163402342978466383c01a42958dae18dc2fc428d93ee3ff41168b3f03ae014412e8635051707d415142898dba17fa140c42500a109fe32a849480d301a4287833a84fb001c21d821b0bd208ec1b6860c84f7001c22c821b0bd20b8a13bc1fd144109ce10e80b684d7423c0ea426984621b6442d42678bc608b418c8ed68283080463b4047828241f42188825008e15a2132c48705d9005622b801484c705d412493a284c30f7412187ca84a307fc0e2424b98b639dc635424784022f3a0f6c45703d9007621f801c842f053410b41a985ae06a211ec9db000d08ee5588006846b07dc1ac41e383c6001a111d395000d0886740800684371934003421599f633a4a018cd08417107c23e42099c724dc464d42058f46208490f41ff863606b20fbc43b000d07b62c081e1001a2ae2000c0010b9507ae00093c483cf00045e641df800228920ecc00118190146000805083ab000468141c5800230ba0ddc00119a506e60008d04836300045ab41ad8002325a0c0c0011c6905f60008e4a82d7000472741658002368a0b1c0011c0505660008dfe82a7000467f41358002391a099c0011c91048e0008e44823b0004680411b8002393208cc0011929045e0008d9e8227000462a410f8002330a084c0011c01041e0008d72820b000469540ff8002376207dc0011bad03ce0008dd481e3000463240ef800236d2075c0011b2903a60008c8881a3000467a40cf800238c2061c0011be902de0008c92815f000463940ab8002337a054c001167502960008d1a812300046ad40878002356203ac001188501c60008cb080b700046ae40558002357a026c0011a710076034850f03724e0200cc17305ce3b9a004c6cd091201d2000c0e9001211a404395130032002400080a1001211a47f380ab196e446c2268d0908020f6476988370b523444a6d8537023206140af8cc927ae3362000c0190156002409680af1c4e047403880b7000201343218daf0a6e057400e404d8c6a002401080ab0a9a3b64190816f1c52024420d828d00aa0a6c02d401d815600242008c0f025a11a47f3854d1a4235dc00e83d90c86140440980ef1cea062c7c0400181561004004802108d23f9c02282b9217a12840ab8e7701a2206c40988190fa6207c3d880cf0146000405480a503b20bec08287b31dda013408d841309fa12dc06183e32052066471f404d815615bc2b8804d1c7e461c6e84071815604b400484691fce389c20080b701d603c4274883508e21124226807081e3002405b811d015615342b785710aee03bc0048021064205bc7148e89012103be60780651b5636bc23580798ca601e2075c0ab0012389c200802108d23f9c02282b90942055c85e8e7701a2206c40988191da61f4c40f87b11d6220dc0678531234e028c05480a503b20bec08287b31dda12dc061815d205214dc0cc8e568187374493f8d30816f02ac2008009181e008409683d910361f4c1148293227e369c0fa832102de0242057c0ab025a006400484691fce011465b811d089a16cc20083d9116e204c41480b70c6a190c68883cb0b46536c05781851a1211141c58d0d0ae213f45088acf023615641c083b0816f02ac004840107b23b4c41b8813103e39e42348fe7196e11340578d090b52469c6888d0d29b644a40c28cfb012a151412e8396815f02ac20083d910361f4c0968ced05263322050c02125bd016e010900925be3b64088816f0f2e108417381c11f82081402d914880f301e41e5841f0715016612184a102ae) (ReplayFast.packedGroup 6 0xc401b80ab24960252018c5b3186a00c4618402182e612b40f0401f803e000401b8015261602ac2d08459004217a410d843b03c619bc1f980a3a49643441998c2c8043007c0008037002a4c2c0108ce5043a30d2010c0210be6007c0008037002a4c2c12d807b0b6608340558a62804300540b885f3003e00042d08037261616cc10680230042028c20480ab150629cc202820d186630a42b982aa815707f453e40a3a49600c414080958af60812018c20d185230b411c81fd0c760fdc5108a830a4a504a011c1710b42045442384ad042636441278eff0a1613cc27c80f90812131a010c2071861007e00085a1006e00549858459022a09d4a3886551d4a0b8498f936b090604f4210922d003e34346848c3519f604b40118cd902b64d5c010402389fa114c0a88317031604bc3e087c310461e9c04a401f802a000422c85a10caa4c7c2418037027a04549b58ea528e24c2c15f8421245a09d4170801f02b60086a5380b523da1b34132401f8042008c00f803104de028a04ac2b10129028e67c8453042900c636e8cd724be114c27e80c6803f02f4674801f2859008e619809908a60322010cc311a0e409467b801f1025000601080230062003c00380a3002a41440b7800f0b16001c00085b3041a2a0c51080a90a4603ec01483dd103a1e4c75640a984e60562018c023001e02ac10e81c48047005401084a70b164dfc2318007022a09d41708023004a05bc8288e291db24b7c0868f7d23da072c2108f91063e1c140ce81a318020b9c14e80b905da18bc31685610b82170c33e8411095e13c2011c021002a4dfc00381d50376008c028803104d2054a031c637289900c600381d500a2090c054827505c2162c08a8173108e12b46048d91253a339c36a9345033a4f3c27c80eb07e606e45699412804702a400380150042018c1474021804600c400780070042028e87781ac8043020c00a80b106d205bc012800f000e045406d849b01ba028c01081eb01e600a484981b508a60b3408440f3823202bc22981b68043056409180f300420eba058c015004a0454a4f82b71fea126c0588627001e001c06d817d02c606b40ef845303f63b0474d81d281b7036c1ee88130bc606bc593810881f706bc05740db835e0562018c023001e001c08e80ab03aa2eec0e24023800e005408a8023004a05bc7148f6b25be043410f80510e0a00c406d817d026a03fc0b5818b02a20c5c36d8a15063e290206dc13301b607ac093826701f5049e22980c681b7099c0794031800e00947b592df022a05bc0288ed9083e38a410f827505c23fd4a4f8137181602d424d82b705b647b412f8031080a18c2018c0b7035a1b742f182608047001c00a80db0046094401481bb000e0754251811c804704740dd850308a6001c01189b701a209ac01887a3024d036e0548007002a036c147d0ef04a10a369c3815281b7056c08a82e701b6511c9ad40e18b0e118c0704281808a1722069c0d3280509a636e8267862e030212fc2f109ba17aa122d38b1c11081e10e8ce0840b087466e41d78c6a2cfa0dbc5e3044e097c83c4015a1de06dc00a80070876116410d85e9006e16840f1866f07e60ccc62941b7802a06dc0e7821b000e116421d80370b4219bc0f18ea507e639642178c8a839f1fa400341b7802a001c22c821b2382001c21d8459043617a401b85a102da19bc0f18c31185a0fcc215416d887a4d320b2c49b105d040e21e84590b26040a00ad0ef0029038620484bf05c502ce36b8637052a3a3c30040478ca2168420481bf231203d41e486b305e606da01cc3392049007e210841b08a239e440f8f7506de47dc2dd855128fa18b200ac039003e00546478047016631e40b681ad0b0e00c462d845907ee038464e90bd1026207c93f84b523ea521c63540e196422c7407040b3835a161c13f80b2808f00e400f8015191e011c63c816502db439461a4165802a00e4650804718f2007c64781ad18b610f40b28c9d10ba32941fb8665217a051440d807f0fa607f410f81d682cb06b421e8c79006211645908b1d0b26040c63580a71fb207f410f8dee820701a48cb85f10745011e01c801f002a323c02380b3a31a30d2023c16d0359005600a901b002a00e400f918d063631c200ac039003e05940e78207002a314c638863b008e322c8208b2b1035011e5888b1301c100560b28039048a081c08181cf087a01940b28039040a2cf463a83f7008e42f4001881b0dae18dc2b580b30c0217842fb80150296317a103c1650072007c1038aa518e1081e1038165007209165528c4e840f040c0e781650072081459e843d18ee31d425085a111220fdc1644205839e05940818039167a164c21e845903ca2c2c1fb83d91036204c2b5881f0a8a16ec0bb8f6b23823f6400585b30c6a087c2fd94130bc21b5457141cf82ca00e400f8c2d167a30a20b2c1030072007c0b2816d887a51d20b2c65508b230b461281651866161c0b68c3100ee121421083f3217a204c0c3881f040905b696083f328d64cfa0b2d4711862178c16a40e18b1611040bb80e1060a0b3a081c039003e03a46a5826681d71c5432984630c5e121c60083b9020500e601b800f007226fc00f831b29d100e601b8038819f18dc2f18f7510be17e2047c06902da0c1201cc00f003e00e404780cf02ca04d4a7490bd1036)))) (q (q (ReplayFast.packedGroup 6 0x1164a388069006a04347e3835d092105ae1ce80d882c7086c87940b98f56001a032c06500ce015204ac0a501720164280814b00a202542954153a616098c08880ff014e128471082d7018503d601b800881cb089c53840df8436467a02ac0e502a603d402a816301be00dc0738aa91825058ea51805482b3168411140e581ca054c38880f482a7054c073840500aa11540ac8163282a03920b1c0cb00a905660a980e7204a206c3e98a5901bd054e01b805482a3019c1c2406da14e01b209ecaa70f39000600084b0826f000457b413580022d7a099c00116c104be0008c48824f00046b141258002355208cc0011a7d044e0008d3a8223000461e410d80022d3a084c0011a45041e0008d20820b000468f40ff8002345207ec0011a4903ee0008c3a81f3000408240f5800232ba079c0011a3103c60008c4081df00046a840eb80023112074c0011605039e0008c2281cb000465540e1800234c2052c0010149037e0008cb681bb00046a940db800234f2048c0010121034e0008c46819300046b340c7800235a2061c0011a6d03060008d56816f000461c40a1800235aa04cc0011895021e000808680eb0004580407180022d6a030c00116b1016e000807480ab0004038404d8002016a00dc00100a90066000804c801f006c004c009001d00560008817010e1b7413380c100c20412004c00100120054003805a802b000402a80150142000404380510636016403880a506420fcc0c9401580020052004c0010012016c0008099002b303c00c4009800200540528659001102660008015014a021c05b805b0132000400a80a5016e016c050c0a100330c6c03840158b4600040d88019010e04441e5936b1fde072c028818502de056c0388105002a50a200cc59d003100261e580bb016e167430786f100a21dbc0048772816f0004903807129b600040c28087016e02440458199020902de000808702aa13f4295857300aa536c29b818501ce022c028815f020900960008007035a01d404680b7004a044c0619041103620647558eb10002128403a827101e2034ca228051012b15bc04a40c3894206b40e281551c35009600380b7000206b403a808d04a2009496f827100a209a407840b98002128405240b588b610f424140b18f960f72055c59905a247bc93184e50cb502a612181dc81471b5436e8773078230aa04cc05900a102560a580a702ea0efc0e381cb030a03f40fc408382ba47fc2164063858a10ec2d092bd07ee31c2023c1470936473a020c155029e041a014c22d018d008e36b8246803f178c8d040158f3a1e547558e75042d004e31b8f750dae0492000c0130002038400f40018002004c00a801f26e210242d081e3153e008c0208047010600a40318189029e383420287de80c736ec20280628107020c20485a103c62a7c0108e511bbe49d43d2888d0489011e000938f0045010620485a1153e078c08a815b0082490494f849b16dd008e0418015003e004c20485a103c600849b880010046011c6508c9d18d6132433f4047802a0004009801f00464dc420485a1153e020c01080950992011c82f879d1d56026463480a301a602f2051c4090b422a7c0f1937102e208342d982768133008c9b884090b422a7c0418021012a011c82f82b30f2902569b88047047e0f7c63383af0411011e63b8c5f236a31d2011c083081216840f18a9f004206fc22f83eb26e204540ad93570046026407a8ca1193a31e416c90e10f363ac4020812d07a632943288f71008e1acc38940418b4204549ab845f0812056c04c83eb01ea2a7c0df937100820ef415e80df041a483c189402388be10242d0815b0132008c04a4099850a082c9e140238b4204549ab815b081203d401181f0812b168408a935702b6102454f81e501ea4cec011c49b01be13e415e929c803f000474a8007002600040358015003e003c120401f94620942009c0130436000400a80830046025432a8651006e008400f8099047e417c3ce856b1f9a087401890a31921025601180010026086c0c0831b0186003c10e80e880c72d9c6354023a31a0002009c02300c6004c00384590002168475281e307e643f48778c7080f3001c21d85e904f608ec306827d2841008e011801280c7004c01b8006804717a4003845907ee0cca009c0630002005404a801300f2007c87281da804316842568021087240ac011846e80f353ec2d080790132060c7e6863b043a07c436a80310936149c36e8af302e231f204cd38f18e101e622c92c107e63e9a009c001002a10446a5801302c62d9c0d640138132278c009937f00f202a45ff8fcd029e03ba00fc01f191e2d9c6fd40138c6e004a04cc0e9043a030a04ac06300f700dc007406380c6000203cc11502e6211c2cb84ad1812339c7fb84f901ca1d3477f4063863626fc1f9935f29d100c62028c8a803f101464740018002007c07080150002168401b930b08b200c42f4821b1d4a078c1f980ab014500c60008037002a4c2c01880630caa01e2031c031000200dc00a930b00c601e612d820d015616cc531807b0581018e01880150002007c01085a1006e4c2c22c8077090a108c1f9807900c60aec1ec881b1026061c2b5881f056a33f467d8ce90dae18dc121860080c730d404c8c3100c630da018c015022a00042d0936b02e2007c01080372616) (q (ReplayFast.packedGroup 6 0x4c2c22d8e69013609740d980b5240618d41f9902704950026004805a801f035c03880b900aa008c007858f2202078a011c0d700e202e402a800f004600b401b8111080a01b472c80fe80db035c0118071001e00dc08880b900aa00b49bf80fd029e02e4036805480e301c406b8023001e00dc088807701860b5c02a8405010501de038802301ae003c01b811100ee03f401683f9012a01549858153097603fa04ac0710046035c007803702220fe4041c0710046035c08c802d00ee03f4119814f222d01de016802301ae01c408c800f26fe01dc07f80550942020c82d87991da600dc50281110622030a041c0d700ee0582038c0d700e201dc02a937f001e00b401b8a05012a020c0834095812a438c40e4095a04a410405b4083831605bc0924077801e10f40414071801e035c03880e1228e00dc07d4071812a035c0078071261601549c98076812b035c00780712616015403b823f005a053c03987991da6045488b8bc5239a0fcc0b2817280ef035c0078077080a062a03bc0d7005a003c038930b00aa053c03b849b0316045486294b5024901de9858f4d00a901c6007858f005a035c03881070942052c053807700aa4c041f990bd1cee4f5c40c812d030a1ec40ba8edd019901de00780d700e200b408392f9031501c68a3800f01ae01c401b80b680e309340164023801e01dc011800f2732035c21e8055006e019618d812e8047003c2c780d71d2a09fc02a400f81ae003c00ac06500a9003e06b800f00b600b405c804d00e2005404a80f9208a008a00ac0b9009a27e400a8050812b00b406b80b9012a0132011c023003501c606b80190172018675e804c805b035c016807100aa0184058407180c2047a032c00f1d2a016a030c02d08722174032402d80ca00b42c88222805b066406b8065010e115c0c980550b22049c0d08113047e01845ea802c80c3019406b8715010e115c0cc807100c2164420f842110fe1c644228487033a07bc9d441a181ae0194043845703260c6c02a419981ae019432880868327021c0c4c6511fe5019606b8065010e163c111818901ae019404381270636044c8a3803701d5062606b8065010e015405c843d2602049c1f985e300ee044c0c1c22722a9019606b85090b0a060c03280550172470c22081770a823f64058930103da0d9c5d740b181ae14242c291c309363f6410f844102ee150436a80b9009a178c0584183823e060c21c80768307060c1198193031201ac12a88988327047c21c92850332047c22b84390a120cec2c285e1030606240c981ed028a470431a84cb0a761b549024199823e115c21c85090b0a158c19f85d6832710e426581bc8307035c0c48183023d062e01b812e83131614111411f81ae001c02682330bc6035c007805b0636450c00c4117a3123d8a06bc0d7000e062a06bc0d70a2a107c08b917b000a00448ac81a10b1e548c90193ab0446515c1428a5709b2132c6a481c903320ef482c40d7822e45ec002801103422f640c481930b1e220405a80d700ea352408f819983860724a2583bd1fc106262c581a108ca15942658189032708d40c5d159011906260d0888128cd045e8ac8067069a40b4046404183ce051c02081168237062c687811b018e066400181931946116c06581888317046c06381990006064c6518201031636b422d826304e202146f2822902920ae418b81d30f9a3aeca639178833306646878193194602e48a38e56834700ac6f741998326328c11b90ab031636b4063811b02aa051c3848e528327046c20781930442395a0c9c11b0332031a0c5c0c70236062c72b81931946066687f92e9280a000a0c9c1931a1e062c0c4ce5703123eb47204193a616046a0c5c11b183630740639261194606240c58003228a39020c5c23d018d062608d80c7237e16844e5861f263d061e05c812e80bf017c9ee8c2a82fb116c9a6417b877a51ea04ec45b00ce10e415685810a12027456f85ef0c32158c30d8ecd09960044a7e40e78172039a03ac28502fa115c2c3848305c210ec21e87ad02f601d402a417b85be0b4c3d68275042219ac21d867902fa16bc20f870f0b8a0a1414181e909ae05ea03ac075272604d20bec03702fa0b8413a8459050a19e416f818700ea10147e681350bd207dc9bb835e830f0b7c16982e104ea00dc10885a102fa116414286790cea19ac16e9523084207dc242931f0b5e17141fe871f07e601ac142828309de1d5c0e58145030e2fbca8e90c11639061e11f911682fb0b8422c828502fa168401b952302da2bf40fb9147168505f622c828502da01520b9c03701e105be1fc8e5882c308cc02a409181222adc0be4101846208bc08c80b900a902ae32a82a6804302ac21c902d0e1243cc22d806705c20ca431291c9004205849858f991f86001400585b3030a066c734861f0c3616b419d84fb0a16012c9ef8b8717622e945dc8b6b089e0402025c1790b360224374804b0395008638482e11fb20082055c21f1fb2210a010c0ab08b2266402a8119046600820b0c2e102c205cca388035043e02ae0bc859b0872480c1f9845b01562ef431291c916ee2cc40b78b6a809705e42cd94790096228a0b9c05502e60c6c0c1d18d1d2a0494966812e82e701540b0821f08b22664010c3f3004203fc0b7c147222d05862cd84392702466434981610e12) (ReplayFast.packedGroup 6 0x3e1c0f984c88053009431d8c4e804f018c879863519e60fcc013801f00ba32a2013c02d0052316c0318167005a018c21c801f00ba116c0338025000231ac0138257055e3d940964027804e018c016802918b601a40128bbc8053018c01e859300ea007c21c805d08b6019c0078025005a0004879885d23921f5c31280d9005201648328d49031a061416c825710de537452a403d801e00940168ca11d7a31da014c06321e618d42cd87090872007c02e8027005a318c6358c6d089e178c17291a302f2318200fc001007a30dc013801f0052498c6184029801e000461984fd005a30d401e8c37003e00a461285e3004a30a4113806308b616941e1805b184e017c8568185013e400c12e8c2d089e41e202fc001005a30d40128c2927f21f1202dc195032d00f60008029184a00b461a85e3004a30a4113800f1866018c01e8c310dae426c42f8865270e3ac46168fe5007e052c0f98c26807b018c67983f3000200b461a85e3004a060c614401f800200a46128063007a30dc00f8709000230ac61280251852003c619802d186a309c02f8503014e0c5c09887fd03a1007e0008c2b005a30d461b86d9004a30a431f8227001e30cc61884fd02ae15cc7c9801e807b0004012802d04ae30d46148227001e30cc57e8aff00c6116c02d8c2700da1b340ca85a503e6027c01e92b114aa00ec86384db012501b6000805b184e018c0ca81f30022050c20f885c80b700046158025005a095c0148c25186a30a4113806308b6048418b81490ca2038c2e94029800200b461a85e3004a30a4113800f186600a4618805b007e30b49c3907a805300040318167184e10e40168c350bc60094614800f1866446442f86fb0051016e000802d186a018c2f180251852003c619911910be4e1c616827900da016c000802d186a00946148227186e1b5c31d851d15fa2bfc031859f1ff501b6031840905d501a62cc817e80531f5c61640278936009c03180290ca2017499b92a880c70094016808d001100a6013849b004a00b422c8075005204bc0748111013208fc03180eb087212b425584a5016e3f1c03481472399018e016812f004a044411f800f01a62044834884c80bb00940168233098100a603a8027093600948e485a10c4a01946a49189005206540e481c3077a051402e91cc8053009c032849b004a00a421c806300ba07348e64065a7be0162031c02d004e116431285a1239201d424d802500022ddc0a288432399016e30f91be8053009c22c802d0c4a16848e480750936009400087d727760f5c40e89ef00b2352402d806302f6210c0144063804a01740e68f4480b7126c01284ad031a01740144059804a00b45908b13167a2c2a014cf4501aa05149ee8b0516ed009e000802d186a0094614849b035d0096016802500b200b4012812f035a116c03385470caa09b47a78a4f013e323c013844f07ee00a441083e50b763eec315842110ba02fa014c02d004a04bc7a78d4d191d009602d8f4f00c600040128c3129f6322a012c02900e2016c031802508b606a432a826d274a087c036402980e2019427e805b00c6009422d81a900022bfc57e8c2d089e195413693a5043e0b0c61b91930156083c18785a5014600a2038c31b00b6018c0128a4f000a004422d826d013e06a432a93a500022bf457f802d032a3d6c12c8c27078a052c0558c2523fa0a8a036c06500c600947d394fb07e60b0c32e8c9080cb003c0008c3329f63232031c0650caa018a032c001038a00b40ff4063805a000412890f300b7000402a8065005b001c22c805b019600b202dc2750a9e039c10d843b005a4ddc8b380f08093019c22d833a805b01240168111015e116c0f28b0b02be06540f9803d007602240e081c709d60882024c05b18ea00b408880af08b610ec0008c29006a017402481a718ee2e8c7598002809301240d28395013d00b60168c7500b702bc0b18110805b018c0008c2909923a12011c073101a1e743ca825d1d5639d4163809e8003008c000805b005a02e463c405b8002001c0d64059801e3282016c02d08b610f432a934c800300b40118001004a06440574001805a119c01180590002293c766809b04ba016c9858c4e80b7008c2f1802d00b608c40c285f301762fa4040812b04e2317a000c023005a016402d843d08ce001401f807d043e178c0008c7107ee216c76b86dd0c6a470463a405b853200d202cc43d005a119c29780051d9a097410c8ffd1d760fcc42f81d71cfd00b601180b9025e00240888001887a19549c483f3045a27dc7fe913f000209741454023805a061c05c81ad08b62c8458e802304ea3f647e1859b02ee067c31283b2805b008c220802d00b245cc0044059805a008c05c827519e60232016c3f3282d008e01280b92616008c0168059025e093405b4059a61610f405c845b04e2016462d8c6b025a05d4841818527ae54d43e34059801e09c422d930b047201646288c61017a052c0c480850c7e2b2202cc27108b64c2c2978175000a420c766818504ba016402d91a51fe5016e636808b18b9016631f9026805b008c012843d017232740758c8108b621742978c9f000a18fca084023804a4c2c21e80b9004632740758c5704e221746338c9f062e05242f185fc80474c2c05c8023025e016405b4023887a09d419480b904a601fc0ae8e6f000a))) (q (ReplayFast.packedGroup 6 0xa60028d7c804f00145d24021832a002200fc00519c500760028cbc8037001466e401588b60022008c0050041003600d8009017e05ac04f4005801a08ac006831b0012003487f800121560024002845b03521684065801d04ea0b84006801f028a051c008812d029a2e546bb91ed17c10046004800d003e051c0a2800508b606a42d080cb003a09d417094b316fe2dda002c009047a0034002831b03b100160048a4f000a00448e4827505c21894233800d00d6007c6a49189002a087c014818d0546010401380728053002400a823d001a01ac12c4015801209d41708d4904da0f1415081f5002a00247a7823d001a43fc000818107fe0d1200ac0090c4a43fc13693a50c6a005400040278f3a1f4c00490ff1d5e0002006c009004e08f4006401d8012116c056400d801209d4170865504da0a6c5278d49002200141e2801d061a51d421e800d0546138a006c009149e00ec13a82e104da195414d8d4923923d3ca38800f08b606a40be8421001a00a42e286770ce24a8c263871f0b4a045a014c00904da18ba013c02700524b7c028800921fe03b400040299bfa0022013c009003e06ec013800f023a00a408780a721fe0004068844f0a0600ac003909303a900a6068800703aa178c676828d0012001c0ea90ff00021f3452c40279e9e0022012c2710011007e2d88008803b002413680aa801b002413686550c59002e00e800f0016003400f4023801208bc011400d801210e423394710b36470442e82230c6a046c0068e6904ba009492080bd206620346dc40258012119c4cc83f30b36088ca38941500430084004400d8012119c4cc83f323820a142cd82230c4a10e442e91c928e200cc000800d012e009c92094df0611003600d8009006600042338999007600fc21c885d239203641f991c1050a166c31294710cda009400d800908ce472406c86250cda088c3198431001a009e0c68c19228e2ec2006c01b248240dc380800d1782198c34484c701ed0096004801b08ce00fc21c885d0236472406c91c1050a166c111862528e201ac35485c5031a199c9208257017a0abc380810b0271007e0038090801700240e7800b011a064408e400b8012119c9958009039e002c6868ce30bc6089c8a1912d276e0002005c009001600845f4400b8012119c3128439238226648448f6b23922fa42d9828507e6066c002800b1cd2187c30d85ad0092142c025941718310076007801d1a0e02e4091843d10ba394c728801f0032000200fc00921fe26d200ec123003a381c00f80291ca1007e004854f02450076004831b047a394200dc0670011005e03c818e80130024013801b00124c2c00b401b801e00240138017003a006c00f810501ba0fdc85e881b0ad602e40648009087a217405980c6803f13f400f80f3089e02e40838009087a217408486d70172033c083401f801210f405c84a1003e049401283f3217a2064758885d10220302012c0b9024a1284004843d190a457c06180e50181007e0048037089e1284000831110260004004843d017211642d0885d02da195400f80a10ae608342d98a830406046200fc4fd1ee9007600e800908120b5c2d0803700aa078c000801b25f203fc9c98106803b5314004401b8012007400d843b003d006e00e801b024e009402a831b0012044c014c23f0051009616b8008803b006c004845901de03d4000801d155e049a00ec0090172015406591670225006e00d94710011006e00d801d004a015460790cf0001009600d8025003a00b40358405026d00b60138008804b006c012801d001200a69c68027806e0002012c01b003a01540128107181e00040fd8009181e0004099813502060b5c0708125014e068a012c01b003a002421c859b08b2470423f863507e632a200ec21f003a3f6402a401d844a087c08c8fd902c1006e00780090172015401280f50002009c06d801d0052006a00ec10d0012166c05c8055087200b40618455080a4ddc094801d093603f4a84813f006900b61fc802b217e04a406291168053166ca8493b5008d009e05c8055044a03d400080b9271a0152012c0ff01720154004843922ce03cc00fc21b26ed006e0808034803318dc00ac04314b1002600a80090036021c003804d003e48048a38018803f001c02680090402006c043844100a2007c3e980a91db2029200fd10f0011006e003804d00360154119806f000e013409e80088037009400f801b000e01341e180270ca6092415282a904ba539a013c00700c20062012c051000e01341658008803f001c02686d7048e002200bce9500a900060168001025e009475e81108003018c014800100ca116c09d819502b6005c6a44001803e009c264805d00c6116c0078025005a00040178257006231e46508c6b025a0c5c1a88ca50ca2038c4d74031805e007c01384c90bc60174039879d0ad60a240129119006900be013801f099200a40b8801f00ba0004012802d04aa2632013c027004a00b463a8c9d1f7e007c02e806e8053009c00f805d00c6003c01680291942327462d84fd005e48541f9856f0ae612143288ca4805300a400f802700ba009401880730f3a15ac88c943518e900c62f18029003e009c02e8025000205540a38b9f032a455459e9003006100a600f802700ba018c0128c57189e178c0148b3d0bf6314c434803f13de) (q (ReplayFast.packedGroup 5 0x2421d821b0bd20884111885d001a0a1c26e84eb07fa005c06f40098012001401f801b001e007c27e844f0072017a002c0090006001c40b8049003600548e08635039e017c812881302ce00c4002805b003d0016003843905c201f404285e100ae40ea001c00b00060014008801900b90046002800901720072005c007000a002400e843d10b900260028007001200a4007803b089e002c01e84fd0022000c039803900b900460048005001e00ec014800b007a13f422780070b42088c009805c8017073c002800900ba001c21c8005001200a41fc80150b26120c31a930e8013003c6768009005a0fe4005800f00a2010c026800705c201fc03b400b82b2001a004c00702b233b400385a1022a002c0048061223e00ba004c0070b42045400582e1089e002402080330a0600440a6807f0069004602980588017008468e4009800e005400580370012011c00382e100fd002e003806b05c2002c038814f009601fa005cecb1789002601a814d0045001601580050012003c0264009800a00ac004812100150026007800700de018a002c005005600bc00385930056001401780090036088c02240098446001c0158005005e10e400a802705c20154812881d13de06ac01a808f00210016012802b000e0b842d080650446001401f804100b201b45e282d9103a27bc0d5803501120024008c23301a9001601280070b42088c1fc8015238201bc31a8011009e0014788805e8023001c2d082230021013e0a38005222d0096227802b000e0564012804500b200cc5b99024808b001c008807a80571284022800f00d200b41fc802b062220743c98087009d01a60038075087a009403480610102052c73b8d870cca00d41e1800280d301d40128007087a003c25083f90622204c034866510ba000a03ac4fd000e128403a844f02de0c4440985a104463dd402f4075a5f2006a034c0bb00ea052c03080630172113c27e8f75006d016e2279408800f001c0344005800a48fa004c05b0011021e0028140810b0274004408393960022040d3bb001101fe2cf800880fb0544004407b800a2fa203cc00500f501de002829680af001402b4075800a05a2039cba3001101c600288a6806b001401a4003800a000a037c709001101b66a4800880d30024002808c80cf46fc00440658c4a0022031c0051b7101860028db280bf0014672405d800a361202cc0051c1101560028dfa80a30014706404d800a381a025c005170d01260028b30808f00145dc4043800a2ec2020c005175900fe0028ce0807b00146c0403b800a360a01bc0051b7500ce0028db680630014666402f800a37da016c0051bf1) (ReplayFast.packedGroup 1 0x1080a5054001400180f20002001c003000e019c04184090c3e4d7a001c007000a4c2c0014005800a000c0038015001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38381 : (runProg 6 (evenMask 217) (s38381,get4 s38381 0) p38381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h72 h80 h82 h85 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u98 := (R u34 Z1712 34)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u52 (R u34 (R u18 Z2557 18) 34) 52)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38381 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3601,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R (R Z4900 u8 8) u72 72),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u52 (R u34 Z1830 34) 52),Z6609,(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨(R (R Z2779 u38 38) u50 50),Z7662,(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨Z1216,Z5388,Z1216,Z1216⟩,⟨(R Z2060 u72 72),Z6833,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4324,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z5958,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),Z7011,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3206⟩,⟨⟨Z717,Z4728,Z717,Z717⟩,⟨(R u27 Z1560 27),Z6230,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2463,Z7232,Z2463,Z2463⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R Z5082 u50 50),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1892 101),Z6708,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u119 Z2840 119),Z7709,(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z352,(R (R Z4000 u8 8) u72 72),Z352,Z352⟩,⟨(R Z1248 u72 72),Z5462,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u34 Z2135 34),Z6875,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨(R Z1495 u85 85),Z6020,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2341,Z7050,Z2341,Z2341⟩,Z3264⟩,⟨⟨(R u80 Z759 80),(R (R Z4789 u8 8) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,Z6452,Z1606,Z1606⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7267,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1112 18),Z5136,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1940 101),Z6739,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2875,Z7790,Z2875,Z2875⟩⟩,⟨⟨Z469,(R (R Z4040 u8 8) u72 72),Z469,Z469⟩,⟨(R Z1354 u82 82),(R Z5619 u50 50),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2203 108),Z6908,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z669,Z4576,Z669,Z669⟩,⟨Z1512,Z6089,Z1512,Z1512⟩,⟨Z2379,Z7117,Z2379,Z2379⟩,Z3280⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z4824 u8 8) u72 72),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1647,Z6492,Z1647,Z1647⟩,⟨(R u119 Z2633 119),Z7345,(R u119 Z2633 119),(R u119 Z2633 119)⟩,Z3445⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3811,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1154,Z5317,Z1154,Z1154⟩,⟨(R u101 Z1997 101),Z6768,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z509,Z4144,Z509,Z509⟩,⟨(R u91 Z1385 91),(R Z5755 u50 50),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2262 108),Z6976,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3187⟩,⟨⟨(R u80 Z701 80),Z4660,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1537,Z6160,Z1537,Z1537⟩,⟨Z2427,Z7158,Z2427,Z2427⟩,Z3303⟩,⟨⟨(R u27 Z941 27),(R (R (R Z4862 u8 8) u50 50) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,Z6532,Z1773,Z1773⟩,⟨Z2700,Z7387,Z2700,Z2700⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u82 82),Z4919,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u108 Z1849 108),Z6618,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2794,Z7675,Z2794,Z2794⟩⟩,⟨⟨Z319,(R (R Z3974 u8 8) u72 72),Z319,Z319⟩,⟨(R Z1226 u8 8),(R Z5403 u50 50),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u57 Z2067 57),Z6848,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u80 Z592 80),Z4368,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1426 91),Z5982,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2304 101),Z7024,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3210⟩,⟨⟨Z738,(R (R Z4747 u8 8) u72 72),Z738,Z738⟩,⟨(R u27 Z1571 27),Z6258,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2467 108),Z7239,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z5089,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1896 101),Z6719,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u119 Z2853 119),Z7722,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4008 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1253 u72 72),Z5487,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2150,Z6885,Z2150,Z2150⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z634,Z4504,Z634,Z634⟩,⟨Z1500,Z6034,Z1500,Z1500⟩,⟨(R Z2350 u38 38),Z7059,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3268⟩,⟨⟨Z768,(R (R Z4795 u8 8) u72 72),Z768,Z768⟩,⟨(R Z1627 u16 16),Z6464,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u121 Z2529 121),Z7282,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3390⟩⟩,⟨⟨⟨Z161,Z3746,Z161,Z161⟩,⟨Z1135,Z5163,Z1135,Z1135⟩,⟨(R u37 Z1959 37),Z6745,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2879,Z7807,Z2879,Z2879⟩⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,⟨(R Z1358 u82 82),Z5691,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2250 108),Z6914,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z677,Z4596,Z677,Z677⟩,⟨Z1517,Z6098,Z1517,Z1517⟩,⟨Z2388,Z7123,Z2388,Z2388⟩,Z3284⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4829 u8 8) u72 72),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1651 80),Z6504,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u52 Z2653 52),Z7352,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3463⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3817,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1182,(R Z5346 u50 50),Z1182,Z1182⟩,⟨Z2011,Z6774,Z2011,Z2011⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z522 27),Z4174,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1390 91),Z5847,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2266 108),Z6983,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3194⟩,⟨⟨Z705,(R Z4676 u50 50),Z705,Z705⟩,⟨Z1544,Z6186,Z1544,Z1544⟩,⟨Z2432,Z7166,Z2432,Z2432⟩,Z3310⟩,⟨⟨(R u91 Z970 91),(R (R Z4874 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1801,Z6580,Z1801,Z1801⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7634,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u116 116),(R Z5036 u50 50),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1867 u98 98) u116 116),Z6626,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨Z2802,Z7686,Z2802,Z2802⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3982 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1231,Z5431,Z1231,Z1231⟩,⟨(R u121 Z2100 121),Z6855,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u80 Z602 80),Z4412,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1430 91),Z5994,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),Z7035,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z749 u16 16),(R (R Z4756 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1585 91),Z6270,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u80 Z2471 80),Z7245,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1104 21),(R Z5096 u50 50),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),Z6725,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u119 Z2857 119),Z7770,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4020 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5495 u50 50),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2162,Z6893,Z2162,Z2162⟩,(R u108 Z3090 108)⟩,⟨⟨(R Z643 u5 5),Z4536,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,Z6056,Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z7065,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3272⟩,⟨⟨(R u80 Z806 80),(R (R Z4803 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1631 u16 16),Z6476,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2589 u82 82) u116 116),Z7332,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3417⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3752,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5188,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),Z6753,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u119 Z2893 119),Z7834,(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨(R Z485 u2 2),Z4088,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u27 Z1377 27),Z5734,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2254 108),Z6923,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z681,Z4616,Z681,Z681⟩,⟨Z1524,Z6126,Z1524,Z1524⟩,⟨Z2395,Z7139,Z2395,Z2395⟩,Z3293⟩,⟨⟨(R u18 Z894 18),(R (R Z4838 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6514,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2657 52),Z7367,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3491⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3854,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u119 Z1194 119),(R Z5367 u50 50),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2032 u38 38),Z6820,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z548 91),(R Z4232 u50 50),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1397 27),(R Z5853 u50 50),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2271 108),Z6989,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3198⟩,⟨⟨(R u80 Z709 80),(R Z4692 u50 50),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1548,Z6202,Z1548,Z1548⟩,⟨Z2437,Z7179,Z2437,Z2437⟩,Z3315⟩,⟨⟨(R u91 Z980 91),(R (R (R Z4889 u8 8) u50 50) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1817,Z6591,Z1817,Z1817⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7640,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5076,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6680,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u119 Z2834 119),Z7702,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3990 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1238,Z5441,Z1238,Z1238⟩,⟨Z2112,Z6862,Z2112,Z2112⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z606 108),Z4444,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1470,Z6010,Z1470,Z1470⟩,⟨(R u101 Z2322 101),Z7044,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3247⟩,⟨⟨(R u80 Z754 80),(R (R Z4766 u8 8) u72 72),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1592 91),Z6292,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2475,Z7260,Z2475,Z2475⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3694,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u18 Z1108 18),Z5116,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1933 101),Z6731,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u52 Z2871 52),Z7782,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z455,(R (R (R Z4028 u8 8) u50 50) u72 72),Z455,Z455⟩,⟨(R u18 Z1324 18),Z5507,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R Z2194 u44 44),Z6900,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z660,Z4556,Z660,Z660⟩,⟨Z1508,Z6070,Z1508,Z1508⟩,⟨Z2375,Z7110,Z2375,Z2375⟩,Z3276⟩,⟨⟨(R u80 Z815 80),(R (R Z4810 u8 8) u72 72),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1641,Z6484,Z1641,Z1641⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z7338,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3437⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3763,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5221,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6759,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,Z2900⟩,⟨⟨Z504,Z4116,Z504,Z504⟩,⟨(R u91 Z1381 91),Z5747,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),Z6929,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3173⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨Z1528,Z6146,Z1528,Z1528⟩,⟨Z2406,Z7146,Z2406,Z2406⟩,Z3298⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R Z4845 u8 8) u72 72),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),Z6524,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨(R u52 Z2667 52),Z7374,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3519⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3863,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1206,Z5380,Z1206,Z1206⟩,⟨(R (R Z2037 u8 8) u38 38),Z6826,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z557 91),(R Z4292 u50 50),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1401 27),(R Z5860 u50 50),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2275 108),Z7004,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3202⟩,⟨⟨(R u80 Z713 80),Z4712,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1552,Z6211,Z1552,Z1552⟩,⟨(R (R Z2457 u16 16) u44 44),Z7187,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3321⟩,⟨⟨Z995,(R (R Z4894 u8 8) u72 72),Z995,Z995⟩,⟨(R u34 Z1822 34),Z6605,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2774 u38 38) u50 50),Z7655,(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3602,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u52 Z1008 52),Z4906,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u34 Z1831 34),Z6610,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2781,Z7664,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1223,(R Z5397 u50 50),Z1223,Z1223⟩,⟨(R Z2061 u72 72),Z6834,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z589 u44 44),(R Z4348 u50 50),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1423 91),Z5960,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),Z7013,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3207⟩,⟨⟨Z722,Z4732,Z722,Z722⟩,⟨(R u27 Z1565 27),Z6232,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2464,Z7233,Z2464,Z2464⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1097 21),Z5085,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1893 101),Z6713,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u119 Z2841 119),Z7711,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z406,(R (R Z4002 u8 8) u72 72),Z406,Z406⟩,⟨(R Z1250 u72 72),Z5463,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2140 u44 44),Z6877,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z619,Z4468,Z619,Z619⟩,⟨Z1496,Z6026,Z1496,Z1496⟩,⟨Z2342,Z7052,Z2342,Z2342⟩,Z3265⟩,⟨⟨(R u80 Z760 80),(R (R Z4790 u8 8) u72 72),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1608,Z6458,Z1608,Z1608⟩,⟨(R u108 (R u80 Z2480 80) 108),Z7269,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u18 Z1113 18),Z5144,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1941 101),Z6740,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u52 Z2876 52),Z7795,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z471,(R (R Z4044 u8 8) u72 72),Z471,Z471⟩,⟨(R Z1355 u82 82),(R Z5639 u50 50),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2205 108),Z6909,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z670,Z4580,Z670,Z670⟩,⟨Z1513,Z6090,Z1513,Z1513⟩,⟨Z2380,Z7119,Z2380,Z2380⟩,Z3281⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R (R Z4826 u8 8) u72 72),(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u80 Z1648 80),Z6498,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u119 Z2639 119),Z7347,(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3446⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3813,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1160 21),(R Z5321 u50 50),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6770,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u121 Z2930 121)⟩,⟨⟨Z510,Z4156,Z510,Z510⟩,⟨(R u91 Z1387 91),(R Z5774 u50 50),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2263 108),Z6977,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3188⟩,⟨⟨Z702,Z4664,Z702,Z702⟩,⟨Z1539,Z6166,Z1539,Z1539⟩,⟨Z2429,Z7160,Z2429,Z2429⟩,Z3304⟩,⟨⟨(R u27 Z954 27),(R (R Z4864 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1787 u33 33),Z6570,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7389,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1037 u82 82) u116 116),Z4962,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1851,Z6619,Z1851,Z1851⟩,⟨Z2797,Z7677,Z2797,Z2797⟩⟩,⟨⟨Z320,(R (R Z3976 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1227 u8 8),(R Z5404 u50 50),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u57 Z2080 57),Z6850,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z2974 121)⟩,⟨⟨Z593,Z4380,Z593,Z593⟩,⟨(R u91 Z1427 91),Z5984,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2307 101),Z7026,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3211⟩,⟨⟨Z739,(R (R Z4752 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1572 27),Z6260,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7240,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z5090,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1897 101),Z6720,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u119 Z2854 119),Z7724,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4012 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5490,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2155 108),Z6889,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z639 u5 5),Z4512,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,Z6038,Z1501,Z1501⟩,⟨(R Z2351 u38 38),Z7060,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3269⟩,⟨⟨Z770,(R (R Z4797 u8 8) u72 72),Z770,Z770⟩,⟨Z1628,Z6470,Z1628,Z1628⟩,⟨(R u121 Z2532 121),Z7284,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3403⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3747,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨Z1136,Z5168,Z1136,Z1136⟩,⟨(R u37 Z1960 37),Z6747,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2887 119),Z7809,(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R Z480 u2 2),Z4072,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u27 Z1363 27),(R Z5694 u50 50),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2251 108),Z6916,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z678,(R Z4600 u50 50),Z678,Z678⟩,⟨Z1518,Z6102,Z1518,Z1518⟩,⟨Z2389,Z7125,Z2389,Z2389⟩,Z3286⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R (R Z4832 u8 8) u50 50) u72 72),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u80 Z1652 80),Z6510,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u52 Z2654 52),Z7362,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3467⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u119 Z1183 119),Z5353,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z2016,Z6776,Z2016,Z2016⟩,(R u121 Z2934 121)⟩,⟨⟨(R u27 Z524 27),Z4188,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1391 91),Z5848,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2267 108),Z6984,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3195⟩,⟨⟨Z706,(R Z4680 u50 50),Z706,Z706⟩,⟨Z1545,Z6188,Z1545,Z1545⟩,⟨Z2433,Z7171,Z2433,Z2433⟩,Z3311⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4883 u8 8) u50 50) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1812,Z6582,Z1812,Z1812⟩,⟨(R u101 Z2732 101),Z7635,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1041 u82 82) u116 116),Z5052,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1879 37),Z6627,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2803,Z7697,Z2803,Z2803⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3984 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1232,Z5432,Z1232,Z1232⟩,⟨(R u121 Z2102 121),Z6857,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u80 Z603 80),Z4416,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1446,Z5996,Z1446,Z1446⟩,⟨(R u101 Z2316 101),Z7037,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u119 Z3239 119)⟩,⟨⟨(R u80 Z751 80),(R (R Z4758 u8 8) u72 72),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1586 91),Z6282,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2472 108),Z7247,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1105 21),Z5098,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1902 101),Z6726,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u119 Z2858 119),Z7771,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4022 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5496 u50 50),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2168 u98 98),Z6895,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z644 u5 5),Z4540,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1505,Z6058,Z1505,Z1505⟩,⟨Z2362,Z7067,Z2362,Z2362⟩,Z3273⟩,⟨⟨(R u80 Z807 80),(R (R Z4806 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1632 u16 16),Z6481,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z7334,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3432⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,⟨(R (R Z1143 u82 82) u85 85),Z5189,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1973 37),Z6755,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 Z2894 119),Z7836,(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨Z497,(R Z4100 u50 50),Z497,Z497⟩,⟨(R u91 Z1378 91),Z5735,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),Z6924,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3155⟩,⟨⟨Z688,Z4620,Z688,Z688⟩,⟨Z1525,Z6134,Z1525,Z1525⟩,⟨Z2401,Z7140,Z2401,Z2401⟩,Z3294⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R (R Z4839 u8 8) u72 72),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6515,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2664 52),Z7369,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3495⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3858,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R Z1195 u85 85),(R Z5376 u50 50),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6821,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z550 91),Z4240,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),(R Z5854 u50 50),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2272 108),Z6991,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3199⟩,⟨⟨(R u80 Z710 80),Z4696,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1549,Z6204,Z1549,Z1549⟩,⟨Z2438,Z7180,Z2438,Z2438⟩,Z3316⟩,⟨⟨Z985,(R (R (R Z4890 u8 8) u50 50) u72 72),Z985,Z985⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,⟨Z2753,Z7642,Z2753,Z2753⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5078,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1889 101),Z6686,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u119 Z2836 119),Z7704,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3992 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1240,Z5443,Z1240,Z1240⟩,⟨Z2117,Z6869,Z2117,Z2117⟩,(R u121 Z2982 121)⟩,⟨⟨(R u80 Z608 80),(R Z4448 u50 50),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1476,Z6017,Z1476,Z1476⟩,⟨Z2325,Z7045,Z2325,Z2325⟩,(R u119 Z3251 119)⟩,⟨⟨(R u80 Z755 80),(R (R Z4782 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1596 91),Z6449,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u80 Z2476 80),Z7262,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3696,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1109,Z5117,Z1109,Z1109⟩,⟨(R u101 Z1934 101),Z6732,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u52 Z2872 52),Z7784,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z459,(R (R Z4032 u8 8) u72 72),Z459,Z459⟩,⟨Z1330,Z5508,Z1330,Z1330⟩,⟨(R u108 Z2197 108),Z6901,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 Z3110 57)⟩,⟨⟨Z665,Z4560,Z665,Z665⟩,⟨Z1509,Z6072,Z1509,Z1509⟩,⟨Z2376,Z7112,Z2376,Z2376⟩,Z3277⟩,⟨⟨(R u80 Z816 80),(R (R Z4811 u8 8) u72 72),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u80 Z1642 80),Z6489,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2594,Z7340,Z2594,Z2594⟩,Z3439⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3764,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1147 u82 82),Z5314,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1988 101),Z6761,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2901⟩,⟨⟨Z506,Z4124,Z506,Z506⟩,⟨(R u91 Z1382 91),Z5748,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2259 108),Z6971,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3174⟩,⟨⟨(R u80 Z698 80),Z4644,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1530,Z6148,Z1530,Z1530⟩,⟨Z2411,Z7147,Z2411,Z2411⟩,Z3299⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R Z4847 u8 8) u72 72),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6529,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u52 (R Z2669 u50 50) 52),Z7376,(R u52 (R Z2669 u50 50) 52),(R u52 (R Z2669 u50 50) 52)⟩,Z3521⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3864,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1208,Z5381,Z1208,Z1208⟩,⟨Z2054,Z6828,Z2054,Z2054⟩,(R u121 Z2944 121)⟩,⟨⟨Z560,Z4300,Z560,Z560⟩,⟨(R u27 Z1402 27),Z5870,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,Z7006,Z2276,Z2276⟩,Z3203⟩,⟨⟨Z714,Z4716,Z714,Z714⟩,⟨(R u27 Z1554 27),Z6214,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2458 u16 16) u44 44),Z7227,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3322⟩,⟨⟨(R u18 Z1001 18),(R (R Z4895 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u52 Z1824 52),Z6606,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2776 u38 38) u50 50),Z7657,(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,Z4911,Z1021,Z1021⟩,⟨(R u52 (R u34 Z1834 34) 52),Z6611,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨Z2790,Z7666,Z2790,Z2790⟩⟩,⟨⟨Z317,Z3881,Z317,Z317⟩,⟨(R Z1224 u8 8),Z5399,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2062 u72 72),Z6836,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4352,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1424 91),Z5964,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2294 37),Z7015,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3208⟩,⟨⟨Z724,(R (R Z4733 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1566 27),Z6246,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u80 Z2465 80),Z7235,(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1098 21),Z5086,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1894 101),Z6714,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u119 Z2847 119),Z7718,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4004 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1251 u72 72),(R Z5467 u50 50),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2144 108),Z6882,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z621,Z4476,Z621,Z621⟩,⟨(R Z1498 u85 85),Z6028,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2345,Z7056,Z2345,Z2345⟩,Z3266⟩,⟨⟨Z764,(R (R Z4792 u8 8) u72 72),Z764,Z764⟩,⟨Z1617,Z6460,Z1617,Z1617⟩,⟨(R u80 Z2481 80),Z7271,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3385⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨(R u18 Z1114 18),(R Z5151 u50 50),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R Z1957 u98 98),Z6742,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u52 Z2877 52),Z7803,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z472,(R (R Z4046 u8 8) u72 72),Z472,Z472⟩,⟨Z1356,(R Z5641 u50 50),Z1356,Z1356⟩,⟨Z2207,Z6911,Z2207,Z2207⟩,(R u121 Z3137 121)⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨Z1514,Z6091,Z1514,Z1514⟩,⟨Z2381,Z7120,Z2381,Z2381⟩,Z3282⟩,⟨⟨(R u80 Z826 80),(R (R Z4827 u8 8) u72 72),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u80 Z1649 80),Z6500,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2644 u116 116),Z7348,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3814,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1180,Z5323,Z1180,Z1180⟩,⟨(R u101 Z1999 101),Z6771,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z511,Z4160,Z511,Z511⟩,⟨(R u91 Z1388 91),(R Z5775 u50 50),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2264 108),Z6979,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3192⟩,⟨⟨Z703,Z4668,Z703,Z703⟩,⟨Z1540,Z6168,Z1540,Z1540⟩,⟨Z2430,Z7162,Z2430,Z2430⟩,Z3305⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4870 u8 8) u50 50) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1788 u33 33),Z6572,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7391,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1038 u82 82) u116 116),Z4981,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u108 Z1853 108),Z6620,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2800,Z7679,Z2800,Z2800⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3978 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1228,(R Z5405 u50 50),Z1228,Z1228⟩,⟨(R u121 Z2093 121),Z6851,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u80 Z596 80),(R Z4400 u50 50),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1428 91),Z5986,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2310 101),Z7028,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3233 u55 55)⟩,⟨⟨Z742,(R (R Z4753 u8 8) u72 72),Z742,Z742⟩,⟨(R u91 Z1580 91),Z6262,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2469,Z7242,Z2469,Z2469⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z5091,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1898 101),Z6722,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u119 Z2855 119),Z7726,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z429,(R (R Z4014 u8 8) u72 72),Z429,Z429⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5492,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2156 108),Z6890,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3052⟩,⟨⟨(R Z640 u5 5),Z4516,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,Z6040,Z1502,Z1502⟩,⟨(R Z2353 u38 38),Z7062,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3270⟩,⟨⟨Z776,(R (R Z4799 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1629 u16 16),Z6472,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2537,Z7286,Z2537,Z2537⟩,Z3412⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3749,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1137,Z5174,Z1137,Z1137⟩,⟨(R u37 Z1962 37),Z6748,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 Z2888 119),Z7811,(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R Z481 u2 2),Z4080,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u27 Z1365 27),(R Z5696 u50 50),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2252 108),Z6920,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z679,Z4608,Z679,Z679⟩,⟨Z1519,Z6106,Z1519,Z1519⟩,⟨Z2391,Z7127,Z2391,Z2391⟩,Z3291⟩,⟨⟨(R u65 Z872 65),(R (R Z4834 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1654,Z6512,Z1654,Z1654⟩,⟨(R u52 Z2655 52),Z7364,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3488⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3833,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u119 Z1184 119),(R Z5357 u50 50),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2019,Z6778,Z2019,Z2019⟩,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z531 27),Z4204,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),Z5849,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2268 108),Z6986,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3196⟩,⟨⟨Z707,(R Z4684 u50 50),Z707,Z707⟩,⟨Z1546,Z6190,Z1546,Z1546⟩,⟨Z2434,Z7176,Z2434,Z2434⟩,Z3313⟩,⟨⟨(R u91 Z977 91),(R (R Z4885 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z6589,Z1813,Z1813⟩,⟨(R u101 Z2734 101),Z7637,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1057 21),Z5071,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1880 37),Z6662,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2804,Z7699,Z2804,Z2804⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3986 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1234,(R Z5437 u50 50),Z1234,Z1234⟩,⟨(R u121 Z2106 121),Z6858,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4432,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1447,Z5998,Z1447,Z1447⟩,⟨(R u101 Z2317 101),Z7041,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u119 Z3245 119)⟩,⟨⟨(R u80 Z752 80),(R (R (R Z4762 u8 8) u50 50) u72 72),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1590 91),Z6284,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z7257,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u18 Z1106 18),Z5100,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1903 101),Z6728,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2859,Z7773,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4024 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5504,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,Z6896,Z2170,Z2170⟩,(R Z3100 u116 116)⟩,⟨⟨Z647,Z4544,Z647,Z647⟩,⟨Z1506,Z6066,Z1506,Z1506⟩,⟨Z2365,Z7107,Z2365,Z2365⟩,Z3274⟩,⟨⟨(R u80 Z809 80),(R (R (R Z4807 u8 8) u50 50) u72 72),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1635 80),Z6482,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z7335,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3433⟩⟩,⟨⟨⟨Z177,Z3758,Z177,Z177⟩,⟨(R (R Z1144 u82 82) u85 85),Z5214,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1985 101),Z6756,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u119 Z2895 119),Z7841,(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨Z498,Z4108,Z498,Z498⟩,⟨(R u91 Z1379 91),Z5737,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),Z6926,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3158⟩,⟨⟨Z689,(R Z4628 u50 50),Z689,Z689⟩,⟨Z1526,Z6138,Z1526,Z1526⟩,⟨Z2403,Z7142,Z2403,Z2403⟩,Z3295⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R Z4842 u8 8) u72 72),(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),Z6516,(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u50 50)⟩,⟨(R u52 Z2665 52),Z7371,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3496⟩⟩,⟨⟨⟨Z290,Z3860,Z290,Z290⟩,⟨Z1201,Z5378,Z1201,Z1201⟩,⟨(R (R Z2034 u8 8) u38 38),Z6823,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z554 91),Z4252,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R Z5857 u50 50),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2273 108),Z7001,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3200⟩,⟨⟨(R u80 Z711 80),Z4700,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1550,Z6209,Z1550,Z1550⟩,⟨Z2443,Z7182,Z2443,Z2443⟩,Z3317⟩,⟨⟨Z989,(R (R (R Z4891 u8 8) u50 50) u72 72),Z989,Z989⟩,⟨(R u34 Z1819 34),Z6598,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2755,Z7652,Z2755,Z2755⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5079,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1890 101),Z6688,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u119 Z2837 119),Z7706,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3994 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1242,Z5452,Z1242,Z1242⟩,⟨(R u34 Z2122 34),Z6871,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4456,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1483,Z6018,Z1483,Z1483⟩,⟨Z2329,Z7047,Z2329,Z2329⟩,(R u119 Z3257 119)⟩,⟨⟨(R u80 Z757 80),(R (R Z4786 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1597 91),Z6450,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u80 Z2477 80),Z7264,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1110,Z5127,Z1110,Z1110⟩,⟨(R u101 Z1935 101),Z6736,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2873,Z7786,Z2873,Z2873⟩⟩,⟨⟨Z462,(R (R Z4034 u8 8) u72 72),Z462,Z462⟩,⟨Z1345,Z5587,Z1345,Z1345⟩,⟨(R u108 Z2198 108),Z6905,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z666,Z4564,Z666,Z666⟩,⟨Z1510,Z6078,Z1510,Z1510⟩,⟨Z2377,Z7113,Z2377,Z2377⟩,Z3278⟩,⟨⟨(R u80 Z819 80),(R (R Z4812 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1644 80),Z6490,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u52 Z2597 52),Z7342,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3441⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3799,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1148,Z5315,Z1148,Z1148⟩,⟨(R u101 Z1995 101),Z6763,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2905⟩,⟨⟨Z507,Z4132,Z507,Z507⟩,⟨(R u91 Z1383 91),Z5749,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2260 108),Z6973,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3178⟩,⟨⟨(R u80 Z699 80),Z4648,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1535,Z6150,Z1535,Z1535⟩,⟨Z2416,Z7149,Z2416,Z2416⟩,Z3300⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R (R Z4853 u8 8) u50 50) u72 72),(R (R u18 (R Z909 u2 2) 18) u50 50),(R (R u18 (R Z909 u2 2) 18) u50 50)⟩,⟨(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),Z6530,(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50),(R (R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38) u50 50)⟩,⟨(R u52 (R Z2670 u50 50) 52),Z7383,(R u52 (R Z2670 u50 50) 52),(R u52 (R Z2670 u50 50) 52)⟩,Z3522⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3866,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1210,Z5383,Z1210,Z1210⟩,⟨Z2058,Z6830,Z2058,Z2058⟩,(R u121 Z2945 121)⟩,⟨⟨Z565,Z4308,Z565,Z565⟩,⟨(R u27 Z1404 27),Z5954,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2278 37),Z7008,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3204⟩,⟨⟨Z715,Z4720,Z715,Z715⟩,⟨(R u27 Z1558 27),Z6222,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7229,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3325⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),(R (R Z4898 u8 8) u72 72),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1825,Z6607,Z1825,Z1825⟩,⟨(R Z2777 u38 38),Z7659,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3604,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z4917,Z1032,Z1032⟩,⟨(R u52 Z1837 52),Z6617,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2792,Z7673,Z2792,Z2792⟩⟩,⟨⟨Z318,Z3891,Z318,Z318⟩,⟨(R Z1225 u8 8),Z5401,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2063 u72 72),Z6838,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4360,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z5966,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2296 37),Z7022,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3209⟩,⟨⟨Z735,(R (R Z4741 u8 8) u72 72),Z735,Z735⟩,⟨(R u27 Z1570 27),Z6248,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u108 Z2466 108),Z7237,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R u21 Z1099 21),Z5087,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1895 101),Z6715,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u119 Z2850 119),Z7720,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4006 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1252 u72 72),Z5481,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2147 108),Z6884,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z630,Z4500,Z630,Z630⟩,⟨(R Z1499 u85 85),Z6030,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2348,Z7057,Z2348,Z2348⟩,Z3267⟩,⟨⟨Z765,(R (R (R Z4793 u8 8) u50 50) u72 72),Z765,Z765⟩,⟨Z1621,Z6462,Z1621,Z1621⟩,⟨(R u121 Z2516 121),Z7280,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3386⟩⟩,⟨⟨⟨Z149,Z3743,Z149,Z149⟩,⟨Z1115,Z5161,Z1115,Z1115⟩,⟨Z1958,Z6743,Z1958,Z1958⟩,⟨(R u52 Z2878 52),Z7805,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z475,(R (R Z4048 u8 8) u72 72),Z475,Z475⟩,⟨(R Z1357 u82 82),Z5648,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2222,Z6912,Z2222,Z2222⟩,(R u121 Z3138 121)⟩,⟨⟨Z676,Z4592,Z676,Z676⟩,⟨Z1516,Z6092,Z1516,Z1516⟩,⟨Z2382,Z7122,Z2382,Z2382⟩,Z3283⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4828 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1650,Z6502,Z1650,Z1650⟩,⟨(R u52 Z2652 52),Z7350,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3449⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3816,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u119 Z1181 119),Z5325,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6773,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z518 27),(R Z4168 u50 50),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1389 91),(R Z5776 u50 50),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2265 108),Z6981,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3193⟩,⟨⟨Z704,Z4672,Z704,Z704⟩,⟨Z1541,Z6170,Z1541,Z1541⟩,⟨Z2431,Z7164,Z2431,Z2431⟩,Z3308⟩,⟨⟨(R u91 Z967 91),(R (R Z4872 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1791 u33 33),Z6578,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7396,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1039 u82 82) u116 116),Z5014,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u108 Z1862 108),Z6625,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2801,Z7681,Z2801,Z2801⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3980 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1229,Z5413,Z1229,Z1229⟩,⟨(R u121 Z2096 121),Z6853,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4408,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1429 91),Z5988,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2311 101),Z7030,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨Z744,(R (R Z4755 u8 8) u72 72),Z744,Z744⟩,⟨(R u91 Z1584 91),Z6264,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u80 Z2470 80),Z7243,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1103 21),Z5095,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1899 101),Z6723,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u119 Z2856 119),Z7731,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4016 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5493,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2159 108),Z6892,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z3075 u44 44)⟩,⟨⟨(R Z642 u5 5),(R Z4532 u50 50),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,Z6054,Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z7063,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3271⟩,⟨⟨(R u80 Z804 80),(R (R Z4801 u8 8) u72 72),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1630 u16 16),Z6474,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2588 u98 98) u116 116),Z7291,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3750,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1141,(R Z5179 u50 50),Z1141,Z1141⟩,⟨(R u37 Z1969 37),Z6752,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 Z2889 119),Z7816,(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R Z484 u2 2),Z4084,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u27 Z1372 27),(R Z5732 u50 50),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2253 108),Z6921,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z680,Z4612,Z680,Z680⟩,⟨Z1520,Z6124,Z1520,Z1520⟩,⟨Z2392,Z7137,Z2392,Z2392⟩,Z3292⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R (R Z4836 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6513,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2656 52),Z7365,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3489⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3840,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u119 Z1193 119),Z5363,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2028,Z6818,Z2028,Z2028⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z544 91),Z4220,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z5851,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2269 108),Z6987,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3197⟩,⟨⟨(R u80 Z708 80),(R Z4688 u50 50),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1547,Z6198,Z1547,Z1547⟩,⟨Z2435,Z7177,Z2435,Z2435⟩,Z3314⟩,⟨⟨(R u91 Z979 91),(R (R Z4887 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,Z6590,Z1814,Z1814⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7638,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5073,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u37 Z1885 37),Z6670,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,Z7700,Z2805,Z2805⟩⟩,⟨⟨Z343,(R (R Z3988 u8 8) u72 72),Z343,Z343⟩,⟨Z1236,Z5439,Z1236,Z1236⟩,⟨(R u121 Z2109 121),Z6860,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2980 121)⟩,⟨⟨Z605,Z4436,Z605,Z605⟩,⟨(R u21 Z1455 21),Z6000,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2320 101),Z7042,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u119 Z3246 119)⟩,⟨⟨(R u80 Z753 80),(R (R Z4764 u8 8) u72 72),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),Z6290,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7259,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u18 Z1107 18),Z5115,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1904 101),Z6730,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u52 Z2870 52),Z7775,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4026 u8 8) u50 50) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨(R Z2193 u44 44),Z6898,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3105⟩,⟨⟨Z648,Z4548,Z648,Z648⟩,⟨Z1507,Z6068,Z1507,Z1507⟩,⟨Z2374,Z7109,Z2374,Z2374⟩,Z3275⟩,⟨⟨(R u80 Z813 80),(R (R Z4809 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1640 80),Z6483,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7337,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3434⟩⟩,⟨⟨⟨Z187,Z3760,Z187,Z187⟩,⟨(R Z1145 u85 85),Z5215,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1986 101),Z6758,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2899,Z7847,Z2899,Z2899⟩⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,⟨(R u91 Z1380 91),(R Z5741 u50 50),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),Z6927,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3172⟩,⟨⟨Z690,Z4636,Z690,Z690⟩,⟨Z1527,Z6140,Z1527,Z1527⟩,⟨Z2404,Z7144,Z2404,Z2404⟩,Z3297⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R (R Z4843 u8 8) u50 50) u72 72),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),Z6522,(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1734 u2 2) u33 33) 34) u38 38)⟩,⟨(R u52 Z2666 52),Z7372,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3517⟩⟩,⟨⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z1205,Z5379,Z1205,Z1205⟩,⟨(R (R Z2035 u8 8) u38 38),Z6824,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z555 91),Z4256,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1400 27),(R Z5858 u50 50),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2274 108),Z7003,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3201⟩,⟨⟨(R u80 Z712 80),Z4704,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1551,Z6210,Z1551,Z1551⟩,⟨Z2449,Z7185,Z2449,Z2449⟩,Z3319⟩,⟨⟨(R u18 Z992 18),(R (R (R Z4892 u8 8) u50 50) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u52 (R u34 Z1821 34) 52),Z6600,(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨Z2762,Z7654,Z2762,Z2762⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5081,Z1095,Z1095⟩,⟨(R u101 Z1891 101),Z6706,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u119 Z2839 119),Z7707,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3996 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1245,Z5461,Z1245,Z1245⟩,⟨(R u34 Z2134 34),Z6873,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4460,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1494 u85 85),Z6019,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2332,Z7048,Z2332,Z2332⟩,Z3260⟩,⟨⟨(R u80 Z758 80),(R (R Z4787 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1598 91),Z6451,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2478 108),Z7266,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R Z5132 u50 50),Z1111,Z1111⟩,⟨(R u101 Z1939 101),Z6737,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2874,Z7788,Z2874,Z2874⟩⟩,⟨⟨Z463,(R (R Z4036 u8 8) u72 72),Z463,Z463⟩,⟨Z1352,Z5610,Z1352,Z1352⟩,⟨(R u108 Z2201 108),Z6906,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u57 Z3118 57)⟩,⟨⟨Z668,(R Z4568 u50 50),Z668,Z668⟩,⟨Z1511,Z6082,Z1511,Z1511⟩,⟨Z2378,Z7115,Z2378,Z2378⟩,Z3279⟩,⟨⟨(R u80 Z822 80),(R (R Z4816 u8 8) u72 72),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1646 80),Z6491,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u119 Z2632 119),Z7344,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3443⟩⟩,⟨⟨⟨Z191,Z3810,Z191,Z191⟩,⟨(R u21 Z1151 21),Z5316,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6767,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,(R Z2911 u116 116)⟩,⟨⟨Z508,Z4140,Z508,Z508⟩,⟨(R u91 Z1384 91),Z5751,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2261 108),Z6974,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3186⟩,⟨⟨(R u80 Z700 80),(R Z4652 u50 50),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1536,Z6158,Z1536,Z1536⟩,⟨Z2418,Z7151,Z2418,Z2418⟩,Z3301⟩,⟨⟨Z936,(R (R Z4857 u8 8) u72 72),Z936,Z936⟩,⟨Z1765,Z6531,Z1765,Z1765⟩,⟨(R u52 (R Z2673 u50 50) 52),Z7385,(R u52 (R Z2673 u50 50) 52),(R u52 (R Z2673 u50 50) 52)⟩,Z3524⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3868,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1214,(R Z5384 u50 50),Z1214,Z1214⟩,⟨(R Z2059 u72 72),Z6831,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4320,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),Z5956,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),Z7010,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3205⟩,⟨⟨Z716,Z4724,Z716,Z716⟩,⟨(R u27 Z1559 27),Z6224,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2462 108),Z7230,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3326⟩,⟨⟨(R u18 Z1003 18),(R (R Z4899 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u52 Z1828 52),Z6608,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2778 u38 38) u50 50),Z7661,(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38381 ok38381)
