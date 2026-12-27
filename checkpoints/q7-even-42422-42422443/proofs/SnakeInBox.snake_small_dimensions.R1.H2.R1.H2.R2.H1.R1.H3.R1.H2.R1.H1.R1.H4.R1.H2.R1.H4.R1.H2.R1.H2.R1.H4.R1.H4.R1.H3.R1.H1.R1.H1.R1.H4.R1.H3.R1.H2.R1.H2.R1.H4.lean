import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s32940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 6641602571436743295004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356162593) (lf 693629114774667272) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 8781641067768174051376) (lf 15369789637) (lf 15369789637))) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879653513) (lf 9150612004428334268512) (lf 11879653513) (lf 11879653513)) (node (lf 13490495625) (lf 8117261023746805940236) (lf 13490495625) (lf 13490495625)) (lf 8657952817)) (node (node (lf 10268893331) (lf 878307491996762156) (lf 10268893331) (lf 10268893331)) (node (lf 106114751766673) (lf 1112510064575086618) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038163) (lf 738675006653104154) (lf 14967038163) (lf 14967038163)) (lf 16980599003)) (node (node (lf 121506572230797) (lf 1144039662764933220) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 135802303152188) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 990879885126402080) (lf 139103322218653) (lf 139103322218653)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194305118368) (lf 7231862342004387381256) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012120989734) (lf 990895278289190972) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 774704907479523460) (lf 117660831580246) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686285) (lf 806241099449761800) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 8191093036038052151308) (lf 14832738445) (lf 14832738445)) (lf 2056419)) (node (node (lf 10330428900450345598984) (lf 954870335466537012) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 87968916832288) (lf 1482805) (lf 1482805)) (node (lf 16711852233) (lf 882790194729222170) (lf 16711852233) (lf 16711852233)) (lf 16980549853)) (node (node (lf 52228882915351) (lf 900805697045331996) (lf 52228882915351) (lf 52228882915351)) (node (lf 33539064504349) (lf 990899682174271556) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 7231970443788607258660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424537))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 846751502105542664) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711753897) (lf 999906875724660804) (lf 16711753897) (lf 16711753897))) (node (node (lf 9731940489) (lf 1135014318682636312) (lf 9731940489) (lf 9731940489)) (node (lf 12684992653) (lf 1112473779751305228) (lf 12684992653) (lf 12684992653)) (node (lf 6510223433) (lf 8781496932788888633356) (lf 6510223433) (lf 6510223433)) (lf 112434676557187076642734132)) (node (node (lf 120407194837147) (lf 963877535526600768) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 990882084149420068) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 7231862355198526914592) (lf 8255152219) (lf 8255152219)) (lf 70927023841401)) (node (node (lf 122608365592731) (lf 1135006071808557108) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100906021045) (lf 120958292295760) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 990882084149657636) (lf 1843297) (lf 1843297)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 9298167918430513791028) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466154191170060422) (lf 990866690986868744) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 138553767592108) (lf 1071965571556163654) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10403111059) (lf 963877533244899358) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 720660606197432346) (lf 16040583343) (lf 16040583343)) (node (lf 64327672045637) (lf 8781641047976964751372) (lf 64327672045637) (lf 64327672045637)) (lf 2089207)) (node (node (lf 51129237069837) (lf 1008922877850550356) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639449) (lf 135801497845808) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057755) (lf 846764696245076000) (lf 68725987057755) (lf 68725987057755)) (lf 70926620958785)) (node (node (lf 106113677910169) (lf 6346382606463792283672) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592315) (lf 5682227753418909384712) (lf 4362592315) (lf 4362592315)) (node (lf 15101304993) (lf 7305793455477668479024) (lf 15101304993) (lf 15101304993)) (lf 3359035)))) (node (node (node (node (lf 286727) (lf 3211591) (lf 286727) (lf 286727)) (node (lf 10699552943005363372067) (lf 6641611578635998052380) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 70922862567473) (lf 693629117995892744) (lf 70922862567473) (lf 70922862567473)) (node (lf 2007269) (lf 1071953476928258096) (lf 2007269) (lf 2007269))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102266259734690) (lf 9298276031209849946212) (lf 102266259734690) (lf 102266259734690)) (node (lf 12175328519692063621130) (lf 7231844329804901122060) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958563)) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544912) (lf 792721498770374688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430036119) (lf 7305703371390492999706) (lf 14430036119) (lf 14430036119)) (lf 16846119099)) (node (node (lf 121508719763613) (lf 1135043458626453624) (lf 121508719763613) (lf 121508719763613)) (node (lf 12819341499) (lf 1112511166368432188) (lf 12819341499) (lf 12819341499)) (node (lf 8265136760400524181660) (lf 8191345248612301635616) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3473751) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 9371909845535072895004) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 8191093033839028895752) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8191345264005464424508) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 136352529252472) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1417381) (lf 891811141637423112) (lf 1417381) (lf 1417381)) (node (lf 6376005711) (lf 7231916387398939181068) (lf 6376005711) (lf 6376005711)) (lf 1728691)) (node (node (lf 101715631349897) (lf 1135014320561684532) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 1071944680231256096) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101141145) (lf 882790197950447642) (lf 15101141145) (lf 15101141145)) (lf 1139548161054572732)) (node (node (lf 88521357615255) (lf 1134992877669023772) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311925) (lf 1112519962998456388) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 846766898489557028) (lf 140202833862871) (lf 140202833862871)) (lf 3277083))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 6912532515) (lf 9371783753541599313964) (lf 6912532515) (lf 6912532515)) (node (lf 8412670170696942895236) (lf 846751505326768136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117019166727536808) (lf 990899678751719492) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 11879456905) (lf 878297595318222876) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1112492471449255948) (lf 11879702695) (lf 11879702695)) (node (lf 102157552558725185994768402) (lf 8117450174931155845132) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712114357)) (node (node (lf 981886983952629915) (lf 1116999922857476160) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515671) (lf 135800692932644) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 8781388857392947822624) (lf 14967087323) (lf 14967087323)) (lf 8658083961)) (node (node (lf 1318945) (lf 1008911879311720512) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 135804584968272) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010329681) (lf 8781641061171104284708) (lf 70925010329681) (lf 70925010329681)) (lf 3506473))) (node (node (node (lf 22541666164743) (lf 3473779) (lf 22541666164743) (lf 22541666164743)) (node (lf 10920724719606218145828) (lf 7822320312737077985344) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 40136939708425) (lf 8191345235418162102280) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 1071978764487606352) (lf 7449960495) (lf 7449960495))) (node (node (lf 3557007385) (lf 1144021518340046878) (lf 3557007385) (lf 3557007385)) (node (lf 4362477615) (lf 792718200235491354) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509879364) (lf 1071933685718958092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693423836756623476)) (node (node (lf 6241394717) (lf 1144030866671910996) (lf 6241394717) (lf 6241394717)) (node (lf 8120639529) (lf 999895880608145456) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 846764699466301472) (lf 68725718556701) (lf 68725718556701)) (lf 3227907)) (node (node (lf 88521223381137) (lf 6346391613663047041048) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575599) (lf 6936606350433440595976) (lf 12953575599) (lf 12953575599)) (node (lf 6778806307) (lf 8781532981377116962864) (lf 6778806307) (lf 6778806307)) (lf 3195197)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 8264952078723155656732) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 7231844327605877866504) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 8191237177614407335996) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 107212988088350) (lf 1155085) (lf 1155085)) (node (lf 12483674274) (lf 135798813253640) (lf 12483674274) (lf 12483674274)) (node (lf 1695939) (lf 8191075021639542636556) (lf 1695939) (lf 1695939)) (lf 811059)) (node (node (lf 14429642887) (lf 900827139535339566) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 846764694902824992) (lf 434227) (lf 434227)) (node (lf 15101255881) (lf 792718205402873882) (lf 15101255881) (lf 15101255881)) (lf 68727731888189)) (node (node (lf 990895282853224602) (lf 810731505474502680) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138001394393243) (lf 103366106546236) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 999887086797176864) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3195229) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414894044227608580) (lf 6641602572536254922782) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 7231916385199915925512) (lf 1630403) (lf 1630403)) (node (lf 15504023753) (lf 999902479959965756) (lf 15504023753) (lf 15504023753))) (node (node (lf 13892837521) (lf 878294296514854936) (lf 13892837521) (lf 13892837521)) (node (lf 97318390243469) (lf 74774777298952) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8191147079233580695564) (lf 7449862223) (lf 7449862223)) (lf 8121131109)) (node (node (lf 828750302635278472) (lf 963877535123947578) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759972) (lf 806241101328810020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008923978503880856) (lf 990876586591518746) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824415)) (node (node (lf 10805829783) (lf 864785696119324716) (lf 10805829783) (lf 10805829783)) (node (lf 95509714830349899919687708) (lf 108859637760070) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 140202699612319) (lf 8191237164420267802660) (lf 140202699612319) (lf 140202699612319)) (lf 3178785))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (node (lf 11745419427) (lf 9298167914032467279916) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848834) (lf 8191237149027105013768) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255299691) (lf 990900775847329862) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773257) (lf 954870333855924252) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879702695) (lf 98415686582284) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 8117459182130410602508) (lf 14698602707) (lf 14698602707)) (lf 16443547861)) (node (node (lf 2214830107) (lf 963880284506996808) (lf 2214830107) (lf 2214830107)) (node (lf 1466519) (lf 1112492473865175088) (lf 1466519) (lf 1466519)) (node (lf 14967070931) (lf 7305703374689027883040) (lf 14967070931) (lf 14967070931)) (lf 8658083905)) (node (node (lf 53328528777241) (lf 1008916277358231624) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 8590590003) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332555735073) (lf 1071946879858491428) (lf 53332555735073) (lf 53332555735073)) (lf 3391797))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879653543) (lf 9371900858127027437632) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 999873892657643528) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 999920072146010204) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182836931263069306884) (lf 954870334661230632) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 11215908654132681343016) (lf 882803943590625306) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443482325) (lf 7231844337501482516506) (lf 16443482325) (lf 16443482325)) (lf 2040053)) (node (node (lf 4093878285) (lf 1144031966183538774) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 1112519961656279088) (lf 16711622837) (lf 16711622837)) (node (lf 12839492372788973043740) (lf 8191237162221244547104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3416479)) (node (node (lf 123708011454621) (lf 7822131141761518780444) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 8117197971152999383048) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8191246178216592326704) (lf 1876069) (lf 1876069)) (lf 3326269)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 9150449837458353291292) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557105825) (lf 8191075019440519381000) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 8117459208518689669180) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997285959254020) (lf 107214867136570) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 693629112828510216) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738501) (lf 7231862344203410636812) (lf 14832738501) (lf 14832738501)) (lf 2007267)) (node (node (lf 18143619768329) (lf 1144021519413788718) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482931) (lf 1112496870838009888) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 8117414153830718210074) (lf 16711868569) (lf 16711868569)) (lf 114852675792889672658288700)) (node (node (lf 1302559) (lf 756690508969213980) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1112497972765573188) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 792723699739787300) (lf 53332690001951) (lf 53332690001951)) (lf 3277077))) (node (node (node (lf 303109) (lf 3342685) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 7379562412976084877352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 8781442887394336833544) (lf 55531042054213) (lf 55531042054213)) (node (lf 15503794345) (lf 8191246189211708604484) (lf 15503794345) (lf 15503794345))) (node (node (lf 113260302041222) (lf 900827138058944536) (lf 113260302041222) (lf 113260302041222)) (node (lf 11879686285) (lf 1071931485487259656) (lf 11879686285) (lf 11879686285)) (node (lf 16040845519) (lf 7305757406889440149516) (lf 16040845519) (lf 16040845519)) (lf 8389566549)) (node (node (lf 85232590831888008332066826) (lf 1135014320964337722) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466995) (lf 90165322604580) (lf 466995) (lf 466995)) (node (lf 1117015867118911640) (lf 8781641055673546145818) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1148555360443678910)) (node (node (lf 10671579287) (lf 837768496401563700) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187765) (lf 1112519963132674118) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 8117459195324550135844) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3457315))) (node (node (node (lf 10134560903) (lf 3539307) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 8265006135112823734324) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 8117459179931387346952) (lf 127008023060679) (lf 127008023060679)) (node (lf 16913301676) (lf 8191345269503022563398) (lf 16913301676) (lf 16913301676))) (node (node (lf 221203) (lf 1135014318951071772) (lf 221203) (lf 221203)) (node (lf 1433767) (lf 1112511163147206668) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 990868890010124300) (lf 1744981) (lf 1744981)) (lf 1040503)) (node (node (lf 1946378253) (lf 1117002671837872200) (lf 1946378253) (lf 1946378253)) (node (lf 9076653869361316282518) (lf 1112497971423395888) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 8781442900588476366880) (lf 16846119067) (lf 16846119067)) (lf 8658067553)) (node (node (lf 10625756967207516225564) (lf 1135030261064368224) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 1071977664975962163) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976316379168) (lf 8117414165925346115632) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3473785) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 9371954901322555981888) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512009) (lf 6936669403027247153164) (lf 13490512009) (lf 13490512009)) (lf 131407076245678)) (node (node (lf 10182981059645553180676) (lf 1135014319756378152) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 97318524493969) (lf 98416626106394) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641470535) (lf 8191075029336124031002) (lf 52232641470535) (lf 52232641470535)) (lf 8389615675)) (node (node (lf 88521223397517) (lf 1135030264486920288) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 1112496872717058108) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 8117459193125526880288) (lf 139103053766813) (lf 139103053766813)) (lf 3490055)) (node (node (lf 123708011454609) (lf 6346436651858344083484) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325151) (lf 5903651732698609958920) (lf 17114325151) (lf 17114325151)) (node (lf 1603345245797105700) (lf 999895880608383024) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 7084324429206577840156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738222010417) (lf 8117261021547782684680) (lf 35738222010417) (lf 35738222010417)) (node (lf 15369789605) (lf 990888683635441712) (lf 15369789605) (lf 15369789605))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416524425) (lf 9298276029010826690656) (lf 12416524425) (lf 12416524425)) (node (lf 1646729) (lf 6051252709085342334988) (lf 1646729) (lf 1646729)) (lf 7449747505)) (node (node (lf 10671562903) (lf 1008913530458210348) (lf 10671562903) (lf 10671562903)) (node (lf 106114751733905) (lf 1071941381091909658) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430134471) (lf 738675009874329626) (lf 14430134471) (lf 14430134471)) (lf 16980598971)) (node (node (lf 121508719730843) (lf 1117019164512288870) (lf 121508719730843) (lf 121508719730843)) (node (lf 11585104751533025091634) (lf 990895278289027123) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139103053717661) (lf 999887084515360800) (lf 139103053717661) (lf 139103053717661)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 9150539909450900865052) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194305052832) (lf 7305649318299359805448) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040911075) (lf 999902477678149692) (lf 16040911075) (lf 16040911075))) (node (node (lf 918820095555379332) (lf 123158389719136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1450157) (lf 846751500763291656) (lf 1450157) (lf 1450157)) (node (lf 1679501) (lf 8781388846397831544844) (lf 1679501) (lf 1679501)) (lf 2056403)) (node (node (lf 88520954929289) (lf 1008913530995081268) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094074917) (lf 135800424103968) (lf 4094074917) (lf 4094074917)) (node (lf 14295834777) (lf 8117450182627737239578) (lf 14295834777) (lf 14295834777)) (lf 16980549821)) (node (node (lf 52231030431771) (lf 954848892573876252) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570860085) (lf 1112510067393658948) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 7305757420083579682852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 2751782947) (lf 7822230229749414133804) (lf 2751782947) (lf 2751782947)) (node (lf 8412670172896167502018) (lf 8117414143935113560072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136354878750920) (lf 1071964470836330564) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10805715085) (lf 1144021517937393688) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 792710503654096908) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 846753704350023692) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980582645)) (node (node (lf 120409073901723) (lf 1008913531800387648) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515699) (lf 1112510065246175268) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 738678305187987488) (lf 6241869851) (lf 6241869851)) (lf 8658083965)) (node (node (lf 14966579351) (lf 864793392700719162) (lf 14966579351) (lf 14966579351)) (node (lf 103916399599773) (lf 135804450734160) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051153) (lf 999889283538616356) (lf 53332690051153) (lf 53332690051153)) (lf 3375401))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061861) (lf 9371954894725486215220) (lf 31339370061861) (lf 31339370061861)) (node (lf 8486466157489704943750) (lf 999873890375827464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 999920069864292432) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1008913529518686238) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 806232304564568090) (lf 1450033) (lf 1450033)) (node (lf 6241820741) (lf 990868892426141708) (lf 6241820741) (lf 6241820741)) (lf 2023655)) (node (node (lf 51131384569883) (lf 1035944475614822484) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639541) (lf 990888681219186736) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 8117414157129253093408) (lf 68725987057749) (lf 68725987057749)) (lf 8657838145)) (node (node (lf 106113677910161) (lf 7379400274593406222360) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523358271) (lf 5903588682303826657288) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095008) (lf 882802289357127728) (lf 123709958095008) (lf 123709958095008)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 7084360458003596869660) (lf 11208532131) (lf 11208532131)) (node (lf 70922862567457) (lf 6051252706886319079432) (lf 70922862567457) (lf 70922862567457)) (node (lf 1876165) (lf 7305793462074738245692) (lf 1876165) (lf 1876165))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11678351522) (lf 9372063007504822370404) (lf 11678351522) (lf 11678351522)) (node (lf 1695949) (lf 7305631306099873546252) (lf 1695949) (lf 1695949)) (lf 958515)) (node (node (lf 14429642899) (lf 1144021519279570988) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912512144) (lf 806241101060374560) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9076798001593970114710) (lf 792718202181648410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1144052860663316666)) (node (node (lf 121508719730829) (lf 1144050657881211000) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 1071960072789655603) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344028) (lf 8781641058972081029152) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 9150593952646429409308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8781388844198808289288) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 8781641074365243818044) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497351) (lf 138551552508028) (lf 10671497351) (lf 10671497351)) (node (lf 12684992653) (lf 1112497968739041288) (lf 12684992653) (lf 12684992653)) (node (lf 7449747535) (lf 7305703363693911605260) (lf 7449747535) (lf 7449747535)) (lf 9224480056518695862450)) (node (node (lf 10805780617) (lf 1144021519816441908) (lf 10805780617) (lf 10805780617)) (node (lf 134702591025317) (lf 1112519960582537248) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950489) (lf 891797393983979546) (lf 16711950489) (lf 16711950489)) (lf 2089087)) (node (node (lf 10805829787) (lf 1144000076923781148) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311917) (lf 107764153057348) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862863) (lf 7305793448880598712356) (lf 140202833862863) (lf 140202833862863)) (lf 3326235))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 6912598055) (lf 8265006130714777223212) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 7305793433487435923464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136354878521512) (lf 8781650085962545086532) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 11879587985) (lf 878300893853155356) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 882803942651101196) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 8781532961585907662860) (lf 14430150867) (lf 14430150867)) (lf 16980549861)) (node (node (lf 981886983818403986) (lf 1135014321366990912) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023609) (lf 846773490995847216) (lf 2023609) (lf 2023609)) (node (lf 14832853203) (lf 738678308409212960) (lf 14832853203) (lf 14832853203)) (lf 70927023808609)) (node (node (lf 18144022470681) (lf 1116998270368809024) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138589) (lf 130849266335795) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332689952801) (lf 990882086565675044) (lf 53332689952801) (lf 53332689952801)) (lf 3440943))) (node (node (node (lf 40134926082057) (lf 3539315) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 8265042170506912530496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 8781641045777941495816) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735143) (lf 122054381387856) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704491033) (lf 878296496611885096) (lf 5704491033) (lf 5704491033)) (node (lf 3288703017) (lf 806241100657721370) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 6051252716781923729434) (lf 14832804051) (lf 14832804051)) (lf 13872528070710259515448)) (node (node (lf 33537319477261) (lf 1008923977362178134) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 999897535378866224) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 7305793446681575456800) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3252619)) (node (node (lf 106113677893785) (lf 7379508360984463310872) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 7231754255613330292744) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 882802292578353200) (lf 15504023779) (lf 15504023779)) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 1859747) (lf 9371756723147742019612) (lf 1859747) (lf 1859747)) (node (lf 106115691323553) (lf 7305631303900850290696) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369543845) (lf 8781532987974186729532) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206980094170578948) (lf 107213659177000) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417261) (lf 135800423866400) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 8781370831999322030092) (lf 1794255) (lf 1794255)) (lf 111830139851395718072385586)) (node (node (lf 7895918115861830975622) (lf 954870335063883822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 846775146974248992) (lf 483379) (lf 483379)) (node (lf 16711950551) (lf 7231970438291049119770) (lf 16711950551) (lf 16711950551)) (lf 70926889361469)) (node (node (lf 8117414157133615939724) (lf 837753103238774808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325083) (lf 103362683920444) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 1071944680835235872) (lf 1826911) (lf 1826911)) (lf 3178773))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 99517413531813) (lf 9371720695450234617886) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 7305703361494888349704) (lf 1728707) (lf 1728707)) (node (lf 15504023721) (lf 1071960073998024764) (lf 15504023721) (lf 15504023721))) (node (node (lf 13892968593) (lf 878297595049787416) (lf 13892968593) (lf 13892968593)) (node (lf 11879686309) (lf 135798813491208) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 8781442889593360089100) (lf 14966972615) (lf 14966972615)) (lf 8121131093)) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 1098981675520925874) (lf 846766893926080548) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1117015867253227672) (lf 999883785980477466) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578693311)) (node (node (lf 122606352326807) (lf 954857688666898476) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919622172) (lf 135802974240838) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140202699579551) (lf 8781532974780047196196) (lf 140202699579551) (lf 140202699579551)) (lf 3211553))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (node (lf 15503515811) (lf 9371954890327439704108) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 8781532959386884407304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630370142700265570) (lf 999907975236288582) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 792721505079361672) (lf 1008913529384468508) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 76973800554508) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 8191246158425383026700) (lf 14430134419) (lf 14430134419)) (lf 16443547829)) (node (node (lf 18143888236557) (lf 1008916280780783688) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564839) (lf 882803945067020336) (lf 1564839) (lf 1564839)) (node (lf 16846151899) (lf 792721500716531744) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 53330676293657) (lf 1008922874427998292) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 12013535312) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 7231970450385677025328) (lf 70925010313249) (lf 70925010313249)) (lf 3473717))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11342766217) (lf 8412724209487914467392) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 1071931486695702536) (lf 13490512069) (lf 13490512069)) (node (lf 140203773452463) (lf 1071977666184069212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046451145162756) (lf 1008913530189774888) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 106114751783085) (lf 1112496870435356698) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443416773) (lf 7305631313796454940698) (lf 16443416773) (lf 16443416773)) (lf 16712114361)) (node (node (lf 6241361933) (lf 1026943873429831776) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 98418102894640) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 8781532972581023940640) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3358983)) (node (node (lf 106113677861009) (lf 7895918118056491204636) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325179) (lf 8190984947447971807240) (lf 17114325179) (lf 17114325179)) (node (lf 55531981545509) (lf 8781541988576371720240) (lf 55531981545509) (lf 55531981545509)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 9298023790048298139676) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115288670369) (lf 8781370829800298774536) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365639) (lf 8191246184813662093372) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 86321394720901) (lf 107215269789760) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124849165) (lf 720650710592782344) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679557) (lf 7305649320498383061004) (lf 1679557) (lf 1679557)) (lf 2007219)) (node (node (lf 2214797321) (lf 878304193998700596) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 1112497970349654048) (lf 1532083) (lf 1532083)) (node (lf 15101239497) (lf 8781496940485470027802) (lf 15101239497) (lf 15101239497)) (lf 16980599005)) (node (node (lf 52229017165851) (lf 774704907478728732) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 107764152664132) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 8117360116132747804708) (lf 69825498701855) (lf 69825498701855)) (lf 3326229))) (node (node (node (lf 565253) (lf 3162463) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 8265006128515753967656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 792708309798223880) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711983305) (lf 8781541999571487998020) (lf 16711983305) (lf 16711983305))) (node (node (lf 113261375783046) (lf 954870333587488792) (lf 113261375783046) (lf 113261375783046)) (node (lf 103915460010125) (lf 1112519958971924488) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 846753701128798220) (lf 1827023) (lf 1827023)) (lf 8389566517)) (node (node (lf 85232590957989897477251082) (lf 1144021520219095098) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516147) (lf 98417297195044) (lf 516147) (lf 516147)) (node (lf 1794139) (lf 990876589007536154) (lf 1794139) (lf 1794139)) (lf 1148555360443547838)) (node (node (lf 122606218076311) (lf 864790094165835828) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187757) (lf 108863664685126) (lf 106115557187757) (lf 106115557187757)) (node (lf 9371954918371161129118) (lf 8191246171619522560036) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 9371810779537410097204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 8191246156226359771144) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15302492332) (lf 990900778263347270) (lf 15302492332) (lf 15302492332))) (node (node (lf 679955) (lf 1144021518205829148) (lf 679955) (lf 679955)) (node (lf 1564847) (lf 1112519959240359948) (lf 1564847) (lf 1564847)) (node (lf 51132995625029) (lf 999876089399083020) (lf 51132995625029) (lf 51132995625029)) (lf 974951)) (node (node (lf 4093878299) (lf 1135017070347386952) (lf 4093878299) (lf 4093878299)) (node (lf 1515577) (lf 96762392371248) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 792721503937757216) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067521)) (node (node (lf 10625756967207516209176) (lf 1144037460319125600) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401632412) (lf 120954869743667) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 8191201142220318539824) (lf 15101321437) (lf 15101321437)) (lf 3473719))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524453) (lf 9298276011418640646208) (lf 12416524453) (lf 12416524453)) (node (lf 13490512009) (lf 7231817308207136849932) (lf 13490512009) (lf 13490512009)) (lf 139654017433774)) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783057) (lf 135800021450778) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 8781370839695903424538) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8523833451)) (node (node (lf 103914654638235) (lf 1144037463741677664) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 103359462211635) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 8191246169420499304480) (lf 139103322218709) (lf 139103322218709)) (lf 3178761)) (node (node (lf 7084274890716363292816) (lf 6641584557038233780252) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1581121) (lf 6936669400828223897608) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1071953475720052784) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 8265006124671490523280) (lf 7822194192156302082076) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738222010401) (lf 8191047997842755108872) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369789637) (lf 8781650074967428808752) (lf 15369789637) (lf 15369789637))) (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 9372063005305799114848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 6493974566855176880140) (lf 745551) (lf 745551)) (lf 8657707057)) (node (node (lf 10268893319) (lf 1026927928967725100) (lf 10268893319) (lf 10268893319)) (node (lf 864788446912544936) (lf 738678303241830432) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14967038151) (lf 6936768489915630878746) (lf 14967038151) (lf 14967038151)) (lf 17114816731)) (node (node (lf 103914654638221) (lf 1135033563021803622) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 999902477677985843) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053652125) (lf 1071944679627030560) (lf 139103053652125) (lf 139103053652125)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 9298113862040845713436) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 738665111048454152) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007367) (lf 1071960072789819452) (lf 15504007367) (lf 15504007367))) (node (node (lf 918828891648401540) (lf 125357412974692) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992677) (lf 882803942382665736) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 738667313292935180) (lf 1695823) (lf 1695823)) (lf 2056371)) (node (node (lf 10805780631) (lf 1026927929504596020) (lf 10805780631) (lf 10805780631)) (node (lf 7852171301) (lf 990879885126164512) (lf 7852171301) (lf 7852171301)) (node (lf 16711852185) (lf 8191237158922709663770) (lf 16711852185) (lf 16711852185)) (lf 139104664395965)) (node (node (lf 10551816850933027127318) (lf 1008892088102420508) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723570860061) (lf 1112511166905303108) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658223678075989245982) (lf 846766895268331556) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 3154452519) (lf 8264952087519248678956) (lf 3154452519) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 8191201120230085984264) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136354878750888) (lf 107760730112068) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 11879456909) (lf 878288799225069596) (lf 11879456909) (lf 11879456909)) (node (lf 1360121175547961382) (lf 806241099718197260) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 16712114405)) (node (node (lf 837756402579759250) (lf 1026927930309902400) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564857) (lf 1071946878650048548) (lf 1564857) (lf 1564857)) (node (lf 8255168603) (lf 8117306070738196004896) (lf 8255168603) (lf 8255168603)) (lf 70927023841377)) (node (node (lf 14966841503) (lf 1008908580776837178) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021037) (lf 122052099571763) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329693) (lf 1071946878650286116) (lf 70925010329693) (lf 70925010329693)) (lf 3408169))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 8265006138411358617658) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 1071931485487497224) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 1071977664975962192) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 1116999920575774750) (lf 14161240211) (lf 14161240211)) (node (lf 26941189365801) (lf 1112477079225761818) (lf 26941189365801) (lf 26941189365801)) (node (lf 7852499029) (lf 8781650055176219508748) (lf 7852499029) (lf 7852499029)) (lf 2023639)) (node (node (lf 2214830093) (lf 1117009268907638868) (lf 2214830093) (lf 2214830093)) (node (lf 4362543145) (lf 990890336124108848) (lf 4362543145) (lf 4362543145)) (node (lf 53332555767837) (lf 8191201133424225517600) (lf 53332555767837) (lf 53332555767837)) (lf 3162371)) (node (node (lf 123705863954577) (lf 7822122132363240767512) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228341791) (lf 6051162634893771505672) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 8117450194722365145136) (lf 6913040483) (lf 6913040483)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 1351843) (lf 7379508363183486566428) (lf 1351843) (lf 1351843)) (node (lf 70922862469153) (lf 6493974564656153624584) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876133) (lf 882808886426894396) (lf 1876133) (lf 1876133))) (node (node (lf 106507) (lf 107212585435160) (lf 106507) (lf 106507)) (node (lf 12483674284) (lf 9372081021903331885156) (lf 12483674284) (lf 12483674284)) (node (lf 1679555) (lf 720652911562194956) (lf 1679555) (lf 1679555)) (lf 1007667)) (node (node (lf 10671546503) (lf 878300895061114926) (lf 10671546503) (lf 10671546503)) (node (lf 864788446778294416) (lf 792721503333777440) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430150857) (lf 8117360110635189665818) (lf 14430150857) (lf 14430150857)) (lf 2072701)) (node (node (lf 846764701413228684) (lf 1144052856904466556) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107355) (lf 1112519962461585468) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811278492) (lf 990879887542419488) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260685))) (node (node (node (lf 73733) (lf 3539287) (lf 73733) (lf 73733)) (node (lf 88255274414891845003001860) (lf 9371954881531346681884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 738665114269679624) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 990895280705208380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11745239175) (lf 139651064135806) (lf 11745239175) (lf 11745239175)) (node (lf 1548461) (lf 74772159815688) (lf 1548461) (lf 1548461)) (node (lf 6375989319) (lf 792710505600253964) (lf 6375989319) (lf 6375989319)) (lf 2007157)) (node (node (lf 12416458905) (lf 878307492936286266) (lf 12416458905) (lf 12416458905)) (node (lf 134702859460773) (lf 135800424497184) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711753881) (lf 8117459189826991996954) (lf 16711753881) (lf 16711753881)) (lf 70927023726687)) (node (node (lf 105014166282395) (lf 783720902826508332) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 135802840416324) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862815) (lf 882795692287361060) (lf 140202833862815) (lf 140202833862815)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3506533) (lf 1543577607) (lf 1543577607)) (node (lf 11745435815) (lf 9298023798844391161900) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 882780299124572168) (lf 1630279) (lf 1630279)) (node (lf 136354744303784) (lf 999906878006476868) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 88520417976457) (lf 878307490923020316) (lf 88520417976457) (lf 88520417976457)) (node (lf 1450159) (lf 1112497969007476748) (lf 1450159) (lf 1450159)) (node (lf 14698586323) (lf 882782501369053196) (lf 14698586323) (lf 14698586323)) (lf 16980549845)) (node (node (lf 981886983952621714) (lf 1144021520621748288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564851) (lf 846775148047990832) (lf 1564851) (lf 1564851)) (node (lf 16846135515) (lf 6936768493214165762080) (lf 16846135515) (lf 16846135515)) (lf 70927023808577)) (node (node (lf 35736342749209) (lf 1135012668878323776) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 130853897093200) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 8781650068370359042084) (lf 70925010329633) (lf 70925010329633)) (lf 3309873))) (node (node (node (lf 9740061028098481635332) (lf 3228021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10920724719606218145800) (lf 9150485886046581620800) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120437257) (lf 990866693402886152) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735087) (lf 130850474541136) (lf 8523735087) (lf 8523735087))) (node (node (lf 5704687641) (lf 878300894658461736) (lf 5704687641) (lf 5704687641)) (node (lf 4362477613) (lf 846775146571595802) (lf 4362477613) (lf 4362477613)) (node (lf 14295916741) (lf 6493974574551758274586) (lf 14295916741) (lf 14295916741)) (lf 1693419988264583224)) (node (node (lf 51129505521677) (lf 1117010368419266646) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 1112511165563125808) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 882793493264105504) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3260675)) (node (node (lf 106113677893777) (lf 9371810764144247308312) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114341567) (lf 7305541231908302716936) (lf 17114341567) (lf 17114341567)) (node (lf 15369789603) (lf 891809488611885104) (lf 15369789603) (lf 15369789603)) (lf 3277117)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7822284264148849655836) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 720650712538939400) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547813) (lf 882808889648119868) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206988890263601156) (lf 107213927612460) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350181) (lf 135802974158899) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794243) (lf 720652914783420428) (lf 1794243) (lf 1794243)) (lf 2023669)) (node (node (lf 1253401) (lf 1116999921649516590) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 1112492472791433248) (lf 417827) (lf 417827)) (node (lf 15101255833) (lf 7305757414586021543962) (lf 15101255833) (lf 15101255833)) (lf 14020102025499227619420)) (node (node (lf 990895282651873420) (lf 900803498022076440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16845856923) (lf 135802303545404) (lf 16845856923) (lf 16845856923)) (node (lf 53332690034775) (lf 7231916400593078714404) (lf 53332690034775) (lf 53332690034775)) (lf 3195157))) (node (node (node (lf 2483134469) (lf 3277149) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 9371954882630858309662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 792708306576998408) (lf 1859779) (lf 1859779)) (node (lf 16711999689) (lf 891820483728162884) (lf 16711999689) (lf 16711999689))) (node (node (lf 13892968607) (lf 878300893584719896) (lf 13892968607) (lf 13892968607)) (node (lf 103915728511117) (lf 1112510063367127048) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 792710508821479436) (lf 16040714439) (lf 16040714439)) (lf 8121131061)) (node (node (lf 32437673631771) (lf 1035935129162006586) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098979476296319140) (lf 882803944261713956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117010369560772760) (lf 1071941381092147226) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140203773386943)) (node (node (lf 12819112095) (lf 1008900884195442732) (lf 12819112095) (lf 12819112095)) (node (lf 95509714816837451367415836) (lf 1112510067527876678) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194702) (lf 882795695508586532) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3277089))) (node (node (node (lf 9666409167489918369799) (lf 3457383) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 11745419399) (lf 9372080991117006307372) (lf 11745419399) (lf 11745419399)) (node (lf 98531217785703672605851654) (lf 882780302345797640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980418733) (lf 1071965570347958342) (lf 16980418733) (lf 16980418733))) (node (node (lf 1204243) (lf 1026927927893983260) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 135799081926668) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 8781541968785162420236) (lf 14698569875) (lf 14698569875)) (lf 16443416757)) (node (node (lf 33537319477275) (lf 1026930679290298440) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564823) (lf 1112496871911751728) (lf 1564823) (lf 1564823)) (node (lf 14967070875) (lf 8117360113933724549152) (lf 14967070875) (lf 14967070875)) (lf 8658067577)) (node (node (lf 10625612834976808796184) (lf 1135023663994601556) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 8590909520) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010214945) (lf 7305757426680649449520) (lf 70925010214945) (lf 70925010214945)) (lf 3359031))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318121808009) (lf 9150593972437638709312) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514274869385) (lf 5903651734897633214476) (lf 110514274869385) (lf 110514274869385)) (node (lf 139654017630414) (lf 1071978765695696990) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10182981059645553180690) (lf 1026927928699289640) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524526737) (lf 1112497969947000858) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653364932) (lf 720660608143589402) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2039993)) (node (node (lf 6241624093) (lf 1035951072684589152) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 135801498239024) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 882793496485330976) (lf 139103322218715) (lf 139103322218715)) (lf 3383707)) (node (node (lf 123705863905425) (lf 8264852999531353325596) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819226783) (lf 8781280757807751200776) (lf 12819226783) (lf 12819226783)) (node (lf 64328208785445) (lf 891809491833110576) (lf 64328208785445) (lf 64328208785445)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 9371810766343270563868) (lf 55528894275619) (lf 55528894275619)) (node (lf 7121298999747529801888) (lf 720650715760164872) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 8781541995173441486908) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 109964250185800) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686309) (lf 1112477078017802248) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 738667310071709708) (lf 13758931085) (lf 13758931085)) (lf 2056439)) (node (node (lf 3825410057) (lf 878307492533633076) (lf 3825410057) (lf 3825410057)) (node (lf 1466531) (lf 87966299349024) (lf 1466531) (lf 1466531)) (node (lf 16711950549) (lf 846761400931418138) (lf 16711950549) (lf 16711950549)) (lf 16980598973)) (node (node (lf 52229017165847) (lf 810733704497758236) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311931) (lf 107760126132292) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 8781442902787499622436) (lf 69825364418591) (lf 69825364418591)) (lf 3375385))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8265096200508301541416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 7231970428395444469768) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711983273) (lf 891820486949388356) (lf 16711983273) (lf 16711983273))) (node (node (lf 113261375897744) (lf 1008913529116033048) (lf 113261375897744) (lf 113261375897744)) (node (lf 12684992677) (lf 98415418540040) (lf 12684992677) (lf 12684992677)) (node (lf 1958095) (lf 8117414146134136815628) (lf 1958095) (lf 1958095)) (lf 7852564565)) (node (node (lf 85232590957988797898440714) (lf 900827140743299136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417831) (lf 90167940087844) (lf 417831) (lf 417831)) (node (lf 6376104027) (lf 6493992592248802672672) (lf 6376104027) (lf 6376104027)) (lf 1148553160883421374)) (node (node (lf 12819095707) (lf 900818891184865332) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187741) (lf 135802974634054) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918370892693662) (lf 8781541981979301953572) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 8265042163909842763828) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 8781541966586139164680) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16913105068) (lf 8781650087062056714310) (lf 16913105068) (lf 16913105068))) (node (node (lf 1812127763) (lf 878307491057238046) (lf 1812127763) (lf 1812127763)) (node (lf 1958063) (lf 98415686975500) (lf 1958063) (lf 1958063)) (node (lf 6241820755) (lf 1071933684510752780) (lf 6241820755) (lf 6241820755)) (lf 974935)) (node (node (lf 6241361947) (lf 1144024269602144328) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 98418102501424) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 7231970441589584003104) (lf 1810525) (lf 1810525)) (lf 8658034785)) (node (node (lf 88521357631633) (lf 1135043455203901560) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298010295745849426076) (lf 130853897240686) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 123710025212065) (lf 8781496952580097933360) (lf 123710025212065) (lf 123710025212065)) (lf 3506487))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342749833) (lf 9372062987713613070400) (lf 11342749833) (lf 11342749833)) (node (lf 1646789) (lf 7305604284502109274124) (lf 1646789) (lf 1646789)) (lf 1144045712428351662)) (node (node (lf 5838675991) (lf 878297596391964716) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766697) (lf 990876586591281178) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104419007622332438) (lf 720660611364814874) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8255266875)) (node (node (lf 121506840682651) (lf 1117018065000661092) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 103366106153020) (lf 16711622809) (lf 16711622809)) (node (lf 123709890928797) (lf 8781541979780278698016) (lf 123709890928797) (lf 123709890928797)) (lf 3211529)) (node (node (lf 8264866511433774596240) (lf 7379454319987958022172) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356260897) (lf 7231817306008113594376) (lf 35738356260897) (lf 35738356260897)) (node (lf 1603345245796859940) (lf 96765613834288) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 9371720694350722990108) (lf 1335331) (lf 1335331)) (node (lf 35738221944865) (lf 8781343808202534502408) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789605) (lf 999895882890199088) (lf 15369789605) (lf 15369789605))) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550791341) (lf 9372081019704308629600) (lf 12550791341) (lf 12550791341)) (node (lf 876635) (lf 6936696424625011425292) (lf 876635) (lf 876635)) (lf 202318730346544)) (node (node (lf 14429659287) (lf 1116999921515298860) (lf 14429659287) (lf 14429659287)) (node (lf 797232803100295312) (lf 1112479278651703328) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14967038103) (lf 7231916395095520575514) (lf 14967038103) (lf 14967038103)) (lf 17114816699)) (node (node (lf 121506840682637) (lf 1144040762276560998) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751532957909018) (lf 999902483382517820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811344076) (lf 87969520812064) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178765))) (node (node (node (lf 873787397950718084) (lf 3424599) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 8265105201110486532124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 869298094524989600) (lf 8117306057544056471560) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911047) (lf 103362683600956) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453732493) (lf 126456924602470) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611185293) (lf 1112496869227397128) (lf 11611185293) (lf 11611185293)) (node (lf 5436465223) (lf 6936768482219049484300) (lf 5436465223) (lf 5436465223)) (lf 1859795)) (node (node (lf 10268893321) (lf 1116999922052169780) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 1071944679626792992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711950537) (lf 8781532969282489057306) (lf 16711950537) (lf 16711950537)) (lf 16980353213)) (node (node (lf 10551960982613844549654) (lf 1116978479159509020) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 35738221977645) (lf 1071964475467087940) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862875) (lf 8191201135623248773156) (lf 140202833862875) (lf 140202833862875)) (lf 3244315))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 6912548903) (lf 9371756731943835041836) (lf 6912548903) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 8781496930589865377800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 126459139653800) (lf 8781641078763290329156) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10805715081) (lf 878294296783290396) (lf 10805715081) (lf 10805715081)) (node (lf 11142328850567662002214) (lf 1112485874379390988) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107619411) (lf 882782498147827724) (lf 6107619411) (lf 6107619411)) (lf 16712114389)) (node (node (lf 981871590655615122) (lf 1035935129564659776) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515687) (lf 98417297588260) (lf 1515687) (lf 1515687)) (node (lf 6376087579) (lf 8191093047033168429088) (lf 6376087579) (lf 6376087579)) (lf 70927023841345)) (node (node (lf 8191210140627843104918) (lf 1135009370343440442) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021021) (lf 122057803939920) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332690051105) (lf 90168544067620) (lf 53332690051105) (lf 53332690051105)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 9371954898024021098554) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 74775381278728) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523735147) (lf 120954869743696) (lf 8523735147) (lf 8523735147))) (node (node (lf 5704458259) (lf 1135014319085289502) (lf 5704458259) (lf 5704458259)) (node (lf 3288719401) (lf 738675004706947098) (lf 3288719401) (lf 3288719401)) (node (lf 7852433477) (lf 999876091680899084) (lf 7852433477) (lf 7852433477)) (lf 2039929)) (node (node (lf 4093911069) (lf 1135023667417153620) (lf 4093911069) (lf 4093911069)) (node (lf 3825541145) (lf 1112510066051481648) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 8781496943784004911136) (lf 68725987057693) (lf 68725987057693)) (lf 3195139)) (node (node (lf 123708011454623) (lf 8264843990133075312664) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 6493884492663606050824) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 8191237171017337569328) (lf 7181475939) (lf 7181475939)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3490121) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 7822230220953321111580) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241712) (lf 6936696422425988169736) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 8117450201319434911804) (lf 16443547845) (lf 16443547845))) (node (node (lf 221195) (lf 107212853870620) (lf 221195) (lf 221195)) (node (lf 12483657890) (lf 9372081032898448162936) (lf 12483657890) (lf 12483657890)) (node (lf 1794253) (lf 8117288045344570212364) (lf 1794253) (lf 1794253)) (lf 811091)) (node (node (lf 14429708439) (lf 878307492130979886) (lf 14429708439) (lf 14429708439)) (node (lf 1466419) (lf 1112485875721568288) (lf 1466419) (lf 1466419)) (node (lf 16711868629) (lf 8781442897289941483546) (lf 16711868629) (lf 16711868629)) (lf 70926889607261)) (node (node (lf 990879889489084556) (lf 702645114417414168) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845873339) (lf 103362683437107) (lf 16845873339) (lf 16845873339)) (node (lf 9298154428528259072156) (lf 8781650066171335786528) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293453))) (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 9372062967922403770396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 6936768480020026228744) (lf 1614019) (lf 1614019)) (node (lf 16711999717) (lf 8781650081564498575420) (lf 16711999717) (lf 16711999717))) (node (node (lf 11745353873) (lf 878287699444989976) (lf 11745353873) (lf 11745353873)) (node (lf 1417357) (lf 98415418146824) (lf 1417357) (lf 1417357)) (node (lf 7449731143) (lf 8117360102938608271372) (lf 7449731143) (lf 7449731143)) (lf 8389599349)) (node (node (lf 12416393353) (lf 900827140340645946) (lf 12416393353) (lf 12416393353)) (node (lf 846777897163571364) (lf 792723697793630244) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1117015867253227720) (lf 891797397205205018) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 115457138711704186634747966)) (node (node (lf 122606352326811) (lf 810742500590780460) (lf 122606352326811) (lf 122606352326811)) (node (lf 95507501207548606221221916) (lf 108863664291910) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 140202699612375) (lf 8117450188125295378468) (lf 140202699612375) (lf 140202699612375)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3359079) (lf 2617319431) (lf 2617319431)) (node (lf 15503532199) (lf 9371810775139363586092) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 8117450172732132589576) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960547) (lf 1071964472044535876) (lf 7449960547) (lf 7449960547))) (node (node (lf 97316510998665) (lf 900827138327379996) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040468655) (lf 76971183071244) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 891789697402585100) (lf 14295916691) (lf 14295916691)) (lf 16980549813)) (node (node (lf 1286173) (lf 954873085252239432) (lf 1286173) (lf 1286173)) (node (lf 1466535) (lf 846773494955343920) (lf 1466535) (lf 1466535)) (node (lf 14832853147) (lf 7231916398394055458848) (lf 14832853147) (lf 14832853147)) (lf 8658083937)) (node (node (lf 53328528793625) (lf 1144019868133081152) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 135805658841168) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 999889285820432420) (lf 70925010313297) (lf 70925010313297)) (lf 3375413))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766245) (lf 8265096213702441074752) (lf 11342766245) (lf 11342766245)) (node (lf 1477224663142137864) (lf 8781650052977196253192) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 69826438324327) (lf 8781650099156684619868) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5704687645) (lf 878307491728326696) (lf 5704687645) (lf 5704687645)) (node (lf 4362477609) (lf 1112492472388780058) (lf 4362477609) (lf 4362477609)) (node (lf 14832804037) (lf 6936696432321592819738) (lf 14832804037) (lf 14832804037)) (lf 1693423836756623416)) (node (node (lf 51131384602653) (lf 1135024766928781398) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 1071955129416925232) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441861148) (lf 8117450185926272122912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326211)) (node (node (lf 123705863938193) (lf 9371954879332323426328) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325103) (lf 630578719991365640) (lf 12819325103) (lf 12819325103)) (node (lf 1035953273856082082) (lf 8117459201921619902512) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3309885)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 8265006121918684200988) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557171361) (lf 8117288043145546956808) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369543845) (lf 891816085681651772) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206988891270258698) (lf 107214464483380) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 26941055082509) (lf 135804450734131) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593524930) (lf 6493992581253686394892) (lf 119860593524930) (lf 119860593524930)) (lf 2056437)) (node (node (lf 1677910025) (lf 1135014320159031342) (lf 1677910025) (lf 1677910025)) (node (lf 417811) (lf 882803943993278496) (lf 417811) (lf 417811)) (node (lf 16711868617) (lf 846761397710192666) (lf 16711868617) (lf 16711868617)) (lf 14020102025499227619388)) (node (node (lf 990895282853224588) (lf 1008889889079164952) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9224227824150620029082) (lf 891820490371940420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 7305703376888051138596) (lf 69825498701911) (lf 69825498701911)) (lf 3227925))) (node (node (node (lf 4630618117) (lf 3293533) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 6641602578033813061672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 8117360100739585015816) (lf 1613893) (lf 1613893)) (node (lf 16711999657) (lf 8117459212916736180292) (lf 16711999657) (lf 16711999657))) (node (node (lf 95668115996806) (lf 878307490654584856) (lf 95668115996806) (lf 95668115996806)) (node (lf 12685025453) (lf 1112511162878771208) (lf 12685025453) (lf 12685025453)) (node (lf 1695943) (lf 7231970430594467725324) (lf 1695943) (lf 1695943)) (lf 8389566565)) (node (node (lf 85231410240267290920763402) (lf 1116999922454822970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 1112496871106445348) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117015867253129368) (lf 84670985928730) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1148555360443678942)) (node (node (lf 14966595743) (lf 1144008873016803372) (lf 14966595743) (lf 14966595743)) (node (lf 95509714830349899516968988) (lf 1071965570347876403) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8265145767599913156766) (lf 891802891542118436) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326241))) (node (node (node (lf 1122439) (lf 3539303) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 9371954891426951331886) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 891787498379329544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16913301708) (lf 108860241739846) (lf 16913301708) (lf 16913301708))) (node (node (lf 188435) (lf 1116999920441557020) (lf 188435) (lf 188435)) (node (lf 16040468655) (lf 1112510063635562508) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 891789700623810572) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351)) (node (node (lf 51129505521691) (lf 1035937878545055816) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023615) (lf 891811144321777712) (lf 2023615) (lf 2023615)) (node (lf 14698569883) (lf 8191147090228696973344) (lf 14698569883) (lf 14698569883)) (lf 70926889590881)) (node (node (lf 10625756950164884652056) (lf 1117015862554853472) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 16576938064) (lf 139100905971885) (lf 139100905971885)) (node (lf 12987084341976450695200) (lf 846773492338098224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408183))) (node (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879653541) (lf 9298167925027583557696) (lf 11879653541) (lf 11879653541)) (node (lf 1646791) (lf 6493947545257412608012) (lf 1646791) (lf 1646791)) (lf 139654017630382)) (node (node (lf 10182981059645553131524) (lf 1116999921246863400) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106114751783081) (lf 84667764465690) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 8117288053041151606810) (lf 1761367) (lf 1761367)) (lf 8389615723)) (node (node (lf 51131384569869) (lf 1117015865977405536) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 882808893070671932) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 891800692518862880) (lf 121510733455517) (lf 121510733455517)) (lf 3424519)) (node (node (lf 123708011454617) (lf 9371657643955939688476) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 630578723212591112) (lf 17114325167) (lf 17114325167)) (node (lf 1603345245797105732) (lf 990888681219424304) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3522881)))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 8265042150715703230492) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305118384) (lf 6493992579054663139336) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219110) (lf 891816088902877244) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552966797) (lf 116561319952468) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685025453) (lf 738665109102297096) (lf 12685025453) (lf 12685025453)) (node (lf 1810637) (lf 8117306059743079727116) (lf 1810637) (lf 1810637)) (lf 2023635)) (node (node (lf 31338296188937) (lf 900827139937992756) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466515) (lf 98417028759584) (lf 1466515) (lf 1466515)) (node (lf 15101239449) (lf 7305793443383040573466) (lf 15101239449) (lf 15101239449)) (lf 139105067049149)) (node (node (lf 52231030448159) (lf 864776900026302492) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064504365) (lf 135802840023108) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 792723702961012772) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 9371954888128416448552) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953940565910645915652) (lf 7305757404690416893960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369576617) (lf 990899676335702084) (lf 15369576617) (lf 15369576617))) (node (node (lf 113261375897734) (lf 1116999920173121560) (lf 113261375897734) (lf 113261375897734)) (node (lf 11611185293) (lf 135798813884424) (lf 11611185293) (lf 11611185293)) (node (lf 6510223439) (lf 8191201122429109239820) (lf 6510223439) (lf 6510223439)) (lf 7852564533)) (node (node (lf 102815008792731) (lf 954870336271843392) (lf 102815008792731) (lf 102815008792731)) (node (lf 417815) (lf 135800692539428) (lf 417815) (lf 417815)) (node (lf 6241869907) (lf 6936714450018637217824) (lf 6241869907) (lf 6241869907)) (lf 9408965512754617893054)) (node (node (lf 14966579355) (lf 1008905282241953844) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472891) (lf 120952453726259) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371950412022486253726) (lf 891802894763343908) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 8265096207105371308084) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 891787501600555016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138553767592108) (lf 999907977518104646) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 5570256915) (lf 900827138461597726) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 135799082319884) (lf 16040452263) (lf 16040452263)) (node (lf 5704933445) (lf 76974404534284) (lf 5704933445) (lf 5704933445)) (lf 2040055)) (node (node (lf 33537051025421) (lf 963886881576763476) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 96765009854512) (lf 3825639465) (lf 3825639465)) (node (lf 53332555817045) (lf 7305757417884556427296) (lf 53332555817045) (lf 53332555817045)) (lf 8658034753)) (node (node (lf 106113677910173) (lf 1144050654458658936) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 135805658988654) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 846773495559323696) (lf 15101321377) (lf 15101321377)) (lf 3522871))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416589993) (lf 9372081002112122585152) (lf 12416589993) (lf 12416589993)) (node (lf 13490495625) (lf 693631313797922828) (lf 13490495625) (lf 13490495625)) (lf 8657952849)) (node (node (lf 5838725143) (lf 878300894926897196) (lf 5838725143) (lf 5838725143)) (node (lf 97318390276241) (lf 990890334647713818) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248573974) (lf 7231862351899992031258) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114833147)) (node (node (lf 103914386186381) (lf 1135032463510175844) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 103362079621180) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218701) (lf 891800695740088352) (lf 139103322218701) (lf 139103322218701)) (lf 3227913)) (node (node (lf 8265006124671624773784) (lf 7822176177757792567324) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862583869) (lf 7305604282303086018568) (lf 70922862583869) (lf 70922862583869)) (node (lf 1876195) (lf 8191345257408394657840) (lf 1876195) (lf 1876195)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p32940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fdc0b58fbe9fef32340af8cf49feb0c8c6e247df86821fe43ef47a590fe1e927f9cff302c605bc67a4ff39b0205546984ff186e61072768c35900be0b6405f48319da220c2127c5390c9a093c32145eb8c9a192c2f5862c9fdf010413e823e9dfb10bc24c848100863bf27f6c3211f553ef62068fbc9fc315540df8fe09fd73fac6438c7902ae32f27f5cfeb02a605b468c4feb9ac605846774fe98efa1e2643f87889fcf10cc24b4fe5885e01242234fe3823601ba73fc31b1cfd216e4a1894d0e96252241ac83510b620027f0c1471fbf006c05c4fdd8e0a1cea7edc2db06b10e5e18d83f1072d3f5e7eb816b02aa05bc6404fd985ba39f27ebcfd702ee058c63a4fd7991e057c67b4fd5890a1c4c2e9856e9fa71c4c50d4fd186360e5a7e7c2dd05151e8e3d180f310fa1e4a7e6c20d051d214e43b88529f9705c40ba8cd89f93132c3554fc7881a389a433c8670d253f1600d814c9f87007411c4f9985ba3e627e0c4091b0d3efe0aa8c7e9f7b233424b4f5f85ba3d7a7ddcf61102d3ee60c880a28f2b1df403bc87f0f2901d603b800100e93ede1aa841c9f6b1e343da81da9f6703dc7d8c86f0f2d3ebe43a88429f5b1e8c43e87fa904f21dc4134fab841a08ea7d4c435092d3e9e0ea8fa58f4621f43d84fa380ae030405d4fa185ba19ea78cc5491e313e7e02b803f018202127cec1db103a1ede3f987b69f37101c0ec4f998522007405f4f9787020a427cac42f008611fc2234f939f2239542588e529f2312ac2548e5c9f1f0c8411e4f8d81b203c27c5c553092d3e2601184969f0f0e041474f858aaa05227c1c7350b75231646281e311993e0636686aa9ec701147b14f7f892e3df621a86aa9ef70c8c1db4f798a92125a7bbc20d05113dd608d806c9edb05e47b680a28fd321fc3f44f7386ea10727b8c5c50add3dbe1b9841e9edb123c0a34f6b803a0a427b4c01502951fb642d87ec8f231fcc3c84f6789de16227b2c01d01753d8e15380a88f6b216c3da4f6190fe20c27afc291004a125a7a5c0c31e963d7600980b89eb715242dd4f59817a02fc7abc05701a53d5616e8eb89ea7015c06080b89ea303fc3b84f4f80ae031c05c4f4d8aaa051a7a5c4a101863d260c380a29e8f00ac04a4f458dca1b842df4f438dca1b842da4f41838a0fdc05f4f3f81aa08340134f3d8c4e19e2102c18904093cee16b80ba9e0302543c3887d0f4605647804f39836e3cba379c6f30d55110623e86f50a7211043214f37805601c277dc1531e42036477d47a990b61ea279ac31f063a009a799c265044d3cc6313847308bd3cbe16e80be9e5b0b7405d47cd907e1f32795c1b70b6d3ca640e8839098612142b64ef7806e3bda793c0151e4b128c0544f23893e125a790c08d006605940494e77836206d41ac45bd848e39da224c049089116e62de84930b713c7e38286e10b4e1cda765c6e107e63b2a39dc6e10e753c7618c836f06653c6e64281611aa93c662ee858c9027204c2444f178ffa205a78ac0371e270254788c4c31e1f1e443f9881c9e1b0fb420f4f0b812a1e2c038877f90de1dfa784c16d1a190e161898384910f22244434f0786aa1092782c1f108453c0e0f684229e03036409c4eff9dea02523fec87f0ff93bf627784449df704e477cce870f0d3bde049843b1deb1e443f988049de720ec43e8814910b1b6c73b47f78fee1fe444247e191121f82778c35502613bbe2ff86aa9ddb03fc26284fc9dd70f6432d4ee98256020a773c5050b6d3b9609581fe9dc713ac35547d18dae0d8c3e8482387ee19e23b8c6d70d663a0c376877110453b8636783349dbf05d46404edd8dc21bfc39b47e386320f341b586cf06651dc6444887087071dc43f183828f8f218c3e3487590ee21d219bc319066d3b6e18c836b06653b661b486d706221ad410f87d18dda0c9c3e888729daf057463a4ed583ae3b4e3c48ed190fe1eca767c6cf0e513b361f684248f4321dc3d048659052215643188548eeb1dd443286928fa3220c3e84ecb8e0e1cea3eac7750faa0d02427c889109d218643188609d931a941ac4ec78da60cd2762c4830256021a554c46715513b0e18d86e10e0e1aaa198c31906610cd618c83349d831be41c1c31307053afe44488229d7b1bfc39c4ebb97de2fac2338bec9d7308341454eb79d6a03ca12dc20b04b53ad6400879990b61e62213c54f028d0cbe18c832e8847109c1a284229d67061c758c04701453abe1f6873a9d5b141422e4eab857e128c02280a48fff21bc3ff4e7b86a6107a27fc6dd09fd1f660238e7a858f0b1c3e5c3410f9621dc3ec445f8862117a754c047093a0292158c2b101493a9e05c80bb010a020c08783f5049f0de41274ea5859e19e23b5c0950f161dac3ff843c9d4715bc750c78d1d3f216c41a4e9d90061f0641f87c09d3715443554e998aaa125a04ac08d01293a5e01e826508d23a5602880709d270b3405d4e9185020212747c37508493a3627d8693104a220c433480790fa201a13ac27501093a2e08d81d69d1309f40424e8187f21bfc740412382460d62743c87d0f453a163c587bd90de1ef2741c4c509f53a0637085ad0e75093e371824f06b139fe1f98707072d39f625e80be9cf7127422342578dc219cc12b862c9cf309fc1388358881f018c231435d86ba0e6c2074e778bca187a374c6d70dd1) (ReplayFast.packedGroup 6 0x1aaa847c0bb03ba02fa846c37f029e00ac04c878b0efe1e1c7438e971b4a3ae410682db051e423c8468e20a133426484dd0251c2d1cfe1f987070e7d42661bf814f188200ac04c878b0ffe11a421d843d0be2196c24f84e31c413bbe3048eeea12f424421e47b98bf220443dc50958916196a844c0cb21111de642a8778a12702e402e8358a10f1c342b8437f85260dfc2519087007e0334052508786fe05e468b80d9011e061c71084a30526053c62090871b4a424c70684e30436385c21880c3096e3a0c0528497002e0434147476f9fa21c0c32e421b805a11a43b7843b043620043cc80f6a1270dfc14980c31d5142462f8865a8edf10a402884690ede201421d508786fe41b60618eaa86ff2df45c0906d06fe015c06380411d720b6c16c812320c541b665d82931b4a0a5c6eb82cd01960a2c00e9087016d0dfe6208cbb20da383401b8293029e024c75c820d0f0e1e2c16d828f1d0e1ffc8468e21211e385c25b80611c423ae416c82db197600dc5be8b81032a138c0d5839508763a0c23281ed03d2117422f85030a12189435583590de209ec195837ea11f053c01b80930f161ffc2349064a11b0e040a7817d1a2e3f4473f80d9026e1c2409e81990a8e388c2ee908b897616ea844cf9105ae421e0ef83088cc3127c13b860d0cc20c3411b87211db5421627684f30d55420e2a1813c825314f42b641238252048a840c80520ff1e44049507d88ca3ba283dc4530876201c3fd5079806e11a47ff8221087941de02090758c1a08e2839c60d0cb541c61f78fd0a0df1b34394506d852641a2835c8070ef541a624d90678c16196a832c4e30875416e82d9060a0c709f4040506181b2057409c410d8e120e5a084c35902120434013505f8bc2163282ec6d109e9416e7d69036a0b3006c04150578c4e116a82ac447088a180627686d10c021aaa74cc4b91d31414e29d853d092e12e47115035a06a15b2828c4d908fe1112827c48101053e1e1038f869f2f081c7cb504da04210f2825c0d9027141264038452a08f11a421d504582560222821c5430a7a345c4158e22a08320bc2b64eb1893a3ac27ccc20f1f3140fe2ef85b6911312ec25b8e231c2e14f4444503d8a7a204a81dc543027540e600b828aa06f138c21f44dd89ba13e406d84c8a06b1714713503382e6025a818c72d1c4d40be2a1902d81b204f2815cc411fc300ac0494fd5896a3cf27d0c54710c53e663018f938c4617ba7c8c0cb05ae12f405e4f83843a1d923fbc1ab1106345a38cc7f70e313cc625b8061017d3c0601980949df716645164ef784fa021a776c47708bd3ab6313845e9d4f01843f94e83896e018405c48898856122243bc4b310ed220e0cc81b710c6151c711487f870221f625e8f98841308243dc48778a923b9a437c2cd017d21b618d8f7e90d7015c7534869811a3bda433c08f1df51dae01b876a90c700cc78047d18d6a1f4242cc16f1fa9212e25c8f8290931b7477645bd8db616f2422c4b31d59188636d86208c3f1b6c30f443b885210ea21fc429087d10f6214843c870f0c4c1c344fb8dba13ea41fc6dd1d051bbe36b86ee8dd71b5c37546ed8dae1bb227ec6dd09f91cbe36c872e826f023c09b413d811e04f209dc08f02751146215845088af10ac22b44558856115209cc08f02710c9e188832688a710ac229435d87c20d72049c08d0125025e04680968133023404c47f98ff23e4a41dc4bd1f4120ae25d8fe08ff3129c7c847f3896a3cc23f3c7f90fcd1dde43b87768edf1fcc3b747f18fe61fc23d5c7f30f551e6e3f9879a8ecf21fc3b347bb90fe1eea3b6c8450ed9207e422882a901f2114407420990c60822408c8631095202e44188668fdf220c4244055911201523d6c8890f591f7641f87ee8d8321bc360476990de1da23edc86f1015122643e84888ecb21f43b247d790fa20ea360c86d0d811a4e43586928f7321a4349465390b2194a264c81f09911226408848886831f741a047798fb60d023b9c7d7068108263dc820880ab1dcc02a47778eee01523b6c77900a900463b680108ecf1d9c008476f8ede00423b4c76900211d963b28010a053010c2234ebd8dc23af2224c42f08913abe3708eae88c710c4231445b8862116a207c431081d1cde37087368e7f1b8439f47398dc21ce226bc43309ad111621784448e7b1b8439e433386320cca316c6e30c591186218846088bb10c422e45ef886a17ba221c42f0885112e217844a888f10bc223450b8dca142a7fec4bd1ff93ae61548eb88fb310bc3ec502789b21622812c0cb2047018425b8e929e030234780429d853a3ae2810c7fd0ef93d9e2f08f66a03f12d424b4ff98a9a3fe27b3c4991ecd40762598ee68f2f21bc3cb80f2a037122c2498588a033032c0d584270402006c0708413083602dc80bc2d106b1183e300860f0d55405624c842f09de112a809c29d059a3ae2808c4bb0a9217747954217842e03c2807c4bd1d493cee25e8f3aa01b0344801c4832005402e381828ea01303348044f4989423d22804c4a1030e401e01f80a28f0b1fcc3c24eb389323aca802c17d084d400e095808b85020226044801301154006167828a9fff014479b423f84f60d6211bc23f002e08da797c42700363cba7fec05f05be02ea7fdc1b906b13fe62a586aa9f273e4c25684af1cd13fde14183589f7f)) (q (ReplayFast.packedGroup 6 0x388c2e3853d0ada136489a45158236065c4f18515143d44e625885a0a26f3834214902b215e32ea89ac613089140ae65d808b1ac205947108cbb188244648158e1700c212dc22e84f708622114711802b01261e1c3eb87f71c4a16943308d168fcf022c6b08cbb0f9f066c2a388668d271f9c3494401823603c403a835f064e1f3c3e987d50f8e067c134840103a944ce0cd90df8a8e04e22d2c4b1011635840cd854720621692815ce2121be40aa10bc2170ec940ae65d808b1ac20594028902a86ff05941bf513188aa115c25684faa25b44b4706512f80ba017c1ac512da1d232ea894c359037a0e4c0a64ffb837a3fea88cd129223144ae25b84311e4544a6620808b1ac232ec0b28cbb00a21194815437f86fe024a893cfa503ad44961c983950e71407e218901ea247182c221406580ca0d62890c0d901e5447e21a90c0a23b140426b511b8236263a88cc4771c2d445e86c8092a22b1e24790502b81163584033802b20560dfe3c5877f1fc5022e1bf808b0946441a889c4a32211444630587d8a21f0a2c00b80a8a21b00fc06680a2a217128c7b15109855e02a2883c0c3090f0abc053408b890e04ac04551059dea40da881c7990f1943f67d887a683f70a5c04a408b890e43f41bf8b7d1702022c02b80c701120a0c13981faa203189487fc2130bdd3e0e7c180f68117034404550fd8906121a831c04120c543ee381839683f739dc05b81fb21f30fa420f50f7836e12ec7a750f5818e12f47fe8e771e9d43ce06380571e5b12f479650e1812a436677a843ca1af197424b870d0a7615c285ec6d3066d27fe10f89fea06b0a8c80048838c3219e2337c70d0ad519862a78f22890f32ec620802b0cde220c71084871c2e10c425b80610cc238347c0c8451c4614f40b984e301261e3474f90348cc32df45c08f80890f220c71086611bae121c706888988d242f2243c08d0936182c7f284431b4a136414b903302e61e1c3c68e9f090e22248764487894a121a441c37f16fa2e0424f8883086212dc030845f0c4a17847918ff90e4213c42c850b79ff2125a441c6611bae00ac1bf8b7d1702385c02890df21c238348598da50c1a426c71284af216e220c24a854f21ad42de257805106fe2df45c0849311071784441509b897a410e30690d88cc3426c3308e21005642dc7068469208542de24d860b216d19868128e170856014486f90e10cc23832878c2dd052143be2f8843ca1db10bc24d8496a1d71b0c39450e9885242ba873c2a30cb53f9624d8fe4a1cb18942f750e3804208e27f2c6171fc942c614b826521623ffa86fc49f08d2437c70650e1893e437e30584ef088543761b88332a1b713dc229466f88ee19ba86ccf992181435e1548eb9041a3c8c14782db0a9a3f4286ac2a90471434e2a6854f1fa143467a38fe91e6d433e151828aa173127c30a8607217143360d580bea193155c355466f997631040158b7d1702385c23e8e0d0cde43248658dd7052e3a5c7f48094a197032c7c882d71ffa06d40d88e771cf2106c18550c99b4a431e16e8eb8a18b1794123861f0d7a430e42887ef0bf1430624f8657217f1c847f3c71b1ff23f9c355466f9c2e11943378e21217b10ac8575043a0861fec8324f6585263bee1668f65051519be70b80510856119401586611bae19bc8598da48cdf2e045be837f0bc242ec70b8e25095e1194441853b0a92153c7118d17093e12bc215808d01b20564434809309b21e1c2c88e87100e122409c845308aa19bc76e8efa9107127c2c685890e421c6c26c84eb08761aac3fd820f100e17bc30c84548cc32e045be837f0bc242ec24f802b011a032c80c8d1701b205643308da52156220c04c81fd0f0e1e2c08a87650efe1ffc0398219087942ee24f86090bfe42e67fc858d0b121c6c77150b7a156410c3c39032a087032c743837f20860a8c166828d05160e0400e80b7033206ac68b81610275412e0ac904a8cc30acc33050b58566196a859c2971d2e42c67f48f46a15f05cc2718868a15b1ff43bf9079a0f23d1a855c2930cb5414e154865aa02b012430b901486ff414c1bf90a9894600fc06690a1855e0292756c4bd1ea518062178447088a180424b47f7896a3ab21bfccbb06fe428482980c70fee3a0a853c4e301e542961518281060d42868298057214a414c70b80c700ae42847068cbb006e0dfc0a7809902561e3474f8787011a2df45c08e25095e429c044828104e60a0c73b8f4f016e0b6c8558487215142ae27190a99c42178420f8202a14f120c82950778552083413e9076a14b12f416e908ea147126c85150a1a0a6126c85090a38c1640a2850c47f20a5427e1519068a0a7414c25181790186422615780a5002e1dbe145828f05b61dba833c4a3055e419a300c5530c01414e6208cbb21120a8c1548dd71b4a414c70b84b700c2423c16e9099a13e38927c0c431093611cc305849708be117422186570c4a132c3808f80a0a70dfc0a7802b01321e3474f878b0efe1e1c132808d1d2e3ffc7068465085e126c305844309b213bc71090531c4a12bc2438497111314ec84c44878976222471184872069414e8299099a10e195a846c70d0cad422665d90691c1a42648448e17096a0b74030908e9e7b12d41678f3ca1133104844908d1bad426665d90691c1a389484c8dd7213f1a04713509d8e02) (ReplayFast.packedGroup 6 0x14f42e38129096220bc3eb90310b3d44ee271803b20ca44a640088050f321e14027c04f01e53cbe01d805108d244a2026cf2f096e10c41058e21094201345bfcd1716f7153c24b440188ee1fda027c00700dd01367978061096e38840458d6101b2013c2008e23226e1e9c743877f1f621ec402684650fed1006218820b09423de2027c0d91e5e018425b808b1ac2389489d8e23226e1e9c74387a50efe3ec43d8883d009a119422e84f70b4901367c08e0d0076022c6b08c41023603cc2738f2f00c212dc1058b7b16fe01bc03a804d009e10046ebc2651bae0b3406280baa2773cbc896c0611f8f10c423b88449e5f385c1058e211f8e388c25d912d227606040df8f2ea277385c0458d611f023834620846900a200ec7f1877d0ffa01dc105811b0852345c04780d90ece03c41038321087a17c410e8da5057e08f27e3c08b1ac23e047068c4108d2014401d8fe30f021ed43be87fd0f4a082c250811b226e345c0c0854f014603146eb8fc72273162426c843a9f8f022c6b085c11f8e076a89bc0d9226544b662080511f023834234808b1ac200ec7f1877b100e3894257845309ee1df403b8e21041612ec2a4912d1a2e06040df81490b7e0fce38383f30e7144b671085490976082c250808b1ac2310408d8f811c1a00ec06c80f309b2176c2c385b70b6a071475e51299fc6428e81090658076419284cc4bb037e3d4a814c47f21453ea62ac85570c1d3e06833820a9ecb13bc2388444819f033c7acc2a101493cfe023849d09de11f42224cbb81b2022c6b0877d0f4a44cc25d8e22841732ec0458d6102ca082a50fc623218127e62ed858690db127c32d47e79ef2388a224ce872265082e65d820b006a112402b808b1ac22df45c087e71e7e3e0450f8dd7052e024c3c5878d1f621ffc74f886d1c42065c27190370252388c0df8555017e051c0a482db01aa038414380f71fee088c4fc486d8a9e3c8c00c84330046127c7d48f6510da02bc0a68395050e1aac39086090cbd21b62a78f23004a10cc24f8f5905220e5409f886d0e4213c42c74a1f8892015c50f4f8197022df422487e71e7e38347c086049f5704540434605808610bc24d9029088a18147d590849e7f3cfc25e90989fef09cc7fb5051825e049c1ac502b825e049c7ed4f658906015c0418085025e049c1398fdb06b206f405b4f3f8892375c437c0c920551f9e65d820b006a022c6b08d17031a0364894886f1c1a1f9c710854309c63d9404c88630f161e347d88e9f1e7d3d96105844919760a5c6eb80c91ec91f9e3f38e2316fa2e047bfc549093e176c2c4858d09e213ac38d8f7e90df44a489680d90892022c6b08b7d1702010c4378e210936414482086011c4541062a191330b8e3a1c82051299976022c6b084bb0f9e388a852c19b10cd40ae16690a4a02f15247914fed896212227dec2d3016d180e05c9017017509d63cd8838841736948158e0d225a09d465d8037089236940208057011635840b28f210f163ec43ff820b1c42138c81b85f104fa021c08a8fed01f1082e65d84491b4a00dc020805704fa021c08a8127025e082a199c4391289082e224827d0a9e022c6b08cbb1e421e2c7d881650082015c5be8b810c063ef410580270476124424683331fb613c436780bf052204fc2c746038892010402b8b7d1702180c30891370416009c2199128a26f008407291298d560e547ed829084172df45c0820b22513ef601080d504760c8407842759b4a44b48158e0d197600dc0458d611a2e054c049878d1d3e1e2c7d887871d0e036413a8e210a86138c8308f3f8ada073c07942758116358468b8cbb02a600dc04987871d0e03648998e23031a3cfc22482751bae152424f8e2708463ef289ac2df05c20d6286ac20d21a93cfe224804100ae022c6b084910976388c79f9132a25b120c2244fdb85b23f6a88cc1c3038a0d6280bc3f5202d09d60208057019209d2815cf811fc904a62e381289f57156424b4f8188fe112250fc0c91d2521be77e84488fe71e4404a45158f163f82224ccbb188200ac0458d61223240ac0b680930f0e1f5c28a84491c1a11a470b8431096e0184422845d143e1fdc71184f7033238942e3853d227111262248cbb188200ac0458d61205605b404987870fae4464217886f1c2e12dc030884508ba388c27b85c70a7a287c0cc85a109621fcc7124a1f80c212dc0458e83017e0b34069486f8856014450f8cbb0056022c6b0816d01261e343da878b1f621dfc3c3855d011a2df45c0811b032e01b413282171bae03547c08147028a123c38490550926004c4374f81811635840cc81bf03ae171c7114a1f997600ac0458d6102da024c3c58fb10efe1e1c0468d1700a210ac08d80d9042e01b228acc41223240ac8968cbb011635840b6855d085e287c70b84b700c2211422e8e230b8e145250fccbb0056022c6b0816d01261e2c3bf80511fc5112665d8c41205636942248e0d0852287c0308e1708d242ba50fcda50892383465d8c41005640ac88c8a1f08d2385c2188f80943f369422491368c270d6437a864c889332ec620808b1ac240ac0b691190c2601842248e168c2740ac65d8c410056022c6b0816d01264464217878d1d3e287c224c049197600ac0458d6101261e2c7d8877f00a2184c22484d9023603e4036832104ba3eaa50fce17108a))) (q (q (ReplayFast.packedGroup 6 0x1ce039879501e149060da8e78a47f20643bf8fe287671c4c1d9523d8a86218a102c419040948ee2508181200d48e607081a9028d48de1b6832ea46b05bc7cd523380c21fda918c1610271484615e9210a45f185430386aaa45b12ec05c41e5817e079405d522b895612a47255229891e196a913c31307ca1f7a912c38d051947662ac839123b1488e1548fcca44319443dc521f893e452c7ee8496a43b183481cc4a3057e196a706c0c5059a383481c80a49c1b122c706521b89460b04053521982d6026290bc03108da10ea90ac0370875484e23e84ef238d4846106838d051d483e0288454a04f053c813520d8e4e0632905c43b241320d42b552078c1a1962902c16d20ff15bc83f8838a407464c04c5201836e3a0a8ffc43108e221128fecef9012547ee73c835923f3105418251f7a326025a8fac0ff107d01960318064a3e7127422251f1837e0532127c46d0099041e29c852f020e093c326834500f604c28f7c549096616d27b7c3031edd47b60af8a16a27b44f403751eb80a211a403751e9895e114a8f3c81b098547961f581c706921082788cf110125478e08d81daa3c303ac8dc51df82a6459a8eec061096e117282bc4b520ad476e1ba8420a3b33e240a551d788da130a8eac32313393bc61ba8ef10841474e1808422a3a312648e7c043089547360b88092a39705c48e4c29b0131471e24c8442a38b12840c380a6a38716b48e0c3f90e7946fe250818b015146f606c8033236346c409e51bb86462cc2826c031209a46e2080c1050202009a8dcc46d006201ba8dbc03701291ea63d4881aa36b17fc7fc5117806e445a085c10b004d46ce18e82131ff146c63d4878d013146be1fa83f1052146b62788ff8a35700ec21d51a98fc222028d3c0371dfe10ea8d2c49323471b8c3708674a343123c0548017051d467e214817110d11dae214876a88b3142c22c8538a33b05ec8b9519b80c221128ccc05b0256465e01f80cd010546560b9916d23273a842b65191a2ea119c8c7c8170ffa41922c8c78b0f121ffc40b843b098613642e0858b8b16123c2c8518d806e44fa8c5c083010a093482851899d3e15ca067c03f019d0ad60c582b5014d461e1668419061146162aa81af0b6d460e81780f7074615c2830c54320c14606157828ea2ff12f47a7517d906a15c23f8c7f1107145ee3d58838a2f310ec8bbc8350ad945d62338f80a2e7123c1c69171829645be010828ea2db00cc0b98092a2d70144229516982c2459e01b8092819f128c0674fa3897a3e8a358c6b10dd1459637f91638b523aba128c0271e6a09441ac516181f6073c09047018e02125a8afc2e1036a02f28aec47b00b61fda8adc467098545662178499092d455e25081870b111ad635a86ec9fa30f9c7e8515583e20f2c210515380c212dc05d51518d9e1c0c7e8834507de3ae4198514f827e0e5a779cef30b3d453637f873a9ee314f47b8514b8a9212e424b4e8d82da3a347c050a1852602627aec70d0cb9217e25d81b71eb9214e0bc90a085630114158468f8d0e217c42988270c3e1a3c27d511fa23e125a270c0510a7a13823e9c7c70fa51f1613487c50bf1452606581b70405451e0be9018a28b05f42a785888f8b1fbc3e24fe3805a3f8a8a1d1411e1e3e028a0c02b227f05b4049513d903a130a89cc12d024a0d62850c1af03f9422e0b085430ad940c636f86449f7712ec0db80b89f031744261481d8f0a20727a9c05106ff00ac1bf4e9d8fb62062746cf0f012538867dd85729ac312ec2db4d5f894e12a42558d5f1c3a375470d8d17836e3e42243c1b72115082e74e843c8117006c043404d809a082c0458d61090e12847464487809a053c10584870116358402681511a2e05a4710814f1ea60054213854f003202c47914f53809a053c884820a9df712cc24b4e8d82d23882712c0c12141388e3818fd09c2f128c8504e0d818a0a8477d4b81838602e25bec00700d91f9e2a985510c1d14fe284845c89c3150429f803108d2114c03780fd087610f4229845509c2179474645a589060222026c20b16fa2e04026803f0fce119402b80c1010a020c0938ff71c1a122c2d24e0d9ea60fd47d14dd784fa08ea435c479096e016c22f886b08b9369602d843108f221123f3c20b009a00fc7c08e0d011635843f380c12132388c65d8e21094206040514cbb89c6419441a812898830abc1454b7f807e42823f3c20b0fce12842d2c20b009a030401f85a501491f9e105804d0182345c06c803f1f0238340458e21032241942a180a30ff6122c7438f53033204e22d2c2af041501363f39031009a00641058e21094231047c08e0d08d2385c25b8b7f206201340098f811c1a31042348e1708ca12dc22e84f70fee389400c88451c46022c6b091370f4a20f42d247e7841640c402680191c4212843f38e17096e2dfc3f38e17096e082c818804d008a3694009808b1ac2310408d8cbb1c4644dc3d3877f1bae01d265dc7e71c2e40c402680131f8d1f9e818804d002a082c71084a101163584620811b1f02383401d80511fc61df43c087fd0f6a1f9c68b81810a9e109c0cc81d70b8244e23f3c77d0f4a082c818804d00323884250808b1ac232ec89b87e6a27716843eb882ea0633e0470684e301163584620811b1e5e385c21884b700c244ec232845d09ee21143fb8e231c4a) (ReplayFast.packedGroup 6 0x40a470a41b580ae031c774412f836a3fda064c09b189203246ef915d215d032604d8c490192015c6618465172a2e441408481011238542338e1f025e049c7064481808612047484cc3998635a404d8c49201a377c3418e33198635a404d90f31891330e88a8e2d238a330c04d8c491e421e2440b92811f0238c42538da8a22b4714661911500323c843c4849f102e4a0471885490976125a88ad1151bbe026c6248281090603249225115893e47146618b9517224a1470a9115102e4a043418e311c66152425c8165222e17c488f5115a38a4454661528581363bf462447a9a5021ea494e51c5a38a026c62491e1807e385a8e2c09b01823122857c6831c6536a66d28e1e9a3b051c300c4930171026e68e8cc3013635a425186011c2a42bc71684e301863aac6d4804d08da485c40287ff0f0a20649518e3124023eec70f80131d2e4a1405250af9a3a330c04d8d692033030c15791c49a3b180470a8d1d08da389a68ec1171c4d2e4e7f480748aeb15d424b4b8f80a2478208bc09b1ad2045c02580511c3e2e3c8128dde971f1a0c2008e328ca705640494243a156025208bd0191a3a4a543008e15011a026c6b4803108522e3c5c98159215e03648b388691c5a1e1c3c586bd09be3a1c40387650efe17a48dc8071023a045c10c824325424a947188547209604f424486fd244e488432952a5a02213dc28284531c3d4a8e25485c3098540663008e15013635a421490af1c5a17842a7809b1ad205f45ca8b91035640640a38ddf00361a0c7ec8e32a52b180470a809b1ad200c4214843d222e20140a787910f0a02540388159215e347471685e125294a8625484a71c62387c94fc50520214a563008e15085242bc716809b1ad22e545c882eb2032377a04dc6011c2a0134236809b19864a541bf529b8a0a11dc82b529980c21002940c4a925014a560288e1f0096180470a804d08da4a6c3c488172532172c94a529b81363c846615299898612a494acfc71c61437636490dca4a314f42b74f7d856641ca773c497043b10cc7be409b9c4e180470a846d253238b425092510b82172c7188549013634740c0858909b2485c40287851fc6014470f84bb037e3b9a04dc11b0c02385401880d902a2026c26c8eb7242d026e3008e1508da4a6471684a124a2172c718815101b2023c08d85490b8200c4214858925363f8c3bd8781209a1d943be8799252a03c404d821d014a01146d452958c0238542368031085201dc3fe80f1087a1d9c10e9294a53701447bc8e1ea4a3180470a925123ae205c40c877f0f4a4a6471684a108da3f8c0288e1f096e3de4718929b0a9e347494ec151226d4a6e21884a1092d27ae07789ea9ef310c425b8f78a4a34a6471684a1094a12a42538e3124a2387a94cc6010f36385294bc48509851e6e2e8846d0062138c08d81691e521e143cd804ea52b0a9c6d4528f823644860a89120a50f01848ff485f885614f425684888fb317c422146018c1601349458e2d10be180470f84a7250e0144016807104ba11f43ec8cc322da1e1c40386470c32483a42fc60b10be484c716485fa50e180470f92951c66182c02684a7251e35a43bf88190936130c34185c31bbe38c423e84470196217a94ad2870c02387c02684a70ef6201c90786190efe206424d8b9517224a5471684c30b8638c425c86750e6243b43f3865708fa41bc2215295972a2e4425e9159252715342a5860f24254a462a7817d1ecd4a3e253877f10323e049458e2ca51b01447f1528b8c16484a943c6011c3e11ac71351e78a7a15c2300c4b7250e330c02391e70c014a1615c8ddea3cf126c232860b088d18069438cc3008e3d94716804d250a126c2178b95172211c422284d92516125c300853b1c6215b42548e9f23cd4a2e9438cc31eca38b40a78eb102d2030c6b45287809a3d94716928508e24a1c00991ff1c6214f48ca928989b2471a943c49b085e111426c84970a764652942c49b172a2e442e18e3108e247fc0098600a38f126c23891229ecb13bc239860b238d050e24c8f64813717c40a7809b0302347404780d90eca03c41038321043a08f46d4410d82860432941c05b1dd14a062e584c2a4ff011c27791f2a12f128c15790969fdb14f47f6527d852e02620f0c1e123b549ee0b98171188549e628385b69fd71cf476583ed07b50a76167829c9faf3f5c7f5486190c21a1a375c06b04d91abe35786eaa4ef0914134527586d60cc63678330a4e70fdc39e4e859d0a08ba918c54324623be404b45158ed21452938c5f1222d49be1f58420a4db0dc43648330a4d70ed43f6c7ed0f193b6e36a8edaa4d3440c04c52678e4e1972932c6d50b0d498e45180269e1b0ddc786518b835605e47b680a30036122c05c4fa387ea462a1bcc37906b10ca61e7842284f30b747d1423580820ca413c8234a4c30aac8df525f806a07ea92ec7250d55496e0a98092a4b301ac0e78a6aa4af0d647ed8389051103ee06e80fb027149560308026a4a70ca413d8234a4a310c47bc42bb808a0aec054524fa0d63f8a926c05108d63f8a925c1691d150ece20483b2a4930de41424f7584ca3dd2923c4b700c23a0c22e819909ee16827a5c4bb036e3d2a1b7c36f065d47be28291ee9c1b12dc30142a185423832922c0570109466e218919aa487445440b4fc380263f0a3cac4af241d)) (q (ReplayFast.packedGroup 6 0xce419f8429011a0c5c3c387650eda10e426c8789102e1f7457b849f06262c74386871b0e420ed4187814f098617042c44b2f85462d6a58ec055052600dc04a878f0f820aa457e8b0522292a561518b4a861f0c3c25284a7092e10c454a821c960b127c3e44afd85462cba3e4c5f10cad1db601b80950f161ffc3c787c1234e485c21f84670eda1f24426826d044e17e257bcaf7155a2e0a4f4cb1d13d2013257bcb630546015255cc1990e56168a556c2ad00a92a7e2a7905e93d300dc55c47ed81321fb41d747af862e0c4c01b804d155a0a6487b8bc50f5e2bdc0af854723611ebe18b8311006e4a540b8926901ed1dde0be81ab1fbe109a105c20d16d106965998e1f160901561058a9f0be22f2c5a08afd03922a7c2f8820b067e0ce418b833d06760c541888037085202345a281fb171611b42339265053202543c3878b0eca3ec43bb80550f5e1e7409081a5177e057c07841a5839204cc0d581a5146227a43698f1c976f15648644b41a38a2d0257eca9f15fa17c41058037168a07ec9328299012a1e3c3ee8bb6971707ec01b843d100a1e4404a868305322e2c7aa8b3295fb471457e4bcb96b607ec3068b38977f18345734afd84162d0457e4bb79c3e18345824b458be22d2c922860d165d2d0654f820b16822d142f881fb215e4ab25a0ca9f0be2082c5b181fb242242bc5a04b69851e41c41454ae9847a454432f491b893e0c5c189803716962edc574815f01261e1c7438137027a066429d854716d212ec48d4bb782fa153c0b892851f652e0e857803717060a6404a878f0fba0c4c1888171075e10245ed4b63a15e2d8a5a2cae921062d8a592c49f24cd2c46247865e953f082c32c870d153e21b48578b1095fb42bc57e4b1186260c4401b8b8324d62d8a581c17107692bf601b8b8316c62c9455cc2991c3e1fb404a4a9f8cb21c9c54f820b215e19643938b630d0a2f6a54fd0af177d2a6e28186aa953312ec0db80bc952f12ec05f4a938916197a548ce77212519b6372810f06b10f363719030845b0dac937420b859a0a2c00e828d041602dc05d830706120fac245827f255219743818fd103561082105cab920260b3443780cb045a082c54f8b39160a2ccc23684ab02d6450c88b8b410be221b2105c2cd051600748098ab9019608b4146886f1522082c18283cd0be249145888aa308da059488b43cd8cc60c4432d86590916127c38183cd017e3f448a781bf0e7e19b45498b1102ee2c92549c16b02da2e0a548cb1d23f60132105c25d059a404c55c80cb045a21bc01b8a910be24914105846d15452a4655c84ab059a404c065822d05160074146886f061e196c32c848b093e1c0c05f83f1072e06e473c8a9115262a5c2369142845b0a34437922519860e3c54d85f115fa0c1412e822d16062ce2116c315062200dc54c822d163a2bdc3e081530f1e024a57ec66306220efc1de83b90e721974336849f15f92c0e54f8b0515ce11b40a991169537198c32c8ebd16052a6618a8311006e08b410587c108da1e3c54d925b15312c0e188865b0cb2127c1e083c70cda2bf657e8ae121062c92336ca130cda282257ec16d02a62bf2105c3150622082a55cc2cd051600744378317062a00dc214808d16063cec811830715722f2c5db825d08da01447ff87650ef52c0e80980cb16062f645a28b27171647ee0b5927497b30b34145801d051a20ec73e8e7f037e3b2a581c2cd061e48948fd8b03210647145ec51fb859a330c1458211003a0a3425e91a3107639f48fd81c31d954ac63198304a55f127c39381891e31082e105822ca55b18345a052ab887a3c5e78b92a2a5530b3432e828d077e0c2293ac03701261e3c3ee831306220a6c92283b524b317c4918c70d0cb107360e69258a0ab11f482a505b8076416a7f5cedd1fd548660b09230a2eb129c8ba504d88da41328dec159237941060ab904089bb10ac26e4e33807638ca716c02f1c59473601d91cca2ab00ac90c44c986d64552216c42d099140de01d90369ebf12f47af47d186221f42661c2ad198531262518c4883c30fac0f0518b8186462a15ac4a1056945461e091508d6b0d8c35a515f897a457a88ec551223940be0ae902e9e8312ec7a043cd879a49d28f9c04723e507ee01b81faa54f3c5c21e5073893e41ca922c0370536491404a52658c1a2cca48dc5dd093e0c4c18890170b7639fc911891b066e1c8493252a582a6057c58852a1896610c480b526ba39a05c414c926aa52b05f42a7928589b217842c44fb3806e0c5c1888fb322cd36a63938da8a4cf1c9c32f41fb83f60a5c922c78f0f8244528e2c49f24cd46e629e85a0a2df0e348b781449c3f0a6470f484588622112841c16122d23be418b83132105208e4118674a15f00dc18b831122da138c8575105806e44148b65115862a0c4401a822ea15f05cc7d9cfb30f15409e90a902722cd3cce21488689d2311fc7f240118f320042719c3170622138c07b4e31823603c2716c31506223cca713c315062200d41134e1f86260c440b58407075d385602891b89c1b463c7c04ddf894e11ac90749f98a9227e26d4c54f0306163a65dc169197535a60d7855502f6051a661c3890519312616080a4972b171c5c8c53d2329120641c879122d9026e04d8e2685033bd481940c9a0a2021a04dccc3013631240648e1f08ce) (q (ReplayFast.packedGroup 6 0x4c16800801d1cf9046608c806e9f5b0b34798429f853e400202fc05f1f59490e9219280a6073be47f052ad86ee1082877c7fd21dd0e5e1cb8e5708d2319a1cbc46708da317a14fc2d7052220ec14f8707072d4526403916aa2734ab42db4a91975e11a4557441b81962a6416985df036e4acc7dd805f097644e4548841b22914c0606582cd15314bfe0d7901ca5fb1e447a352fb90021e6407c52f98646280297bc01d002e020a97ac3c1051d21a626c814f10d14bce0b8804ca5e303643b252ef8dc219da976c5e122bd4bae8748dc0a5d343a473350e18be24382973c1af02f60e347c252e5976e0532971c20705214b863c487fd204d3b8e2788ee2a063054c0cd9030a5bf483c96ec2dd11054b6e2a781830b194b662718c6a976b42dc5da4b9384ca2e4c92f52d782da49462e392508247015c0638122977f15545df52d582fa0522104c31504114b4e0be854f17053ffe2348ffe81cf039c03752c9895a1a3234ac28304e6120c0958694a3fb3fec79850c582a647f48624651881a076a2a2c6510a8a1222862c153226542b640b8819215a43128afc1890b151a7e1b583588d2b457c7fb866d0bc21a5434f86df25914b462f8876aa59f0c6c18e82909d13010474452cd8dea14da965c19910c5416e2a1905aa59313d429a518b808206d268ecd1d23154b1e25d81b7017d4b163398644a5874adc8bd906090ff418443f902ea583170c95cd2b920c94afe0cc8e82a57b13dc0cc91b89a3b004c00a80c3035605e468e52bb8be2191295cc8011d3e4ade2a184e302ba15b295ac4ab18dd4ace37286e10b71406e0be901b0eed1bce1ac823f0de61912956c7050e7120fe028883ea553463c951483f806220fc0384eed896e3bb2953c6f506b120fe8b584551c2a03f441f52218c9e488279cc4bb1e714a9633985b8a52b06ac802515f84e6120c7fb866d20c71b7c29b4123a2be3ff40919062a50b031c02b812b20c53e360aa811b06463e32864cfa5219149d694c8db687070e0c3b94fa783363e9c94e44e18852201c270848890ff066443f51298062046c83284e302d244a275ad0651d6a429a935c3ed0e7949a63f883b6a4cf1ffc40c91d6a4cb129c6fa525b823641328c4d189100149160cd85470b4543fe87f86aaa18b01442538031102e205440c87fd100e1dfc90b843d241e43140385241848e187a432cfc71b1d20fe41f88650b792ae625e82dd10762ae405f51fb8646089a8d8c20f0bdd46b63418c1aa343170c60c413b833204ea861c5cb0b45039e07387648c3f1794861861ea2ef023c3484851901621442de51738eea21c28a7c4bd23450f561ea823a9def01042418ef681c303840135115894e12a46f8510f8ba237fa871c0571fb1032624180c8a193066c0aa8f9a95572aac559846917652aae2368467155542de25b8b84a14f055c018811b01b2429a7efc4bb037e3f7c0a650af870240ea418c1db106215ca849c4a103160aac8875083801a03da838c01b0942060421380ab0145096e7fd862904b5411617081c51cf940c620685cd03b13ece1068fb284b73fec057825aa057101c7bd4289851202b4013423f84de08fa811c0e102993f1681580869f670e3415282889f5b18a412d47a382364a740a880d90f453da6271856c8b43066c2a385a09eab0aac1c6817f22e646847b480a89e3b3a1c94e4f1982d2138c09441498a9e0522346c08f0d191c9677a85890e4a3fe277ac58d235a162a738c16b03b138b62e98e278816076270fc05700823cd25edc2d3017a0fac1844bd982b205940b98cf6979700548714bc59d4202625c0c05d170115be2a181610add2efe0df8fc51cf92e2e247865c8c07032c0308e830362180a5c2c6e30dca01842314b8383560522168c2b30c1a09dc1e6823706320b425b1c17302e2358a5a2cd6702ee362a5a0c4e322ee419259cc0991dea10ea599d0651f5a418258ec5c30b9e31c2168c0cb212a2c7416882d315222cbe20d827f06192c7606580bb017a0c1c02e924096070adc5924afd9a922bde33f8d4a85030a048324ae7983a173c60b4ae198362ab633f8c1c9547170c2e78d90953f1b8c2314a95856e47124f4c49f216d246e0b681289103122c32e47af895e45aa3b6d2a725011c56600929d18c51a46254868d8a8e1222345c5430a7a34ca19fc547033604ea19ec2cd05190cee2b78573090a10e4261430f859a48920fdc31f0636052a09bc5cb0baa39c202acaad15ee127c02a8293006e02543c787c1061e04dc4f487af1c5a0aa459c413780aa0a4c01b80950f1e1f7409b81a50e1a0c4c1888b02834b1a1404d413780aa0a4c01b8095062e1e1c743878f0fba1f0457b849f0aba0cfc346833b0d160c4c18881a503920cf40fd83b5075e102438a88810f5a1a4409b82a915ce0bbc7134137827a04dc2a381a68d2305f454f41fb80aa2bdc1548b33160a07ea19ec14f02e2069457b849f1e3201541498037012a1e3c3e08b85055212a459985911c5a389c2328aa304ba031c82241a580aa0a4c01b80950f1e1f7457b849f055206943e481fa861f01545568af7061e0a8c48d43398baa026a187c055052600dc04a878f0fba2ab457b831306222a54597830f0a9e0ce438683b5254a05ac5704339963a2bda187c055052600dc04a878f0f820aa457e911506220c54348868b067a) (ReplayFast.packedGroup 6 0x1f3e1608f2480f316145b28b0b0ba21a6c18e86a906320c7c56280d300ae3cd45a992db16ae10c470f8027166201e427a84e3220a297c1118a3c8b0b1614585886916d6172c3e7818b23a22bac0a88a6ea3a3153c0fd4a6f96d62c2c1a6835115d6071c0cd89f48f9f2c2c4348b6b0b0a2b1424f925d0f9e2baa434c5850a9229bc56280d31dfa369424f872716a62d5c2c3858d0852119c4344a6f8a92062c25087270b191616585858514cb17545b94585969a0d341a1841d16161a9434d831b06322dcc2058a5914ca250c1d0839f0746285c5258a77013a1ca42c285830caa2b14069857923a229bc539849716a610e42528f14a6bf18244f4535d82a634b29adc34706a610829acc5c71b854d5e36986aaa6a3075c8dc87d70f614d0e73585c71ccd4cde33f8c5ea44f19fc71e4af78a062bda195c32b0c2208da8dac60923693c2e33f8e489ac3124c2c74b8f8cfe338a06ac2a101a92bde07293368a2b06fc05f430f8aaa06fc6b04217902e20643c487fd0efe3f845c7921681ab404c437821701aa0c3c6a18c2509d23272187c30f0cfe3292187c86f15ee13a478540d5842e10dc06a8515061e085c4379227262f19fc5fb531580a2119c40b881510321ff4403877f087a377c03885f10c320974322522780a2119c257811b1c1a41342f8867f262a338a28ad227061f085c187851510de3c2e96d84670cfe4c5c636451588ce3d4a187c217061e1452556c49f24b914564378aac861f00f4785829b0526014423384af085643a418785150e4e4d0633f81168a2b42b499985c1102e475a187c293011a358c867830f040e33dc5ec85149e1701440468467007a10ac8d380951e161e1c3c5877f0ffe4cfe21e821901cd4bee33f8c2c8a2b036428a527188fa191a913c67f19290be605f82f90171456e0cd929d0a8e4d0210bd09f042d455628e864d05fe2672891c38106793d6625d90169d0b126c30593289ae313644f0c49b08fa448a10bc86f042e30846d68d41060e326210bc9e101aa085c5cec67f1999085e2359343095e10ac0468307042e35bc8b687870f12201c40b920f0f5e130c951866509ee17046b88489097614ec2a193510b6d085e24f8217152a35724f0c86f189a208633f8c54860f11ac7a940d58542035210dc4a31eb10046047811b0646036403982190021035e1e3865881ab035c18380d508d2208415b89e1191a360404684e302e60a0410d830f01b233d24f0c46909d244a466c482188d201344108c8d1b020a6c1404821809a11a401e84e919b2046c0b3832309c64bec83244e988d23d4a06ac03d10de30545f7816518c2138c06a82b709c600f4437833d061e0e0460080d90a8640bc8de87a71f621ffc07b8225206d03566308bef182a0594026819706464d2c3c5878d1f623a7c07b812901aa03646318c01076315540df8146860f035c1838a95093e00f402683b1042e3232008c011268d0ec6026849f00a211a4274816706460cf415183810cba1c347f18cdf0efa102c3f483b089d311a4938430790de2fbc54a849f007a013410bc29b219e439c10385f11d09035e150830710de31346b68cc7011a00bc028842b0236059406b8e3f22821e1c3c58f530efe3ec4232806d04ba085c00680d91a4208bc6638d6d02ca01340cb829b06463a141b785f1060219349368e450816282a183c30709d20adc166833d219e0c241df801d110202ea274ccc71ada38fc0b6804d05360b3419e90cf054600744cd80b7027e064a183c2cd067a0a8c18483e7060e09fc99f422f856e0c3a06bd15b0aba059408d802f173a0a6c8aa83230f1e1e2c3c687c10fba1dfc7d887b500da4d1c07c825f04ce003406d80d7045e1af472284e9081620840ea9227075d0dbe4f0836f14014d561c68196a6a71b3c19b5351837e33c29a7c04308fe06d29a6c2a119254d269a4929c9e6b10bc0218f348d230c6c19ec2a30679199e2a3819b02a6023425890c50126003c3c387d70d22199c2d1534b806a47229a4c5a10f571eac4204905808611fc828808291ff23fc1118904a68f00e40b3832301e14d16191822ea68700cc01c8c989d0b05c41918e8501312e0625d8b80a19f0b3486753418f4a20f42d1533fa38a1082648c5d10b86324299ec36f011134660ac8d189dcf1c6c3908ee6a66700dc3fe9332a62f059498b533b831e266a986c493016a053296dd30d22e9497639392da8e3f1c7c92e41378ba204da764c5d31cc51a7634e8ec8a67305c40ac8bfaa04f1fec813533789d6135a99ac67f01354cce21e93318be219628adca9500990956253915a84a3094412a835880d3089c003806901e14c66635867f18d949c6938804ca62f4c5c88b527182e24c6288ed11d0d5542b624f8659171649c42c644e1894e475c2538037011a205c40a88190f121ff43bf9079215a10f421d84e10d7a136c910532fa0162da258ecb1d18d21724636532d813617542e48d64a6570a8c32e5329856e196a993c5c91e292f1601b8177178a4c963898f70a647175478a53218e5a273a98fc7130ae549c60a79270a63b10f498dc5f121cd4c6693890e685970b2c6615231a4620cea98bc5f1262b127c873531387da19ea988c6e30dbe192a987c4bb037e02e2986cf0f23194c2e0b5816d18854c2673c83068c2739e4309469f86321a7a983c2cf0cf5))))) (q (q (q (ReplayFast.packedGroup 6 0x17b47fc4243893e3594622802b048535966b28e2926f2369c0268b89170e426c9ba4d658f12205c0268d651c36129c9bed363098535969bc8da7009a4e04708937f009a1e2c3ff8c45005610f49bc8da717ba032c159937d1ac94e062388fe4a6fb17c43c488170f1a3a7c2e8816d24614de6622937d00a2386c0268bdd26f2032c9bfcddb0d064a647175379809a02445ee937901a54df63c5877f188a2f7479b82651bb6032c1bf8d64a6f33cf49ba50efa1de196a5eecc4526f22f72984cf3b00ba0b5c5ed9308a6f3013424f84a3093638a465f8e1126e711b48744bdd988a4dc46ed8bdd052641a47088031009a4dcc9bb8e2f0cb619742f8843d0ff6201c9bc8e1b26f7377c30c900ea6f33f5425a862705aa453433a5377a66a01329b9c04d08da41a47084bdda6e2376c622804d26e632fc5ee846d213e38425eecddb00562f740269375a66a38ba5eec04d012a1e1c4038f3b05ae12f4025806117ba386a9b9d3711bb6086c00b90cea6cf12f49b35371834a01329b7c2af014a125c00b810d051d4db6997865ea27b129c235913c9fbb19d44118fdca6d7103404d53698702488a9b3cf2d05ba007400f8497017a04341485365841a4cba9b1c5cf01354d862339214a09f010c8275059802a41627e6c2a51f994d16271817323ed3a8e0b98ea320654c560bb934aa6070f3c1de828e87ab0f5411c525d89c6268a547c75f151d495617689ce94f71d243a8874314f52a3e3ad8a8ea4870fd4336510d85ee0dcc87c5081806e420421f500589464432772c12b093e178496a900502fa497400a8ee503fa021c1f38f6ea47f1e4489f523b8066412c77c86529dab059476a8f20a3ff030491d510d82f24432073c02d01cd19be26c866ea3c3032c06a4f85832e3e1277dc55508623bea2f6c5ed16d1474602b930e828747fc0098142a37706fc2dd47b9870240ba37bc0a5002e2da22f3c5e70dee1ee28c0c1611fc1457e0158098a29705fc15d4a9780ae2a5a88dc3270fa609aa428c6db0bca2142862d0c505320a5c6d050c59ba60a6c6ca4a85910219ea082c105218a29d43a88a84a18b1d3c3b18a7c820b1d7c3ae874914f1040e0818105017131e665e815d18f11fde31387f70c86208c1bd80648b5702ec1fa80b88b4f16ac2d384968c0712dc30150a382c2024a838c46b094e450a328c5d30ca13fbe1f68fdf87ce1c2a7cec061096e117a550c69115412dbe332879484ef0acc13b860d046d192e23b864a95432c2c5508b6f0cfe2dca7abd0a31d2d3cd6393915e8c97189c3254f11830a486a18ec31d063e10c492a4f0f82fa474270fc49f2295375e18e83190c1a375a5b2c31b063e2d925b5c49b16d52f76253888308a92e4623e8fe496d7182c239844680d300240344b6582f605125abc1592606412a598c5c317212c2e18e831b21e12bae25e8e7d1eae02f22c8c037222e02540a78590958b00c498a4aa98936182c32b4079863a0c6c14882dd00f22a86342868317b929be2e8803b1c1a138c242917894cb0ab43544a5f857a18347f74a3d894e46424e1c4e31365265e2038900932726ec4e183a31399264618e831b230122f619180f8913300e49a240798d2201e2445c2a3051d21a60a681450a9e065a346c7890ffa1e1483c45a18c1649c206fc46d1551037678791d6801f151c0cd85cb095200ac33390c502a6003c06f80dd1fc21e1c3c687891d0e1f5c34687b5102e0cfc2d085a30dfa076494083e10ea21cbc235888b104e13f23fac5e30a610a260198f1083a73e748eb40799616074c5b5807915421fd45628f210f12205c940828916e51fd603c8aa106a303048f0407983a62dac03c85c116160c7418f835108d611b45ab8b5308621fd402392548feb2c2c03c85c103a62dac1a8846b16ae046c0338ac501a61c6679081650f1a1ed495f81d686a30d445a9871924862b1238cc42f023600b418e831f008e009c025806f0efa1dfc3d28819253a4a8c575907116c90d462548cbb23ae2d9440b87890f4a3c8494e8ac515d606048e841d396160d445b281d315421c645ab87e1894e11ac028923f1f011c660308b0b03a62a841a88b650f3647fc5a941d39b4a2d5c0e984a708ce0d445b28e0d161516162aa8fde86bb015c79a43518bb601e2144c0571e6a2d4c2338b57253219fc5b741d3a0522d4a03cc34d0686109458581d3158a01e41448b4d06a216145b285d102da26941ae89d907b21aa618e831b051d0d7618c89bf063627141f08ac516162d940b689a50d521d6c1ae46a98df21fd43f083850266063a2c2cb0b00f20a241a88b4d06360c642ae8a65138a26fc2c286f90d761d6c38c835c8b0b1c9c4ec4289961601e4144835194ca2722144cb0b08162dca0e9c079069a0d0c144841d169a2c2c18e835106360c6418f8585137227144e188992376074c0228993004e015c098458580f20d341a18289083a2d345858351063216144df89bb03a626448f081308b0b0e7c8dd839b054e26c2144c07916160d0c1a88289031612848e8900715d62a84098815122350a265858b650ba201e434d86a9051216145a984f509c6274a2c2c31d063e10bc0238057004d0a2603c8b0b06860d4455081310236265a03ccb0b06860c741a8831b063e16145b285d100f20304550813102d21e6c08d8b5313ce22f4023809d0511) (ReplayFast.packedGroup 6 0x46c0b289eb002237ac790878d0f121ed440b8b331c0e27442e88e251c0527466ad89eb13c632d40b2811b1e421e343da8789102e2ccc7038499002237ac5ba89a113a2176c0cb4b7588d64a1c6fa4b33a502172c2358b7503ad12666ad89e3196a05940088deb1c12380c24c8dfd1e421e1c3c68e870f6a11d45998e070b964a74688854f03063bf42778c3b088a046c00a8ddb03ad2cce6fe89e3196a356c7048e03002237ac5998c3b1c4b050c1838df4966700446f58e09166511d64f18cb51ab63c843c48817002237ac2328e2518762dcc23a92650985389623289e3196a356c0088deb1ea611c46fa4e09802237ac7049029187538266ad89e3196a27ac08d8dfd0ba241c476a8b75a57e37d25b9c5d116673bf470149eb917a034c4f1c01120ce37aa45ec011205237aa429c01108fa37aa34ac05122790db626c81ad8936111202dc49f2289013e03792e10ef900460088d5b009e380c24f805b196a061c883405b9bfa013c701805b187600446ad81ad1c0e12a424f846d0bc210a4046836d092612f425b92e11c1237d440488170f2a45ac8eb86650b2a204c2448791204d0db66fe805b1876013c70180111ab606b470384a908da00ec5b98b75035e34440ac8289222e35942f88df50417440486041af893e153c7c49294835b127c6fe846d0bc2152425d90111e96082c27b8cb51bea4b8402884a71012114a008c05b1876013c701803b08522dcc5ba81c90236447c2508dfd08da06bc688808f02a203644358e070a9212ec0d6818b0136082c6fa80511c2a41343be85f1002201dc3b38d9f1c62081c15f80451f1d082e2188496835f11b42508b7316ea153c0c081ad1c0e4a0440b88190ffa1dfc90b8e1509b237d42c784b71dcd06b625d8f7e80b7013c701805b223e128401f8e248143028407589ea8143278c0768a0c81130db41198ee080b70224688804f1c0637f421b8b7316ea028423284671bea016c57b85e10256153c0be9239093e3b9485d91450b1a06b434a84f10e36021c355801721c902860278e03201232d40448d110bc2127c5569145013613648cf4089825637f45b980c70142119423380891bea477474191530506490a050d0f71c0e013c701849f01b2402465a8159026600ec050819921be3e843d382930ffe10f42f8865f164a082a050c0c700ae178409580b7040607f40c4910d0b49013e6fe804f1c0e4e2c9c38cb5035e00fc271803b0142356c0b48f19197620bc41984671d0e3ec46fa929d00b634447aa809b01823a240418d9f022a22f2050c04f1c0e170c0d7938b270e32d40508467233237d2050c1af009e381c9c38cb50a7a138c01d80a122f106be0278e0709c630ec6fe84a90b86499c90b404fa71e37f4027846d26f230ea027cf6d0b8206bc0278c3a835f2ccc42980cd0256053c0ae81fd035e34427b6d06510023a7c59992b71a3a3442599cd5b16664e1483288011d3e37f42e892b721323442599cd5b18761e6c6fe485390a637f49bc938f019a00fc2ef812b20b22ccc68881af1ed9214e9c780cd08ca177c0958852a71f4e1c65a40a1819a00fc0a7817501420aac04d538ba7164e3c29e846509c600ec8bc85c31bf9013e027938f82ba05d46888f550135013e9c7879b1ab64194402878510021e64271804f022a177c429cb3310a63442599d06510023a7c3cc87fb1d0e138c01d854301b22ccc816857101ee06641d181fd030a026a9c7c79b0186356a9c5c46521d232d29c3c09121d24e1c61d938527154de62339378a70f32d49c390e8a717381c65a84e3166237f28bdd02d22f64ada88fd11f1c0632d49c590e8a23f356c65a911f1c0e4e2c0b2803b01261e2440b92811bf9447e65a8d5b02ca2dcc5ba85492716445c2f884bb223d4e2e9c58dfca71b138c5ca538b9ab632d4790846708da1e1c3c68df518763a1c74f8da51c0e4a7478c8d111c06153c6fe8467225637d29c4c4f113f14e1e2368dfca70b36946fa84671bf9082e04d82930536367c38d820aa7070a449c0c02102994dfe2178f8b20a94de66d28df49cfb0b8473e5375899e13340a551a98332418238bc38110fa38221c2c6f90e2e46a41c2537186da0cc2921c24d24854dbe18c836d06b13b061f28ec0a6bf08cc936532d89261c2a982c4a326dd4b1e06090069d2b01848a992c701a532fe01782651d2921ae0cd8cbe8ca700cc329431d863a21aa964c1c901a9017e137805ea2df0b74982514988564b223d1c02d0f4538a6156916e954717445514603a16e180a26ec53d09b9375e2ee8e28865701046eb427b84f60caa57bc55715ed3bb60308eec963f01e458f4f8380723e0a88fc49f223d01ce0168072809f00b40275049a0921e1a893c1ab01963a0a717d12d034938a62a491569c37172404d4e119b4a06926edc199028d369e2cc81a49acb11ac25685470ca648ec3c38599229132fe94e85cb02a2046c893424385ba06fc54b41a58486013443781a51bb531160608eaa97bb07249964b89805e0994038424397ba090c65f80c526e2376a5c3c5ff26bd17b60238b6a84873114026824308d611b470d8e11086212dc24d860b238e125c90984d90a7638a49b1919484873594121916d1c51090e24f8c451aca00ac04a829304864ddc717865d097a127c622802b012a0a4c5c48b870d961c6c10e84970a9e)) (q (ReplayFast.packedGroup 6 0x4ddc6ee428982863534144934f1ba50a260a18d4d21ee069402681431a9a40246ec85c3007e0a240a18d4d2012376480292b91a090a260a18d4d035e119423392831ba9050e0d782891ba6050c6ea805b063a37642388ca709422dfa238c1431baa0a246e9804d08ce11c418e8dd9035e22740b2865288e30a246e981431baa120c02d428988fa0c746ec8efd185e050c6ea927f194e0c1c0264143863a37640d7804d0512374c2778efd028611c48f98c2f034a329c2e5811b0e310a261448ed5185d0a2618e8dd9009a11b43308288863b0c740264339a47e20e218ec3391ba607240d7831d185e2f742368dd50cc210c474184b7260a329a18ec3391ba617440d7831d194e463496d87871baa1f5c6d2847b1c1a069429e9246863b0ce46e981af007e383418e91911ba90ce68338ca70ba206bc790878d0f6a40a4617907124964afc6ea41af867206bc0608ca6835f013419c81af1c2237520d7c04d0b5e374c0d78dd90f53119c87445afa0520ce60d78dd9185e0ce4653804d0b5e3f843c68e9f0f52374c3fb9287034a170c29e92890ad91fde19c8ca7009a30bc2d78fe10f12205c06981c9035e37646ea8d5f08d64df23d4c339194e013461785af1fc21e2440b81af1bb2016c2368dd5254638ba2d7c339194e06bc0b98dd88673013461783391ba616bc6ee81af1bb212ac2718c3a8b5f0ce46e9805b1baa12d4617846d006206bc6ec8e2116a22d342d781a52546205c3fe843d0be2189c3fb86468b5f0ce46e9805b1baa128c80f8e21096a189c82b85af0ce90ce67109110835f0ce46e981af1e7e329a19cc1af194e03040d78ca70672030c6a6433980b63754617804d035e0a2665384b7086211b42508d5b034a1ea45bd8d04835f06bc77e8338835f30bc048804d01a638c46e9805b1c4a11b46ea84b7253e06940d78d0502b2386c1444339809a3b546ea83390bc2375a76ac04d1c2311e49198e109c633bf40268c2f01a611d40d28e1b194e38c42358f651ba938c60d284a9051205649488d049c4b12ac25384a91bba37540d284311c3d0ce62538dd308ce02440698d4d1c4a059419c82889c4b024424f8d4d01a6069494088170f121e947128f21194d389601f80c123fe028c682814f226d388623b847d1baa016c6e94e11a66a377219cd0f706723532706c4a7095238446ea4e0988d60a22701c1730066119c27191789baf375c8148dd29baf2d445a6846721d2376424f8dd7029e0564682854f0b1a4b84390871b102e026c10e82550b9219fc0d28e991bb9375e233844d0392357c14490f71c1108e615f82388cc33d4c6ea804d1bae37640268431096e194c0a986608ca7459c3c48817266a4a043294dd79ea637548a184a91c5d194e0d28e1f1bb9016e5ee804d094e30bc23486530986380c02d8ca7009a375c704ce1b0349194e6178bdd1c06016c653804d094e11a4018805116a22d3440b881510321ff4403877f087610f4907916b00de178426c85f10c3213dc08a91570a6615342a586f121fd016e02682171c06013425384690986170402d880922d613dc04d90110b92069202dc7890ffa194c9b08d0509b2016a703c665241d380e0268dd926c611a46fed18f04a92f766178d4d009a00c4253846900a23834274811b1bb2329c89e8bdd1baf0134234803100a237f48d584d91bae353408d8339227937f62348051100a1e147f18f4b1a991856411914c8c0f0aa4911820d0cb6197430a8607265e1c0c10e86ab0aae125a330c6611a0937d601890d91e8d37ae8a0816d1f690de601f80c10149040e25e80571ffa020c04285ab02060de26edc2cf0519367e11993709ab7128c7bc4d1189c646523e5c6d504790b163e582c4996b12f424b4c3b88da485c3ff881926f908c62e88e211f0108a6017806c800b08c4002822896eb1c245b446a78d4e1a842ad4b738b5a071a599c44f18b90d4e1a98345050927ae90e8d4a937b10bc3f38496917b1f9c9144853897243b23d5c0c106391c5e0d58f4e87830f0432f46679046487a187c5cb006e199a008c8bd002237ac187928b1c0511d62a484bb22b10c3e4298c3b08ea37f43d58717137a37d4235830f1c0e170c4f18d1d1969278e0b98288861f30ec4de8df500a237f423588530f561c5c23a85df1a3a0c3c65a84f702e641247f049bd90a637f43d5871708ea26f470389d18bbe155497f49bd802237ac83389d11bf91eae25384a91bea466c7034717937a34446fe8853187611d40088deb0f56381c8cd81b71bea1c5c65a80c31d611c5e2158543011e1c5a3d5cdfd0b8626f4688815d10a630ec3d58df508d611d44d08289018632d23d5c5c310a611d48ee84f70f5526f66888dfd10a611d44de8df52336477470384f70952170c3d5c7ab03323a0c06189d1996a00446f5928916611eae83087ab237126f66888dfd094e30ec2158543011e11d44de80c303ba32d438bd1810e2e1e1a4decdfd094e30ec235842b0a86023c42989bd196a460491d878703321c5e7438807091240bc6ef86650e2d26f623a80111bd647cc0c28eab09e6026c6cf8337064626f224cc0c31e224d9a23ac49908ea37f224cc0111bd6274402189eb0932045402b8082893300446f589d1008612646ad89e3196a05944f58efd032e263c6fe8b73134a147c0d649d19bfa356c4f18cb51876) (ReplayFast.packedGroup 6 0x432c9a08d1a95e72bb457792931ecd2bc60b281590afe2bc4277872725d92bc60b281590afe053c692846508da11ac5788af31a3e178422fc49f0e4e42ec77a858d0c4a124c2f7801d08bd349654a816502b215fc019814f0e4e4abc5508e1b1a0e34942f084a91c423c4c2e48d289c43127c2c68af305260a5c58890b919fd386e24f8cec9c23124c5c347e78fce214a706c36b06e608ea704c0251c070f9c1f482909ac733ec1608b50945333ec1608a288f9733ec15e8a288c2313d430887ca9a8f33ec32e4d3f8c1a195a67ec755129133ee38e8723043933e610882d9051533de1a98ff099eb0abc25e82dd05160a3400e8025017e04345714cf381863c42678c0d90a86138c83287fb10023a1c3cc8e9f230533be253846b1f010126908804899db00dc39391c50cae0a4c8704671849619c44424ceb81964a540d5801b016d31d60bd8e288ad720043ff8e9f10324a5c2b54bf989c615b441987ff212240da5ecce9f10364a8a3ecc4d90fb12ba623590b095cb0b7474a4ae38946125a54dc28b051a084c1c79084943f0e3c7e6424f85320a5c149824f0c16287c3068d3f0be244148e28d44943f18346a0488795364772127c2930cb2221c14b8293053221b41278d451a961aa438e8b070e461c340198173143e15fc1c6828f0042084c97280930f1a3a7c7b881bf1a8d287e0b98033160e150c851907f0f0e1e342e28e871d3e351c817857107021364147802104264472443c293052e0a64436824f01220834911921117b2063c443823d008219641df809105c6034c176899e910f0a4c14b829910da093c908922322a21962127cd3f0cb208344438d5d1ac6287c11e8041181e093c8744a1fa4461c0c76748878936196a2f3c6b70bcd185e9118eb90946442c30683ef1bba197a024c49b2446083430b804915d120fe2d581c68eeb0b0c62046fb8d06187c6ef457f99ea1bec2bf8cec8df71bec4378bf88e5f12f498446fb8df60a8463a46fb80561bec3c487fd012a0a4c443872f093e427c98e8cf08e5f1bec3c4872e8df700ac3ba80951fc22f6467a86fb107e33ea443ccf508da41a4678483f8cfe33f23bad09f19e220fc3ba8cf6907f1df484f8cf119ea11b43c587ff005610f490b881710124a8c67c912d19e6129c06a883e8eeb33d4236878b0ffe00ac21e85f115ca2b8c67e867f19f612f450f900e8e5f02445448fe08df71bec14e8cea8df70a6c54a8cee8aff1a1467e457d9f4602e22bac8870df61dd4327872e87eb0f9c1df8420879715fc2ba410987ea04221b8c57d0bc508b61e5822c866b07bc04e819682231b241b88334821704440854ddd878e388a6eccedd0cb90ac606282b09baf062c90d4dd58e1a41fa5bfc5f116fd358615c90949abf1a445ae4d5b95422e6a6a6caa117990c7e18d831f0aaa47c268cc53d0b8641fa653c72d22b52d765508b5c94ff29ec5478a7e990312ec2ee81b71eb531e60628ea88ad3171c8dc45638ad2158a589cf011fd23ffa4e3c409081a2c4a4e0c9c10736271a63bc5b307f2043c39d86a30a1530ee2e785d31ad930be33c873897bb30dc0b98be69353355c4d48d5496ff00dc77f843e96f710cc217848d0b1a13d25abc70b04392d46246865c969f0fa417d8424969b35e49ae8cd095132f645448c8102a2323a5a5cebb19b211b46644a8d8e0a3a6a545cc7b02ba3322544c1691dad2a060ae8c7693eb138c50249d5806627d20d7c3eb07d227520a1c143035d28a6246865e8897126c2254a279b9e373433f8dc293eb05cc8b6910301f127ce0fb84248dd31ba47d785d6919f233c01349d580ae02da4e9c04d187a11ac705426b8f8e09aa4d4c5c70b86354a4d1c54f0b0d1fde2518656863b122c6b04143829e0c740a1476982e2012a3abc48b091e16ea3a2c3eb038d0b26164821105211c6624684950b11159e2b3871902e6346238cc56718f11bf606a8c128cc3324c06a8c8a8ca73efc02645af9cf219322d2c60d0c9915a63a587571519159e0b8815b1dbd158e5458a890e8a2a0223ac02505210e0e2b4856712c10c762b4856713a50a26144831d144e1674516431d8b361664514428993ea27cc2cb89f684931c0c7e841af828626942b189a2828726a44ea856513b1016e1b48770809701340d781431a9a016c6e9831d1d6205e468280d9011e0a24617802d009606947598dd90a7a053c5a78b4b0952170c23e91f309b215b441788331d0e201c3eb8fb1205a418492380f307ca06846ea811d085601446ef91490ed2092437e8382863b016c6e9804b034a0a2461781431a9a329c01584751bb2013425492911a0a151c0ac831d1baa35947044475809a329c02581a500b6374c6b88b30863b0a2461781431a9a06bc741819903562d5c682405b863a37640268289185e11b4832804b034a0c746ec804d051230bc2368f168097050c6a685df009a06bc0a18d4d240237546af8fbb00960a2402d8dd3002612ec6178b51169a11f423a8dd90b4a329c24e937e8b4b11ac04881731fc226843c38195100e436c8c242898512050c87b8d4c88e304ac2d242898906015c0a18d4d035e0a240218ee8851306bc0a18d4d0512329c0d284711baa3a0c0cc81ab1a0a151c91d447b8a7a170c68844718512329c0d2804d1ba611c46ec831d893e0c740d7936688e314f42e18e02863b))) (q (q (ReplayFast.packedGroup 6 0x33a243ac397019a337c2338cd68473009400c860d04711ba6006822687831ab401b817908620f042ec80110dd236fc92f8297018e1e3c3c5839718be1f043bf91a704ca2e4c5c48871801203b411346e98bb200441e086ad02f2123421880c7072e21c46e38b49168e30b437482931a8e348a438c4310d5a05e406383970bb2004401b8435003e1244859829718ce2afc55e876b094e17c43418f13218231cc79c8b1c8dd346dc7ad876a8d631af41308f4a878305e406586ad02f2123421883c10552031c1cb90910ed50f061498d23004a0a3c306848d004a00641e0823c8d5b10bc72285d900221ab434190c71c9d1ab621781790d5a030c66646ad885e36d42ec8011086238f4722817915d2031c62a45d9819605e2286c48d056e351a0bcc1790022007c2488e92830b125474a4179839212342178019003e10c4286817919be39147a480a31cce344c0c28d3701363b9c2ec839682f31434217801f0d5a05e46668c550bb304ac241919682f31434356817917ee176478341798bb21ab424680191e92028c0bc818501363c1c77446ad8bb214342468019086221d401886ad19ae3d240518e5b029e05e40c28eff1a5d1ab6550868310ea1764286801909221ac410a86ad0dd23d2456f904319d11ba67558ce28d5b0144018842f086615742719065113e1fec40284f5100e1e1435686d11bbe01c492088a48d632a8443a85d90a1a123400c86b1194a2d247a480a31ac6372c0bc809b1dce340a358caa10d06129c44e806705c607241328e9711261df43bd877f0c7e190431c83530ffa201c40c88a51152229c8d5906522d609542fa86b10dd2136427b85c110e2165c299884f115a049409688850dc209041ac48758a1a10bc00c8e171999176621784311e0221d2286c42f08623c442ec850d10eb0e5c71e846b18a9143678888750a1a227421785f10c7e224c13282eb1bea18346da450d9e2e3c442ec842f086221d40158091091a12444528aa11eca38f45d68e49094e05cc286865713c6223c27b870d19f617040ca91851c453d96246843121d2396c574865b05263d1c7adcb13234e1e1c13084e71e97201c37d4f179e22176443a8f17086a12443418aa121822f7e8d18bde9e2f227421784910be218fc449868304ca0bac5508df5175a36d48218e4e90eb0b8c2468435085e124462a8abf157a43a46368ced2182348c968450d894e22740128019003e008c450916b0a2214344049263113e1e242b28fe08bb33c4421784311c8a395c63383972166371c44e8f17111a10c472b842f1c8a072424a848d004a006400f8023023a43a473385e125c2498c3be85d91ffe210c12e88750dde22a4290863b0b1208ec1ea90dc9e2f10c472b8051085e391401b8495091a0454294804f25d13c467808f0789062272780c019003e41f277fccf1013505665eb82e30866348c0ac87ca9dd330246368ee782b600ec67843a5919a24b41d2894a9dcb12ec7c549bd893626f2770c3491e0d3b7e63f815d19b13b5e1c682ad27020a3a76ac17b035638a2759c38d055a45c2758c5cf263d3a5624f871b20bd3a3e2f085869cef13dc8ee4e3182de4c92717c03108da4aaa0d4c1a92045389666d8cd90a7a1714643c4e324150386643816701c1388e70d8e4c9c4314f42719209206d386e0b98d18890312042b84ddda2fa40da69dc553245d349636f852e9a47026c14c80109a2b1f9c24d844699d70b346754d139b0e05e466f4a8184022a0465742a58b0641ba11ac20d054a08d2643cb6301c205d464747d382d232ba070c0e102ca05a465e40e196c6321a02cc05901c11b762aa84bb237513fe1f583e901790c9e1f482f708490b9635d821f064e1f4c172441d827e0fc46ee4233846648da0f5c1eb1ee50bf61b982fd08390b96172927686831b741a0881f09fd343689780be9a0b22bc46580ed11a131ee07780eb1169235646388cb04462352580c117160232225bfc0e911ad2c060a88c7a95ff07cc7474af586d60f2420f4689806a472a2fec5d3263d17ee2fd86890bf91de61b0877895df1b948314aed893e12f48d1821d1ff232d238fce111969116e15e8b2482b3287c9174117822e08040ac8af326710566100816502b215fc0b8814f0e3e116c0b28159201a15fa22fc67f002106c6238812f836204ba22dc20102ca05642bf8171029e116c22f8efd1a25117e579820088b72a8422f804b1c36119423385e108b63422392c4d916fd117e22f8aef1542127c09584830bc242ec3928d1522ba1a0c68d472588ce028485591a68143136405090dd0a71117e550849f0e4e120c2f08e1b0b1a119c249849508b62bd4578445b893e1c9c2c6849308b6117a100c15902e634c4576817302b205942bf8117201a300a08bc201022e05940ac857f02e2053c38fc04d0bc22bec57c849f0e4e1c7c2c6843509262bc238fcef50e4a13ac38f4af3855a471222dc6e50dc6116a578c2ad1e463844592420182e6045c0ac8d30822f05640b981650afe045c048856715e2080469682b715fe032c59786028403024408b856715e20adc0b281590afe10640b98b0115fe053c7428d23042e09542e080cb061a2cbc10082711ced2bc608b815902e62bb668686851a75045e0b281590afe05c40a78af115e6344c2368aed1a0a1a1408b4aed95e6344c2368aed15de) (ReplayFast.packedGroup 6 0x4dc4366875d123a24fc4a183631d0216a446e8f5112810ba665b891500fa0e9461d802505223ae41fe807d1cfe44947119371085e1d7c17489271ba624661918d94922b30ec012829100fa12444878751123239fc89286790ebe18dc48a4e93891a18f432b4e7b8ebe235a704c40d1ab932de1fe8025196e0dcc6178e09055a2d42711c48d092219e431986569c1332dc1b983fd004a3824701c41f077f0efc6cfc3d1051d351e246863d0cb532de6cf88fb1a8e32dc03e80250e9223dc36f8e0307fa10bc20f8d5b19f5367e6a38cb707fa1b841f6841f19f60f443544d47996e0ff403e834b06860d141bb8cfb11ee108c3a4875d11f623cc2ef914c996f0ff403e88f90eaa1d0c3ac88f711f623cc1bb8cb71d992ef65de88f89a270094617d0f9185e107a681c2ad083d33f605d81e3017d32de0fc889298770094156828a985f0f9c1484bbd8eaa23da5ddc3471cf509361268c2e97571b8437f821c968f431465b8ca9052a326256fc52d0101245e48a8755122d0ff603e842f09220ff45cf91a30cfe2ea256ec07d1d9e49b437f83a48d5b1234219865b0d5a1bfc7774abd987638fc2ea8d6e9453125424685250a56161a4cbc49506ee3fbc210490b885e242c62748c9919225dc3aa897887fb12341fe932a925b23643aa88d6921710bc2188e3f08d638da464c7590eba2622463c9530eb2256a445c95d0e86256a1fec2e31abe0ff243ac9230ea624aa356c90b0e92241a1fec3fd0bb3009444543a5874a10163a8875f13150ff624684330e063bbc87343c18ea21d6c4c643a5929a1d244a4433b80d62302193c32719fa252a193c75f0eb62622140c75f12ed05e64548755115505660ac87550eb6235c0f8894882b323644c481f10ebe252a03ec48d085e0094219807d02b22eac5d685d882b305e401b815900fa1234218865b0be20a043c587ff072e10f2140c1790502004403e848d0cb6183432e803724be02545a38b4919f6348a140c025219d05e603e83a5091a00942198add15be17620acc431074a056466b842f1c7a00dc0bc8d7f092212345dd8435177a0a0485f8e5b227e1e2440b878d1d3e33ec04d816b0e1a395c2e8833b22090a0603e8b5082b30e940bc842f02b20a0404d83c1064e3334233886f0022108c20386ac864f0f04140886f1a460c9a1e0c28101360e940bc8c9502e20e940bc8c9502b221d42178d7500fa12341e0428182f201f414083fd238a36321fec159074a05e41408c9510ea10bc8748d74850305e41d2842f07fa3334202828119c50ff60ac8179085e0ff45d6807900fa13062468d46880b01f48e243fd82b201f4246846702ca0f06848911682b301f41d28179091a337c6c38bd717a621bc00881591a8e0c9e008807d02f20c9c04d415997a60a5c0ac8dc6864f108c4cb42c786e60c9a140cc95147a337a08cd2b72242073c830407d855a01f204bc8a70cd622b203ec179023201e41498435085e1244163807d165a35d443a8037236e1e2c3ff843d0be243041408d8c80fb04641638179074a026c149843102d6025c3c687890f6a205c1e080110846101c44d80d3080a1a0c1fe80af11ba01f412a82dd1cc101f626081cf127a01f445b43fd880e226c00f849107f910162178119058e05e41d28293013605ac04b83c10022108c203889b01a61e343da801f09221a0c72782dd07fb02fc487819905ce3e6c47784c100fe24f21e0c293012e1e1c403842f092210c443783c11c7a31549648ddf1c9e186475243c1812e1e2c3ff8431006e0e5c21e85f1012e1e2440b878d1d3e12341e085d1211a0cea1e0c17900f20ff42748abf07810ff621a849108622ef48608e5a878310d424890c118d90b1e0bc83a5023210bc2488431199a325466b8467058e21bc9648bf719d201447528619249e377a163c42f074a333408c843119ae119c0bc8c95013600442118407113624f424180d282330a4c1d28cdf085e391401b809b02f2361c0b580990f1a1ed43c38e870f1e1f345e98bd7004a006400f8491058e004421184071136034c08c8465078202fc0cc81d5022a021c14182731ff644641488d371cd60e0419f43c18526006400f82c305e209747e2411982f20a4c1d28cdf085e391401b809b1b0e05ac04c878b0ffe04645e98bd7086a124421e85f12182065a163c42f1c8a0e9466f84311cae05e46c3886f18ce0e5c7a9411985260e9466f842f1c8a00dc04d81791b0e05ac04c878b0efe2f442188e5717aa223c8e988cd080e10141fe801105fe0bd446388c9048a21bc8f08c67072e0b1c0288118874b0f0449682b9074a2f4c5eb848d086a0094248865b0cba1b2c7f3900b0e5124b615783c117ae124424683a5013600440bc8d87080e108c48082951b8e2f4c30343a5891a006405483c117a62f5c0bc8d87157a49840bf8a291cce34dc2f8903710021e64853837918cd0e8649688cd074a0e846cf891c97bf1b5419b4333866624fa55ec3c1085e39121e0c01907820044062821a910b0e7c1d1890890eb05e421784311afe1f2e2338d748d5b120c49e43c1855e1a0c1e0817900f2123401284330bb3196c32e900b1ddd0f062488bde82f305e406183c115ba2b7c2ec860d0f96123424886068bb31ab41e08179086221d40638bf70bb2337c66b84a7002212446528e970ef6201c341920f25ba)) (q (ReplayFast.packedGroup 6 0x33ec3568423168e02a40f680a48cd70ba4445808900fa0bac173890711fa22543ae8b4f03f2240a2fdc48d080a196c044825d101e0ba444583fd0032007c24883770c5e18ec17582e70bf623f444a882321f22bfc043866a8bf70ba41bb86df111602241fe807d085e0bac173868111fa2e9c67d90f8880b0ba41fe802507a210141bb8c2e880b0ff417483d11776022412e8655079a01f42468435092210c432284050c5a19ec1f490f915ea0d0c1ad8375217e213c2fd89810e9225f22fdc42f0866088c35f85fb0fde21cc423884d11671b3427a484f924e1d24495484d92ca1d244b4484781da1bb445f44058112097432a83cd05d20f4444583fd091a10d4248843107da1bfc12b8af5083e0d0c1ba90bf20de0b9c48688b301da244a174c405055a0ba2202c40505d30ba4480808905d6222a407c025003241d2237c32700f9101603e846f080a0aa4936832688df101444582e9011201f421a84310caa251417386810d0a23c448782150bf6211c426884f101e16f44a38257074a253431a874f127a250c237852b00d622da202c88b05d2022412e807d092a12342178025003224742028655128a08ec11182e70d02243c6d982871ebd1016246865705d2252c044825d00fa10bc00c801f08620c9c3ac89430a56101431d88b711e6021c0358c4a91e301f421a8491063249b419383a50caa2b7437090c0911712344458657111610bc1fe8b5516a60ba4044825d00fa123421a80250032124485f8cfb11e2251447f8d9504763b3c37f90dd074923fe10a822315ba247247bc8ff043e088449248f1885e0ff45a98b5519f6108c6e98491091a10d485f888b05d2022412e865b0526344c2178de50e1a10c46f0802500320ddc70686451b2a186443a8c311bc6377c0ba832310121fa41db488b885e0ff45aa8b53004a10cc777888b0caa402a445c42f07fa2d4c5aa84331dde10c46f082e9111623c4479c94b00fa0c9c3178759128e250c2278513128123c61fe808904ba10bc47884650862378424a8019003e378c2358c31010a021c1ba8aff1d9a3f7a445c07d05d20ff4217840511ee2d4c5aa84331dde182424a848d086a009400c801f0046197444588c707da3b0c47983771e1a147421282c1079e4bb465488cf0296080247bc42f07fa2d4c5aa84331dde01f4246863b0cba2324479c3fd00fa123421784910bee108c1948d4f058247646548d0702a624b22fbc1f902f1101649e863b064d0ba6044825d07fa01f41fd82e9080a17dc47988f1064e1d6c31d895a91e310bc6f1842f0862378423588f091e70ba4246865691e321d461845f785d2123432b83fd085e101417483fb0112097403e8019003e0c9c31d85f7010e30c43ad833b8676256a2fbc07d05d20fec193842f0a5628a455e875b12f11016177808885d30ff403e842f05d217dc18c86cf11e223cc10e86ff080923ce5aa840916f123c601283d725e917de044825d07fa01f4217839b0bee19ac47888f319f62d4c2068b1691e72d542068b1891e3097443a466b885e23c467d8b55154e099459b45f7811209741cd83fd00fa10bc33585f71ba610346ae88758032007c762466b811209741cd82e907fa01f421784091b2a0c8c3af892685d31b7c174831919f62454911926c85d31b0c36f808904ba0ff403e842f07360ba429384831ab633ec10e85f70dfe102448c887485d3022412e839b00fa0ff436f8931085e006400f82e90a56021c33585f719f623c65a98aa504ca2cd2335c42f0812378c6188d9508d60c8c48f45f79ba630f41328da08737009400c860d04750ba636186df011209741fe807d085e006400f8d5b19f6087448a86ff10ea1d8c49982e90736021c6e9812b1c110ba6217843112a624cc1cd89d281130ff403e842f11ee19ac04486df0d8625b4174851d0a1e14846ad8cfb043a245437f88750bee1d8c47945f7885e124431b86750bee2e5a174c96d0dbe24c417488f10c8218dc4a789630ec6113c4b0851312bd25b636186df063233ec10e86ff126a1d4447d4935a6be351a174c6df0d8610bc24882e90c6e24d44b6821d0dfe19d45bb8b979c261a046e94b77885e10246f1867f1bd125b65a9840916ed24d65328cfa926310bc2188b9719f630ea2fbc399073630ec4978935089e24c2174c8ed0ec623cc29580ed1161022633588f705d201f4246843508623a4c65b825707ee196c3228643229a02243af859312fa260c49387630bca1afc4bb85f71d0216a442388e512da3afc28d91f512c932de65b83a500f93a4e65b807d074a23dc711c6550c1210d401284330d6b3b0c147466b91ee32dc03e848d086623bc3358d47074a1b8437f865b0d523bba335ccb711de01f4217849108621ad41d2894d0c8218dc3a7893d0cea251c4a1866b0a2638ec22789408d6b32dc47b88ef0112247432a89450d7e0ba421a842f08621b8412b86ff128e17942fb87ef10e61ad44a486c31ab6087247bccb700fa23dc7498326987710bc2188de10812382a47bccb700fa388c47742e9996e0ba4477807d004a4b3c1488c3b1d2a24543af88f69d2b01f4711c75b11f1245636f848d086a124438190bf21d50ba621a802509224b3c1488c3b05d21b7c31e8e9321821c0c87542e9987600941488eb9196e01f421a843305d225241d28e7f1d963b0c89285931c46) (q (ReplayFast.packedGroup 6 0x1b840f384350866021435586c300b622a2042c1130686357c17182eb083e0f4444a406b811201f40f3825d09b2124421888ad05ee228c3a488a90a5602142938513111a07d444e88a100d618bc33a88a7012e2cca1c1c0ed11190bde3a7807c83cf1364089889303ce0f9c456807d01121d2445486410c7a07d20f3c89309b20e0c0f383730226009470141e789220bdc33c86330c72079a302c46908ce30d22fbc43508660c649ab438587c20e122bec57d017509b613680a312950c9e05183271319021600c801f15be02122f5c59912e115162e085f68a1b00c48f544fd85822c92153c2a70c2d13861b486ae88eb0dd44f9446f8dc22a32209c751151d104601b843c80930af4024422d83be08b2202c3771d990fae2ed887680bf0b7c02f43e787da3af2051c70d0145096e00b8e168157119c27040698156096a000c00100d10d6e2e39350869711fc302433ba62217aa174c16914dd0b96258854484df00bc7c6425782a23e9a10fc16f1c59072e7879146822722ac051c07d0eaa028a052c1cb026a15fa051c07d0226028c48b82e5022622a405180a502f3009416440a38226029405182fb1151028e08980a500fa0c9c13783ed0dc2028c21184250686087c03381791ac6034a10fc113014a01f4193826f07da028c212836b124e1aec218843504ae260c1b98bbd048e0dd445f835b08460e6488d821f05d10b9608980a500fa0c9c13783ed014610941b5892706ea22fc1b98bbd06b6108c1cc82e505d30ba41948b7e85930c04145426f8eaa262a0f3c1f50111044e0f3851d014a0ddc36f80a3064e0224089899708420d341f6821d0d8a149c42741f791ee23d4476822511d5044e0f3851d014a0c9c089833b12d224ac29580ed1185044e05283770dbe028c0898ecc83eb229444e8439113d079e03e80a3014a0ddc19388731d9a1b7c1f681b38842044e1718d5f0a1903ae4268960814b11bc136808900fa1d644a1851d0a2614ac293893f128222dc49e8439098a03f44a2863d0c5e23cc477894709fa0d9c123882910aa1f1c31086810dd5028e136807d01461d4c13680a30faa028c136870b0a3a07d4466893f01d622da051c70b092a1234052851d03e207e42c780a30366044c35285df1d5d06ce19388ac8227106420881f1004614740fb81e706ee1b7c00f851302260d640778af5022209bc40740ef81de22d446580eb124103be42388d101da22ba051c1f10046006424681f9014612540f381470b82159c3b040a58e160c9c24a8433092210c40528355069a0fb41f583e7080a10444bd893b11d216ec364850b125625c41d18da6814b06cc3858377083e0094164828f077a0094052807d0e160fa407742c983661c2c1bb841f079e2bd41f4807d01df1d6407788d28367222c03e832710e6104c385837706961ce439e81b305921a720d9c495092206cc93c434b86960bcc23a888b80fa0c9c4398025206a0fca439c75912f5216e2368c588fab07bc44d470b8e161d5403e47618ec207c40fc888e8ec3009400c801f0046234c0f692628e1709b44a4870b0773232403e432780fa0c9c1dc470b83f222a22fdc0eb11b1105e46c896701d62302202c49506ae0f9c5ab43c183f210921dcc7490e862622193c72b00fa0c9c1dc851d07820cec20b840512510cee18c833a882f1d0c03e43c18e86259a1dcc7430e9e25e21b2c9530a3a253a19dc6df092a1b2410e870b07724372193c26d0ec201f2136c07d04da1cac1e0431392ce10e44bf426d80fa0fec1938417131a01f421a843310b618f4362862f11f23b0c4c285fb06ca0bbc12389390db6144c295831307c225bc46080fd0faa1f0c13685270675216e20b808900fa25fc2fd852712b610e428e8966909f25744c0843912d1213621c8972857712340a782bb0922437436f83190d9208748ec811702220224217801f086214ac2938ef71dbe2134075894f08da3aea426c42f086222ec45c84e3169503be49180ef12c1211e63d892101d222ea3f7c91d01d222da2fbc6ad0bed1d863a1894a8ea71d644a1474d81de259a2fdc75b0bf50aee08882bb21b919ae335885a82971254011814b0402051a0fac1f511351b1e3af807c8d5b1d8c3a8897a85031d8c140466b8cd625ec3a689768cd71d843a9898a8bf71d8c4bc45f78e9e253220bc75b00f9101629580ed11810ff63b1807c87d312543638b7a877f00941df438389220fa4989434b804a4002174c9090eaa241a100c5ad1d9506165a7828a82b308045454143804a0ab414740a587720a3a044c42f1ab6123405286570c12056417483770c761b7c32e808904ba0ff403e8495086a124410e834b07920f3c1dd82c123b21c2c7668875030a231c77a890b070607cc29281428707022424a8b7b1a0a10bc100838306762faa0c2c3c90a5606121a5c377092a3c347ef841e830b0ddc24a83cf07761c2c76681f9112e2234074888e82b3123405286570c12197417483fd0866061420281591dde0d5c681415986960562202c42f1ab50d2e246865d077601f446484950e160fb42fb8424830b123432e82e907fa01f4217849106960d0c10e8159079e0b0420b91d9160224b20acc07d1192125424680190046108c78281f903ce051c05181850ace0562052c2e9011209741fe807d091a10bc00c8405101e17ec335834b0686) (ReplayFast.packedGroup 6 0x1fbc466401f81fe06cc3618185026a016c00c801f086207b40f481ef00fa03ac31e8087077e037c5d540eb830a016c0f781dd03da06cc03e80ff0d8604d424a8491077e2eac1a6914d0b6e143c07541b384da12540c2805b03da12340fc858d03e603fc2178433014606cc36484f50146105a0d9c8d901fe24a41f4874c830b03fc246818506c619720c2c1b301fe016c01281fb03760ddc0c241bb836607ec246865b036607ec0fa807d01fe04d400c801f0c7a18bc04381c104720efc28e81ba84731b0c3548baa83771bd403e83bf0a2606ea0e0c6df0d5233ea0ddc495092201f41df85810bc616fc20e85930d861b7c39486a5047206440dd81c106b2090415288b7127e03b448e42a587c21d444c3892b118625c447d831106be03f4227834083f703fc02d83d923a60a9432a81fa854b0f6403e851d054a1bfc1df41fb80b60f648e980ff0d8601f409a833306262eac0fd4313938e357a0fac0a300fa06cc07f813506fa14941ab83130a5614641b1865503ea03ae075876306650d8e02d832704da0c04202431381fe04d436186c506250d5e07f848d06ae1b0c362865e86af0d5c07f837d036604d4246852b0a3219740fac31b092a124421883d31756108493784230b6a07d40a180cf010b0214233846d18b502160428e5286af03fc03e826d0d8614ac3548bab077d07ee09a83330ea2213a0d9c1b300fa125400c8d5f06362a8458f81fb15f21034466815502a601343e78ad0836701f407f81b30d860d5c5d58363077e14ac28e884706cb23343a888da86c71b7c361843508661aac3818cfb0bb2108a0d9c0ff0dbe0c9c13683ed06ee06cc2024319891a124454491d901c108e618c86df00b6123467d926d126a08e47be80d286af03fc1ab90dd01fe1b7c18c84c086af03fc36f831921ba33ec1e4826c867705fc3e740ff81fe016c03e8327074a01ac0fc831b06760c0c1b983c108460d5c67d433b81fe01f41d2806b00b607e418d807d00d6016c1d281f9064e1244218931119f6108c17d867b26b60cea18dc343069a0e0a176c07d00d71884035898a8287050c4bd85eb11d1050e0a188e30b2e23820a1c59b0b3a25aa07fc31b028603fc326805b04da0bb41f683030781037e06f8a90863703fc1dc42ed84da0dcc32641139fee193207fc42f08660bb41f3807d01fe050c3af811285db03fc1fd8201850201f207fc6e10dfe0bdc0a18135040203fc49284391242185c176807c85ef10d4219869c85db1d744914201828612340898949012e0fb41a18d5f05c6107c1e8865a81ff1bfc0a1813501fe025c19983ed00fa1d74075916300b607e4190853523b611d41cc83d1060607dc3e840ff86c6357c171869b069a0d0c18d802500fa03fc6cf841e82870bb4363814305da080412586e10dfe17dc365891d06c601f407fc34d0dfe10bc21982810e763a042d4859311ba250407f8771127e15ec27a41438402092c6af82e3069a0d0c20f814300f90bb6100824b1abe0b8c1a6834300fa0bb44a4841f02870e640a142ed85da195448341439abe1a1418d8143009908061b283b904da016c1f681f9014626241b1820112720dec8e98f6f1212221417b437b891a0ca432e4201814610d421987071d863b2c10091630da2164c473896f1ea2259a194c0a300b607e41f6830106520eec57f8ee111b2052c49c88c1014a2dcc4734365814624a4136836b07da016c03e88c903f210841e48b5085ef3b6447c424b8d962eaa09ac135127a092c1fe8952858f217434341358496254c02d80250032007c01186af02f20bdc1f6807d058e0c6c1a18d5f125e109420f868503c607b45b28af911be04d446742f792ba092c17b895282f305e402d42c985f60b22163cbab00fa1b0c3ae895882f30bec0bc805a8497092c4ac82c712ba1d2403e42c787ea092c4ac805b00fa1d7c49e830303f20dcc766424b8b82092c4ae80a306ca256c29586ba84970fd431b89570db60dec02d80a312b614ac45c807d0c7a144c3a8895512a224f407e830303f20b1c3f184251222247c1ef824b0ce20c443bc43f587ea1abe051895a87eb1abc4ac85c100b60094295807d06ca1aec4ae8751127a07e41bb8b4f07ea0a4235dc8b90d862eac18c80ed123d1abe373864d00b601f4051875f0e92256c49e895d0d9607e41f68bab06860e0e6af82e30849044e089896483cf304c2338c148227256421c897c80b701f40f3805b0226226c44b875f115214742958383113d044e08983190d9e2eac03e805b11361d44456469d86321b3c35543e38dfe43aa0f3c1e700f90f861f183e11275151620e828e85030a044a1875d1291079e0f388a2877f1514356894283cf016c3b1889a80b70efc089805b113e1b340f38019004a007c011869d0af6498c35783451a251abe1df811300b6227c36681e700fa107c1a18377175622a43a588ac877f0efc089469d885e10cc27a46218e9e1d244bb41e783ce188403e874f1145079e1718d5f0226079c3668bab1159188602d889f0226185e217843307cf15ec45941f587a6123421a849106ae42fc0cb41e780b6227a04bc6cd175502162348c6280d71d243ae897a80b7079c0898435004a0064219801f004601f403586e10dfe0fb402d9263010a1d7435586c31151016e089806b1d0222448b288a101fe0fb48a685930dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x934641423b8d0a27aa0ffc1c103fe08ec136824b050a019c069846b0c16321424d847d02e626840cb8eeb0cad09b60e081ff047641a4149860b00a211ac13690d11e8e09743c388071bbe1864938426d9722320a125cc8f1aaa2ba45c88d44847707fc0e0824b047609b4142cae905031a1464a423b838207fc125823b04db32146a78b0d161208e4055423b838207fc125823b00ce034c0e0868504a611ac13692a31aea1a14140878705090a0634281c100a211ac4038ddf0c320a943be807105d60a042f8860d0ed6320a152c789050b050c64a42818d0a01e412e83cd0c8a364437a84b9170244d433c426d8d0a094c028846b102e20643c4877f00e20bac7a38c94849701442358d6f191e35540a1824f1bea2ba4125423b83fe070411d825915d21a0c649423b8476096622f8d5884a700ac0188c8884770144235823b0d06324c126c143049e37d4125c78721a21ac48d3424184c21bea11dc6831ae507fe83381f30382129c235820103fe353c8c784c30473173c00841ff83fe00bc10a84a708d6019c03f877d0ef61dfc3fe880710321a146ef916b0986186427b82390be210f46ba42398946196c32b82c11aea170421d84d9043b12f433a867907c60b7c96292490a6508066aa86851b1907fe90e81f79a7a1a146a541f383e607d6341845e83e735643428d92838307dc6b581f51916070483481f305264bf441c41fb86460cdc50641f7838207a458d8079201e188c0fc81f71af107e600c84bd093e1c7c86041f783ea4dcc64541f5838207a458d81e380f20ae40f141c1838235f20f9c60b13c22aa490984d90e1a35e40b98b310ae235ec0f7c53b10a507b616e8497093a011c82a87050cf507a66a886851afd03fe29c80ff0a6d078e062872e83bb03540e0c67f1afd06ee43786fd183506ce68e81ab09263d3c5f7854f19b215542ac848f15a22b5466f81bb199e06cc05c801320aa331c018846918ea01343898e248377347466f9127195a4a643408cdc836734742ab8ad115aa1564777848f0cae347466f85590a9e06ac63a906f0aae34745688ad50ab23bbc2aa854f091e06cc4f08cc6836734740638bef005a032c6568cd9039211a471290650e1a1c4c402865f009a1e1415e8e971a86347464e4185862a0c5c3b2417987ae0cc20a3c3970b8a02120a1c24f236d03fe3688fc881f3150c43340f58646420c44c40a98c0a37b42368c32814b03e400180f4814700641298259004d025e00c83f704a102261818cf680ff11ac65f407d8066045c04c406b80d6054c784406b9e3615fa011c6e51a4900660448019004609b202dc4a704aa3a7422a4025894e2b1426140238146008c00c80251312148400c81b2804b1b9c03f80230a3a146c07f40238032016c01183ed004a05e404b81f900d60f04211807d014624241b58373177a0e644c48ed91251025e012807f80320ee2012c0230032016c01282c90146259c1f6805b080a2bfc0f685fb118101ae194842280470064193401f86923eda00cc07f014a00641df807c803300641e9805b03da05e421140198046029403f801f00b61254246801900fa01ac1df86df0d86025c18d821d0a4202a42c4831911b61d3c46940238046123400c91088047008c0528719014a01fc00f852105d9008e052807f003e016c03e802303e614b4335402380fa029403f801f092a009400c8491004606142dd814703fe01ac32086350c76145c33a81430fc608ec51388d503ee0f442b3418580fa070402d414b8cc233749648cce814b029400f87e300fe01f429383a4814b007c03f805b092a124405281ef0b02144407785e30b7e00942a240ef8b020f6419a40a5803e14a428d80ee812f0f448e9407f891a01fc1718d5f0496439a03fc01f00b6123404b863900fe18fc320865b030a0774370807d0dfe10d4248848d217e33ec0dd81e3068a0dcc39c914d050219e42d6814b0bbe0a1c0f481f503f622fc49b80a511c907ee342875f0742012a0fac8d70ebe23320f4c04d1fe639ec1d041e385521244142835304990616149825d08620d0c1a78aa1175e2abc14282bf16262b4204bc01f030a120c00f8523012e2a842188baf0dc21bfc17b839b01d6357c02d8aaf1c4642cc13281f715a223b4458809d01d223520c2c01f030a14b40eec52900b601f414083ed15fd061621a80250866061430486550d6906160c286e10dfe0bdc2468435092207dc0f18aa1217e07720f1c6e10dfe0bdc0c284350922078c860872706860d346af807d009a107c19184091239078e37086ff05ee07dc0eec1bb108e23520ddc05b07b2027419a819703da0f8c10041858dc21bfc17b839b003e1194386805b091a10d424880eb19f642fc03e81851b82366402684e302ea10244688f03127d06160c286851b35061627190650b9e15aa09ad2eb193903ae5508b3a803f03ac07f81bb03ba14ac2188135003e03fc0c2805b03f217841cb83650a3a0aec42341dd81fe10c409a81bb003e0e5c0c2805b03ba02141df86ad03e6078c0a1850f0fc6211c02d88c50ec2166c46d41dd80b6125424885bb0383078c1df41bb80b6031c0c240eb803e03fc0d986c3030a1b7c09a84310dfe2eac17b834d1abe037c8a682e3025621d42ef86370d5203ac1e88f0c81d701f421881ff18ee03ac4b589751542113c5d740eb8ec6) (ReplayFast.packedGroup 6 0xd8c2e89175102e205440c87fd100e1dfc21e843b0be217d426d838917ce2b0c02880251bbe01c437a861904ba088411188510022191c3878527137e26d40bc89d8871345d440c877f1d2e0e0e3428bf686c732bc3428ce2843b2f941c18c9e838301641d081c1147a00f461b811b07121a520e0ca3d007a128c23381c104aa1a146368e97043a1df416090ee843b170401e8467094e3a5c3be877b0ffa201c21e843b1bbe45ac2f884d90c3213dc10e87f6838300f42518467102e20643f487fd0efe10f42f8865b0fee0a4c160870d06c607021d0ca3d07410e0e01883828743309c018811b0d2a17546e5439b82de055c5fd438388ce45d440b87fd087610f435e88190efe205440385d107050e463428ce8871f175467143898baa00421a9c059147a0d4a1c1c46700a21a546ef8071023e1794123861f0d061f121bdc5f106cb0abc914909506650d8e20381671ef50d7e657868319c10d4e1a9835788be38021a9c683069f1a1473941c180963a5c621405980b20704609886f03d10d3625c831083d301640f441f78a7a2ae20f7c391265907b606c8199243101ee1c7828e80b3016484f807a80b301640e081f7181902b637186df0c91016603d928b03da093c056807b038200cc04a878d1d3e40a424d860b13c2305c32b84d902e62cc43868c1903de15c200cc01900b10d0e00c8ee486830064578433580320f2a084c0190211094600c825082170064085433380322b8a080c01902010cc600c8cb486530064982432780323d6218dc0190b4d0c6600c8b86862f00644f443158032405a189c0190e010c4600c8f8a8617006486b42ed80323a6215dc0191e450a7600c8496804f006401340ad80f6070481480ac85030974064424d8a4a1922125c38905b60a320f6c1ed03822f8c0fbd02900f5028603c911915d501ee0e0807b182221bc05041078e4e044203dc107014201ec43781f684032a8c6c641f78382119c54a90e9182d0286083807b0142119c6a786850f96028657980a08223129c0888293160a1642088d333102e09542e090ac8143044405041f3857a481a0ddd331222d04468748200820f07b40e08be310de07b4140407b80f60704083829d038206ea083d077181a1a0c8638c1a80f7070403d810710de3042083c07b03da0704083811110de0bb2088c1c10499041e4378be280f701ec050c2bb1a9d01ee0f6828103ee0c2c03d849f0066119c03c81f301421a243c587ff087a17c432b871b0e42092c58781f8814301e458a81f880f7065c5b1846700f2459c88b8f330f12205c12a85c109b217c424189a1020e0444506822313fa01ec050430b838230343428c1c85ef48dc99e4281850232120fcc019093e32d40fc8e110d32188c8d985ee85db01e40ee8ae085bf006470f424d849a21bc23384a70382303c14d8ae71e2909364378c0a849701e4341824d0d0a092c3118aec859311fc68a42bb8d0a35d2159c14f17f10aae13a80f6853f1544777428596ea0a3a0f6c2a1053e0a1424e81ed05563aa20f6c1c1053e0a140608019153a127425e807903d9050600c8ead094632d40a09006850b0acc142829e85670a7c0e0807901822a7412c81c10182304c6088467182e0acc2bf8c1715ce4ae2159c01909463a649548c18853f0d440e080ada35a3032022c019008a3ae4911820d207202cc0568ae3004e1c2426a922e80bb0b5c25e80bd1e7600748d7829100ba39e4983829f06161c1c0df8eae85570aac9b3428585ba096c62042598032128c65a84bd1c3e07e470886230fee185433a42538dc64bba0ffc4bd018a468c39741e390121a3440641c184a607fc03c81c103bb12f480791a30c4607e20e0c1ff04a60a140f181c100a211ac21581dd0cc209647a390d10f0e09744038ddf0c320acc2d08d72856700bc7a3878b0efe1ffc3c390d1011a4cfc8d3425985362a546b3425384b207fc14281e30382094c1598293094e11ac80786191bbe20243ed878910323d1c2618c8f0b9e3252159c02f00a2129c23582d7097a403c33d91a30c3218a46ef8809101a1f6c3c487fd0f0a206403884c304ba0c1415986590be210f455e8d7485670fb425e82d700f21bfc39d823b082a03847f08c8920ca323a129c28503fe07040ee86611b162c9c59482531ae50a9610c80e6850b0a840ff426d8b86278a0f1c1e304b3427c0ff41e383c607fc6a0829d1ae619fc6ba423ba23234320f1c23b03c607fc0e08259003218340ff82b3245242547914259853a03546498d8b164e2ca4129c0ab0b9e364a11dc1e304a607fc0e0805108d601e45838c8303ba352480786190c46377c02d81f9101235143c487fd1fc2159421d41e383fe487457e8b0703c507fe13681c103fe08ec12c928b1a9d0966142806701a611ac12c8c85093e33b49b34285850a419c6a742858022006422f8d591c3e355c5868b09005e085424f8051094e11ac2e491d700b61a540128817102a206430c87fd100e1dfc21e916b00e21bd42f8822301fa097412f82670b7a196c3fb84fd0c8e215c0bc804b0846149c3ef83ff14b109b611d81c103fe01fc3bd88071bbe18643418685049700646c984bd0cce19d211dc1ff0476096469e8b0f00f2426a11dc1c103fe08ec1258685202a352a125c24b00f21a141268b2d2135093634286831b25092e028846b1a82)) (q (ReplayFast.packedGroup 6 0x12f4189908487c311f42e1853d07c200d4834851b05261fcc41c43e1894e0f8460f43cba0520e0c2df85bd07962ba492f878d1d3e2a8423e84a108fa15f21e5caa108fa17642e78dcf1692214c3f38d1513c2126c2a9801709e63e4c1e545d98d0a129c616846b13c516f61c185bd0b7f2a8423e85bf15d22ad42da45bf88fa2d0c2da45bd88fa170c29e85bd24be1e3474f851a8b7b1a142538c2d07c311ac1364383830e0e0c1f08acb092d0f869458383830e0e0c1f045bb818e43d414184708707061c23e838316ba2b1c2dac4bd13c2126c3058aa90b530c4c22385a92109088623584a70a7a170c9518815100e1f5c907861904410e0e23e8187154240a41c189e10936182c55484f309da111c00b8f9307da2b642da45a9802e3e4a1c1c47d0b522a8423e818713c2126c3058aa909e613b422380171f2616ec29e85c30a3620cc3bf807f070516ee56b85b5a13a0cc22d4c187193e40a429e85c317ca146c2358bd884430b7425e85930cfa1cac76582210b45169e0c383e08313127c2f08727031242ec32b45a1802e021a2cdcae90799165e0bb93248afb126c3058aa908861c3426c81730ae5146e24d860b155219bc22144a18936182c5548443088e1b3400b8f9307da2c72119c81710321e243bf8f4705d63cda0c3c51b030e06042508f630afa061c048844d1a3a08ca2c8ceef10d915f628d81870a9e1284198457b866e1b4c32d456b89421c9c2b3c2c10cb9062e0c592c68a4710742118a38830f061c1538522830f146c0c384a1055e444c00b91c50edd151601f80c1094631247dc4537841a1dba299c48d1d2d14a63428c6c8a4f081c3ba40cd819a385a291c44d0122009228ec68518e5146e048844d0a2a0d7a246c48d0ef9145e157825b26d914560618d1d19e6128c8444431859e376c73f8676882f10c420b83d08a2312ec28a435f804a431c1af40198082083411a8fb300323f6a1afc02517220d7a27ec0310ed90d7e02c8025243a0d7c3f084fd20ee2faa27ec025243a0d7c51e805886bf338406a835e89eb21bc6354025804a08cc26ac079092f12f48d181f88307153c0c14431a516332a1ebc54f057508ce012823308620c9c24b83d710de10d622f8cb287af08cc02c843501aa32c41eb8be6898317c4248449784661a0c1c844958baa172c6734491855a2c920c1c1831d6510d65fa8ce507af172c1eb4431994603543418c968467009421882328867153c14e43f587ea3082218c079229e0962119c233004910be6d990291855107608180110816012a202c54909760a72119c059080a016421a842f055e12841bc82af00f208cc1508683083908ce2198232885f10d402c8327086207d4217443580b210d419384910baa172c1a88c70892300f42338255102e12363fe9096886b0abc028843510d9101679f840508eb36cc227c67f1b69101615784a1064e10141e8844f25f612841bc444f86f230aa17ec1af05f910d62f8925a886731e462944318572035425080c518f2029c725818110d6349a20ecf3f186108ce20e8f3f0466314a217c41d0d0a3cfc727441da0ce37a220bc5d50b9639d220ac721271110162ea85cb1b9d0f4601883d087ff0dac19743fd871a489414780af27010fd64378d94871f015c2be40f580720a5407a400d801a2262110c19910f907fe16b825281eb059c07a40e1897246947a14025804a21bc070408b802a022a070c02501c207fc02c838f0ba208841fa8be517d63a1423e860b13c241a45f4819702d213cc191833722aa28421faccef102a201c9bd4221844203545fa422188d6014467788151032201c3bf8ddf04421864017807104ba168406a8cca871f016451e80e083ff0e3c03c81fe871f01648338a3d0fc207ee4108c5281c30094437802500b20a8464f8bf108d601441fa838f199211f44f08e8501c2065c27981fb19790e3e8078619071e016a1fac0d519c10fb625c8313079507fe15c81fe87d3066487143e7864602920e0c16f0bf9040e203936a804b009408181c08463066476b410380b208c4814810307c10f8e3db923487c332a43428ccc87b304543fa43cb8972468c74d829c877305bc934925086c71a146da4231894e0f2c1b183b919522f9c4f08aa908d61f4c26c870d04610ee62e883d908fa126c305844700520f841dc838287c30f445f243d997d60ee464c43cba0ce0f242e883cb1b2a30c41ebc02f07a3046c34a43cba0ce0f2c1dc83cd8d0a31521e5c7e118410f266f283c18d0a39221dcccef103a01fa0e0c025077207021dfc68319950ee681483b90777117c6f443b9a0520e9634183898d0a393a119d029175200fc25184830182015c7cf83791892020c13982330712384a1d0ce470d0637921c4d051080e0c8c0d789ba86a70a541918713076d08763418db28383009402c81c1043a0d4c6778bf50d062f9a1a9c8190efe0d4c9268be686a70e242358352871320643bf822100fe0d4e3418bf484434a345f2421d971e33820e0c05920ce070410e8cef044230c210ec05920ce20643bf821d249a30c210ec8190efe016410e807f04410876610846b043908863418c52843b20643bf928d184107067858e46804b01641a98025020628f41b1410380f2120c25e91a3020505e63428dca820700fc0608102804b0d4c02c81c101a6198c233821d007a) (ReplayFast.packedGroup 6 0x97c84f830705c60fd212fc25f00fe008c59b82e31abe113402c90cb08e909c6319865884cf170c29e851a84bf427c01141d18e1a2aa20c2c4bb04e209fc11d407f8046427c03f80350046129c0c281c904be11ac028907101aa391c8078619241e202440687db0f121e1440c809300de0744261425f85c6357c01a92c910de313c629816d227e17443c3878d1d0e1ed4807862905ae21bc55382a3067a45bc1c08199207607645fe83fb1ff609fc182424182da07242c9891b24a214f426c87430eb6167c0ed84f707b1061603f8023089a01640c2821d852602ee065833d219e0b3400e8309017602dc20c8881035643ea0e5c5c31c950616215844d00b2072c253846b006a02543c38807241e1864807842b089a01640e5846b094e00d4789821d0546061210ece4f0b9e391a0c2c46b094e00d404a8787100e45ac028878b0efe01bc07e920f0db60234215818521a2097c1338f130b82113402c81110cfe186c29d84c70b2a13ec412882d103e209c3ef887b10860f7c37785d70a8215842af880b064a1b042f886591d7a121c72641cba01a0b8c6af8035189e2a9c065841b2196314462981cb05260a6c8c38c3c8397023404a87871fda0a8c1668669135901fe03f802303960a6c10e4239863221b210ec079092e4a2c06a8a951c25081633f8e4a83974a2c01a807f00f2113402c8023094e21bc1028f130baa125c94581ca840b01e423580d503ba314a0e5c0d51c9d056608a80e9864605c4052407f8046427c011807f02b20b8c6af81dd019600d425385e10836072c2618f130d2a205c14981150f122cbc1028093065e03a44df41cb83f22eb40e581e283f319fc2e48e4a83c739346b28d2882b321bc1718d5f03ba07ea050c2d704a6432a03fc02308d60b8c6af81dd10de4a2c0fd402382b2008c03f818708ce028465780110b9e37f2088c42b078102860c38221086901fe011807f02b2119c05090e91b350286110845f1b3901fe0ac802300fe02840c380110cfe04442e78255102e20643c487fd0efe459c83c8bdc8223119c2538c371c02078c90782dd097a220a050c0a1002219fc11083271c09041e233810680ff008c0ac807f0022113402c811125b6119c0c384a70baa19fc78a82551c020a4c14d881705ba012c3c4922500d6459a088c467094e0444393804b00220a6c991407f804601fc0ac40a188ce129c08887270096004414d932680ff01fc233845f014243a45ae8b670b7502868748e0080ff00dc23384a702221c9c025829b0d123c548d3878f0f0e1e2c2e084d90f82201c3ff84110be204ac10e4023830e008c03f8685194901fe0ac80230d061a140508467030e129c5fb8ce900fe12f43bd880725bd02863418159089a008c012868508ce2a8401e818703f233a411c88170ffa028421d423984aa1704095848315de16ea0fcc22119d102862718ce280471a140ac846721d202840118dca82f346dc3c5877f0f0e201c23391a70ed61af41208ffe804705642338023014243a43428ae918d90286050868307050286011868315422ba43428c73157e07e2011c68302b2113411c80230142016496d817881430564341823900461a145508dd1169216ea011c4a708ce0a5c92f8f15234e1364342876b0be21e1c403878f0f822a841e5844d00b217442e08187094e120c0118e73026e09cc323864d0c3218a437a84512232028427b92a484e7015c2418023050609cc88c80a11cfa44d482885070a610f2e23391a7094e3c5401b85f109b2170423384a70256120c29884f708a6114400486190c8e097411380ed018e265211cc68304720e0e34282211ba108e6341815908ce2a84226925f052e1e3c3c387890ed61f0440388170d0a08e402c9281092e0c9c73a423982b2129c2338f150b820444393809b234e00dc09585f109b20876241853109ee114c22880090c32191c12e91fa82b3056410e8239030e10d211cc383043a05641e583e11c0240a411c8c3887c34a2c1c1423988d6129c11c89e28797087422f43c18912201c7034383843a05641dd421d8d060872092c12d024a3b4210ec15907121a0c1c1821d02b240a4574851c843b056410e838302b21a0c253842f251611ac6e489e30b9e37421c1c1590d06061c1c84363a0d61eba110caa1092d05661e5838302b208845ae84968443088426a40e181c22e92110d0f304422ba4552849684432cd424b415987960e0c226822102b22d746f28b551b2a16ec01a8059227e1e1c74383631bce015c1218fd92352341a1b1c383079605646f2844d16ba08845aa85bb00b2129c6ca80350ba244fc2be878682b30e0c1e5822102b20f041b1925f0d0a1e1c7268e8700ae090c7ec91a91a5105661e0844d094e061c0ac80590b96015c29e836324be08ce3c381b58fae2ae20acc4bd09063d3c0da8717033200a40ac80930f0e3a1c1198ba3174216ea119c68520c234a2110c187094e11341198de5186211ac015914300b208846f380110b9e3c4c2618b47102e4b9c3c491811a0d08ce2cd8187094e11346d78c2108d6450c02c82331b620f842e78db487c300ac78984c3168e205c9738789230233fa119c05108d608cc95143cba5160e0c55083cb094240a41f0457d8fae015c0fb44a188fa2d9c2da43e1954211f41f089e10936182c55484f3088e005c7c983ed16da))) (q (q (ReplayFast.packedGroup 6 0xbb401184bd0662468c2ab85590246419c5cd81419dde0d92093c02320ce36b2091c0230246354c60a80ad1a85048e251802302d23cbc61a8aaf184a318c7778f190fee196c41b870d05260b043ee902b0099021e0118cad193a2fbc25e8087036643b466380ad88d23d5a043c02317de014464e8039195a09946468169023601b43c087b50ca2337a038c11f2052008c02b8069198e32341218cdb095a14f478c85c7036a20ba034c0c10281013e011921d009e2fbc0348c7f1dbe01c42a1802d09c611a46789065009a20040f98e9f210d01a6011921d00d201c65c88cc680d300b4028805f097a008c90e8ad115aa1834234912920ca32343fd88050366201c3c2807104ba01a466d84ad08aa1864322867510461bd476581a906b101a60d5805f097a3e642ef8309230a212c93c84f70a02115c30c86f2809f008c90e8ad115aa40a402b827d02460104663804f09c605a40348c7f031e049c23285a5015a021c05584230a4a2852093d2b90ba6337a034c0232052487456a8ad10246013c663804104fa015c02f817908ca3a242d280870dea049c034417980ae2b4456a8cbb19b606fc73e80c8828b428c89f857e820f3ea414e40e1a1fa4182055c04d083a3f046a9406f8036051202dcde32252354a029c4a306f1013e6228c8c8047008c5c8806f01562a84226805904d611ac2538787100e45ac27b805b2022127c0298789102e130c2e0920f00a21e2c3bf8f3704ba1864015804f004603840fc860d0c8e1914290914503c5038625e91a3208501be029826b08d6129c0558789102e130c2e08aa1009e016c011821500de4a0434180e1064e392a070c0e1213502ae13580531e8e0a4c02d90730045013e135805b00a6113408382e3015613a40278058820f041c135846b00a605e43fe84110be21e248db829310da016a0bcc053004608540bc804b03ba47320bcc0530efa3ffc011821505d605e2083c053020e016a135c023202609cc183826b03eb07d461c426b84e6097e341851c80b7016c80980228157014c011821503ba459a02dc02300b602ac6f28683218e391a055c05302e6016c1e48aa100a602ac23584a71fc21e2440b84c30b8201443c5877f1e6e09743c38807241e18648b584f700b611348a192a30b9e0164011860d236219143788e4d036e12ec2db846f0b7102ae135805b85a2097c055805300aa016c3b48053004608540bc86830532431c715405b88ce014c2538177065a016c02582eb0aca3ffc810921485a3097c055805304e649ea055c2d10046014c908811680b70144029846700b61b6c055432da34e159478a42d184be0f240298023094e1134168805904d611ac7f087870f12201c40b916b09864a8c27b85c10b9e0af43068e4d24524254795426b84e609aa168c27300a641c4135c3cd1861097e011805304e6459c10a826b04be0b440bc81dc84d709cc12f826b05a314a461b426b80a6459c3c5877f08ce008c10a80511e6e0bac0ee425f8f52014a051c0a30c5901a689a806915d5061e0b6816b1c5502b613e85a51f3218340568041057a297c0f98fc3179648a4196871d010e1aac28c852509ad014e02982d106bd014e19a825f0392061c0298ccb01aa169a029c335030e097c0e483d906be014c06a84170705014e19a818704be12541e88053079619fc5fa405384be07241af80230c1a119c10a804104fa120c02b808707c21074211852314d614ac28f864914da29a430c83690d661bb402d887900a609aa1f0c60d08b50f7e24f8da887b30c9c1af43cb84be061c24a83d117ed0cd61af849f04be008c0c3860d0cae127c30690b50392116c211841d00f212f419882df066a15e41e583d90b96285a1ecc3d90c1a116c0aa8ac921350f6624f83310a9e2b0484d43cb95b2426a1e0c54b245d0d7e12f81c9089a0d7a1c1c0d5042d0c9630690528613177c398848684bf097c183d0c700450b4680a802285931834154886c84e741dc01142698d06004212fc18704be008c226805905a20e44659425f8046113402c82d103e909561569224848f010c164421d89363e5210bc86f17e9047e0d5917e80ff03640ad80f6804b182c24d847d088e005c4f084f31f260fb45544023889a01fc012802301770a8c05d407f80fe047c274802300fe113402c82e3043a047c0ee8216809f032c02741dd88ce129c3c3878b100e1dfc3ff920f1ffe385490a8411048e0d9c2f286bd0f89047e10e802300fe21bc1718d5f089a047c02c80d525b630ac0ee8c26843b01fc10e84e9043a3c84011807f08ce4b6c4378789102e095494085d518da4b241718d5f092e0c9c637421d80fe113402c811f04be008c03f8217843a46da027c14f00a200dc2338217022e09540d587770a9e17040fe848b022a013a12fc46700a2023421587870f161dfc3ff8fff242a0a94208411f804601fc437811f22ce053c08b81ab19d638a493d411f80fe119c011886f05c6357c3c3878b0f121ffc40b921504aa136408f841b1639047e2e080cb2036045c20d811f01b2097c55b90cb18de19fc638425f900e3a1c253842b0b92437c8bb81990b323e44228866518e5047e60285c9181101be015805108d6023425387870f161e24403877f102e483c8b5806f1e6e4a0426180fd023e091c2ea82690d1e1f0c0888ebf098e13ea03fc02300fe) (ReplayFast.packedGroup 6 0x127c093425189c60c8c124c6e901ed016e156919d00b507e60ba84090e263dc43f8835283e70e5477741c3853636620d4d2590ae5013e02781a9056e0b8c6af81c30972468c16b900f0cf618a439a818523f208ea0f1c1dd036906a60d4804f038607760df82a322dd070e02781b58546376c765883a8367173471341a9809e017e16782a30862376c73f9307150a425412492b0809f017c02741a78de214d20bcc4bd05ba20ec1568679198645341384135869a3bbc32d41278a9e0cc206fc49f066e1b54390858e80bf017c06f80eb85ba424c67a40e78236103412b40df80462b4424b40ad893e195c392858680bf02b487980df015a013c02f849681bf039c06f925f0f0e3a1c027802301d503f624f872707be1c9432b40eb893e125c1988b1f0a9e4a7457c40e7809e008c0738bc7092d039e16f804e81bf013c6af8496815b008c0568c3500a2023421580df1bc611a4027849f19da0134073829b0d122c4c8d387870f161dfc1528df481cf008c0568b6116ba426c6cc40dfa516013a056c023009e037c056804f2516356c24b40ad886e02b424b40df8046013c06f82c91849037e06f804f08d2014424f808d004610ac3318ced009a0a648db8b131bea469c3c3878b04c21af4403877f0c3e143422b80fd098a44c441480e7102217a42fc40df809e008c24f928b01be414c6d640ad973642cc557405f865603aa027c023015a017c71f8aa90e1a40a463090690526013c0198df71722370413282dd055a01340b8832301321e3c3e087dd044e3e5c1da405f809e024401180ad1bee017c63084692166431c09a405f809e008c0568bc31782017c698811722ce1e1c74385bb1b024a74731812385ba015c8228483097a19e433d80bf0c5216b488c85b320a24b3206bc4df09ce202a02fc4bd004602b45e18bc11bee013c048811f1b020594241805f1b820b7412a8679024601340cb86090c660c8c19b89fb05ce2822064cff70191017e306827d0082017c09340cda0de2782056c04f004605cc8b6878d1d3e02b425e80cd028e378a066c023015a2d845ae804f22da1e3474f878b1f621e1c7438033089a43a427180a90b76354c78c81191bf2090c68540ad819a02b406b40fb8e1a03ea06bc04f22da1e3474f87871d0e05cc01184bd028e05e2056c0cd015a013c8b6878f0fba05cc06b81a7052e06a40d5883b10fa0e541c9873a835306ac01182ed0936391443e92e7070206ca0d3c4bd22da1e3474f8173028e008c8638dac81af12f4027916d0f1a3a7c3c5877f0066008c06b81a7189a35b40288f74834f05cc0a3caa921da1c3429d80fb9ae215c206bc04f0122034c25e916d0f161dfc019802301ae03ec6268d6d1c82014408d85c71bd60bbc03640fba0d22aa487682930e1a14ec5c88ea326b2350a06fc60d0c1636b206bc4bd23460c7c17681bf0b0a4c3c4158b8109362bac00d8013003a065c1e18dad05c2494c12840cd815a013c8b6878d1d3e1e2c7d887871d0e00cc0b9802321d2138c23480cd1802150c06c92b7205e418408c80f701e60f941b080fb02421e743d68c670b8a069a066c04f220a17c422690e91556037c234846509c601548b6878d1d3e1e3c3ee87910f0e05cc048808d0046033414b80d70352318c29e8147232906a60d584bd0aaa177c2438c6724f206a405f8bbf00360e046b481b3876601320d4c673226a1bd432140d781a6305478c8c63105616140cb83c301ad033625e8ab10be2138c612805f019a06ac0d48c630a7a217c26e85e70ae106a62aa85df109649e411f83590dea1692066c0d3182a3c64631930f105616145c08013003a065c1c5823f07a902b6027916d0f0e3a1c0119029019a02b40bcc87f1a4102b60119029023e35b402b916d0f0e1f5c12180ad1c81049e08f80570906048c17080c8819b013c0119077019a0a5c0938179097a43dc0d48f4f0d164b2c57c41a9897a468c2dd4179824e138c8b6878d1d3e1e2c7d887871d0e00cc0118179163e046457c4179804600cc8b687871d0e1e2c7d8878d1d3e0a5c089868b028215fc1f488628283138c78c81191a65044e25e91a3220a17c4874846510760b7487187350cf2070c0894127a20a17c48748b0b023e119404882dd024712f48d18aeb0cf206e40de81138c524a9c08940cd89c645b43c68e9f0f163ec43c38e87006603ac59f85bb1a863c6408c8dc304863402056c4ad0a7a171c55c4087802e444a038c4e30cba196c38685f11bb901a620685d303b1016e156805b0cb6155c2ac8eee80b705ec759404f8046013c6fb8cd9243a370483380391c7e016c63084690a65016e03480cc809f013c03880870282016c25180230856049c01c9067189a34846f18051011e036413280ad0efa01b408d84991ad902b601c8767040e0abc7e7405b8946126421b802302f2048c056846900b5048e25e91a309460cc42718aaf1802305406c904118c60d0c09141798046350c7978c248283021c038804f00462b546568ad1193a2fbc25e80ad198e126c55490ed0626278401286a72109021e13c8086819b00fc0668544824715440a040878046013c0388ad515a2327463f8edf0b7640a40118cc709c6036401c8cad191a337c20685d3256e4b0c41b883303321f347d887ff15d603dc81b82c3044608941784071809e01c40438d1d0946)) (q (ReplayFast.packedGroup 6 0x17e7ea82d500bd01ae027802525322ebc24b802500d6013c94c8c57199e044c6f68e51052e3d1c3c38e8702820b7415682551f9e0a34695801d070205842a1813b1fb1050625e802500d6013c94c8c57199e044c6f68e51052e3d1c3c68e9f009a05dc0a081471c690506667817718ae37b414b8f470f163ec43c787c104ca00bc1284113a53200940278e5117662ebc667806b18ae432c6bb816d22821e1c74382a31bb645bc1c081992076078c69540fb80c2454c86680d2804b0884035804f004a03ec611814100d6009407d8be5009e044c61141419d4e3082089cc2708f64a6c61440fb804a03ec02792991b71041e8c791d681f7013c0128107193603ec012804f020e326c0358ca11e7a2b92083d2990056009402784bd26e636ac0838dbb0b860502083d299004a013c9b981f71b5503ee29e85c30952018425a8627246619d423184650e5613dc77984c2804b4a6401240a1802e111202fc40100c6019473c86f50c950096035804f03d200d40508c5900be37bc132925f052e1e3c3c587c10ffe009471b846d08762e4c43890d0804b07a4050804f00be37bc5da84bd154203ec0128e5881f70a5c01a80fb0b92396a07dc4a909362a8478984651552182c2d489e080bf2ed425e8aa105ae403c33d81b51cb21cd431481850476090c0ee805e814301ac0f480a1020e4dcc03581e9014212f4550804f022605e42e7801124be1e3474f8e3d21da14ec012817301f505e601a84bd009e05e401a84bd0d0a050471e41799bc237c424d823305da09ca089c1e900d6028401a84bd009e170c8d1811308ca05e40eb925e82f337840a0c1730465044e2e184a9006a2a8478981131d1a0b4402d8058820f013c0bc8c32814300d455081070282094c23680a100b2174489f816d0f1a1e2488b8e9f102e0a8c1834253897a0b5c33d8253201e2a8402780a10c5201642e8913f02da1e3474f82331c721cd471e81850476090c70581dd0e2615bc68f4243856e47e2119d0ed155214ec6ea4141820e00d429e85c3095212f416b867b0e560b8c550804f0cc6028402c913f0466450a083c4bd05ae19ec129900f006a2a84027824318b6345c39a805918be18a411d834902821bd408384650b5e091e2f89104820f44fc3c488170f1a3a7c0b685d11d1a445c42c8107060d090e25e82d70cf61cac17180351542013c33184a90b8614f40508059227e3a34119c7870f1a11943eb87b51d3e168c2cf891b10920904430882883d301ac0278bed03d209e20fbcaa1004907a60278cd1154206d46698d1700b217440f4879b198907a668b84bd05ae19ec0278acd093643b43f3865b0b620a4c15b80bd05fe0c6a0dac5930369075e342878d1d3e099c71e41798d0a317a07dce3901f62aa20a0caa118b600946254127a0d22aa4149870d1d45044e2e184a925463c4c40b82930f12428c8348d1e820f0adc61f406b86a24574035804f175e125c035804f1b6e333c5d78e51020e40a471a8113009e394401a90f31aee44fc3c68e9f0f163ec43c38e870281041e0278ccf020e090c7294107809e00d472890f31aee44fc3c68e9f02da2ecc5d784bd0b8e14f448d84d9020e3da471a41078936041c8e7406ba2ba01ac02782c910de45746cb406b86a245740354123907e02e208fc465254501ae08f804f21e601ac091812705be05e4152806b0246013c08f90f3024e0b7c0bc925f0f1a3a7c43781e90ba21a1495b8d2e82f321bc0f48d091bde150c2e88d10824f21bc87981e90246047c550804f024e497c3c38e8702f2125c72c929d1a5905e692f878d0f6a1e1c3eb8057097a17440b682dd21c620ec33c819907f2075c0fb811502f20ab48a686591f9e18c42d0412790de43cc0f4806b1542125c119412380d621bc87981e9023e2a840278acd18fa048c5508cd30b96066c24b92c319a101ae879811f1542013c1a682df00d638dc5da824680d7013c43781e9024e00d4035925f0f1a1ed40b6902905ba013c575819900d238f2035c2df03d22a846f08b591bde01ac0218d150fce17440a2846508961e4426c8f28869b013c08f886f21e607a40938aa1069a497c3c387d721c6066481484971076347c71c8e370e56150c25490c2869b21bc8148de0824f40a4662411f848645741a6811f024e015c027823306be497c3c3878d0fae1ed416e90e304aa06640fb8e591c32172c18441f78ba248d40d284a903ed0d7e08f8127069a08cc027805719a6334425485cb0a7a0b748718ab904aa066442083e3197108ce027886f00ae37bc6f89115046637bc8c68caa869b090c08f915d024e015c437804f205233146f08e391c6e497c25482338b9614f4119411f823e457402c43438a7a2fe219ac16f007a0c8c78c84e3055509e60278278865b17542e58e5e8637013c65c8cd7081633440b782f506020cb425c82ed0cf6064c18d8a16865b335c2058cd10e26178c6698a7714760ee432a822314e50c262038e70860f17c491841a989c606a488242efa06e20d47b442eb802237dc5e28df885cf138c6ee42e18a7a3442168c2711b2e0a646d142cf8a7a171468842c98d0a36fa152c6851cb509261918171049109e6655868519ad09c614d827084e705846844271852e012a0d6c04308fe13b40d6407b855a01ea135c54302c2480a130c2dd10763cb473f8f6a824f) (q (ReplayFast.packedGroup 6 0x11946238c5d15761ed48ee816b00c212dc0d9850303320c6417c80dc83ef061c011886f09521724012820b02d6459c3c4881723ae317455d81f68417008c5c68e1d03ef12dc11c418790de009439382b7160622042f8835f15760c62088c0791656016457084b707d20a4c11c40fb8cfe016c01e80251ae637a4437802318a638ec00784b707ae349a045c08b02990376323864d0c4a1bc418b86ab0e360e2a02dc67f007a12a42e48025022200dc02d8e0101f6356202dc03709521724012805b030e082c0fb916701ba13d2105c1870b92362c6b3853d0e2641fa02dc02500b607dc27a800f045e34e20fbc0370952172407dd13f01f63a32088c4a90b9235cc6f48e4710de314c8a0914301f71e1c3c684650fae1ed474f824080b711ec6c5403d807a016c0128e6901760f6a02dc685007a009433f80bb1c0900f601e868100b5039634585471a61016e07d805b041600f407d805b03ee2bcc6af872d01762d84088817d0a9e4a540d592d3072a0e4c91c801501ca0f64917823f21a904465b0808d009a127c6af84b11a160d342a3815f1b324d2c3c38111044b031c2f0847102560a0c09783d1040504466f68c3507560442105c0bb203232b20fbd0b7096e357c0f2c2bb236a082a02dc0fb04f603ec02d804d03ee0794214803d011a02ec6f682eb1bee0a6c2cb8d99105e41dc4038fed186a0eac5b7405b81f633cc02d80bb1959016e0f28d5f01f600dc05d8b6104ce37dc29e805b1a1605841c290771b324d1427192b705de036411282aa870b357c07d81e503ee33cc05d8b6100b6099c1d5838483ef0e7407d81f704f702ec28a8cac83ef03ec02684b700c2357c04880bb03ee0a4c14d8d992446481c75c8cf90e060b6c394827b03ad0e766af80fb19e60f841ce82d119590f866af82d104cd0e760f280fb204a0b846fb42d18196180c15b8b2e83cb03ec05d8de281f719fc01ec02505a20f8472183e507ea371401e851519b900f60268295081200945e78bcd073a127c01e8c6504ca42cc7a380fb1caa1e3c2e08061096e1f3417882c31dda423c31290bb218100f6026803d02e21a24191878f0f161fb43ee8fb107020edc969870d1a6a3e8406c819901ee3d3c26c84931d1d03ee048829505c6019c13290b31e8e39543c78061096e1f3417882c301f6423c0f28cfd23da34d21fac2d107c20f9402680251c8641b466e8299073a00941fa928518c90fd6012906d19ba01340b885e1004a41b466e849f0c1a0fd479984d9228a0d321fac025179e2f342348e5507db12dc10543e587c2009457983a707c200947218e650a7a0094732802519e60f8e6888cdc87c31a1416843d1835e107a168c02505a202ec6fd42d1804a172425483d105a20f941f080bb07c609c41f48c39018e0fb40258215064617842388483246e29721f6c0c716e2357c2338df3036306c474143e988da3c521f2c3d105a2009405d8d9d004a127c6af8b71004637cc25b860685a3009416883e10176380402583b307c7145465942d1804a0f8c05d8e0100963674168906d19650b4638982d087c737a48098db287a32bcc2e4802507c202ec67983d119650f8605d8de887bb39a41edc6811bf10f662a7817d0096366401292d501be0fcc0b8832314250f5633f86851c090f461708e00879b0a8c11c43cb8e7e49cc14643c98d123a842cb43b584ba09421cec39d1cc90ece14d8bc483af11dc0eb8064875702a46f14137826e1d743a78a2e874f39942e28e68873b2f14734438b8916195a1c2cdf715021a2c5a043838a020b2211dc23b13b61d244eb4369a16e47f21afc46d09f90d361548536808b2644022405da29e01721a0c39d0709061e0c38b44859312ec164410b802a042a0f1c75b03c50cc624f8414823300ec08c431b893e42fa183d2cf15350bb636c857485bf29941a042d78b82158a16ace5110b638da168c53d006e170c0bb907e859306dc81f427380b235da085c4d30216142a136c7231621013e027826d04e63b246c142a5854a1d6c3af89dc854b272c3aa89cc84f3154469d404f809e4d0c6c342738b9a17146c0426d8baa2a8c2e48d8884cf099c2e285cf1bf1099e6ff85c91bed09664d485cb221d094e908818e847b27243a889da84771d743a789de80cb019429f835884673f2c02641f783ee32b2110c03720fd080650e8a1b0e8228620f4c1e915061d7c53b41f785d6378a0f4c75b0eb21d5453a41e38e861d6453c4025a18e00920eec0371671075e3728a9e836b264c4e0839d075226e20a0c20d055208f209bca2b0e9228b209ac4a904d903ae53d8a7f08261d5453e407180e203ac53083a714ed03ae1d683ab14b101c65228a510752292a027c13704010096038804f01d605045d98baf04b20092038c0eb009e05045d780250946394403882c10cb6197483481351cae17c43868e351ca617147104071828203ac0278e51175e0094251804d055e41a409a8e351ca614f40ba8070828f0f741ed836b1d8d050601284a3203e4a6c0a340eb804a03ac0a0417982d20bba0a0caa1004a05041608179026b128c25c829d0aa2468c09a4179804a050416084a30cba1c7432d85ff0c122a8425e833119e6468c7ee8bb70ab6178c317863109a213342974147896a189c7ee414199ea0092089c5d1234101ae1fc914c804b0094035804f24e9) (ReplayFast.packedGroup 6 0x37404a81870b9a016c01e80ef0e5a03f4579804d084610740a58681195a01340b58293083a108c2a78025015a03942118a1d0b020dc40758a710a56437407689ec815b0094056414b893e00946ec8a79149e1a04656816b053628741108d9881fb00f402d8187012a037408880ef01fa1a0465640fd80b600f40c3809501ba044407780fd15e6194c14984b10e5a173401b80990f0e1f5c92286811a1503f6077872d093e17340128dd915e60134211841d0ca6293c53c8a1d0d02160490381c3195903be2e680251bf63374206814b1a6a153c0ce81bd052646dc07e878d009a108c3da816b1ce2076c0cc80ad01de1cfc939938281df273c50e80ef06e203ac53890dd01db03b452d40ad94f23b7405641bd893e00946ec91c5009a108c14c8a4e833b00946fd814b1a6a10342e6819d052646dc3c7878d0fba1ed407e804d02d6076c08a811b18ca015c3a18ef71fea0eda0cec40d238a0134211816b0532292c50185810e8629320a5d0311da6477a088c0dd00b600940e940e58e7e49cc8e1938281bb0a841518095007a016c0c380dd01ca153c0128af3009a04440ce912b0295067624f80251bb203543968af3009a102c2e6805502d606740e681e3037a07dc5278a070992160409f8a4714aa0e8c52441f78a9e013414d82bb202612dc6db41e3847228ca0e6cdd903ee29e45168a35027e08b4533839f14c50676026816b093e00946ec80d50e5a102c2e6819f033a078c0cc872d093e08e40e68a068473013414d90131f5a36da0f1c199004a376443782e314f23bc44f789db06060bec51f8a571e6209141b38bb1058903961518af30ca60094026811101aa1cb4205849f0b9a08e406a872d15e6013420582e31abe0094072849f1bb2066c0f191e50cba160450e40e59a5612dc072886c847300946ec8a7923ca28d40cd8fad1a5508862c08d3e83c7127c6ec89f7039b160432e41118816173466e816b10de31948b3878d0f6a478a072cafb0631037602d803d012a03945cf80251c860b8c6af80d501ba38d2072c05b030e00f42e68095004a390c3968a95009a102c5cf82e31abe127c06a8e35096e044453c89db060208e204ac1870b9a016c01e80250bc60254026840b01ca0734211821702de1c4c0f1932514ee128c41788391dba201c3db8a79020a1cb436187290626129425b8e5504420d44632422188d245ac2ce81b2842f39943408df683c7102c2e6853d0e2629dc76e8a790e5a08f466e41cd854203940c3805b012a0134205803d0bc6173401281e30e5a085c66c816b10de03546308e51096e01848b3878d0f6a39c40ed81991d063cc417c847724e60bec0e68a3e842f078c258872d0b9a009429e816f264a20bc3eb85a30332085c7d6814a842f21bc0b7932510721e441d99141202630920f1c5cd004a399466e853d02de1c4c11040e5830e016c04a804d004a074c1508e3f02de331c99288390f224d2c8098dac812b061c2e6805b004a03940e981e3042e128c1608681012a37da10bc05b030e039401281d303c617343408df705c232b20f1c5cd004a399429e83e30a7a05a41bd82ee83a7378c3408e4281cb0adc0c385cd00b6085c0e984a303c61cb425880c52436053c0bf80e517f2456c69841e3804a399429e816905de17c499441d3842e00f42f181870b9a016c012823f03c63364165822f067a1cf463f815703a5078e2e6802503c60b2c117833d0e7a34c40a981d283c7173401281e283a7074c516423f8b9a1cb43a18e6519ba14f411ec0372409085e15b803d0bc6061c2e6805b004a390c71f872d0962085c2518dd902d2456c516817f1a41085e0128e430e5a38fc2f185cd198e078e0b682cb0e7a28b419e81d3877a0f1c0f18a86830f016c01e80251b0a074c01e805b1ada061c0128d8516462c7c06a827303cb12dc0f2420b8c4a0c6486040dd80c212dc23b845d0a12144c281831910da03742d782ff0b5507de6ec8a52830f00946c2818703a71a046a941879b0214f40278187018a0ae425182b3014d061e6c0853d1b02013c6888c8c80b71a1402d4123a16e2ee2088c7370e0a0a7203cc4b71d06048c8f2810f081e0c3431c91dc80b701e424f805b0952172401e80250cfe04440c38cb31ab215ac025841d055e0de461c811b02ce074a0c3c67f093e1724012934d030e0ae40628dd91bae086c0538013030207dc2c08659110202e48f2830d0c7a03aa0fbc0c50436004c15c8dd9047608f41bb926f1f7a10820c3c49f004a085c98d835e8223127c6658d731bd2033c15c8c5310d6349c07dc181018a029a03cc03d0bc6016c2e480250cfe03ec03c8e011966356425181110096108c20e871314ee3b7408286c30e520c4c25b80231be5044625182c106f21e6c61c40798cfe4d3403c8111030e0a8410b41878b9212a49a691d706be205c2f88f61030e128c06282b91ac2376411d8bdb255a08f20c3cce11c623302088c5c9056e044410b84f50946031490d814f0685044615b85c906be17c432c8edd0e461c7408880c524360f4c11e411180462b6c66a8eed08ee189444340fb8cfe332c1508de8812b05a41a1405b80b600f4012867f01f602546ac80231be612dc579804b02d6459c3c687b50366066c1eb8d0e812b00dc33f84a90b9201e4012886f0222008c0c381f70526025478a83e90f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x61402d8e5a830b12ec0118bb508da0b3486782a319f2007410980bf0c5a06fc0e29119169a061437a92bb222d019605d8241096e008c5da8fad067a0a8c67c83f108ee019437a91dd069209fc326850303e6071a120c023176a11b41668fad067a0a8c67c81bf038a44640c282431fae43ec0dd41cd821e073405d8241086e0acc02d8ce88567008c8968cd4848311b415584ab086e11dc8968c9100b6475c40a87d70482339a0e6c02319a2018421b8fc703990ac69518ce485570ba402c41cd80b6338a022c0451d55043e01281cd07764a2c0e6810f004637bc75381cd021e0d5a141c4a918dd09ee02d8e4c839b043c6af909f0399043625b8fad067a043415d41d3893e12dc1f5827b0622071439c41cd83a6008c0e68327050507360e98023039a12dc1e6428380b638f20e9c1d3004644b471b427b8bb647ba0e9c05b1c91056e37281d280e703640ad832300e509d61478e870f71094e23e860f0885043e0878253004a008c22f8df284a7009408782531bd2043c22f425388e63e7431284b7216e357c24d91c7210a0c4c554416382de058c2bf40cb819606ac129426780463172131c17502d2303a12bce851f5a12dc19e810d21d9047e2e184a90f0e1e243eb8817023e06ba129c2cd219e007405b410fa13e043a122c09b00f206920fdc5550665017e25a8b8500bd043e150810e8223128c77d410f821e2e740878ccb00463cf4662410f83f608b4011810f2026113c05d92270956091434487870fae19fc6ba85d1228611948968241022109162558d5d0ba245048a1878708ca1f5c8ee8505059a06bc0d24241859a06ba11fc5df203908b601180251c7644b402d8e4e821f043c0fdc02503f5089600e8fc6821f008c6af8225045a19fc71e82250956450c2328023039a357c7ce91dd0c560b347d682cb021e39e4121866c845b08b411cc0bb00b108b633f82d11ae908960118225228205b43c38e87004a38ec1178fad067a349c0cc90ae844b008c0128d73204a38ea110d1d10aaa0ff210dc0d90076150c0ab82ef206e416c0e78eb6833b128c15783650cba17c43869189087d020602b82fd033a020210bc1bf1f0a0a1c54b42058a8605848c99168840710e400240f1864605c4078412b8be2420201ed029025643dc01e41f781ee0e8c0f1c54301b24184817857101e603dc76083610fca1e848b0412ba1ee04aa0d8c40304c60bc2095d0a9025504be01a927c825740a40978479036204ac2f08aef03ee2a840f141f797a6078a0d8c12f002200940d88cdf04d233a20d8c025036207dc3418e4e83ef1a0c739847b1ce906c65eb8bd3018e06c2097c011025e009401186831cc107ae6f88def25823422097cbd719be2f4c09781e383120892097c4831c8a2f4c5eb8e6b002204ac733853d03c6031c8c5847125ee371c0978297268a17040fe93030405078e01b804d1a4605dc04c878f0f1641dc3e08fb11b8e031c1da847083b33e9492541d59df2437a0e9c6e308c1073685b8b98838711dc0d741bd9c56452c69c41afa3ba4af479841ad8236095a0d4c3231b8106760d781ea830f14f40b685c723ed052e1298196821700840854137899e1842088ce4d08da31c207ec03f0f5503ee07b82750ae101de02d928b00ee009403c80fb04ce1a041d340fb812a1c3403b802500b601e407d8681042e14f407e829320ce3a8c65640fda0d2016a07dc0950e1a009402d80791cca14f48348293004a419c7518cdc81df1b8c36f864281cb36f41918e1c815b06b4307821c812b2aa402d407980ee016c01286850cfe2aa438680792516380203cc0231be617b45b58cb30052386a03bd09f00b701dc02d802507ba01dc012805b07a901de02d803d012a127c05682b900f2360c2b581a5081603ec6c181a502ce033c631811b004a39a4699807703aa066406a80c51d06394a03bc7b300ee09bc1588dc280f302b404a82b9093e016c01e802501f62bcc33f82b9018a008c10d8e5d002601e2056c09500b600f40568e411b06336c07281a5081603bc09b85c1022205ac24f82e31abe13a47298af721ce2f2424f85f12102136407e89a2826f39040b591670f1a1ed40ed811b022321bc63140ef80b602b466d8e41007a360c07281a502d6459c3c687b508160094734809501de07642e080251cd2336c69980ef1b062f2424f82e31abe0634433853b0b1a162438d84eb05461642077c19901aa3eb472940ad80b602b40128095152a069410285d5081619fc07740fd8e363bba077c1a519ca00dc0b580930f1a1ed40ed811b10de31ba056c05b007a009405640e595e60252056c67f1b1d025602d803d004a013c2f180ad0946033c15c8dd9012a03947208e6318c603bc0b484e3023603f40bf81a508161c4c41840fd826e288429289e681df033c631868b1a6603b60ab8f6904ea429a072c0cf040a19fc737879b18dd02b601e804f00b602540568e411cc6336c8c6878d1d3e03940d284e30381039615b80dd82da463475081a8815b025401e804f00b6009433f8e4b19ca39bc01b816d227e1e3474f80ad034a138c75840ad856e06a204ac03d00b600946c7867f1b05016e02d8187012a0374056856b01ca029e15781810a9e127c0538f27084e02c419940e5809a173401280e50e5a12c4340915b1a1503962e68dfb1a6a432494e40ad8222) (ReplayFast.packedGroup 6 0x26ea03ccaa100f212dc08780250046048c007848304163e7203cc10f004a04440878025001e21bc1938e0500f2004206ec10f004a003c43780dc821f1a0c007886f08bd03761a88cb281a302b402d8e74819f009405680d101ba016c6c9800f021e033c05680dd00b609a2087c0ad01ba016c0688c94821b138c10d40dd81a2003c6d2805881a3003c01e80d1001e400c01e40ada052003a03dc0ad06961c740f74065a01a00f202fc49101b9012e0618fba801f003c087805f0096047a02fc05f004a003c12f810e80bf017c007810f0bda00941d2405f804a017c550810d08e62dac30591c70026005c880815b00f6421202fc02500be2a8485b81e480bf44b4550805f08ca04345b5801302b6182c88091c715420192086c00f021e012c1c4405f80be11cc5b5860b238e004c880815b00cb2aa4366849b096e4774876831309962edc2ad405f801e043c1df802b00be0a6470781350349017e91582e31e261a0c0e583a08097003c341810e801f0094007804b00be099a025c05f001e0094025810d007633cc60d8aa106ca3d5403285f1180e31bc3b684a90b96119473b9348821b017c012800f188e12dc0258141066604342a7855518d64b64089817502c5043602f800f004a012c25b833315762a8408691b502ed043602582af096e0ccc14280171e4a05040c84065a16e061202fc68300960a84032404b80be0094025800f0a39012e341805e801f0434007811f00950446011811081bb0554154849315264d940be92952472005406e409b8946145a007c00f096e42dc04d8aa1063205da0aad2231d720aec1f790d2801f003c0868155009505de25b90b7093e0abc32f91010635026e007804b08da0094030809b073204340bb8ce1094633cc6c581891b9206f44358fc7039906260128cf31b16046c0188265091a01d20bbc10d02ee012c342846d004a0ba46c9417781360434007804b19e6055601283908137026c0868155004a003c6708d8b00c23f1c0e6837b06bd055604d810d096e003c025846d004a05540bb84bf090a00c423682af06662e2c3868c8682ef0184012837b006211b4717843d0ffe20647c0886482ab0b8c0698cc119263a0c2e8816f03323e6c3da82b310360ac204dc10d001e012c342809b004a33a20a0c4b70186090a007c04b0d06003c08fc023004a04463428e6081bb0aa49118eb921aa050467c83ef26dd003e06e804b1542009485b84b7021a044414c829703a6047c0aa800f049d055614c8aa103120912007c35f001e17c424882bb0a9e346a08fc1a51b9a124415d8a1f0781044606e846d1bea17c455090b707d90436341804a81bb012c012868326e60d3a02fc05f00ca2a54120805f00ca012c08780252632009411b82b7021a174406e410d804a2b8207fc47708c2189477181a70d55017e0128023009603fc032810d00bd03fe99b826680bf012c087815500be03fc088843703f50446011811118b103fe087804b0482055402f80ff04c6047a0b1c03b0339047e2e8803b09c6067207fc0590946098c77d803b09c6044c0ce405f80ca012c6af80ff0046316402f931881ff055412080650096043c6af8025023e008c0b18be9188e30fc98584ab01fd058e16690cf003a14440b184ab0505058e16690cf003a144408f816f0ba2008c07f8bed05c2316a07fc2cd219e00742888213067a0e4c1ca82a319f2047c85b8fad06d206e40b184651cf20c148ed83770bc603fc32641638ba20b342618817102a1e243eb916703862fca08fc2cd17c6303c02c81771f5a06fc08f415580960904032810f03760a840aa8025067a0e0401181e702c6305c601821f18d5058e232838102c620f401182cd0226047c12c8c6f04ce12a40d742598226119416684ab043e30140d78bfe843f119410f8085061e2fb210fcfad23ba0fc428481c6823f2f8c02c8c19023e459a0f3c163102e079c60b928118d1079e08992a3256a130a0b1c7890f4a459c5f08bf3067e2f8a0aac1631886305c0aa8c0282c7058c1cd8c0e83770194150824100ca012c0878025046e06ec23384651fae10dc25d82cd219e007405f819922ce1e343da884503ce0b541cb821f187d06ee7eb82a309760b3419e90cf003a02fc87d802303763f1c5f642418176019211bd31717e907ee02d8c6c83eb459c3c68e9f210249642b841f3897607ea032c04b004a07d2025c065009609020f5c05b0021012e0128023009601940f992a11be5012e032802500960d5a083c2bf046d012e012804b00ca043c23681eb04b208e408341eb8096043c236912d0555026e0618cf304fd012e0258065004a0d5a025c04b01360194087846d0046030c68e8cf303d609fe25b824386523a0a025c02301360194087846d004a128c0f98df309662744687906509c63b9c0ae880100963a7c160830a83e7019422f409b80ca0904032810f03e6019404d41f3a6e6008c0f94241821e004421b805a847312ac2548e0483e744b46f7409b804644b4655406585420194087803108da10dc6af8025064e08e401181f30ff20cb48eb88170482016c04d4241804610dc02d8cd681371e243fe9167087a05ac2f88b03013508e611c81f3896e42dc1e641cd804a39ba04bc6e1012d01961508064830b12cc251831106ca0a7c1994065804a043c6af81cd26e602ec0328023086e)) (q (ReplayFast.packedGroup 6 0xb340e481991f5a02fc25d81af0336056e0f780d50385049e8098b9105d1026e20682fe808f026c141802506ce049c20d81230bbe056c02381cb1a3a1b74186916d0f1e1f74973804d02820fcc1a9922301c9011e04d8283024e12ec09980470946030c67983110735011e023827f02b60c340fbc0d90a86057401d84e322da08141e087870f161e347438fb11d3e07dc816412782b6011c13f8135024e072c112837b0219089606c813502d200ec271830d22da081407c878b039e1e5a093c09b0506049c25d81bf0aaa089400d814d1e9a0ccc9aa42258aaa12ec987833301a5049e01290cf044a069a04dc15b008e026c186827f059e050204dc365008a056c07282a10246049c0ad804704fe03941508123055e128c271813301b2410409a80c319e61bdc02683ef01361a8c191829520ba290a093c1cb1eaa01340fc8140808f056c023906705060dc418682830a7a049a1b8c5c50281011e1b38025250e0dc4023830d0066056c0b9812309762e4487680e50a76155414b812f03961e1c3c5878d01b246f47438fb11d3e278426c857103ee422a1b8c41b034d011e023849d09760d941b3937e81e70dc407943e3805a0fa2079c413039215140e5802d023603cc7d888331e320f8a1b8c413025220bc743929d06c206f4419877f0392000c003854506e2046c036804504ca079a20ac4e304c5104e0b4815103a50fe61fc82d510de056a208c68104c502760b3832314160274520440f8af628da201c3d90021100624f8efa87f708e41fcc68105710fd62118a0a87df42f49a987f687db0094056811107d71a0408743e9823603ca031c34906aa018c0eb43e78e060e3439443e580b21a0417f40e181c201fa1f1d06703f50f860fd84e30906297c13e860d06423f0c7d580a487bb19643868573072f174c1cb41e3a0ca200474f87990ff63a1c01d84e31dce078a0afc29b02be457a1edc0db08590f662e68ca687af1364554870d07810f56556851f07bd0f4602d821a86ff0a3c0108868801b046c24d837f08ca3f94056800d079f3a1402643cd80b60aaa1e3c26504910f0e0128244878305cc2404307855a41a2050c2ad09360a2c18380a0877f1a040a04391809a4c54881839087770d3406a819c834f21bc12080d5034d0bc619680d504e506be14f8243259206ba03ac4a306be011415780d1052a099403a877d0f061eec3e683bb0a4e0bc2029c2c100a50a161e18585031d06461568a050442063a043c2af0322021c14243bb805e0994848822a876b42cc0c442b5818a0ad21d9c2f1044e0b0c97143ab84ca0a5c33482f0828746340a143a7884602ac4d843a5885240f20f1c1e325710e8e159929d03a50e8601e8122873f3ec4890419383263f5c4cf415782ae05b4181430585460c121cec04d06f247221cdc2af04b62da20f1c15d03c502061e7808084a305d41284249853609221cac691079906c614a81b08657150c8bd401986560062076c54301d90d4e204835280ef164c03b405d961601721c1c5510705094601d8250849300cc124435382ea0d4a08cc4e302310e1e3498386872308cc1f3804c81d34b84404400d85361a243c7878b0f823ec407487d9001a03c601a80f08717155414e41a984ca0372007c00f035108ce00782328157003c0554389801e1a2a1c2c00f1dbd0de600792f286e3003c38a4367801e2aba1b2c00f15650d860078afa86bf003c5e1404d801e01321abc00f15a10d3e0078ace869b003c66e4343801e2b4a196c00f1b090ca60078bd28637003c59e4317801e2c82189c00f17a10c3e0078bd4861b003c5f7430b801e3232181c00f18fd0bfe0078cde85fb003c5eb42f9801e2f3a176c00f17910bae0078b2285d3003c6f142e1801e37ea16ac00f1bed0b460078b5e8597003c5ad42c7801e2d82162c00f19b10afe0078bc08573003c73342b3801e398a158c00f19b50aae0078e6a853f003c6c14283801e318a13fc00f189909a60078e3484cf003c71f4263801e391212fc00f1ad909660078b9e848b003c7214243801e39a2120c00f18c908e60078e64846f003c736422d801e37e210fc00f1aa5086e0078d868417003c6c041fb801e34820f7c00f1a69079e0078d0083cb003c69941d3801e34c20e6c00f1a6d072e0078c008387003c69541bd801e342a0ddc00f1ca906be0078e52834f003c62b41a5801e36da0cec00f199d06260078e50830b003c6f64177801e2eca0b1c00f1cad056e0078c608283003c6334135801e3052091c00f1869047e0078dac8227003c6e14111801e3662087c00f1b8d03960078c2481bb003c6a140d1801e3702067c00f193902b60078dc480f3003c6634059801e32b201fc00f15a9008e007803d1aa5003e01f8059015a01e48c6878d1d3e3c64011800f021e00946d280d08047008c087811e80f301e40878025069e008e01f80ad006e015421480590046003c241886f011a01e408780251c0237cc0b6918d0ba247746d287870f1a1e4427b82391c0a1f5c74f853d1a3215a42cf891b10261ae40cf874309b60bb416340ad821e02b41164059801e21bc01e8057007e01e40878025015a362c6b9805908f6219201fc10f004a003c01f80fd0722037201fc0cf01ba008c007886f09060724087802519aa00fc2518c4501820de49638c4901020bdc0728e1d080e) (q (ReplayFast.packedGroup 6 0x459c080c867232a1e2c0e7839e8137022c08685f10aba038c0238545031e198c01b886f08260ac425d855d053a1544459865f055a026c17f84231fa60132071c5430aba104c04580e3020204343d190a71d6a17c43cc8fb108ca1e3441991410ae21c34084919b0fee0ac2084c7f703390406271808a81c711a475a4027826e009a004c32302ce00e414a82650236037c05282270f3200243c0806c81bf046c3df87c10f321e0c9a38007045102be2e3929d03360762045c0af01160ba2057c259078602ec12f80d504d212dc006839504cd022e01281ea807b009401bc351006e02bc437803d0116065a04cc71305fd022e045835120520c9c02d82fe811741dc0e3848301160fac056408b893e00dc0a781c701be02bc0268299006602643c687b50f1e1f743e087cd080e0d44437803d031a153c19183af02920e044d183b30b82097418481db0332045404540df90de00f4814832707a102be579803706a221bc01e818f038e00dc0a78351205202bc06f886f007a0964071811f00ce05141c6812f0f1a3a7c3c787c1052e00d412c886f007a097c6ad8057055a33e4110824b051e09ec103801724a21c3408085f1050208aa080c2ad0cb1038e00c818e81bf019c0a2886f015e00dc0a78351007a037c07191670f1a3a7c78c886f007a063c0a582ad0442044a071c14b01b9037e43781c7006e0d440578297007a063c06f8067028a038c07882ad138503c6437803d055a0ff4110853b16221c34027823c81c7071c01b814f06a202bc097878d1d3e0a5c437803d031e037c0338145055a0644271829f1366479c1fe870d1621037e0578067048e0512057c03706a240a403c8083855a092c67c803f10de00f4185835700ae019c03f8145031e41441c68221051e0ac400b82131976171c29e846502f2020c2f883fd04da2eda03fc34d10de00f4185832703060ac418184b107b20bfa01bc351205221bc01e805700ce00dc1ab8079061600fc03f82ad19f2037c07880af019e010410682350032287c9118eb9004e042492b810106060e0407189f113ca48bc0e7849106560512078c35110de00f4185816902a20f7c16240df80fe0d44814803700f200fc1ab84e3058a1c9c248831d063102be03f8351006e0ab41258cf9007e21bc01e8357015e0d6406f8ee11429037e1a8886f007a026c18540af940a0d4401f886f007a0c2c057809b142902be1a4869f06e627fc507407f86a200dc437803d061640a403c81c700ce01340b3840700fe05142718a1520ee033c19183ff141d01fe437803d06a200dc18581c7009a101c193807f20ee033a03fc04d06460854158830b02ce0d3417f84230b9a1cb45058a17143a3c7c06f4037828e08540e380af009a0a640a1803706f202643c587ff1f621e3c3ee87c100aa019c03f814506460d4c12884e3206e03dc50785f50be6036c9a9926d144a288c38886d722e6138203fc327038e02bc0a1804d053200dc437803d06f202643c787dd0f0e051c24f82150f163ec43e6832302920c742c784330a7601fc2038423141642f432b407f86463a1c01b805508520234437803d00ae019c18b832d053e12c4172857f0912412c06c807f0c9e06640d080f101ae02fc3cf82c3036204820a4c04d10de00f438680ab076d051e0a181c7015e013414c837900ce051c05682a902922814271814482933ae415481550166266a0a3c1c720ee0faa0a1d029028641dc08f4143815e0de40e3804d053240a401980990f1e1f740338323028605141a98262828702bc02681c7205221bc01e825f080e0a641bc803301321e3c3ee83af07020edc386878d0f6a162c2e08f9b0332176c0a4826304f640c40fd40afa052050c0e3886f007a097c0b2814703f6096400c811f052e0ab412a8e29015e266a0a1c1f700ce05140b98147038e0ab40a182551c5202bc92e414390de00f40a1878b1f6240a42718a05052e079c02083e083ef051c39383df063a0d8416f4147838e0d44437803d00ce04cc0a881f7059e051424f87270b1e0c7429d830523be1e1c7438727205a0e047e682ad028e1242182c86f007a0bac16f42cf859e093c15689f4859f050c3c3878b0f1a3a1c7d88e9f023106461a8886f007a093c271819083ef40a40e381eb882209120e3c86f03ee019c0f58327028a071c83b8110838f40a443782e909c60d4401e8327032e0164011804d02d609c40e38a050f0e1e2c3c682171d0e3ec474f8119037907ae437902903d507de1a8886f00b240a417482e1004607dc11684b1059e0f7c20181bc859f21bc0118067271a05120fbc86f06a2016481482e9055a019c1938221028a07dc0de427fa41a27e2117d19b0485089614a82118532033a102c081036905460a881170615054608b81510605026e04d805883c31cb425885cd22b5071e0b5934a828b0fe411c4003828a000c01a81e72266044a006c86f0aba011c15081c920260a8c08d8169001a071c117804d032e07840ce81a506460a6c1b741e18aba0a8443781c9038e08bc0cb82cd219e0074288833d072605a4023811b05c6357c85b8fad037239e418281e1009e178c4f341c78542072400690cf0422007419e82e31abe081411284b71f5a3f1c1f88063038d08960ce80f903850036012886f0aba011c0e4805101aa3cbc122800d06990816867801d004a) (ReplayFast.packedGroup 6 0x1c24783fc80070094036800b009a0724001814502a201fc0368efd0101000e012806d10de000c1f2834c8007055c00c806d007a136400f8389000600cc2b64003839220bc41c8e870f22000a019c55d0392013a00fc03502ae007c04591670f0e1e2c3c68e871f623a7c08c802503de1a040e6401f80da12ec0ab835d0066024c3c5878d1f623a7c0208361003d0106036803d09b2029201ac01900da00f426c886f037a04442a1803502023c82013c339123500660368e9100d20064036800b009a009c08b803d1d22022c26c812b08b5009e02b83d51ded0066005804d00da009c01f8018804f01b40e480b101160c0c012803d09b2002c0268027028a116c24f81510be2036401d8405087e0ac422487fa804f0c0c012834d00da00f426c81570a86009c23c8da523ba0ac427b84b10252066c2e3913a804f00942ae800b009a01b4058808b057a0c0c0208057007a009c08681e30042083c2f88465014502c6748806c814b448484581cf01f102661af891b05d9020601e84d90016013404584c1210101b6023800b15e60132005c06d0102048c005901301c90206040806d801641dc0364085a16e05da036c86f07d901a6106804100ae00f41548026803f26f410e400b842a0e6403683ef001602140918407052a01b4191816700d20e640e4809903960abc1938a410506007c0cd8745146102660c083f4810b0a84036c00b00d208541cc806d24da4d4c197833706d60d140a0802506621cf4075406d80160c3401c8399039201a404c818d00da0e743c687b5010a0a6c1918167014a02c40a08025034e10047988283033206ca058c2fb05ea2902052c00b01610266042800b061a0a6c191816700d2085404c8a01014a282c058c40b02810296034839903920bcc180915300da09840d3409982ce0e649369353065e0cdc1b58bdf068a1a5c2c585db02821cec2058200810b002c191816700d208541cc81c90246034c203806d031a26741ff899e80170d440b381c900d20e64005818d00da0c8c00583990392063424f8433016202cc0e48efd0116127c1cc800b031a00f42c1857710de020c26c9383070202141d787eb0fba3ec43de878f22ce01643e480f4810b072443783990155002e0e48399042a00f45ef886f0646002a034c069004a0512034c047007a136443780850182020c04c818701c2026401e84d9262a1e3474f81c10f163ec43c38e87073207240cb886f010605bc21b80a50232073410b8068814b0e6410a803d17be4be204cc3990392065c437808302de00f402c8407064600e405282b10132280476d8a02813300f426c8399042e0c0c2a180d9013203ea042c047039202dc04280b4816f02dc070d029011502de0e484370946001a05ac03d09b2015c05a91d1245a0c8c01c830303320382042c04700ae02147968144810b00f426c93150f163ec44378083010a08541cc8197016e022c0ee846505ee475205bc03d09b2015c0ac904e816b0ac4052c2c510de01640fc82fe810b05ac0b782c480db059c0368085004a127c0d384b7086502160918081804a0efc120406d864608541cc803d09e20cdc4378083001601b40404083873209c414a8058810300f41cc854f0016160c02b80b7135e0a1c0a681b5002a0202036c03d0b06153c15d80b5027e0a3414880170409002e05583f4800f001c01b808b0aba10a40368351008e05a4271811b010614f42e38f1905de20bc41985f11f6238cc1f180a50016036c7f690390d7e3d54026832306364882041c03700da0d44045855d008e44a404181f30109020e89683cc80db00dc04580e309c601b40418b9500d3022c0b4822d22ce1e3474f87b509c6157402782ab1ed20704034853b04620132041c06d0116001c071855d056214f42e384b11e3232ec41784650fae020c02380d308d2491c0ce4083811600dc00380e300da0ac478c88390f6e15740b4853d0b8e0bbc2f880590cc600f4041804d080e03b491a40f3852a0942076c04d1e3220dc3ee855d02d214f42e382ef0be20d0c1a781330332067c07682930552033c19183350bea17cc1dc83af01b61be41c340ed8cbe0dfc36683e6810700f4156838d0106197c9ba88b280db01b401b40a3814609f41268ef681c715744378047000e0354045816909c6046c071819d2282441487489d50f1a17c41908e9f07ba09dc15b83910349038e2ae886f008e44a42ae886f008e11948cd80e30a7a171c98d82ee81c7046c271855d056244144ea85f106424ca413b83910225001e01b808b000e00940dd8f2f0aba011c07183510699038e271816922ce1e3474f891b048601b625d838a800f022c271855d004a001c02380fd1b4a0d345ca8242800f138c01d8169023644a4079853d0b8e04a41778833107217c43bf8fb10f220f8c0529141000e0c841a6806d04ba088c08380ac806f022c01b809b0aba138c06c904101da011c0718eb5004a03ce232822e81db138c04d855d082600942a281090699038e2ae80471d6a0e5c076409b804a07ba01bc55d011600dc271809b008e3cbc0e1912d0712079407185c7232a0c0a071c1e50aba0a84079409b806e022c271855d0826151418191670f1a3a7c48d81e509760a7429d91950ba6073201bc08b006e171c0cd92c2806f157407180470116104c331803709b2026c084c03b0a86)))) (q (q (ReplayFast.packedGroup 6 0xf601e8025008f0aac1718d5f035e3bb423b91dd0a12016c315860b00a600da01ec03d008e178c1718d5f10de006402592991dda11dc8ee85090c56014c39e83590dea14e426c82a1020a0bfc15c821b004f00ac013405385c6357c1a282d306d1012e03b816301aa014a023c2cd10de012c0348519008e14b48ee8077035d01a602785e303d204148a68355068a04c2025c2ab0096014e01282368097086c15c811501aa12c40b191531e6211dc062819923ba0bfc27b816506b5011e437837d007a0b8c6af84bd02620d241aa81b91a190116178800d007f08e406a8188807b021406a81ff05f100e604280d505f100de0778612806b00242c29355105500c611d8edd24d60a92017cfcf078a43c200dc9a513920f4c4ec40198032000c09a800900b6007a00cd28b008d002e29d828b051a00741c0813b017d002601b8025036e12ec00483f30bbe002c061804b17022a6400c801b0026007404b8311051e04b404f81fc801700e401e802f0aba009498090f7008e00241f9803f00f20d3402c819d08d2488c067800b006a0a4c026824b0e72154c1648e9709ee0d8a005c02f0aba0094980803f00b243dc023803d00120fcc0db8079069a00e40ce84692446033c13284af00a200c42ef84bb0016138c026907b055a092c27b9138807f009401790f70aba011c980803d007200241f9803f05c206ec12290b3244602b201fc02f0aba4c0401c803f030a00f417490f71112011a020d223021d00fe87b802f0aba011c01e80390d02058c44482628073009400481b7007100f601285df00121b8401b81b709764a1c01e86a10aa60c443999279024a3b441a3862d088100f6012800907e600fa017c4bb005e00f42a49158807b0094980803c807f1ce47a083f71ed500f61fd82d4805f00bc1938007058900be0048025036e00bc01cc0611e821ce42a9823e805f00bc01c930105a900e601e802521ee15242ee901109ee4c04170818505d202a401c403d806e106c1d0402fa1ee00bc1938046805f00bc19383b504cd00be012800907e60c9c0174039893e03a43d7402fa4460342004c009004a320498090f7006e0e0c0db85df25661d5c24385530b7213dc28282d50dba06f4023818500a200fc088802f007a0ba430788bd0072195a01ec18505c202a400391e900b2202477781610f12428432d4009836e177c2438757256600dc01f80251902177c36e800903de06dc2dc8505037608e411b84870aa614ec3ab92b3070643dc0238037015a00f4003834c807b00bc04780510856058485190b30f0e1e2c1228fb10c1e094c26c850f01b23e0c8ca83c10e1a0b5a004cc81036e177c2dc8505090e14ec87b8047008200f413281a501a2001c00480ce8083177c24381b70eae00dc959803f84f2414a01ecc81036e177c2dc8505090e154c3ab92b3070643dc02380370d02058c08780071dde0bfc32b865b052e2c4c1318039855a033201bc0251abe35343408328806b020c108400f801e0ae2019c117070900860c281bd08564bc200fc1410006019410d40198e72071400c400f82e60bfa005d065100620043e0879904a10026444811f07ae2782003c00720ce00541cc84a306a20abc15082a707de00240e48037001e101c00f800b04b64cbc21183a713760eb44e6401f802a0e6425184bb062a021c14e400b880e002c00f81e7035a044a00fc4070016099414a81c907320c8c04e8089146d003e0058111037a0b54193826f045a3c743c940098a2a00541cc83ef05420abc1a884a3043e04d406e803506460a542078cf701562902003d067002a128c68e808b014e0a840f9801f0e1a001c10f82eb04160a7c29e84e302ea15c441b88330f823ec41a88045008e008407980dc800f419c68e84a3000e029c00a800b05420b54203835f20ce347404584a3008a00cc01080d1001e037c00482950405007e157801e804300d40038020806b06a410f401f8fee183400f40338542029c68e801504160b5408d80748043034413282d4803f0a840538d1d002a0e642f1804f08460fbc0384015a0ce005402684a30e3a159a00ac015009a0b048df8dd7002e008418a801e804302cc145401f802a013467984a303160ad4219804d05be0d8417682c706ca0bac07382fc80330fdc05e4015894601341608015216e44b423b91dd0a06196c777805b06510056029804719e60b0401284a3002a196c2f8801f09760a747ae8018803f022c3fc801f041606241d1811b0f4e1dfc286401f811600c400383890afe09cc14f815d20b6138c028846905de166483d40198be214ec2a88019057e0d7c77740198116001c00c401580a6011c679808b0946452c19d817f002a486c1d880c500b6043c10d82ab057200440b484e31e3220cc3bf8fb1003d006600c857e803f00e4132811b16fa0f8a00cc15d05cd000e005804d00da014c036800b009a000c00c84bb0aaa06fc7a280570a220c7c1c682db05b2408c0a6801501910066001802500da00f426c800b009a00641c68183028a05b45328255055a0a3c0108017261a40a404591671e6642043c684650be23a7c0788099071d0066001806d0016013401f83570032022c23f805700f60d2c05082ad19f20fdc0598904803300941ab806d007e000c005804d039210dc0c18145090609541c682ad19f20b6c147905125ee) (ReplayFast.packedGroup 6 0x3600b800900ce009400d800d008a07c41bb8030808b009400b8009068a1cf492a800a801b009402b8009000e002c01c8299009a05ec006401b802e006c01b804d02f6009402b800900ce00ec00583cb24aa0036002800d000e00940058039052e00ac04987870f1a3a1c74f80450b8a1cb42b680ad09c60124045404583ca044c9b4902e80730ac4396834c806f005c0048007004a00ec005840905320ac41a683cb2641006e00280070076006c0268195008a020401c83931eed006e00b81df00760f4c1de801b01720074147401b8076220200bc00500ce0094003800b00a600842e9840d02d2005c2f189a51392065c935801b0e86276a00bc005097600d40c78037133e0e64025801706d60ddc4cc899d1db2269a029c00700760014029803500664cea029c0050bc6013c4da4043800a053c1198043006500ee003803a808706ac1c6806f00c500ee002803b055a08ca01dc03b004a018201dc2ad0526010c8af878d1d3e0094034803b001601342048597133e014c0048681048501a6002803b0016009400382ad009a08cc204899f00d200240294069800a08e4159872d24d626aa01dc03b00cf001400580250d0208e2032c9e100b500ee01280070076002c15682a9009a1a0412181f901590186005805f8d020d32021c007000a000c01e82930086017c004803b00cd010e1498065029e00ec02b8019800a0184001829f00ba082c819853d0f1a4d1474f808b0ada010c00c836c80cb0014001803d052601940048067905648b402e820b03da15fa032c00500160184156804d0466102450b805700a5018e5c181ab0c0101860028057009d017e00280570bc500ee00280090075011e002805b001e0ae417f82630556105429e82ad03e900165798007009a011c17f8083000e0bfc005801f093e4a2c1318001064a043a000c17122be1e2c7d8877f0f1e1f0419182650002001412484391711012e27f804a802f13fc00b405d80060c2a02cc06700fd006623f801880af019400c404380860062028c0c7003100fe0608018807b015c00c4037839200da01dc285032d0086010800a807308940054023801206fc2bf401786e6012a009c2ad0cb500468e092730179002e00b800b00ee008c02e800900d214f40098007007234442e280108047004c00b800b00ee138c00c8007007213a4013803f225a01a200bc0670006008a005c013000e00e401d806d0032005c0308085007e01447a9805d00121784034806300fa0a4c00587fb208e10f426c85f11e6a021c02f803c801701642a380d90026001c01c8117011a00ec743800b1f0e04f2031c01700b20064009800700720184042803f1ea6017400480690a8e014406c8117011a009403c803b00e201d421487870f163a1c403914905ca002c3ff81390f5e1e543279047087a06840d184f90c3a1af406b85f1092208243b9804d043204740394061802e016406c8013000e00e408b92a100d20184798819903aa459a030c0170026001c01c811722ce001c01c801700b24a84034807b0bc2151c03084b701b2045c24f806d1abe1e1c743813903320a742a6854b05b60b6409280631dda075c07f86250dea3b8c22c407b8a8e001c01c90a500b9005e2a7912b0032004c0038039004a021401f8f5300ba00240d592d3252a05f4034873f0216178455683790511004e03d801300ba005c02c8089252201da044c0110026017400b80591a3a00e40048069011201341e4812700790226009805d002e3b5402c401780f6023c03b801300ba00240348089005a001c24d80390c1611f44f0844709b2005c00885c504d6422c1498275105d023e945807a802701ec9458077000600b403381c9000e126c01c807f22821e2c7d8847d13c2182c26c8447004e4a3c0098069261e0162010c24f0615002e00580208113002c1d040238016008a043c00b04e1021600580a88107002c691401180160042040c00b21f101fe00580d280f7002c174407980160b8203bc00b05a901d600582d080e3002c165406d80160b1a034c00b04590176005821e80b3002c0de40538016108a025c00b08490116005841e807f002c0c2403d8016044201cc00b00b100de00584230206064a006c3890566151c0e9400b8176002c006829f004a44b4178400d8016164c01282f104ae0f42005c00d006e002c04d400d80160094006824300962e4405683cf10de006401e815f0f163ec4137400d8016066c012803d02a621bc00c929d1d0e1ec411b85cd1d15002e01f8257009600fc25b803d006e01143c380391d0e07940a982cd0546003400582bb05650116790803c8073198c01c803f096e00dc022800d072a074a022c03d0f0e3a1c0a98052807f198c01e804502a600fc025808b035e477c3c38e8700a7448c19f403f8cc6003401f804500720354277816300a607840d74053893e0b8c6af803d012200dc25d827f1efd012e896803d01160094437801905e213a401282f1064e00340c44045806e056a01ec0bb000e0bfc0128007061600dc181834d007a0784158403d804a001c89683ba806f032c0128037008a00f4023c3272516016a022c04b046d00de1718d5f1dda18ac25b8053004a018c23b803d00720c6401b403d804a00f48968044807b00f402380770572003410d403d807a20ec765805d0602376a025c0d502c5)) (q (ReplayFast.packedGroup 4 0xac155916d0f1e1e1c3e08e8700020ab476a81cd205e0e04020828f052e0994103822b0be2004c24d804680030014006800b22da1e2c7d8878f0f821e4429e8025046e12c418783130122003c015808d009a020c00b8263082a44141d280010782179c1d480db01ed005e006800b1722278408784d9078d005600680050571004610d800d80360244006801100b200c2008c0050036004404882330016013414c800d00a2457c3c68e9f00120064012870d00ca1a0426c824323ce08e2008c01700220e6400a84bd003200bc16e801d017e01ac41d4011801a00f4028801100423f6200bc00d006e014400b4037860e016c1cc80158012005200bc003002e002a00cc00d00160094003801900120252018c00b00061a04012832c8047001c02c4015802a01640064021800a0664001803f0416008c010923d00b900460068025000e0164008401980b2000c00bc68106590046002800d0006051402b803f061600840b98018801b00ec00b8009001a00444db874f0076003400b801b00ce002400889b702e6266c00589b503e226c42048747009a3a8c0bd8388802300940088edd1101006e0058007004a017a006c017000e010c00b8009004a001c005800d003626ac01c829700b61a045c880ac8037005c0048025007649ac7f580370099) (q (ReplayFast.packedGroup 3 0x540088173001a000c23e860b0936111c014801501261e3474f89e109b20aac0e891e68007003400382ff001a098c00682ab001a000400a8003001643a423291051112138c02a842922da1e3474f878f0f9a1e443c38173011a009429e91e70d6e0c3c11b81631fda47741d5922109ee0f6a001c00d003d000600080030392008c002800d000e00040058407009a000c0e482b905fe45043c68e9f00260aac2f1804f015e009c96b81cd09ca0d041c689c480270014006800100060ae400382ff22821e2c7d8802d006a0734853928f1ae2022a000c00100230034007c00705fd0006008800d002a0244005800900ae) (ReplayFast.packedGroup 1 0xd001e003400f80050002003400180090122016425d80350066063c4cf821b0096046c1ba898e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32940 : (runProg 6 (evenMask 217) (s32940,get4 s32940 0) p32940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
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
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h56 h71 h74 h85 h104 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s32940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z827,Z5089,Z827,Z827⟩,⟨Z1614,(R Z6771 u104 104),Z1614,Z1614⟩,⟨(R u116 Z2570 116),Z7676,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z188,Z3873,Z188,Z188⟩,⟨(R u116 Z1034 116),Z5840,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1860 116),Z6926,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u56 Z2868 56)⟩,⟨⟨(R u91 Z541 91),Z4328,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1241,Z6272,Z1241,Z1241⟩,⟨(R u108 Z2197 108),(R Z7312 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z706,Z4692,Z706,Z706⟩,⟨Z1447,(R Z6504 u104 104),Z1447,Z1447⟩,⟨Z2371,(R Z7462 u104 104),Z2371,Z2371⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z5158,Z896,Z896⟩,⟨(R Z1655 u128 128),Z6796,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2619 u52 52),(R Z7706 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4020 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1124 85),Z5982,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1940 101),Z6954,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z590 u44 44),Z4436,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1307,(R Z6319 u104 104),Z1307,Z1307⟩,⟨(R u108 Z2263 108),(R Z7354 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u118 Z3201 118)⟩,⟨⟨Z737,(R Z4758 u8 8),Z737,Z737⟩,⟨Z1506,Z6546,Z1506,Z1506⟩,⟨Z2404,Z7512,Z2404,Z2404⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z5432,Z936,Z936⟩,⟨Z1755,(R Z6831 u104 104),Z1755,Z1755⟩,⟨(R u116 Z2693 116),(R Z7743 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z380 71),Z4116,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u118 Z1141 118),Z6040,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u56 Z2028 56),Z6990,(R u56 Z2028 56),(R u56 Z2028 56)⟩,Z2972⟩,⟨⟨Z648,Z4524,Z648,Z648⟩,⟨(R u27 Z1377 27),Z6377,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z7401,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3265⟩,⟨⟨Z766,(R Z4836 u8 8),Z766,Z766⟩,⟨Z1533,(R Z6606 u104 104),Z1533,Z1533⟩,⟨Z2435,(R Z7540 u104 104),Z2435,Z2435⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,Z5636,Z995,Z995⟩,⟨Z1815,(R Z6857 u104 104),Z1815,Z1815⟩,⟨(R (R u118 Z2805 118) u120 120),(R Z7796 u128 128),(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4224,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u71 Z1194 71),Z6233,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2134,Z7025,Z2134,Z2134⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z680,Z4596,Z680,Z680⟩,⟨(R u27 Z1397 27),(R Z6464 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2332,(R Z7436 u104 104),Z2332,Z2332⟩,Z3283⟩,⟨⟨Z809,Z4906,Z809,Z809⟩,⟨(R u27 Z1554 27),Z6715,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2474 108),Z7643,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z852 u21 21),Z5102,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1621,(R Z6778 u128 128),Z1621,Z1621⟩,⟨(R u118 (R u116 Z2578 116) 118),(R Z7687 u128 128),(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨Z192,Z3881,Z192,Z192⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5860,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6936,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u91 Z550 91),Z4364,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1251 u120 120),Z6301,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2205 108),Z7334,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z713,Z4724,Z713,Z713⟩,⟨(R u85 Z1475 85),Z6516,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2377,Z7474,Z2377,Z2377⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3721,Z35,Z35⟩,⟨Z905,Z5171,Z905,Z905⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6801,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2627 116),Z7718,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4040 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5994,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1960 37),Z6972,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z608,Z4464,Z608,Z608⟩,⟨Z1344,Z6343,Z1344,Z1344⟩,⟨(R u108 Z2267 108),(R Z7361 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3207 u128 128)⟩,⟨⟨Z751,(R Z4766 u8 8),Z751,Z751⟩,⟨Z1513,Z6564,Z1513,Z1513⟩,⟨Z2414,(R Z7521 u128 128),Z2414,Z2414⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z951 27),Z5453,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1762,(R Z6838 u128 128),Z1762,Z1762⟩,⟨(R u116 Z2697 116),(R Z7758 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z385 71),Z4136,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u85 Z1175 85),Z6060,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2086,Z6995,Z2086,Z2086⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z668 u69 69),Z4544,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1381 91),(R Z6400 u128 128),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),Z7409,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u56 Z3269 56)⟩,⟨⟨Z777,(R Z4852 u8 8),Z777,Z777⟩,⟨Z1537,(R Z6612 u104 104),Z1537,Z1537⟩,⟨Z2443,Z7555,Z2443,Z2443⟩,Z3514⟩⟩,⟨⟨⟨Z149,Z3839,Z149,Z149⟩,⟨(R Z1011 u52 52),Z5708,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1822,Z6869,Z1822,Z1822⟩,⟨(R u56 Z2810 56),(R Z7810 u104 104),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u10 Z471 10),Z4252,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u56 Z1210 56),Z6245,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2138 u44 44),(R Z7036 u128 128),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R u10 Z684 10),Z4620,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1403 27),Z6473,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,(R Z7443 u128 128),Z2348,Z2348⟩,Z3321⟩,⟨⟨Z814,Z4922,Z814,Z814⟩,⟨(R u91 Z1584 91),Z6720,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2497 57),Z7650,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z5120,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1635,Z6783,Z1635,Z1635⟩,⟨(R u116 Z2582 116),Z7692,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z247,(R Z3984 u8 8),Z247,Z247⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5874,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z1894 101),Z6941,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z558 91),Z4384,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6305,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2254 108),(R Z7342 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3168⟩,⟨⟨(R Z720 u74 74),(R Z4738 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1483,(R Z6530 u128 128),Z1483,Z1483⟩,⟨Z2381,(R Z7482 u128 128),Z2381,Z2381⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,Z5209,Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6819,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2676 116),(R Z7726 u128 128),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u71 Z335 71),Z4060,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1133,(R Z5999 u104 104),Z1133,Z1133⟩,⟨(R u37 Z1972 37),Z6977,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z612 u74 74),Z4484,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1355,Z6354,Z1355,Z1355⟩,⟨(R u108 Z2271 108),(R Z7371 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3251⟩,⟨⟨(R u71 Z755 71),(R Z4802 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1523,(R Z6571 u104 104),Z1523,Z1523⟩,⟨Z2424,Z7526,Z2424,Z2424⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z973 91),Z5492,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1786,Z6843,Z1786,Z1786⟩,⟨(R u37 Z2714 37),(R Z7770 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z396,Z4156,Z396,Z396⟩,⟨(R u71 Z1180 71),(R Z6070 u104 104),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2102 121),Z7003,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z672 10),Z4560,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1385 91),Z6452,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2313 101),Z7425,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3273 56)⟩,⟨⟨Z790,(R Z4861 u8 8),Z790,Z790⟩,⟨Z1541,(R (R Z6625 u104 104) u128 128),Z1541,Z1541⟩,⟨Z2450,(R Z7566 u128 128),Z2450,Z2450⟩,Z3564⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3858,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1022 116),Z5724,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1846 108),(R Z6877 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2824,(R Z7836 u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z480 10),Z4280,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1222 u8 8),Z6254,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2155 108),Z7297,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u10 Z688 10),Z4648,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1424 91),Z6488,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2354 u38 38),Z7448,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3331⟩,⟨⟨Z819,Z5064,Z819,Z819⟩,⟨(R u91 Z1591 91),Z6725,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z7655,Z2541,Z2541⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z5145,Z887,Z887⟩,⟨Z1646,Z6788,Z1646,Z1646⟩,⟨Z2594,Z7699,Z2594,Z2594⟩⟩,⟨⟨(R Z272 u38 38),(R Z4004 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1109,Z5965,Z1109,Z1109⟩,⟨(R u101 Z1936 101),Z6949,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z570,Z4420,Z570,Z570⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6312,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2259 108),Z7347,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3181⟩,⟨⟨Z724,(R Z4752 u8 8),Z724,Z724⟩,⟨Z1500,Z6536,Z1500,Z1500⟩,⟨Z2389,(R Z7504 u104 104),Z2389,Z2389⟩,Z3417⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3749,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z932,Z5363,Z932,Z932⟩,⟨Z1726,Z6827,Z1726,Z1726⟩,⟨(R u116 Z2683 116),Z7736,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4084,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u118 Z1137 118),Z6021,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1998 101),Z6983,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z640,Z4508,Z640,Z640⟩,⟨(R u27 Z1362 27),(R Z6369 u104 104),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2275 108),Z7386,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z761 71),(R Z4826 u8 8),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1527,Z6596,Z1527,Z1527⟩,⟨Z2431,Z7533,Z2431,Z2431⟩,Z3483⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3809,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z982 91),Z5601,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,Z6850,Z1799,Z1799⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7782,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4184,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z6084,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨Z2117,(R Z7010 u104 104),Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z676 10),Z4580,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1393 91),Z6460,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z7432,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3278 56)⟩,⟨⟨(R Z801 u8 8),(R Z4887 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,Z6665,Z1546,Z1546⟩,⟨(R Z2461 u44 44),Z7637,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3575⟩⟩,⟨⟨⟨Z179,Z3862,Z179,Z179⟩,⟨Z1029,Z5737,Z1029,Z1029⟩,⟨(R u108 Z1853 108),Z6921,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u10 Z485 10),Z4308,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1233,(R Z6262 u104 104),Z1233,Z1233⟩,⟨Z2181,Z7302,Z2181,Z2181⟩,(R u57 Z3112 57)⟩,⟨⟨Z699,Z4668,Z699,Z699⟩,⟨(R u91 Z1428 91),Z6496,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,Z7455,Z2365,Z2365⟩,Z3347⟩,⟨⟨Z823,Z5073,Z823,Z823⟩,⟨(R u91 Z1598 91),Z6764,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z7662 u104 104),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z828,Z5091,Z828,Z828⟩,⟨Z1617,Z6773,Z1617,Z1617⟩,⟨(R u116 Z2571 116),(R Z7677 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨(R u116 Z1035 116),Z5850,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6932,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u56 Z2869 56)⟩,⟨⟨(R u91 Z544 91),Z4344,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1244,Z6285,Z1244,Z1244⟩,⟨(R u108 Z2198 108),(R Z7319 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z707,Z4700,Z707,Z707⟩,⟨(R Z1469 u21 21),Z6509,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2374,(R Z7463 u104 104),Z2374,Z2374⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z5162,Z898,Z898⟩,⟨(R Z1656 u128 128),Z6797,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2621 116),(R Z7707 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4024 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5985,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6957,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u121 Z2940 121)⟩,⟨⟨Z596,Z4444,Z596,Z596⟩,⟨(R u10 Z1324 10),(R Z6320 u104 104),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2264 108),Z7356,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u118 Z3202 118)⟩,⟨⟨Z740,(R Z4759 u8 8),Z740,Z740⟩,⟨Z1507,Z6548,Z1507,Z1507⟩,⟨Z2406,Z7513,Z2406,Z2406⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z938 27),Z5434,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1759,Z6833,Z1759,Z1759⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7746 u104 104),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨(R u71 Z381 71),Z4120,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1148,Z6053,Z1148,Z1148⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6991 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨Z660,Z4528,Z660,Z660⟩,⟨(R u91 Z1378 91),Z6380,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R Z7403 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u71 Z768 71),(R Z4838 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1534,(R Z6608 u104 104),Z1534,Z1534⟩,⟨Z2437,(R Z7541 u104 104),Z2437,Z2437⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1000,Z5637,Z1000,Z1000⟩,⟨Z1817,(R Z6858 u104 104),Z1817,Z1817⟩,⟨Z2806,(R Z7803 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z4228,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1201,Z6234,Z1201,Z1201⟩,⟨(R u10 Z2135 10),(R Z7026 u128 128),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z681,Z4604,Z681,Z681⟩,⟨(R u27 Z1398 27),Z6469,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2341,Z7438,Z2341,Z2341⟩,(R u56 Z3284 56)⟩,⟨⟨Z811,Z4911,Z811,Z811⟩,⟨(R u27 Z1560 27),Z6716,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z7644 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z859 65),Z5116,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1622,Z6779,Z1622,Z1622⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7688,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨Z193,Z3883,Z193,Z193⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5861,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 Z1889 101),Z6937,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u91 Z554 91),Z4368,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1252 u120 120),Z6302,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2222,(R Z7335 u104 104),Z2222,Z2222⟩,(R Z3155 u117 117)⟩,⟨⟨Z717,Z4728,Z717,Z717⟩,⟨Z1476,Z6525,Z1476,Z1476⟩,⟨Z2378,Z7477,Z2378,Z2378⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,Z5175,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6804,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2630 116),Z7721,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4044 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1129 85),Z5996,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1961 37),Z6973,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u108 Z609 108),Z4468,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1348,Z6344,Z1348,Z1348⟩,⟨(R u108 Z2268 108),(R Z7362 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3211⟩,⟨⟨(R u71 Z752 71),(R Z4767 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1515,(R Z6566 u128 128),Z1515,Z1515⟩,⟨Z2416,Z7522,Z2416,Z2416⟩,Z3449⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨(R u27 Z954 27),Z5457,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1763,Z6839,Z1763,Z1763⟩,⟨(R (R u116 Z2698 116) u120 120),Z7761,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R u71 Z387 71),Z4140,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u85 Z1176 85),Z6062,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),Z6999,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z669 u69 69),Z4548,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1382 91),Z6449,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2307 101),(R Z7410 u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3270⟩,⟨⟨Z778,(R Z4856 u8 8),Z778,Z778⟩,⟨Z1538,(R Z6621 u104 104),Z1538,Z1538⟩,⟨Z2444,(R Z7556 u128 128),Z2444,Z2444⟩,Z3539⟩⟩,⟨⟨⟨Z161,Z3841,Z161,Z161⟩,⟨(R Z1013 u52 52),Z5710,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1825,Z6872,Z1825,Z1825⟩,⟨(R u56 Z2811 56),(R (R Z7811 u104 104) u128 128),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 Z472 10),Z4256,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u56 Z1214 56),Z6246,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2144 108),Z7293,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z685,Z4624,Z685,Z685⟩,⟨(R u91 Z1421 91),Z6474,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z7444,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3322⟩,⟨⟨Z815,Z4981,Z815,Z815⟩,⟨(R u91 Z1585 91),Z6721,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),(R Z7651 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z5126,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1640,Z6784,Z1640,Z1640⟩,⟨(R u116 Z2583 116),Z7695,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z3988 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1095,Z5894,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z6944,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z560,Z4388,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6306,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2255 108),Z7343,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3174⟩,⟨⟨Z721,(R Z4739 u8 8),Z721,Z721⟩,⟨(R u85 Z1487 85),(R Z6531 u128 128),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2382,(R Z7488 u128 128),Z2382,Z2382⟩,Z3412⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3745,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z920,Z5221,Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6820,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2677 116),(R Z7732 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u71 Z336 71),Z4068,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u118 Z1134 118),(R Z6000 u104 104),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z1995 101),Z6980,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z618,Z4488,Z618,Z618⟩,⟨(R Z1356 u74 74),Z6357,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2272 108),(R Z7372 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3253⟩,⟨⟨Z757,(R Z4804 u8 8),Z757,Z757⟩,⟨Z1524,(R Z6572 u104 104),Z1524,Z1524⟩,⟨Z2427,Z7529,Z2427,Z2427⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z977 91),Z5493,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1787,Z6846,Z1787,Z1787⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z7771 u104 104),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R Z405 u104 104),Z4164,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u71 Z1182 71),(R Z6071 u104 104),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2106 121),Z7004,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2981 121)⟩,⟨⟨Z673,Z4564,Z673,Z673⟩,⟨(R u91 Z1387 91),Z6454,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2316 101),(R Z7426 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨Z796,(R Z4869 u8 8),Z796,Z796⟩,⟨Z1542,(R (R Z6626 u104 104) u128 128),Z1542,Z1542⟩,⟨Z2451,Z7633,Z2451,Z2451⟩,Z3568⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨(R u116 Z1025 116),Z5732,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1847 116),(R Z6883 u128 128),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2850,(R Z7842 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u10 Z481 10),Z4288,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1229,Z6256,Z1229,Z1229⟩,⟨(R u108 Z2157 108),Z7298,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u10 Z689 10),Z4652,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),(R Z6490 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z7451,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3340⟩,⟨⟨Z820,Z5065,Z820,Z820⟩,⟨(R u91 Z1592 91),Z6726,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2551,Z7658,Z2551,Z2551⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,Z5146,Z888,Z888⟩,⟨Z1649,Z6791,Z1649,Z1649⟩,⟨Z2606,Z7700,Z2606,Z2606⟩⟩,⟨⟨Z284,(R Z4008 u8 8),Z284,Z284⟩,⟨Z1112,Z5969,Z1112,Z1112⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6950,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z576 10),Z4424,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6316,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2260 108),Z7351,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u118 Z3192 118)⟩,⟨⟨Z728,(R Z4753 u8 8),Z728,Z728⟩,⟨Z1501,(R Z6538 u104 104),Z1501,Z1501⟩,⟨Z2392,Z7506,Z2392,Z2392⟩,Z3420⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3750,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z933,Z5366,Z933,Z933⟩,⟨(R Z1734 u38 38),(R Z6828 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2687 116),Z7739,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4088,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1138,Z6024,Z1138,Z1138⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6984 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z642,Z4512,Z642,Z642⟩,⟨(R u27 Z1367 27),(R Z6370 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2276,(R Z7387 u128 128),Z2276,Z2276⟩,(R Z3260 u128 128)⟩,⟨⟨Z763,(R Z4827 u8 8),Z763,Z763⟩,⟨Z1528,(R Z6598 u128 128),Z1528,Z1528⟩,⟨Z2432,Z7534,Z2432,Z2432⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,Z5607,Z985,Z985⟩,⟨Z1812,Z6851,Z1812,Z1812⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),(R Z7786 u128 128),(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4188,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z6096,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨Z2122,(R Z7011 u104 104),Z2122,Z2122⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z677 10),Z4584,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1394,(R Z6461 u104 104),Z1394,Z1394⟩,⟨Z2325,(R Z7433 u128 128),Z2325,Z2325⟩,(R u56 Z3279 56)⟩,⟨⟨(R Z803 u8 8),(R Z4888 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1550,(R Z6669 u128 128),Z1550,Z1550⟩,⟨(R u108 Z2462 108),Z7638,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3577⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,⟨(R u116 Z1030 116),Z5750,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1854 116),Z6922,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u27 Z518 27),Z4312,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1235,(R Z6264 u104 104),Z1235,Z1235⟩,⟨(R Z2193 u44 44),Z7305,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3116 57)⟩,⟨⟨Z700,Z4672,Z700,Z700⟩,⟨(R u91 Z1429 91),(R Z6501 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,Z7456,Z2367,Z2367⟩,Z3351⟩,⟨⟨Z824,Z5075,Z824,Z824⟩,⟨Z1606,Z6768,Z1606,Z1606⟩,⟨(R (R Z2564 u52 52) u54 54),(R Z7665 u104 104),(R (R Z2564 u52 52) u54 54),(R (R Z2564 u52 52) u54 54)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z829,Z5093,Z829,Z829⟩,⟨Z1618,Z6774,Z1618,Z1618⟩,⟨(R u118 Z2573 118),Z7680,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨Z190,Z3879,Z190,Z190⟩,⟨Z1036,Z5851,Z1036,Z1036⟩,⟨(R u37 Z1879 37),Z6934,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u91 Z546 91),Z4348,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1249 u120 120),Z6293,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2201 108),Z7332,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z711,Z4704,Z711,Z711⟩,⟨Z1470,Z6513,Z1470,Z1470⟩,⟨Z2375,(R Z7466 u104 104),Z2375,Z2375⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z5163,Z901,Z901⟩,⟨(R Z1657 u128 128),(R Z6798 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2623 116),(R Z7710 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4028 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1126 85),Z5990,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1958,(R Z6958 u128 128),Z1958,Z1958⟩,(R u121 Z2941 121)⟩,⟨⟨(R u108 Z598 108),Z4448,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u10 Z1327 10),Z6325,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2265 108),Z7357,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3203⟩,⟨⟨(R Z745 u7 7),(R Z4761 u8 8),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1510,Z6552,Z1510,Z1510⟩,⟨Z2408,(R Z7514 u104 104),Z2408,Z2408⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u27 Z941 27),Z5436,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1760,Z6834,Z1760,Z1760⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7747 u104 104) u128 128),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R u71 Z382 71),Z4124,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R (R Z1169 u7 7) u21 21),Z6054,(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u57 Z2067 57),Z6992,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z665 u69 69),Z4532,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1379 91),Z6393,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2290 37),Z7405,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3267⟩,⟨⟨(R u71 Z770 71),(R Z4842 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1535,(R Z6609 u104 104),Z1535,Z1535⟩,⟨Z2438,(R Z7544 u104 104),Z2438,Z2438⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,Z5656,Z1001,Z1001⟩,⟨Z1818,(R Z6861 u104 104),Z1818,Z1818⟩,⟨(R u56 Z2807 56),(R Z7806 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4244,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1202,Z6236,Z1202,Z1202⟩,⟨(R u10 Z2136 10),Z7029,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z682 10),Z4612,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1399 27),Z6470,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2342,Z7439,Z2342,Z2342⟩,Z3317⟩,⟨⟨Z812,Z4912,Z812,Z812⟩,⟨(R u27 Z1565 27),Z6717,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z7646,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5117,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1626,Z6781,Z1626,Z1626⟩,⟨(R u118 (R u116 Z2580 116) 118),(R Z7689 u104 104),(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3976 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5862,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1890 101),(R Z6938 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z555 91),Z4372,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u120 120),Z6303,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2251 108),Z7337,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3158⟩,⟨⟨(R Z718 u74 74),Z4732,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1481 85),Z6528,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2379,(R Z7478 u128 128),Z2379,Z2379⟩,Z3376⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3724,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z907,Z5177,Z907,Z907⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6805 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R Z7722 u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z332 71),(R Z4048 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R Z5997 u104 104),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1969 37),(R Z6974 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2946⟩,⟨⟨(R u108 Z610 108),Z4472,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1351,(R Z6348 u128 128),Z1351,Z1351⟩,⟨(R u108 Z2269 108),Z7364,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3219⟩,⟨⟨Z753,(R Z4799 u8 8),Z753,Z753⟩,⟨Z1518,(R Z6568 u128 128),Z1518,Z1518⟩,⟨Z2418,(R Z7523 u104 104),Z2418,Z2418⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3782,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z967 91),Z5462,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R Z6840 u104 104),Z1765,Z1765⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7762 u128 128),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨Z390,Z4148,Z390,Z390⟩,⟨(R u85 (R u71 Z1177 71) 85),Z6068,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u121 Z2096 121),(R Z7000 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z670 u69 69),Z4552,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1383 91),Z6450,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2310 101),Z7423,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3271⟩,⟨⟨Z783,(R Z4857 u8 8),Z783,Z783⟩,⟨Z1539,(R Z6622 u104 104),Z1539,Z1539⟩,⟨Z2445,Z7559,Z2445,Z2445⟩,Z3550⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3845,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1014 u52 52),Z5714,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1831,(R Z6873 u128 128),Z1831,Z1831⟩,⟨(R u56 Z2815 56),(R (R Z7817 u104 104) u128 128),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 Z475 10),Z4264,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u56 Z1216 56),Z6250,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2145 108),Z7295,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z686,Z4640,Z686,Z686⟩,⟨(R u91 Z1422 91),Z6476,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),(R Z7445 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3323⟩,⟨⟨Z817,Z5011,Z817,Z817⟩,⟨(R u91 Z1586 91),Z6722,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2523 121),(R Z7652 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z5139,Z883,Z883⟩,⟨Z1643,(R Z6785 u104 104),Z1643,Z1643⟩,⟨(R u118 Z2585 118),(R Z7696 u128 128),(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z3992 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1106,Z5918,Z1106,Z1106⟩,⟨(R u101 Z1898 101),(R Z6945 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z565,Z4412,Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6308,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2256 108),Z7344,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3179 u54 54)⟩,⟨⟨(R Z722 u74 74),(R Z4741 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u85 Z1493 85),(R Z6532 u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2383,Z7502,Z2383,Z2383⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3746,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z5297,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6821 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2681 116),(R Z7733 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u71 Z346 71),Z4072,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1135,Z6008,Z1135,Z1135⟩,⟨(R u101 Z1996 101),(R Z6981 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z621,Z4496,Z621,Z621⟩,⟨(R Z1357 u74 74),Z6362,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2273 108),(R Z7375 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3257⟩,⟨⟨(R u71 Z758 71),(R Z4806 u8 8),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1525,Z6580,Z1525,Z1525⟩,⟨Z2429,(R Z7530 u128 128),Z2429,Z2429⟩,Z3472⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3789,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨(R u91 Z979 91),Z5508,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1788,(R Z6847 u128 128),Z1788,Z1788⟩,⟨(R u118 Z2797 118),(R Z7774 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1183,(R Z6072 u104 104),Z1183,Z1183⟩,⟨(R u121 Z2109 121),Z7007,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z674,Z4568,Z674,Z674⟩,⟨(R u91 Z1388 91),Z6456,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2317 101),Z7428,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u56 Z3275 56)⟩,⟨⟨(R Z798 u8 8),(R Z4874 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1543,(R (R Z6627 u104 104) u128 128),Z1543,Z1543⟩,⟨Z2455,Z7634,Z2455,Z2455⟩,Z3572⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1027,Z5735,Z1027,Z1027⟩,⟨Z1848,Z6917,Z1848,Z1848⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7848 u128 128),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u10 Z482 10),Z4292,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1230,Z6260,Z1230,Z1230⟩,⟨(R Z2168 u74 74),(R Z7299 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u10 Z690 10),Z4656,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1426 91),(R Z6492 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,(R Z7452 u128 128),Z2358,Z2358⟩,Z3341⟩,⟨⟨Z821,Z5066,Z821,Z821⟩,⟨(R u91 Z1596 91),Z6729,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2561,(R Z7659 u128 128),Z2561,Z2561⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z5147,Z892,Z892⟩,⟨Z1653,(R Z6792 u128 128),Z1653,Z1653⟩,⟨Z2613,Z7703,Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4012 u8 8),Z287,Z287⟩,⟨(R u85 Z1122 85),Z5972,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1938 101),(R Z6951 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z579 10),Z4428,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6317 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2261 108),(R Z7352 u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u118 Z3193 118)⟩,⟨⟨Z731,(R Z4755 u8 8),Z731,Z731⟩,⟨Z1504,(R Z6539 u104 104),Z1504,Z1504⟩,⟨Z2401,Z7510,Z2401,Z2401⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5383,Z934,Z934⟩,⟨(R Z1735 u38 38),Z6829,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2688 116),(R Z7740 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4096,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u118 Z1139 118),(R Z6026 u128 128),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6986,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z643,Z4516,Z643,Z643⟩,⟨(R u27 Z1368 27),(R Z6371 u104 104),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2278 37),Z7399,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u71 Z764 71),(R Z4828 u8 8),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1529,(R Z6600 u128 128),Z1529,Z1529⟩,⟨Z2433,Z7537,Z2433,Z2433⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z5610,Z989,Z989⟩,⟨Z1813,Z6854,Z1813,Z1813⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7789,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z4212,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z6098 u128 128),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u10 Z2124 10),(R Z7014 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z678 10),Z4588,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1395 27),(R Z6462 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7434,Z2329,Z2329⟩,(R u56 Z3281 56)⟩,⟨⟨Z805,(R Z4901 u8 8),Z805,Z805⟩,⟨Z1551,(R Z6710 u128 128),Z1551,Z1551⟩,⟨Z2465,Z7641,Z2465,Z2465⟩,Z3578⟩⟩,⟨⟨⟨Z185,Z3866,Z185,Z185⟩,⟨(R u116 Z1031 116),Z5751,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6923,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R Z2858 u117 117)⟩,⟨⟨(R u27 Z522 27),Z4316,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1238,Z6269,Z1238,Z1238⟩,⟨(R Z2194 u44 44),(R Z7306 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 Z3123 57)⟩,⟨⟨Z701,Z4684,Z701,Z701⟩,⟨(R u91 Z1430 91),(R Z6502 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2368,Z7459,Z2368,Z2368⟩,Z3352⟩,⟨⟨Z825,Z5078,Z825,Z825⟩,⟨Z1609,Z6769,Z1609,Z1609⟩,⟨(R (R Z2567 u52 52) u54 54),(R (R Z7666 u104 104) u128 128),(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z830,Z5101,Z830,Z830⟩,⟨Z1620,Z6777,Z1620,Z1620⟩,⟨(R u118 Z2574 118),(R Z7681 u128 128),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R u85 Z1070 85),Z5852,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1885 37),Z6935,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩,⟨⟨(R u91 Z548 91),Z4360,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1250 u120 120),Z6296,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2203 108),Z7333,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z712,Z4708,Z712,Z712⟩,⟨(R Z1473 u21 21),Z6514,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2376,(R (R Z7467 u104 104) u128 128),Z2376,Z2376⟩,Z3372⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3719,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z904,Z5165,Z904,Z904⟩,⟨(R Z1658 u128 128),Z6800,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2626 116),(R (R Z7711 u104 104) u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4032 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1127 85),Z5992,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1959 37),Z6971,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u108 Z600 108),Z4460,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1329,Z6341,Z1329,Z1329⟩,⟨(R u108 Z2266 108),Z7360,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u118 Z3204 118)⟩,⟨⟨(R Z749 u7 7),(R Z4765 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1511,Z6562,Z1511,Z1511⟩,⟨Z2411,Z7517,Z2411,Z2411⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z945 27),Z5442,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1761,Z6837,Z1761,Z1761⟩,⟨(R (R u116 Z2696 116) u120 120),Z7757,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u71 Z384 71),Z4128,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1173 u7 7),Z6056,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u57 Z2076 57),(R Z6993 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z666 u69 69),Z4536,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1380 91),(R Z6398 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2291 37),Z7406,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3268⟩,⟨⟨Z773,(R Z4847 u8 8),Z773,Z773⟩,⟨Z1536,(R Z6610 u104 104),Z1536,Z1536⟩,⟨Z2439,(R (R Z7545 u104 104) u128 128),Z2439,Z2439⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1003,Z5692,Z1003,Z1003⟩,⟨Z1819,(R (R Z6862 u104 104) u128 128),Z1819,Z1819⟩,⟨(R u56 Z2808 56),(R (R Z7807 u104 104) u128 128),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u10 Z463 10),Z4248,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u56 Z1208 56),Z6237,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u10 Z2137 10),(R Z7030 u128 128),(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3052⟩,⟨⟨(R u10 Z683 10),Z4616,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1402 27),Z6472,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z7442,Z2345,Z2345⟩,Z3319⟩,⟨⟨Z813,Z4914,Z813,Z813⟩,⟨(R u91 Z1580 91),Z6719,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2493 57),Z7647,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z5118,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1628,Z6782,Z1628,Z1628⟩,⟨(R u116 Z2581 116),Z7691,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3980 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5872,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 Z1891 101),Z6940,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z557 91),Z4380,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1254,Z6304,Z1254,Z1254⟩,⟨(R u108 Z2252 108),Z7341,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3161⟩,⟨⟨(R Z719 u74 74),(R Z4733 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1482 85),(R Z6529 u128 128),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2380,Z7481,Z2380,Z2380⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5191,Z908,Z908⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6818,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2675 116),Z7725,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u71 Z334 71),Z4052,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R Z5998 u104 104),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1970 37),Z6976,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u108 Z611 108),Z4476,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1354 u74 74),Z6353,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2270 108),(R Z7369 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3233⟩,⟨⟨Z754,(R Z4800 u8 8),Z754,Z754⟩,⟨Z1521,(R Z6570 u104 104),Z1521,Z1521⟩,⟨Z2420,Z7525,Z2420,Z2420⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3784,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z971 91),Z5463,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,Z6842,Z1773,Z1773⟩,⟨(R u37 Z2712 37),(R Z7768 u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z391,Z4152,Z391,Z391⟩,⟨(R u85 Z1178 85),(R Z6069 u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2100 121),(R Z7001 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨(R u91 Z1384 91),Z6451,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2311 101),Z7424,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3272 56)⟩,⟨⟨Z784,(R Z4858 u8 8),Z784,Z784⟩,⟨Z1540,(R Z6624 u104 104),Z1540,Z1540⟩,⟨Z2449,(R Z7560 u128 128),Z2449,Z2449⟩,Z3563⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1019 116),Z5718,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6876,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2817,Z7835,Z2817,Z2817⟩⟩,⟨⟨(R u10 Z478 10),Z4272,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u56 Z1219 56),Z6252,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2154 108),Z7296,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z687,Z4644,Z687,Z687⟩,⟨(R u91 Z1423 91),Z6486,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2353 u38 38),Z7447,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3327⟩,⟨⟨Z818,Z5041,Z818,Z818⟩,⟨(R u91 Z1590 91),(R Z6723 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2537 u117 117),Z7654,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z885,Z5141,Z885,Z885⟩,⟨Z1644,Z6787,Z1644,Z1644⟩,⟨(R u118 Z2586 118),(R Z7697 u104 104),(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4000 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1107,Z5930,Z1107,Z1107⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6947,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 Z567 10),Z4416,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6310,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2257 108),(R Z7345 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z723 u74 74),(R Z4744 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1496,Z6534,Z1496,Z1496⟩,⟨Z2388,Z7503,Z2388,Z2388⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3747,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z5314,Z931,Z931⟩,⟨Z1712,Z6823,Z1712,Z1712⟩,⟨(R u116 Z2682 116),Z7735,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4080,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u118 Z1136 118),Z6012,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6982,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z639,Z4504,Z639,Z639⟩,⟨(R Z1358 u74 74),Z6364,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2274 108),(R (R Z7376 u104 104) u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u71 Z759 71),(R Z4812 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1526,Z6593,Z1526,Z1526⟩,⟨Z2430,(R Z7531 u104 104),Z2430,Z2430⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3792,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z980 91),Z5571,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1789,(R Z6848 u104 104),Z1789,Z1789⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R Z7775 u104 104) u128 128),(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4180,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u71 Z1184 71),Z6080,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2112,(R Z7008 u128 128),Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z675,Z4572,Z675,Z675⟩,⟨(R u91 Z1389 91),Z6458,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2320 101),Z7429,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3276⟩,⟨⟨(R Z799 u8 8),(R Z4886 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1544,(R (R Z6628 u104 104) u128 128),Z1544,Z1544⟩,⟨(R Z2458 u44 44),(R Z7635 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3574⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1028 116),Z5736,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6920,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R u10 Z484 10),Z4304,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1232,(R Z6261 u104 104),Z1232,Z1232⟩,⟨Z2170,Z7301,Z2170,Z2170⟩,(R u57 Z3110 57)⟩,⟨⟨Z691,Z4664,Z691,Z691⟩,⟨(R u91 Z1427 91),Z6494,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,(R Z7453 u104 104),Z2362,Z2362⟩,Z3343⟩,⟨⟨Z822,Z5072,Z822,Z822⟩,⟨(R u91 Z1597 91),(R Z6730 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z7661 u104 104),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z5150,Z894,Z894⟩,⟨(R Z1654 u128 128),Z6794,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2616 u52 52),(R Z7704 u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z293,(R Z4016 u8 8),Z293,Z293⟩,⟨(R u85 Z1123 85),Z5973,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6953,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u121 Z2937 121)⟩,⟨⟨Z582,Z4432,Z582,Z582⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6318 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2262 108),Z7353,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3194⟩,⟨⟨Z734,(R Z4757 u8 8),Z734,Z734⟩,⟨Z1505,(R Z6540 u104 104),Z1505,Z1505⟩,⟨Z2403,(R Z7511 u128 128),Z2403,Z2403⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,Z5402,Z935,Z935⟩,⟨(R Z1737 u38 38),Z6830,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2689 116),(R Z7742 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4112,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u118 Z1140 118),(R Z6028 u128 128),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u56 Z2019 56),Z6987,(R u56 Z2019 56),(R u56 Z2019 56)⟩,(R u57 Z2955 57)⟩,⟨⟨Z647,Z4520,Z647,Z647⟩,⟨(R u27 Z1369 27),(R Z6372 u104 104),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u37 Z2281 37),Z7400,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3263⟩,⟨⟨(R u71 Z765 71),(R Z4831 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1530,(R Z6605 u104 104),Z1530,Z1530⟩,⟨Z2434,(R Z7538 u128 128),Z2434,Z2434⟩,Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,Z5618,Z992,Z992⟩,⟨Z1814,(R Z6855 u128 128),Z1814,Z1814⟩,⟨(R u118 (R Z2804 u117 117) 118),(R Z7790 u128 128),(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z4216,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u71 Z1193 71),(R Z6100 u128 128),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u10 Z2126 10),(R (R Z7015 u104 104) u128 128),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z679,Z4592,Z679,Z679⟩,⟨(R u27 Z1396 27),(R Z6463 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2330,Z7435,Z2330,Z2330⟩,(R u56 Z3282 56)⟩,⟨⟨Z806,(R Z4902 u8 8),Z806,Z806⟩,⟨Z1553,(R Z6712 u128 128),Z1553,Z1553⟩,⟨(R u108 Z2468 108),(R Z7642 u128 128),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3579⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u116 Z1033 116),Z5752,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1859 108),(R Z6924 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u27 Z531 27),Z4320,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1239,Z6270,Z1239,Z1239⟩,⟨(R Z2195 u44 44),Z7310,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z705,Z4688,Z705,Z705⟩,⟨Z1446,(R Z6503 u104 104),Z1446,Z1446⟩,⟨Z2369,(R Z7460 u128 128),Z2369,Z2369⟩,Z3353⟩,⟨⟨Z826,Z5079,Z826,Z826⟩,⟨Z1610,Z6770,Z1610,Z1610⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7673,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32940 ok32940)
