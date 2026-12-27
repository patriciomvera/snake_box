import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s31225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171569856) (lf 120960775716952) (lf 57349)) (node (lf 88255274414894044026257412) (lf 783720902490964012) (lf 8560289152679581302844) (lf 88255274414894044026257412)) (node (lf 139100906021045) (lf 9371657643955939688476) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305041) (lf 135801095684138) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261111943) (lf 3473717) (lf 1071977667123593230) (lf 110512261111943)) (node (lf 1342097980676988962) (lf 1117002668079775816) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 118210990497927) (lf 9372062967922403770396) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 1153030368271532102) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1237015) (lf 3211631) (lf 990900780007997466) (lf 1237015)) (node (lf 26941189365801) (lf 95668115193886) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 9150548923247225389096) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 990882087102087176) (lf 2023635) (lf 2023635))) (node (node (lf 121508719730843) (lf 878287699444989976) (lf 9445579735936314867754) (lf 121508719730843)) (node (lf 3825639465) (lf 116561655005256) (lf 3825639465) (lf 3825639465)) (node (lf 9150593986187708924056) (lf 8486457139288823463994) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114816699) (lf 972858892768444436) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335435) (lf 3326217) (lf 936830095883141134) (lf 1335435)) (node (lf 8412490009117514285188) (lf 954870335063883822) (lf 9445732873716808532038) (lf 8412490009117514285188)) (node (lf 9298023808193998979228) (lf 7084324429206577840156) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604255219359170596) (lf 130853897338990) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 774704907278172292) (lf 3350935) (lf 7305703368091958116372) (lf 774704907278172292)) (node (lf 33538393350181) (lf 1035945575126450262) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286921) (lf 7379472340983537303592) (lf 5973286921) (lf 5973286921)) (node (lf 1925293) (lf 1071984266676387944) (lf 1925293) (lf 1925293))) (node (node (lf 10330573011789929414664) (lf 3539321) (lf 936842191987621924) (lf 10330573011789929414664)) (node (lf 12953460905) (lf 123156577386536) (lf 12953460905) (lf 12953460905)) (node (lf 9076798001593970114710) (lf 7379481350381815316524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 7305757404690416893960) (lf 8389566517) (lf 8389566517))) (node (node (lf 10551960982613777367054) (lf 774704907143184412) (lf 9445732858323645743146) (lf 10551960982613777367054)) (node (lf 12416524441) (lf 139652339056726) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 8265105225299742343240) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050813) (lf 891802895568650276) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 10000375941) (lf 3522841) (lf 6936741461720796839950) (lf 10000375941)) (node (lf 15503515783) (lf 1135014320561684532) (lf 1044956074325377112) (lf 15503515783)) (node (lf 17114325179) (lf 7822257242551085383708) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 891811143516471332) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1204243) (lf 3342663) (lf 1071971070456479764) (lf 1204243)) (node (lf 11611185293) (lf 1135032463510175844) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874296258696) (lf 7084360464600666636328) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943791) (lf 999876092217769992) (lf 16040943791) (lf 16040943791))) (node (node (lf 14564139161) (lf 10470121500) (lf 936857585150640164) (lf 14564139161)) (node (lf 101716973625493) (lf 138550008840236) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 8486529189186280128556) (lf 66526426865689) (lf 66526426865689)) (node (lf 1040503) (lf 999913475613114376) (lf 1040503) (lf 1040503))) (node (node (lf 12953313437) (lf 1035913685531148316) (lf 999913478297468976) (lf 12953313437)) (node (lf 9224227824150620029098) (lf 6641584554839210524696) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1576329145255452702) (lf 9150593984532266614870) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445881521099734106334) (lf 1071950179198681130) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8191201123528620867598) (lf 11208351879)) (node (lf 97318121808009) (lf 1008911878976176192) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526449) (lf 9298113862040845713436) (lf 12953526449) (lf 12953526449)) (node (lf 66527500738633) (lf 114361223217200) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 83418980840614172431630340) (lf 3342687) (lf 936842191316533274) (lf 83418980840614172431630340)) (node (lf 97318524477583) (lf 86871887822876) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 9298023796645367906344) (lf 14698602707) (lf 14698602707)) (node (lf 2105553) (lf 8559955857719852957704) (lf 2105553) (lf 2105553))) (node (node (lf 8043492070650799079562) (lf 13422911560) (lf 8560289139485441769508) (lf 8043492070650799079562)) (node (lf 1564857) (lf 139650057355316) (lf 1564857) (lf 1564857)) (node (lf 119311441666201) (lf 8264979113515059462196) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303956054201) (lf 693632417336082446) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2885984291) (lf 783718703467708456) (lf 9445777897618454413360) (lf 2885984291)) (node (lf 35738221977629) (lf 7896161310237346398232) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329689) (lf 9372081032898448162936) (lf 70925010329689) (lf 70925010329689)) (node (lf 14167680482238421270592) (lf 1044938477039059004) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 1153040261258936408) (lf 286739)) (node (lf 99517413499043) (lf 864785695783780396) (lf 972891882009591878) (lf 99517413499043)) (node (lf 106115557138605) (lf 6862945485923151052828) (lf 106115557138605) (lf 106115557138605)) (node (lf 9445746397716005191888) (lf 135802974732358) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 110512261243017) (lf 3408183) (lf 936833394820726804) (lf 110512261243017)) (node (lf 102816082665643) (lf 1144024269602144328) (lf 102816082665643) (lf 102816082665643)) (node (lf 963880284776317062) (lf 7822176178857304195102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638012073) (lf 127557308932200) (lf 15638012073) (lf 15638012073))) (node (node (lf 10268893331) (lf 3309935) (lf 1044949473094860826) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 123155906297886) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 52232775721031) (lf 9298167911833444024360) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 6494019600652427411464) (lf 2056371) (lf 2056371))) (node (node (lf 12684861581) (lf 878307490654584856) (lf 972891880130543658) (lf 12684861581)) (node (lf 4362543129) (lf 126457259802696) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 8486529196882861523002) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 1153002877863591956) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3260687) (lf 6493947546356924235790) (lf 1597603)) (node (lf 1368103) (lf 1035935128356700206) (lf 1044953874765250648) (lf 1368103)) (node (lf 4362592287) (lf 8412490002516081475612) (lf 4362592287) (lf 4362592287)) (node (lf 16443580645) (lf 806237801317482510) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3522881) (lf 8560081965106489327636) (lf 774704907278172292)) (node (lf 95119232770189) (lf 1144031966183538774) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 9371720700947792756776) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876141) (lf 1153057310265835630) (lf 1876141) (lf 1876141))) (node (node (lf 10330573028832560971784) (lf 3391869) (lf 7305703376888051138596) (lf 10330573028832560971784)) (node (lf 1482931) (lf 138549740404776) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 7084360466799689891884) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980582645) (lf 8560136001704948105224) (lf 16980582645) (lf 16980582645))) (node (node (lf 14966579355) (lf 837755301926486044) (lf 7969840213335401267248) (lf 14966579355)) (node (lf 33539064422427) (lf 138553498501216) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520916) (lf 9150593976835685220424) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 999889286625738788) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1105927) (lf 3277083) (lf 8560054940210190172174) (lf 1105927)) (node (lf 57727649128485) (lf 954870335869190202) (lf 9445732883612413182040) (lf 57727649128485)) (node (lf 1581121) (lf 9297996768450533867548) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 999897534573559844) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161191059) (lf 3539285) (lf 999920073488187412) (lf 14161191059)) (node (lf 26941189349391) (lf 1135043454868357240) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925315) (lf 9297969753449839362088) (lf 1925315) (lf 1925315)) (node (lf 131407411994799) (lf 6051171642093026263048) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10404224882845128286226) (lf 11275427880) (lf 120960239042596) (lf 10404224882845128286226)) (node (lf 134702859460757) (lf 109962840309806) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526426767385) (lf 9150422825756193669166) (lf 66526426767385) (lf 66526426767385)) (node (lf 2089207) (lf 990910674404835336) (lf 2089207) (lf 2089207))) (node (node (lf 15101075615) (lf 1135014318951071772) (lf 990910677089189936) (lf 15101075615)) (node (lf 1548349) (lf 7895963151853741735960) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 9372062999808240975958) (lf 140202833862871) (lf 140202833862871)) (node (lf 9408965512754617893054) (lf 114361021595696) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 936857583674245134) (lf 7305658333200028598407)) (node (lf 128104984289417) (lf 1116998270033264704) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 8412724189696705167388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282128667113555558440) (lf 114361826246707) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283283) (lf 3514795) (lf 7305703371390492999706) (lf 117110136283283)) (node (lf 131403384971431) (lf 102265050841116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 8412616109902717845544) (lf 1744981) (lf 1744981)) (node (lf 15638077617) (lf 6493947543058389352456) (lf 15638077617) (lf 15638077617))) (node (node (lf 1286173) (lf 14362894422) (lf 7305703380186586021930) (lf 1286173)) (node (lf 1564851) (lf 123157785346106) (lf 1564851) (lf 1564851)) (node (lf 136903762026697) (lf 7896107282434980642868) (lf 136903762026697) (lf 136903762026697)) (node (lf 9187586568371679461560) (lf 846754804666957838) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 11476983971) (lf 864783496760524840) (lf 120960239239228) (lf 11476983971)) (node (lf 68723839311901) (lf 8265105198911463276568) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025212121) (lf 806234502379896840) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304359002305) (lf 972886380559138886) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 140752253452416) (lf 1204357)) (node (lf 125905692598437) (lf 1116987274916986924) (lf 1071971073811923014) (lf 125905692598437)) (node (lf 139101174472877) (lf 8264898035527627112476) (lf 139101174472877) (lf 139101174472877)) (node (lf 15504007331) (lf 16577593484) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379454317793297612932) (lf 3359035) (lf 990882087907393556) (lf 7379454317793297612932)) (node (lf 8633859947400709554314) (lf 1035944475614822484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 9371720695450234617886) (lf 1646665) (lf 1646665)) (node (lf 1925347) (lf 1112511168247480408) (lf 1925347) (lf 1925347))) (node (node (lf 10671546515) (lf 3539315) (lf 8560262112390119358490) (lf 10671546515)) (node (lf 1369129474381430824) (lf 94569274638376) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 119311441748167) (lf 9371972902526925963304) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 8560054936911655288840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572181645) (lf 1026927927625547800) (lf 1071971071932874794) (lf 121506572181645)) (node (lf 8120639513) (lf 117661971955796) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 7896161332227578953792) (lf 14698569883) (lf 14698569883)) (node (lf 1711436586065756220) (lf 972862191303327770) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 6493992582353198022670) (lf 2483101701)) (node (lf 11342766243) (lf 1144009972192886830) (lf 127558114476136) (lf 11342766243)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 135803645837326) (lf 1892455) (lf 1892455))) (node (node (lf 148437156880390) (lf 3227973) (lf 8191201126827155750932) (lf 148437156880390)) (node (lf 11611234445) (lf 1117015862219309152) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 7379481348182792060968) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 738667313829806088) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 3359103) (lf 8191147092427720228900) (lf 14563877015)) (node (lf 1482805) (lf 102266124582956) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 9297996777246626889772) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549861) (lf 7969885227341442498568) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966841503) (lf 900827138327379996) (lf 8781496952580097933360) (lf 14966841503)) (node (lf 94905178124558541550665754) (lf 138553766936676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232471708) (lf 9298276015816687157320) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70927023726687) (lf 792727002301202474) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 936845489046159374) (lf 4764803079)) (node (lf 89464347826474012186542088) (lf 1116994971498381370) (lf 1071978771869712478) (lf 89464347826474012186542088)) (node (lf 11806492703664705568816) (lf 8412616103305648078876) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870067985174806694) (lf 846775147645337642) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3227993) (lf 8781650059574266019860) (lf 1220629)) (node (lf 61027123601455) (lf 1144052853146370172) (lf 61027123601455) (lf 61027123601455)) (node (lf 128657491771530) (lf 7822257249148155150376) (lf 128657491771530) (lf 128657491771530)) (node (lf 2105583) (lf 8559928836122088685576) (lf 2105583) (lf 2105583))) (node (node (lf 1270046982769172498) (lf 11678081070) (lf 1153035864823037988) (lf 1270046982769172498)) (node (lf 9002857885867424759956) (lf 136351119769646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509781) (lf 9371846805035894243374) (lf 123709622509781) (lf 123709622509781)) (node (lf 70926621024345) (lf 1044956068956667912) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15101075609) (lf 837756401438113822) (lf 9445705840024416354352) (lf 15101075609)) (node (lf 68723839311931) (lf 9371702677753190219800) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 9150621013826612281444) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023841345) (lf 1044931879969292336) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740061028098481635332) (lf 3326251) (lf 999913476015767566) (lf 9740061028098481635332)) (node (lf 8560081976655523119240) (lf 1144019867797536832) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6778691657) (lf 9371954881531346681884) (lf 6778691657) (lf 6778691657)) (node (lf 128108608659657) (lf 1112507867833499708) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 117110136316053) (lf 3408231) (lf 8191147086930162090010) (lf 117110136316053)) (node (lf 131403384938639) (lf 123155772080156) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 9371846801737359360040) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395718072385586) (lf 8559982879317617229832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537361557) (lf 15302418532) (lf 8560081977201117233194) (lf 10537361557)) (node (lf 1564823) (lf 139650460008506) (lf 1564823) (lf 1564823)) (node (lf 123709622395033) (lf 9371972909123995729972) (lf 123709622395033) (lf 123709622395033)) (node (lf 8389615675) (lf 120955809660942) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528088969251) (lf 954870334661230632) (lf 1153035866433650748) (lf 55528088969251)) (node (lf 68723570745373) (lf 9371954879332323426328) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025179345) (lf 1044933528968298504) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358772929) (lf 1071965572361470022) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1071984264059142248) (lf 1204359)) (node (lf 125906229502117) (lf 864786795295408174) (lf 9445705852119044259910) (lf 125906229502117)) (node (lf 139100905971869) (lf 9297915703657241051164) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047258211) (lf 16577691788) (lf 7047258211) (lf 7047258211))) (node (node (lf 1171595) (lf 3522875) (lf 936842190913880084) (lf 1171595)) (node (lf 1417261) (lf 1144030866671910996) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 6420241649148895789096) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772442795) (lf 135804586000478) (lf 15772442795) (lf 15772442795))) (node (node (lf 14429642887) (lf 3424633) (lf 1071977667928899610) (lf 14429642887)) (node (lf 106114751783081) (lf 105564391079976) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061571270) (lf 9298275998224501112872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 936845488643506184) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 1144021517937393688) (lf 9445705836725881471018) (lf 1302559)) (node (lf 16711622837) (lf 139652204838996) (lf 16711622837) (lf 16711622837)) (node (lf 123709890977949) (lf 9372062987713613070400) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 1153006176398475290) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 303109) (lf 3375385) (lf 990882087504740366) (lf 303109)) (node (lf 11745419427) (lf 1008913530995081268) (lf 1153043564357222494) (lf 11745419427)) (node (lf 12953575583) (lf 9297969746852769595420) (lf 12953575583) (lf 12953575583)) (node (lf 108203214755541699262988326) (lf 114361223036954) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 86871016292486) (lf 3211591) (lf 972891878654148628) (lf 86871016292486)) (node (lf 12685025453) (lf 1144037459983581280) (lf 12685025453) (lf 12685025453)) (node (lf 128107668906121) (lf 8486285992607378423848) (lf 128107668906121) (lf 128107668906121)) (node (lf 201219084509230) (lf 891789701160681480) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 101715094446217) (lf 3539327) (lf 8191201135623248773156) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 123156845821996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 9150485875051465343020) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443547829) (lf 8781541966586139164680) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218043535) (lf 963877533110681628) (lf 8191246178216592326704) (lf 122606218043535)) (node (lf 138001394393259) (lf 138555109113976) (lf 138001394393259) (lf 138001394393259)) (node (lf 69825498701855) (lf 8486466160781729382484) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 972870987396349994) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 9445525677347623534606) (lf 10134560903)) (node (lf 128104447402149) (lf 1144021520219095098) (lf 1153052361255551086) (lf 128104447402149)) (node (lf 17248559295) (lf 8265096193911231774748) (lf 17248559295) (lf 17248559295)) (node (lf 57731273498665) (lf 1071955129014272042) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46732801155093) (lf 3244383) (lf 990882088310046746) (lf 46732801155093)) (node (lf 97318524510375) (lf 109961363914776) (lf 97318524510375) (lf 97318524510375)) (node (lf 1522263958689046546) (lf 9371783751342576058408) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 16040730801) (lf 7305577260705321746440) (lf 16040730801) (lf 16040730801))) (node (node (lf 120409073885339) (lf 12483387450) (lf 9445705833427346587684) (lf 120409073885339)) (node (lf 466967) (lf 109963242962996) (lf 466967) (lf 466967)) (node (lf 123709622509769) (lf 9150620984139798331438) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 9445732839631948070920) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123158188507292) (lf 1144001176099864606) (lf 1153042462698111024) (lf 123158188507292)) (node (lf 33539064438813) (lf 7822320290746845429784) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621479582) (lf 9372063007504822370404) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889590881) (lf 114361826902076) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740205152083657170950) (lf 3309873) (lf 990910674807488526) (lf 9740205152083657170950)) (node (lf 1400875) (lf 1008916277022687304) (lf 1400875) (lf 1400875)) (node (lf 1468229559387750471) (lf 9371972895929856196636) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136904835915977) (lf 135803646296134) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957885309074) (lf 3211625) (lf 936852086921330714) (lf 7822230220957885309074)) (node (lf 8781442908838841073806) (lf 138548935098396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206549) (lf 9150539916047970631720) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007251) (lf 6936714436824497684488) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 16912572540) (lf 990895283523518506) (lf 86322065875085)) (node (lf 2023575) (lf 126456722931776) (lf 2023575) (lf 2023575)) (node (lf 8265118743802991411352) (lf 8486403096093294919738) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 16980599003) (lf 1152999579328708622) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528894341157) (lf 1035935127954047016) (lf 999920076172542012) (lf 55528894341157)) (node (lf 106115557187757) (lf 8264852999531353325596) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821471) (lf 98415821291534) (lf 17248821471) (lf 17248821471)) (node (lf 17249050849) (lf 122059750473822) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 999917873928061016) (lf 286725)) (node (lf 88255274414894044227608580) (lf 810742500255236140) (lf 8781650081564498575420) (lf 88255274414894044227608580)) (node (lf 103916399599773) (lf 6346436651858344083484) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821469) (lf 98418102992944) (lf 17248821469) (lf 17248821469))) (node (node (lf 92919001325701) (lf 3506485) (lf 9445732842930482954254) (lf 92919001325701)) (node (lf 1342104577880981547) (lf 1117002671837872200) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127007083520135) (lf 9372080982320913285148) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899561) (lf 1153057307581481030) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2080579607) (lf 3244399) (lf 972891879056801818) (lf 2080579607)) (node (lf 35737416622125) (lf 109961766567966) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269854716052) (lf 8412724196293774934056) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2023603) (lf 8560027915313891016712) (lf 2023603) (lf 2023603))) (node (node (lf 10537312397) (lf 878296495538143256) (lf 936857585553293354) (lf 10537312397)) (node (lf 3825639449) (lf 117661166649416) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 9150539925943575281722) (lf 14967087323) (lf 14967087323)) (node (lf 16846250171) (lf 120956212314132) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3162383) (lf 990873291411587086) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1008913530592428078) (lf 8781695123058330501190) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7379472334386467536924) (lf 1564735) (lf 1564735)) (node (lf 15638241507) (lf 135805659086958) (lf 15638241507) (lf 15638241507))) (node (node (lf 85771370446980) (lf 3375425) (lf 936845489448812564) (lf 85771370446980)) (node (lf 97318390292621) (lf 1117010364661170262) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028745) (lf 8412490009113151242280) (lf 7047028745) (lf 7047028745)) (node (lf 16980467941) (lf 1153049059969204328) (lf 16980467941) (lf 16980467941))) (node (node (lf 10330573028832560988180) (lf 3187075) (lf 990885387516067876) (lf 10330573028832560988180)) (node (lf 864788446912544936) (lf 125355600674856) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1777753) (lf 8486285994806401679404) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 936852085713371144) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671579287) (lf 878296495806578716) (lf 9445777894319919530026) (lf 10671579287)) (node (lf 16711622825) (lf 125359358771296) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 8486466154184659615816) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 114360216289316) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074117765) (lf 3162395) (lf 7305676343195658960910) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 1144021519816441908) (lf 1071977672089649240) (lf 8486285992611741450374)) (node (lf 12819226783) (lf 8264979100320919928860) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 114361223118884) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3195219) (lf 1153035863749296148) (lf 1812111379)) (node (lf 12684992653) (lf 1144039662764933220) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443769480) (lf 7379508369780556333096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718439) (lf 1044912088491556872) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822186296669536392) (lf 13087506460) (lf 990900780679086116) (lf 7969822186296669536392)) (node (lf 134702591025317) (lf 139649520484396) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 9150611975841031946284) (lf 66526963769417) (lf 66526963769417)) (node (lf 974951) (lf 1044949471886901256) (lf 974951) (lf 974951))) (node (node (lf 15100797085) (lf 1116978478823964700) (lf 1044949474571255856) (lf 15100797085)) (node (lf 9224227824150620029082) (lf 6862945483724127797272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357932668993566) (lf 9371954913417183887446) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 9445881521099734106302) (lf 1153014972491497514) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 8560136005003482988558) (lf 13355835527)) (node (lf 101716168319113) (lf 1008913531800387648) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197695665) (lf 8265105201110486532124) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500738601) (lf 1044933531652653104) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 990885386844979226) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 92369446043676) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 9371810772940340330536) (lf 14430134419) (lf 14430134419)) (node (lf 2105521) (lf 8781316786604770230280) (lf 2105521) (lf 2105521))) (node (node (lf 8043618172539944263818) (lf 13423370312) (lf 8781650068370359042084) (lf 8043618172539944263818)) (node (lf 1515687) (lf 105565599039546) (lf 1515687) (lf 1515687)) (node (lf 136903762043033) (lf 9297996781644673400884) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302812360920) (lf 738668413609869326) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11208532131) (lf 878297596123529256) (lf 936857586761252924) (lf 11208532131)) (node (lf 68723839311925) (lf 8265096191712208519192) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922200) (lf 98415687041032) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 14167680482238152835136) (lf 1071960074803331132) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 1161947396767268868) (lf 3293443) (lf 122060555780190) (lf 1161947396767268868)) (node (lf 125906229436579) (lf 954870334929666092) (lf 120960239321158) (lf 125906229436579)) (node (lf 106115557138589) (lf 7084306414808068325404) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 13959790643) (lf 6913040483) (lf 6913040483))) (node (node (lf 756688309476966532) (lf 3424567) (lf 990876590349172756) (lf 756688309476966532)) (node (lf 129204361732267) (lf 963886881576763476) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035937878814244998) (lf 8264898036627138740254) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835670185) (lf 130855843815534) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671562903) (lf 3342703) (lf 1071971070859132954) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 136350046027806) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038939215151126) (lf 9371954888128416448552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 7305676339897124077576) (lf 1859795) (lf 1859795))) (node (node (lf 14832345229) (lf 900827138058944536) (lf 120960239091754) (lf 14832345229)) (node (lf 8120705081) (lf 136352864600136) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 9298185936127558189114) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607229) (lf 792718206208180250) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 936833394418073614) (lf 7158066364012550996100)) (node (lf 3154452519) (lf 1116988374428614702) (lf 1071975472529522776) (lf 3154452519)) (node (lf 8523358271) (lf 9150359765465805717532) (lf 8523358271) (lf 8523358271)) (node (lf 15638241445) (lf 806241099852414990) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3547567) (lf 8781442893991406600212) (lf 1171471)) (node (lf 11611234469) (lf 1026943873429831776) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 6641611585233067819048) (lf 114912455614601) (lf 114912455614601)) (node (lf 2072749) (lf 639588122027474952) (lf 2072749) (lf 2072749))) (node (node (lf 10268893333) (lf 3416479) (lf 936845490522554404) (lf 10268893333)) (node (lf 1532083) (lf 139649252048936) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 9297969755648862617644) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712114405) (lf 8781496930589865377800) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546511) (lf 878304192388087836) (lf 990895283926171696) (lf 10671546511)) (node (lf 34638576050203) (lf 139653010145376) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927827197329564) (lf 8486529204579442917448) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980353213) (lf 1044925282899525668) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1006706695) (lf 3293467) (lf 8781415869095107444750) (lf 1006706695)) (node (lf 57727112224777) (lf 963877535123947578) (lf 9445777919608686968920) (lf 57727112224777)) (node (lf 70922862567473) (lf 9371783744745506291740) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266394278) (lf 1071955128611618852) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403111059) (lf 3359063) (lf 1044956069761974292) (lf 10403111059)) (node (lf 61026184060971) (lf 1135043458626453624) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925339) (lf 9371756729744811786280) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 6272532570977943535624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1270031589472165906) (lf 13087604776) (lf 999913477492162596) (lf 1270031589472165906)) (node (lf 134702322458773) (lf 116559910174766) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584173128) (lf 8412616113201252728878) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2023655) (lf 8560262102494514708488) (lf 2023655) (lf 2023655))) (node (node (lf 12953297049) (lf 1144000076588236828) (lf 8191327243009885143088) (lf 12953297049)) (node (lf 35738222026805) (lf 8264898033328603856920) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 9150612004428334268512) (lf 123710025162911) (lf 123710025162911)) (node (lf 2105473) (lf 972874285931233328) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3195179) (lf 990900779202691086) (lf 1122313)) (node (lf 128105521160329) (lf 1116999922857476160) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630403) (lf 8486511165991677591580) (lf 1630403) (lf 1630403)) (node (lf 13282196222757367775272) (lf 114361827221564) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 99516339658901) (lf 3391845) (lf 936845489851465754) (lf 99516339658901)) (node (lf 105015105904783) (lf 109961632350236) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973385237) (lf 8486403086197690269736) (lf 5973385237) (lf 5973385237)) (node (lf 17248690353) (lf 7305604282303086018568) (lf 17248690353) (lf 17248690353))) (node (node (lf 33537051025429) (lf 15033524320) (lf 936845490925207594) (lf 33537051025429)) (node (lf 1466535) (lf 125356808634426) (lf 1466535) (lf 1466535)) (node (lf 119311307448473) (lf 9298059832039456702516) (lf 119311307448473) (lf 119311307448473)) (node (lf 9445854497302006923448) (lf 891790800940744718) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15235113123) (lf 878307491728326696) (lf 999913479102775356) (lf 15235113123)) (node (lf 33538661785629) (lf 9150548914451132366872) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212113) (lf 806241099449761800) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249067257) (lf 120959567757382) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1044957168736731230) (lf 1335429)) (node (lf 99517145063557) (lf 1135001673426501676) (lf 1153035867104739398) (lf 99517145063557)) (node (lf 139101174472861) (lf 8412471988117571960860) (lf 139101174472861) (lf 139101174472861)) (node (lf 15772442787) (lf 118759269433432) (lf 15772442787) (lf 15772442787))) (node (node (lf 900812294652502150) (lf 3391803) (lf 8191093040436098662420) (lf 900812294652502150)) (node (lf 8633913991695816810634) (lf 1117009265149542484) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5973286983) (lf 9371756724247253647390) (lf 5973286983) (lf 5973286983)) (node (lf 2056427) (lf 1071975465952673843) (lf 2056427) (lf 2056427))) (node (node (lf 14429642899) (lf 3252619) (lf 8781623041275036631066) (lf 14429642899)) (node (lf 1369129474381414440) (lf 95668786282536) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 122610110881991) (lf 9150620980841263448104) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 8781415865796572561416) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730837) (lf 1035935126880305176) (lf 1153035865225691178) (lf 121508719730837)) (node (lf 12953526453) (lf 123159530176596) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 9298167925027583557696) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768189) (lf 120956614967322) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 73733) (lf 3227925) (lf 6936714440123032567822) (lf 73733)) (node (lf 11745435815) (lf 900827139937992756) (lf 130856649359470) (lf 11745435815)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 1044933529370951694) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 148437157003279) (lf 3260741) (lf 9445579723841686962196) (lf 148437157003279)) (node (lf 97318390243469) (lf 1117015865977405536) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 7822203205952626606120) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438291503) (lf 765688911594078216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268876937) (lf 3383707) (lf 9445525689442251440164) (lf 10268876937)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 9298023798844391161900) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549845) (lf 990900778800037896) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421577519247) (lf 954848892238331932) (lf 9445579739234849751088) (lf 87421577519247)) (node (lf 105016045559979) (lf 139653278580836) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 9372062992111659581512) (lf 1826911) (lf 1826911)) (node (lf 70927023595583) (lf 846770197829746730) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 990888684574605326) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 1116999922454822970) (lf 1153043565162528862) (lf 89464347826477860678582280)) (node (lf 12953575613) (lf 8486403079600620503068) (lf 12953575613) (lf 12953575613)) (node (lf 1908841) (lf 891811143919124522) (lf 1908841) (lf 1908841))) (node (node (lf 29138736029715) (lf 3277145) (lf 9445732846229017837588) (lf 29138736029715)) (node (lf 61026184060943) (lf 1144052856904466556) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206729) (lf 8412553059507934543912) (lf 15101206729) (lf 15101206729)) (node (lf 1958097) (lf 8781289765007005958152) (lf 1958097) (lf 1958097))) (node (node (lf 87421711769747) (lf 13087653934) (lf 990910676283883556) (lf 87421711769747)) (node (lf 9002839869819446395028) (lf 139649654702126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764553) (lf 8265105211006091182126) (lf 119311441764553) (lf 119311441764553)) (node (lf 113643749955258445950943320) (lf 1071977666720940040) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 105563720745112) (lf 900827138461597726) (lf 999920075367235632) (lf 105563720745112)) (node (lf 33539064504365) (lf 8265006119719660945432) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 9298194966416557129828) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 1071953477733564464) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205143286557491204) (lf 3178801) (lf 1044949472289554446) (lf 9740205143286557491204)) (node (lf 8560118005452542083208) (lf 1144021520621748288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1459221260487163908) (lf 8486529180390187106332) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16712016103) (lf 1071960077420576828) (lf 16712016103) (lf 16712016103))) (node (node (lf 117110136348821) (lf 3457383) (lf 8560081968405024210970) (lf 117110136348821)) (node (lf 131404458745999) (lf 125354795368476) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007239381) (lf 7896161319033439420456) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023669) (lf 8781343808202534502408) (lf 2023669) (lf 2023669))) (node (node (lf 10537361549) (lf 15436636262) (lf 9445525692740786323498) (lf 10537361549)) (node (lf 2023615) (lf 109964048269376) (lf 2023615) (lf 2023615)) (node (lf 136904298930329) (lf 9150620987438333214772) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523833403) (lf 999877191997833230) (lf 8523833403) (lf 8523833403))) (node (node (lf 29140078370853) (lf 1008898684836642856) (lf 990910677894496316) (lf 29140078370853)) (node (lf 95507501207548606221221916) (lf 9372062965723380514840) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490649) (lf 1112516660436992008) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249050873) (lf 1153030365654286406) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1153049057351958632) (lf 1335431)) (node (lf 125906229436549) (lf 878307492130979886) (lf 999920076843630662) (lf 125906229436549)) (node (lf 7084401006900703232156) (lf 9371702679952213475356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6778806309) (lf 135804585345118) (lf 6778806309) (lf 6778806309))) (node (node (lf 1269899) (lf 3178813) (lf 990885386442326036) (lf 1269899)) (node (lf 26941055131685) (lf 1008923973604081750) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 6641602578033813061672) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250155) (lf 140754066047104) (lf 16846250155) (lf 16846250155))) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 1153042461221715994) (lf 7895918115861830975622)) (node (lf 11879702697) (lf 109962437656616) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571222) (lf 9372062974519473537064) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 990888684171952136) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 878288799225069596) (lf 1044956071238369322) (lf 52228882915343)) (node (lf 12953526441) (lf 123159664394326) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 9372081002112122585152) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 765702106002047012) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3408153) (lf 8560027918612425900046) (lf 9463472261)) (node (lf 15503515811) (lf 1026927929504596020) (lf 1071984268622545000) (lf 15503515811)) (node (lf 17114341567) (lf 9371756723147742019612) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 1112511164086730778) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95667109314694) (lf 3227975) (lf 120960238911508) (lf 95667109314694)) (node (lf 11879686285) (lf 1144037463741677664) (lf 11879686285) (lf 11879686285)) (node (lf 1044953874766045382) (lf 9150368779262130241576) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1648386740300070958) (lf 114358605643784) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 119307280490633) (lf 3309953) (lf 8560136017098110894116) (lf 119307280490633)) (node (lf 93091568007182266614972436) (lf 125355869110316) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287332377) (lf 8265105209906579554348) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443416757) (lf 9445624753240890982408) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592719) (lf 1008892087766876188) (lf 8560181059691454447664) (lf 122608365592719)) (node (lf 105015911211163) (lf 139654620758136) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418591) (lf 9150548947436481200212) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358756543) (lf 120957688709162) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 7305757407988951777294) (lf 11208302727)) (node (lf 97318121824393) (lf 900827140743299136) (lf 9445777922907221852254) (lf 97318121824393)) (node (lf 12953559225) (lf 8412670146501176623132) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755017) (lf 1153019922307088426) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801187861) (lf 3277151) (lf 8560027925209495666714) (lf 46732801187861)) (node (lf 105015240155307) (lf 116558433779736) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430150867) (lf 7379562412976084877352) (lf 14430150867) (lf 14430150867)) (node (lf 2105577) (lf 936830095480487944) (lf 2105577) (lf 2105577))) (node (node (lf 120407194820755) (lf 13087752250) (lf 999920074561929252) (lf 120407194820755)) (node (lf 516119) (lf 123157382692916) (lf 516119) (lf 516119)) (node (lf 136904298930391) (lf 9372062977818008420398) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643749955258445145505848) (lf 9445777875628221857800) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 123158188507288) (lf 1144021518340046878) (lf 8560289146082511536176) (lf 123158188507288)) (node (lf 68723570860077) (lf 7896107267041817853976) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446814) (lf 9372081021903331885156) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590849) (lf 972880883000999996) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9740205152083657170948) (lf 3375413) (lf 8781623034677966864398) (lf 9740205152083657170948)) (node (lf 32438747504683) (lf 1008916280780783688) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468220762355195910) (lf 9150620974244193681436) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16712016101) (lf 1044943977214443590) (lf 16712016101) (lf 16712016101))) (node (node (lf 7822230218758660702340) (lf 3309929) (lf 7969840201240773361690) (lf 7822230218758660702340)) (node (lf 8781505959783715651726) (lf 139648446742556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269854716114) (lf 8265105207707556298792) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2007219) (lf 7305649318299359805448) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 16913031292) (lf 8191201138921783656490) (lf 121506572230805)) (node (lf 9076653869361316282518) (lf 136352327729216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9150593986187843240088) (lf 9150485882748046737466) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16980598971) (lf 792714907673296916) (lf 16980598971) (lf 16980598971))) (node (node (lf 88253503491431971867082756) (lf 1116985075893731368) (lf 1044956072446328892) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 8412426952121298173980) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890961617) (lf 135799216635918) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249050817) (lf 127557308612712) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 1044953870201847896) (lf 155655)) (node (lf 95119098552483) (lf 878300894926897196) (lf 8781695117560772362300) (lf 95119098552483)) (node (lf 139100906021037) (lf 6420223628153316507676) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272273) (lf 135801498337328) (lf 15101272273) (lf 15101272273))) (node (node (lf 110511187370117) (lf 3522869) (lf 8781695092272004923406) (lf 110511187370117)) (node (lf 1342104577746755618) (lf 1135017066589290568) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 127008023044231) (lf 6862945487022662680606) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712016073) (lf 118761215909976) (lf 16712016073) (lf 16712016073))) (node (node (lf 5838675991) (lf 3260783) (lf 120960238960666) (lf 5838675991)) (node (lf 35737416622121) (lf 116558836432926) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 8486511172588747358248) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 8781388844198808289288) (lf 2056419) (lf 2056419))) (node (node (lf 12684861589) (lf 878300893584719896) (lf 990900781081739306) (lf 12684861589)) (node (lf 8120639541) (lf 123158724870216) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 8265105217603160948794) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 1044916486806503444) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 3211535) (lf 8559955861018387841038) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1026927929101942830) (lf 120960776274008) (lf 8412526040113556504708)) (node (lf 4362592315) (lf 7822194192156302082076) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425509) (lf 140749501988992) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 94567463469188) (lf 3408193) (lf 7969786154746709934100) (lf 94567463469188)) (node (lf 11879686315) (lf 1117010368419266646) (lf 11879686315) (lf 11879686315)) (node (lf 57730333745161) (lf 8486276985408123666472) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980467885) (lf 1153057309863182440) (lf 16980467885) (lf 16980467885))) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 8560054952304818077732) (lf 84628054252196339615170568)) (node (lf 434227) (lf 126455112319016) (lf 434227) (lf 434227)) (node (lf 53332287348821) (lf 9150368781461153497132) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564533) (lf 990895281241817096) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579279) (lf 878297595318222876) (lf 7305757426680649449520) (lf 10671579279)) (node (lf 16711622809) (lf 126458870415456) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 9150548940839411433544) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549853) (lf 972867688861466660) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074183301) (lf 3195163) (lf 936842190511226894) (lf 11074183301)) (node (lf 1384489) (lf 900827140340645946) (lf 1153042465382465624) (lf 1384489)) (node (lf 17114325167) (lf 8412553052910864777244) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 135803646017572) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 3293523) (lf 990910675210141716) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 1117019164512288870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766045320) (lf 8412526037910170271784) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911023) (lf 1071933686255829000) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 10604339230) (lf 8560181053094384680996) (lf 1269787)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 9371981911925203976236) (lf 53332287234073) (lf 53332287234073)) (node (lf 974935) (lf 1071971069651173384) (lf 974935) (lf 974935))) (node (node (lf 12953313433) (lf 1116999920441557020) (lf 1071971072335527984) (lf 12953313433)) (node (lf 9224218816401005428890) (lf 7379454317788934766616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1576329145188270110) (lf 9150621006130030886998) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 9445881521099733975230) (lf 846773496364630064) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 8781496933888400261134) (lf 13355901063)) (node (lf 128104447385737) (lf 1026927930309902400) (lf 128104447385737) (lf 128104447385737)) (node (lf 17248559289) (lf 9150548916650155622428) (lf 17248559289) (lf 17248559289)) (node (lf 57731139051561) (lf 1071955129416925232) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516071190675) (lf 3440993) (lf 8781415875692177211418) (lf 99516071190675)) (node (lf 131403519221903) (lf 94568469331996) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 7822320299542938452008) (lf 14698569875) (lf 14698569875)) (node (lf 1712305) (lf 9445399573259522048008) (lf 1712305) (lf 1712305))) (node (node (lf 8043618171440365453450) (lf 14228217940) (lf 9445732855025110859812) (lf 8043618171440365453450)) (node (lf 1515671) (lf 109963645616186) (lf 1515671) (lf 1515671)) (node (lf 136904298930389) (lf 8265006135112823734324) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445854497302812360888) (lf 765690011374141454) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11476967587) (lf 878300894658461736) (lf 8560181066288524214332) (lf 11476967587)) (node (lf 35738221912093) (lf 8412670144302153367576) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337444088922200) (lf 135799082385416) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 17249067261) (lf 1153024868096147516) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 127558113919080) (lf 1106053)) (node (lf 99517413531813) (lf 963877534184423468) (lf 999913479773864006) (lf 99517413531813)) (node (lf 139101174472885) (lf 7379454319987958022172) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504023779) (lf 13960110220) (lf 15504023779) (lf 15504023779))) (node (node (lf 900803497552822404) (lf 3506487) (lf 6493992585651732906004) (lf 900803497552822404)) (node (lf 129205167038635) (lf 1008922877850550356) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486466154191170060422) (lf 7895981169550786134046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 140751448465536) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10268893319) (lf 3482023) (lf 1153035864151949338) (lf 10268893319)) (node (lf 1369121227842879528) (lf 138549069316126) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 103367511405016791359471638) (lf 8486529186987256873000) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859763) (lf 936842190108573704) (lf 1859763) (lf 1859763))) (node (node (lf 14832607389) (lf 954870333587488792) (lf 999913477894815786) (lf 14832607389)) (node (lf 3825541145) (lf 138551887888456) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 9150620990736868098106) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025499227619388) (lf 891797398010511386) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1089541) (lf 3326223) (lf 8781343811501069385742) (lf 1089541)) (node (lf 6912548903) (lf 1116999921649516590) (lf 1153040265822339160) (lf 6912548903)) (node (lf 4228341791) (lf 6641611578635998052380) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 891811142040076302) (lf 16443547813) (lf 16443547813))) (node (node (lf 1215997190170861574) (lf 3178821) (lf 9445525680646158417940) (lf 1215997190170861574)) (node (lf 103915460059277) (lf 1035951068926492768) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107668906183) (lf 6862972514117985091624) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980418733) (lf 666609719791747080) (lf 16980418733) (lf 16980418733))) (node (node (lf 84122774184073) (lf 3441021) (lf 7969786163542802956324) (lf 84122774184073)) (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 7084387488397454164012) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114389) (lf 9445579717244617195528) (lf 16712114389) (lf 16712114389))) (node (node (lf 12819095695) (lf 878307490923020316) (lf 8191201142220318539824) (lf 12819095695)) (node (lf 67623924883483) (lf 126459138850916) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135030266232520860) (lf 9150611991234194735176) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345000124) (lf 1071946880663797796) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 6936768483318561112078) (lf 1543577607)) (node (lf 57727649128457) (lf 1008913531397734458) (lf 9445804941206451241048) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 9298023790048298139676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076843046387410583718) (lf 1153019921904435236) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14161240211) (lf 3424599) (lf 1071977667526246420) (lf 14161240211)) (node (lf 26941189316623) (lf 1144050654123114616) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794187) (lf 7084387486198430908456) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 6493893499862860808200) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1270046982769180699) (lf 11543863340) (lf 1044949473765949476) (lf 1270046982769180699)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 8486403089496225153070) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023639) (lf 9445705818034183798792) (lf 2023639) (lf 2023639))) (node (node (lf 15100780697) (lf 774706006654812190) (lf 8560262124484747264048) (lf 15100780697)) (node (lf 35738222026797) (lf 8412471985918548705304) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841401) (lf 120958091362352) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 22541666164743) (lf 3244331) (lf 972891878251495438) (lf 22541666164743)) (node (lf 6789194545579406164104) (lf 1135012668542779456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 13282196222757233557544) (lf 114361826730044) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 117108525703317) (lf 3457381) (lf 7969786158045244817434) (lf 117108525703317)) (node (lf 131404458746027) (lf 116558702215196) (lf 131404458746027) (lf 131404458746027)) (node (lf 12544308436063486623764) (lf 9150485872852442087464) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153052362061512880) (lf 936833394015420424) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1279055281468424212) (lf 15033983072) (lf 7969786166841337839658) (lf 1279055281468424212)) (node (lf 1466519) (lf 136351925076026) (lf 1466519) (lf 1466519)) (node (lf 136903762026649) (lf 8265105214304626065460) (lf 136903762026649) (lf 136903762026649)) (node (lf 2056315) (lf 114358739894286) (lf 2056315) (lf 2056315))) (node (node (lf 8338730055520019054755) (lf 900827139132686376) (lf 1044949475376562236) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 9150593950447406153752) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490653) (lf 891787497708085256) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249067233) (lf 999907978323411014) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1071978766501003358) (lf 1597573)) (node (lf 125906229469349) (lf 1144008872681259052) (lf 990910678565584966) (lf 125906229469349)) (node (lf 103915996946589) (lf 8486258964412544385052) (lf 103915996946589) (lf 103915996946589)) (node (lf 8634112179769926238370) (lf 135804182691928) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 900812294652502148) (lf 3440955) (lf 8560027921910960783380) (lf 900812294652502148)) (node (lf 8633913990596238000266) (lf 1117009268907638868) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7047028807) (lf 9150539910550412492830) (lf 7047028807) (lf 7047028807)) (node (lf 1925291) (lf 1071975470583365720) (lf 1925291) (lf 1925291))) (node (node (lf 10671546503) (lf 3375481) (lf 999920073890840602) (lf 10671546503)) (node (lf 106114751783085) (lf 98967321215016) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441649815) (lf 9298194933431208296488) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 9445498652451324379144) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 1116999920173121560) (lf 990910676686536746) (lf 121508719730829)) (node (lf 12416622761) (lf 136353669906516) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 9371981922920320254016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 1044919785341386778) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 7305649321597894688782) (lf 2483200005)) (node (lf 11342766215) (lf 954870335466537012) (lf 140752254009472) (lf 11342766215)) (node (lf 12953575611) (lf 7379508363183486566428) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 1071955127135223822) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1215997190170861574) (lf 3293509) (lf 990900779605344276) (lf 1215997190170861574)) (node (lf 11879686309) (lf 1135030260728823904) (lf 11879686309) (lf 11879686309)) (node (lf 119311039013001) (lf 8264925063722461151272) (lf 119311039013001) (lf 119311039013001)) (node (lf 201219084509286) (lf 792710509358350344) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 12416393365) (lf 3408255) (lf 936852087592419364) (lf 12416393365)) (node (lf 33538661720085) (lf 109962706092076) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 8412616112101741101100) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549813) (lf 8191246156226359771144) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014032031887) (lf 954870333855924252) (lf 936857585955946544) (lf 105014032031887)) (node (lf 138001528627387) (lf 136354877866086) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825498701911) (lf 8265105231896812109908) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 891806194103533610) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 8560081961807954444302) (lf 4764917767)) (node (lf 97318121824421) (lf 1135009370007896122) (lf 1071984269427851368) (lf 97318121824421)) (node (lf 12953575601) (lf 9150485866255372320796) (lf 12953575601) (lf 12953575601)) (node (lf 66527500755045) (lf 114361223168042) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004497941) (lf 3162463) (lf 6493992588950267789338) (lf 29139004497941)) (node (lf 25841409253391) (lf 92369177608216) (lf 25841409253391) (lf 25841409253391)) (node (lf 15034097864) (lf 9150422822457658785832) (lf 15034097864) (lf 15034097864)) (node (lf 1958065) (lf 6272559592575707807752) (lf 1958065) (lf 1958065))) (node (node (lf 102815008792731) (lf 12080734260) (lf 8560262117887677497380) (lf 102815008792731)) (node (lf 9002857884217955877012) (lf 102266661453876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043093) (lf 8486529190285791756334) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643749955258445950943288) (lf 1153042460013756424) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123155906789528) (lf 1008913529518686238) (lf 1044956071641022512) (lf 123155906789528)) (node (lf 33539064504349) (lf 9298023787849274884120) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621479638) (lf 9371981942711529554020) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023808577) (lf 1153018271026380848) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152082650513412) (lf 3211569) (lf 1071971070053826574) (lf 9740205152082650513412)) (node (lf 8560118009301034123400) (lf 954873085252239432) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630279) (lf 9150611967044938924060) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1112519962461585468) (lf 15638257865) (lf 15638257865))) (node (node (lf 6641530511650192507012) (lf 3539303) (lf 8781442897289941483546) (lf 6641530511650192507012)) (node (lf 7010555477762724118670) (lf 126454307012636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510599237781) (lf 8265096200508301541416) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056437) (lf 6272631650169745866760) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 16644137080) (lf 936852087995072554) (lf 12684861595)) (node (lf 1368215) (lf 123158187999296) (lf 1368215) (lf 1368215)) (node (lf 136903761928345) (lf 8265006138411358617658) (lf 136903761928345) (lf 136903761928345)) (node (lf 17114833147) (lf 1044913188271620110) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528357437477) (lf 1008913530189774888) (lf 8560262131081817030716) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 9372080980121890029592) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321433) (lf 1071955126732570632) (lf 15101321433) (lf 15101321433)) (node (lf 141304224751841) (lf 118761215590488) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597575) (lf 3260681) (lf 1153052355886841966) (lf 1597575)) (node (lf 6641602578041397330052) (lf 900815592314437678) (lf 1044956073117417542) (lf 6641602578041397330052)) (node (lf 9298023808194401632412) (lf 6641602571436743295004) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047258149) (lf 127555362455656) (lf 7047258149) (lf 7047258149))) (node (node (lf 1400971) (lf 3277117) (lf 8781415872393642328084) (lf 1400971)) (node (lf 33538393350187) (lf 1008923977362178134) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259986953) (lf 6862963506918730334248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 1112516666208354398) (lf 1925349) (lf 1925349))) (node (node (lf 1253401) (lf 3473785) (lf 9445732849527552720922) (lf 1253401)) (node (lf 12953460911) (lf 116559507521576) (lf 12953460911) (lf 12953460911)) (node (lf 9076770979996205891734) (lf 9372080988917983051816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 8781442887394336833544) (lf 8389566565) (lf 8389566565))) (node (node (lf 52228882882575) (lf 756690508633669660) (lf 1071977669002641450) (lf 52228882882575)) (node (lf 12953526425) (lf 136353804124246) (lf 12953526425) (lf 12953526425)) (node (lf 121510733455517) (lf 7896161336625625464904) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 792723703766319140) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10000343173) (lf 3424537) (lf 8781388847497343172622) (lf 10000343173)) (node (lf 11745419399) (lf 1035935128759353396) (lf 1153049061915361384) (lf 11745419399)) (node (lf 12819325103) (lf 7084387479601361141788) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643239) (lf 806237802793877540) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 95668115988618) (lf 3260743) (lf 999913476418420756) (lf 95668115988618)) (node (lf 103915460010125) (lf 1035953271707844708) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819656) (lf 9297942731852075089960) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943847) (lf 972854494453497864) (lf 16040943847) (lf 16040943847))) (node (node (lf 12416393353) (lf 10201686040) (lf 8781496945983028166692) (lf 12416393353)) (node (lf 103916265447589) (lf 126455380754476) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865737) (lf 9371909854331165917228) (lf 66526426865737) (lf 66526426865737)) (node (lf 9298276040562678857908) (lf 972891877848842248) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 1008913529384468508) (lf 972891880533196848) (lf 8191210140077751713934)) (node (lf 138001260044443) (lf 139654889193596) (lf 138001260044443) (lf 138001260044443)) (node (lf 1576329145255452758) (lf 9150593983432754987092) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 140204578824415) (lf 999892585160622122) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 936852086116024334) (lf 13355786375)) (node (lf 128104447402121) (lf 954870336271843392) (lf 9445804944504986124382) (lf 128104447402121)) (node (lf 12953559217) (lf 8486457122796149047324) (lf 12953559217) (lf 12953559217)) (node (lf 66527500754985) (lf 846775148047990832) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83417800140907063963435012) (lf 3293535) (lf 8781388854094412939290) (lf 83417800140907063963435012)) (node (lf 97318524510351) (lf 138548666662936) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698586323) (lf 8265006128515753967656) (lf 14698586323) (lf 14698586323)) (node (lf 1908945) (lf 7969660047360073564168) (lf 1908945) (lf 1908945))) (node (node (lf 120409073901723) (lf 12886040640) (lf 1044956070835716132) (lf 120409073901723)) (node (lf 93696104730989123072213014) (lf 125356405981236) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709622509721) (lf 7084387492795500675124) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 9445804897225986129928) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 123158188490904) (lf 774711504212951080) (lf 8781650074967428808752) (lf 123158188490904)) (node (lf 68723570860061) (lf 8265042148516679974936) (lf 68723570860061) (lf 68723570860061)) (node (lf 1144036915530088606) (lf 9298276032309361573990) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889394241) (lf 120958896668732) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92919001325703) (lf 3391797) (lf 999920073085534222) (lf 92919001325703)) (node (lf 32438613270563) (lf 1026930679290298440) (lf 32438613270563) (lf 32438613270563)) (node (lf 1468229558448218118) (lf 9298194926834138529820) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638241481) (lf 1112516664597741638) (lf 15638241481) (lf 15638241481))) (node (node (lf 7822230220957683957892) (lf 3342697) (lf 990895282449776666) (lf 7822230220957683957892)) (node (lf 8781505959783715618958) (lf 92369580261406) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990910679573217428) (lf 8412679160297501147176) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056439) (lf 936838891573641224) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 17046790270) (lf 8560136020396645777450) (lf 103914386186381)) (node (lf 1515577) (lf 138551351017536) (lf 1515577) (lf 1515577)) (node (lf 9150562459341049888920) (lf 9298059835337991585850) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 17114816747) (lf 891794099475628052) (lf 17114816747) (lf 17114816747))) (node (node (lf 88255274414894044227608610) (lf 1116999921246863400) (lf 1071977670210601020) (lf 88255274414894044227608610)) (node (lf 139101174472891) (lf 9150296715071022415900) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345474265) (lf 98417297686564) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018049) (lf 130855843496046) (lf 17249018049) (lf 17249018049)))))) (node (node (node (node (node (lf 286727) (lf 3195139) (lf 1071975467966120024) (lf 286727)) (node (lf 99517145063587) (lf 837764098019508268) (lf 9445777904215524180028) (lf 99517145063587)) (node (lf 139100906021021) (lf 6641584557038233780252) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821465) (lf 108863664783430) (lf 17248821465) (lf 17248821465))) (node (node (lf 110512261111941) (lf 3359031) (lf 9445804900524521013262) (lf 110512261111941)) (node (lf 96218878664867) (lf 1135017070347386952) (lf 96218878664867) (lf 96218878664867)) (node (lf 1035945575462789314) (lf 7379454321087469649950) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16712016041) (lf 14765654195) (lf 16712016041) (lf 16712016041))) (node (node (lf 5838725143) (lf 3285391) (lf 999913476821073946) (lf 5838725143)) (node (lf 35737416605737) (lf 117658348077086) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721043) (lf 9150593959243499175976) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056403) (lf 9445471630853560107016) (lf 2056403) (lf 2056403))) (node (node (lf 14832345237) (lf 878304192119652376) (lf 8560181056392919564330) (lf 14832345237)) (node (lf 4362543145) (lf 125357748158536) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 9298167921729048674362) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 1071938084570775572) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597587) (lf 3244303) (lf 8781316789903305113614) (lf 1597587)) (node (lf 8412526040113757855876) (lf 1035923581135798318) (lf 999917878491463768) (lf 8412526040113757855876)) (node (lf 4362592303) (lf 8264916049926136627228) (lf 4362592303) (lf 4362592303)) (node (lf 15369789605) (lf 140754065391744) (lf 15369789605) (lf 15369789605))) (node (node (lf 94568470126730) (lf 3440961) (lf 990888684977258516) (lf 94568470126730)) (node (lf 103915460059301) (lf 1135024766928781398) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311039013063) (lf 9297933724652820332584) (lf 119311039013063) (lf 119311039013063)) (node (lf 2072805) (lf 1153052358504087662) (lf 2072805) (lf 2072805))) (node (node (lf 10330573028832560988168) (lf 3375485) (lf 6936768495413189017636) (lf 10330573028832560988168)) (node (lf 483379) (lf 136350717116456) (lf 483379) (lf 483379)) (node (lf 66526426882133) (lf 6862999537914772619308) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852433461) (lf 8191201120230085984264) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819095707) (lf 878300893853155356) (lf 936852088397725744) (lf 12819095707)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 8412724213885960978504) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549821) (lf 120957286055972) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 738671712145571973) (lf 3244315) (lf 990885386039672846) (lf 738671712145571973)) (node (lf 26940786647049) (lf 954865384912748602) (lf 8781650096957661364312) (lf 26940786647049)) (node (lf 17114325151) (lf 9150422815860589019164) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 972875936809287716) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403094675) (lf 3391829) (lf 8560262109091584475156) (lf 10403094675)) (node (lf 1433647) (lf 1135033563021803622) (lf 1433647) (lf 1433647)) (node (lf 1794243) (lf 9150395800859894513704) (lf 1794243) (lf 1794243)) (node (lf 17114718383) (lf 1152998479548645384) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437673631771) (lf 13087522846) (lf 972891879727890468) (lf 32437673631771)) (node (lf 134702859460773) (lf 102266258800686) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526963769369) (lf 9298276000423524368428) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 1153035862943989768) (lf 2040055) (lf 2040055))) (node (node (lf 15100797081) (lf 1134992877333479452) (lf 1153035865628344368) (lf 15100797081)) (node (lf 9224227823600260169882) (lf 7822176175558769311768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195679) (lf 9371981935014948159574) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881518900173848766) (lf 891809492638416944) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13356032135) (lf 3522857) (lf 9445579720543152078862) (lf 13356032135)) (node (lf 101716705222793) (lf 1035935129564659776) (lf 101716705222793) (lf 101716705222793)) (node (lf 17248559281) (lf 9371909845535072895004) (lf 17248559281) (lf 17248559281)) (node (lf 66527500509225) (lf 1112497972228702268) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525670547) (lf 3490145) (lf 6936768489915630878746) (lf 117108525670547)) (node (lf 96218744414351) (lf 95667980976156) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 8265042157312772997160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248886993) (lf 6272586614173472079880) (lf 17248886993) (lf 17248886993))) (node (node (lf 8043618172539877081226) (lf 14228676692) (lf 6936768498711723900970) (lf 8043618172539877081226)) (node (lf 2023609) (lf 116560715481146) (lf 2023609) (lf 2023609)) (node (lf 123709622493337) (lf 9298023803242437673012) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445854497302812229816) (lf 792711609138413582) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15235063971) (lf 878304193193394216) (lf 972891881338503228) (lf 15235063971)) (node (lf 68723839311917) (lf 9150539907251877609496) (lf 68723839311917) (lf 68723839311917)) (node (lf 193522637217880) (lf 806222407751811080) (lf 193522637217880) (lf 193522637217880)) (node (lf 141304359002337) (lf 114362497990726) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 130856648802414) (lf 1138821)) (node (lf 95119098552453) (lf 1026927928967725100) (lf 1044949476047650886) (lf 95119098552453)) (node (lf 106115557073053) (lf 7822176177757792567324) (lf 106115557073053) (lf 106115557073053)) (node (lf 15772475619) (lf 13959790711) (lf 15772475619) (lf 15772475619))) (node (node (lf 900812293645844612) (lf 3522871) (lf 936838892378947604) (lf 900812293645844612)) (node (lf 6862972516324592599178) (lf 1026937276360065108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575395639430) (lf 8264916051025648255006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958123) (lf 999917870841004083) (lf 1958123) (lf 1958123))) (node (node (lf 14429659287) (lf 3391859) (lf 990910675612794906) (lf 14429659287)) (node (lf 1369129474381430828) (lf 139648580960286) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122610110882003) (lf 9150611973642008690728) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 990885385637019656) (lf 1728691) (lf 1728691))) (node (node (lf 103914386137229) (lf 1008913529116033048) (lf 1044949474168602666) (lf 103914386137229)) (node (lf 8120639529) (lf 139651399532616) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 9298194943326812946490) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025499227619388) (lf 114359545200666) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 6272631653468280750094) (lf 1409359877)) (node (lf 6912598055) (lf 1135014320159031342) (lf 122060556337246) (lf 6912598055)) (node (lf 8523341883) (lf 8412499009715336232988) (lf 8523341883) (lf 8523341883)) (node (lf 1099005867797004452) (lf 114361222938638) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 148436083138566) (lf 3195205) (lf 936852086518677524) (lf 148436083138566)) (node (lf 12684992683) (lf 1035951072684589152) (lf 12684992683) (lf 12684992683)) (node (lf 119310502125705) (lf 7084333443002902364200) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554170441900) (lf 693631317556019208) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10268893321) (lf 3539325) (lf 990888686051000356) (lf 10268893321)) (node (lf 1466515) (lf 98967589650476) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 9150422824656682041388) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114357) (lf 936857583271591944) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966579343) (lf 900805696709787676) (lf 8560136023695180660784) (lf 14966579343)) (node (lf 94905178124558541550665770) (lf 136354743648356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135028616763703452) (lf 9150620998433449492552) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089087) (lf 1153011673956614180) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 7305703364793423233038) (lf 2617319431)) (node (lf 89464347826477860678582308) (lf 1026927929907249210) (lf 1044957174105440350) (lf 89464347826477860678582308)) (node (lf 11806492703664705601592) (lf 8265042150715703230492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 806241101731463210) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 1153042460819062804) (lf 7748434236364146507923)) (node (lf 61026184060967) (lf 1144050657881211000) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925259) (lf 7379535391378320605224) (lf 1925259) (lf 1925259)) (node (lf 1958121) (lf 936826796945555464) (lf 1958121) (lf 1958121))) (node (node (lf 1270046982634954770) (lf 13087637548) (lf 1071971071530221604) (lf 1270046982634954770)) (node (lf 9002857885867424759972) (lf 126455514972206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297449857048) (lf 9150485876150976970798) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2039929) (lf 999920072682881032) (lf 2039929) (lf 2039929))) (node (node (lf 15101075613) (lf 878300893987373086) (lf 8781623053369664536624) (lf 15101075613)) (node (lf 35738222026781) (lf 9297915701458217795608) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610245099679) (lf 9372063005305799114848) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841377) (lf 999895883695505456) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 120960238862350) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 1135014321366990912) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1859779) (lf 9298167905236374257692) (lf 1859779) (lf 1859779)) (node (lf 15638257893) (lf 135803646214204) (lf 15638257893) (lf 15638257893))) (node (node (lf 99516071190661) (lf 3359079) (lf 990888685379911706) (lf 99516071190661)) (node (lf 131403384971407) (lf 117658213859356) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510599237843) (lf 9298059825442386935848) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007699) (lf 990876589543866376) (lf 1007699) (lf 1007699))) (node (node (lf 156134677913620) (lf 15301959780) (lf 990888686453653546) (lf 156134677913620)) (node (lf 1564839) (lf 138550948364346) (lf 1564839) (lf 1564839)) (node (lf 136904298930377) (lf 9298167918430513791028) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523849851) (lf 972855594233561102) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 954855489308098600) (lf 1071971073140834364) (lf 1351717)) (node (lf 68723570810909) (lf 9298167903037351002136) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101321437) (lf 114361222889480) (lf 15101321437) (lf 15101321437)) (node (lf 17249067201) (lf 1044943974597197894) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1153043559793819742) (lf 1138823)) (node (lf 99517413499013) (lf 878300895061114926) (lf 8560262136579375169606) (lf 99517413499013)) (node (lf 139100905971885) (lf 9150341751067296202780) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 14765416588) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3506491) (lf 8781388850795878055956) (lf 1155211)) (node (lf 8633913991695749628042) (lf 1135023667417153620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4899528713) (lf 8412724190796216795166) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 1153040260453302323) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429708439) (lf 3408249) (lf 1044956070164627482) (lf 14429708439)) (node (lf 11879702701) (lf 102265856147496) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 9371981909726180720680) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 6936768480020026228744) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117414155484147122316) (lf 1135014318682636312) (lf 8781623050071129653290) (lf 8117414155484147122316)) (node (lf 12416622745) (lf 138552693194836) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 9298276011418640646208) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598973) (lf 1071941383105658906) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 172037) (lf 3293461) (lf 936838891976294414) (lf 172037)) (node (lf 15503532199) (lf 963877534721294388) (lf 1044957173300133982) (lf 15503532199)) (node (lf 12953575599) (lf 9150395794262824747036) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 1153019920428040206) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96217938911367) (lf 3162439) (lf 8560181044298291658772) (lf 96217938911367)) (node (lf 103915728511117) (lf 1135030264486920288) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 8412499016312405999656) (lf 128107132035209) (lf 128107132035209)) (node (lf 201218077802542) (lf 846753704886894600) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 14563877013) (lf 3506559) (lf 990895283120865316) (lf 14563877013)) (node (lf 93091568025198314593337380) (lf 116559775957036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 8486403088396713525292) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547861) (lf 8560181037701221892104) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218076303) (lf 963856091493089308) (lf 990900781484392496) (lf 122606218076303)) (node (lf 103916399583387) (lf 139653412798566) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690001951) (lf 8412679184486756958292) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 114360618942506) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 8781442890692871716878) (lf 9597689991)) (node (lf 92919941079177) (lf 1144016569262653498) (lf 1153049062720667752) (lf 92919941079177)) (node (lf 141300197744817) (lf 9298059818845317169180) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731273498697) (lf 1044933531249999914) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46731190542357) (lf 3211615) (lf 936838892781600794) (lf 46731190542357)) (node (lf 61026049810447) (lf 95667712540696) (lf 61026049810447) (lf 61026049810447)) (node (lf 5839167571) (lf 9297996775047603634216) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 6493920521460625080328) (lf 16040927409) (lf 16040927409))) (node (node (lf 120407194837147) (lf 13087703092) (lf 8781623046772594769956) (lf 120407194837147)) (node (lf 516153) (lf 105565196386356) (lf 516153) (lf 516153)) (node (lf 119311441764505) (lf 9150611976940543574062) (lf 119311441764505) (lf 119311441764505)) (node (lf 113643749955258445950812216) (lf 8781650052977196253192) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1008911880251736216) (lf 1116999920575774750) (lf 1071977669405294640) (lf 1008911880251736216)) (node (lf 68723570860085) (lf 9371810764144247308312) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008928926708973726) (lf 9298276031209849946212) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023611969) (lf 891816089708183612) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 79791760605869319544422404) (lf 3244337) (lf 1153035863346642958) (lf 79791760605869319544422404)) (node (lf 8560118009301034107016) (lf 963880284506996808) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 56630687899719) (lf 9298185919634883772444) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257833) (lf 114362498310214) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822122132367603810436) (lf 3178857) (lf 9445525683944693301274) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 136349911810076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134704738771093) (lf 8412670153098246389800) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007267) (lf 6493992579054663139336) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 16644595832) (lf 7969840210036866383914) (lf 14832345243)) (node (lf 2023591) (lf 125357211287616) (lf 2023591) (lf 2023591)) (node (lf 9150593986187843240136) (lf 9298023806540972556346) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16980599019) (lf 1071934786035892238) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528894308389) (lf 1026927928699289640) (lf 8781623059966734303292) (lf 55528894308389)) (node (lf 106115557187765) (lf 7895918118056491204636) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321425) (lf 1153019920025387016) (lf 15101321425) (lf 15101321425)) (node (lf 141304224751809) (lf 14765654156) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 6493920524759159963662) (lf 1204363)) (node (lf 8412526040113757855906) (lf 900827139535339566) (lf 1153042464174506054) (lf 8412526040113757855906)) (node (lf 9298010295745849426076) (lf 6862963500321660567580) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7852564517) (lf 135805256433768) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3309885) (lf 6936768486617095995412) (lf 95118293049477)) (node (lf 33538124898341) (lf 1026938375871692886) (lf 33538124898341) (lf 33538124898341)) (node (lf 7047159881) (lf 7084324435803647606824) (lf 7047159881) (lf 7047159881)) (node (lf 2072811) (lf 1153057309192093790) (lf 2072811) (lf 2072811))) (node (node (lf 48929945329673) (lf 3506553) (lf 9445777885523826507802) (lf 48929945329673)) (node (lf 12953460909) (lf 117659019165736) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002144061472918) (lf 6641611587432091074604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566549) (lf 9445525674049088651272) (lf 8389566549) (lf 8389566549))) (node (node (lf 10551960982613777399830) (lf 878294296783290396) (lf 8781650071668893925418) (lf 10551960982613777399830)) (node (lf 16711688377) (lf 138552827412566) (lf 16711688377) (lf 16711688377)) (node (lf 139103053766813) (lf 9150539933640156676168) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 846766899294863396) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 11074084997) (lf 3490073) (lf 6494019603950962294798) (lf 11074084997)) (node (lf 15503581351) (lf 1116999922052169780) (lf 999920078051590232) (lf 15503581351)) (node (lf 12819325087) (lf 7379535384781250838556) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 806241101328810020) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 783713206178758790) (lf 3293511) (lf 1044949472692207636) (lf 783713206178758790)) (node (lf 12684992677) (lf 1117018065000661092) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249747592) (lf 9371729708147047514152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114718443) (lf 120955675410440) (lf 17114718443) (lf 17114718443))) (node (node (lf 14563877001) (lf 13087473688) (lf 9445579732637779984420) (lf 14563877001)) (node (lf 134702859493557) (lf 136350985551916) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972287513) (lf 9371954890327439704108) (lf 48933972287513) (lf 48933972287513)) (node (lf 991351) (lf 120960238813192) (lf 991351) (lf 991351))) (node (node (lf 10671595673) (lf 1026927927893983260) (lf 120960239140912) (lf 10671595673)) (node (lf 7010609527555859234970) (lf 6420223625954293252120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1576312652513853470) (lf 9372062998708729348180) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 140203773386943) (lf 1044928581434409002) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 990895281644470286) (lf 10134610055)) (node (lf 101716705222821) (lf 963877535526600768) (lf 101716705222821) (lf 101716705222821)) (node (lf 17248559293) (lf 9150539909450900865052) (lf 17248559293) (lf 17248559293)) (node (lf 57731273269289) (lf 891811144321777712) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 6936741468317866606618) (lf 83418980732527781374738436)) (node (lf 131403519221931) (lf 139648178307096) (lf 131403519221931) (lf 131403519221931)) (node (lf 14295916691) (lf 9150449844055423057960) (lf 14295916691) (lf 14295916691)) (node (lf 1908913) (lf 990873291008933896) (lf 1908913) (lf 1908913))) (node (node (lf 6862900449933387776138) (lf 13087801408) (lf 1071977668599988260) (lf 6862900449933387776138)) (node (lf 1515699) (lf 138550545711156) (lf 1515699) (lf 1515699)) (node (lf 136903762043081) (lf 7379535397975390371892) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185305) (lf 666610819571810318) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1335331) (lf 878296496611885096) (lf 8781695110963702595632) (lf 1335331)) (node (lf 35738221977645) (lf 9150485864056349065240) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 9372063008604333998182) (lf 1843297) (lf 1843297)) (node (lf 70926620958785) (lf 999902480765272124) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110511187370119) (lf 3424565) (lf 1044956069359321102) (lf 110511187370119)) (node (lf 10994520702001000833058) (lf 1035937878545055816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 127008023060679) (lf 9298275991627431346204) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 1071965574978715718) (lf 15638241449) (lf 15638241449))) (node (node (lf 7822230220957885309060) (lf 3162479) (lf 936857584479551514) (lf 7822230220957885309060)) (node (lf 1450033) (lf 94568603549726) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109332) (lf 8486466136592473571368) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023651) (lf 7969732104954111623176) (lf 2023651) (lf 2023651))) (node (node (lf 121506572230797) (lf 17047249022) (lf 8781496949281563050026) (lf 121506572230797)) (node (lf 4362543157) (lf 139650862661696) (lf 4362543157) (lf 4362543157)) (node (lf 9150593986187843141784) (lf 8412670162993851039802) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114816731) (lf 114359142547476) (lf 17114816731) (lf 17114816731))) (node (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 1153042463503417404) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 9297870667660967264284) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101305049) (lf 98417700339754) (lf 15101305049) (lf 15101305049)) (node (lf 17248821441) (lf 140751448146048) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p31225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25044a2845b08a64cfc2ff935112b20cac44283c712fa1bf437a87cd0ece25d29a8c09b012e051c7c5534f8e8e15bc95a534d8aea1daa40dc91310351dae3a3839f0d0a1daa9a2c09d012e3ec404d8f8b268a3f340c692e91f8a0ea44ac50e78e8e1daa4d0d0e713520f6c4d050e787ba0fc4503491988be4ba44bc895926964d340e089450ffa25d448c90e6a69b25e426685ad12820f748d549198e2a1cfc22f934b12d64ba44ac87710f96027404c81471282072c49e854707221d5c48b89191256246c49488e50f1e178c1d4819b207d439e4bc809b012e027487383d707b625544a682c5041a08644a4896f0db6198c879534ba5d2256404d81cf039225044a283dd028e439a983c00f002e0e741cd808a92634c1c498528b8e8e4a2a9a4c3a525154d1e3969312a68b13342d6933e87630c9c0a383b0a6870c9c1d848a9915222ac9a0c92f0f194cfe04b8fcca67b24cc4984a69956a29a299dc74707461d9299cc19b02954cde41288af924a22ba95ac68b25694cd6007801f03ba103407a53339176244c4135331800a052a997c0971fa94bf604e809925f921fe48d887ea65b036419c489192662242994c44305e928569948a14a65719dc9934401813a026c20089f2a61325749848974a65328243ea8a10a64f08dc3265325803e003c09b80f6a64310dc99053238e9217243e283710a41203e4078338a64308cc18c82f4a63f1d1c3418764a63b12d426a531b89de1c4298cc13701e94c5e09f808ca62b1a1c97253118e8e0e8c3949310a5670e6c21d832108d1298653092b2a6271d1c1d193118d0e1d9255cc73f0e3249b43ac88cba60e232a530ca6115714c0e0b58f92910b110498148139026221219cc32506714c3e3a487750f81231e49588c6a61b1f344bc530b865210341c9873506a14c263ea897ca60f24cc48a52fb871e1cfc97d530592f21f6c4ae4865921a2192981c09d01360cac3c083c6a5eb027404b8021001e0c7c97a4ab994e21f7c55c48a7914e4c0648d8918a5ff07d489b435586520d52530c7d30faa298297ec6c705f14ba604e809b06564ba297dc2530eb24be6432890d12394bde194839306a14bd616292f38d52088a978c6a704414bbe43e8916956b4bbc55a87db14c14bbe3ec87df14d94bb627a80fca5d71cd43d64a518752294241ec91b10794ba621a83bea5cf034409148f3921a23ca972c7470e5e0e643b252e381b2048a93fd2db107120ee43e883aa1bf1834326487d925621f2443c7810f89205640a888706b923be49988ee901f21f4407883b02452ab60378ee1092a3b6252bc12314630d7493f883893b308fc362864e9397027404d89cb13b228c450a8a57028e0f6413d90de95371c241bd4a7995362ab423b8a78a5c31ce41a9483f827e0242408c811107d2b3619587490f021c421a7c329069d0d4e194835295932b2456687d114d10ebe19383aea5bf1f7456452dd8972023a96dc93311950bee3ba87c285f30be41b782faa5b31a5496952d78bfe04dc96ac18703b94b4e04e81e505214b460f18242906b241c41a52cf89b613fa966c58902c1302e19583c10dfa0dea1a6c329069927ee6058cc107aa33324f9c32b0ef60f124f7c32b077d228e4f989fb0a7227ba228c42708a20d7493f88a29a031d1c68052cb8e9608ec308864aa59313ac8114cdf99c633743e98cde8fe31fc421d87c4a58f0e8413a52c580864a8a961c18308c7025c02080a288af118c22b837aa583144c24448fb916a19a4406c80d11f5029604b82c100860292458c91311614afe1cd8275257b0dbc23441918082064405152bb873e1daa95ccd070e8e2f2c9568d06891711ac24552b78e8e4ad61d1876aa5672b3455887d714d1140e1cd83a103b513f627e86f90a054ac637a870709f509de11b864e84e309c41b1827697cf0e8c3b44be397c62f9c5f5852517d94abe07884fea55b0e943b54d01874a1da267cd2ad1a02341c2928cf8a55b4ab467d852719e94ab6296853919e52f8e5f08be90a4e2f8a5f0c52d0a722f82955c09901754aa611f860d0c954a9e3958762a54b026405c80bb011e023408b8443074249aa947c49d251d4a8e04b80a4a543248c434529d85660292926c053015d492e018824b00e921be406886ea3a31a3c2684805a0121b7492586d3249a1b948e8929d100a456294fc13301e9218646f8860a53b4024010801305820292939d26f050121ae492886aa333012c058480583be49cc9438859100a21a4946928923314a6e029929985a602c294bc0b124df49bc43552958b1e1342949c02100260a8c05252918072091c24b928f80a201d2946c2cb05014a2e3948766a513008400982b101494a1e01c82490c3a07fa942c92b121d22de49188b6a50701d442d892510314a061ae887b24ff24cc4435219892e486293ec261011d49ee02980b0a4f3099404747e7888e1dd43f352779246208a93ac12f06f549ce14c802100260292421c923108502b60569271908a49be492882490bb244c42e48e791d2239a936c4d70a151f9e3a485cd0fce1f12935c74b046e0dea934c4410f020f0a365c7490d96499e11f865097cb148c29c85470a5a2f92932c56124c1498e1bf832503f20f7c19b4be597ca36dc930c10f0a3537163a187451b8918de3058636a4bf133c2648205041e00aa3a9c73f0ea5) (ReplayFast.packedGroup 6 0x49cc05a540980260282a03c1e10501501602e802aa807144c243540185220a4c0ef83a71012211c0a753ff858e02fa9fed3cd01154fee0259298a7f305c49bc53f78e0e4eaa9fac2d705014fce0f1802a9273226449c53f182e249b29eec04527b94fbe061814ea7db18cc23e53eb88fa4fa635b93d3921222fa9d8c03f04c2022a9c7c2c705214de60638160a66f11549e9533582664ec2172c2e525554b7e99b80b4a55f012c05752a5825604d41bd529d80c602fa936c0c701ed1906320824297c309940484ab9804a03d249dc199028a066c93491eb126717bc9bf492b8c7e122a12dc25b04ce0dea494c0630171249604e805d08d64f62491c0572549246e0c293349227149c55c409589720252488c09d26a5243e3a192de921b1cec9574907812e4a7247fc54717c118de3a186368c731d0c31c450b8e8a142a474c74524d91d5e39f87568eb71cfc3ad47558e7e1d523acc73f0eb114363a2850c8f6f1d043db47b58e821ed219bc325066d0cee192833a915705c49bc48a186564e3a44cc8ab1131219e4558866909f22ac427484191562102403c91b100d21c64508870905b228441644d9924a1362005c9250015216e492885a919f23a4467484d91d22132476c90d11d923ae495890e91bf24ac49448d5925623aa449c92b11252146499885091a7237c49d489f91be227a468c90711a520264898808918b244c46848bb922622ea401c9231005230e49188fe911b248c46a46f192221bc226cc8c309b1222e46284d886bb22341ae480791160d72005c8070015202e405800a9013202400548039006002a9f3c17301454d363fe934ca6931d1c9a453918c0a4c723b5c7fd0ed54ad63a392b4a64f1d2c993532b8e964caa564c4e315910bee3a482faa63f0e8c98f49d98e96276286fc74b21bd4ace3f792b28fe31d243f852cd81364b32956c74725594a9e3a392a6a5771d1c95d4be78e8e2f9a954c74b255109de3a5827682c7026c0b1415f8136057a0b2c09b02c9059e04d8166852b027414a428f813a0a3a247c46b091d121e2358486817f026405f47c18e921f021e3c32b078d0f1619583c48f931d243e447c38e921f0a1e0c32b07810a4e04e8292852f027414b4291813a0a420b0c09b02c1139e23684e6814f025c05340a1812e02823b4c7470ed11d963a387648ec71d1c3b147c78e921f1a067c32f019d1d9e3a3876686a30ca41a8464d8e961932933c74b24cd19463a586508c931d2c32452638e4a498a325c74b0c95193e3a5864e891b11ac246448988d6122230ac46f0c2907b619681ec817b026405e40b9813202e2051c097014549963a69264a4c31d3493045198e9a1462290c74d0a41146e3a6851a8a3f1d3428f5369813a4e42381c70326d14c463f99310a5b30aac96c4191812e06426e2c73f1b894f9635c93e38b824f8648288db920e236a9efc7510cd94f761bd8135068203d29edc8af10314f262c393c8a7b300fc0f2802aa6f302649bc53d785c20dea484c8df12114f563d886b8a50b04cc94253d388c24f329e8c04504414f3e40c882500e602bc08e819903a94f3602c805b06f54a1694280f6a6e702749b9536f812e4dba9e5c02f023e01ca942c0190115222604b818b0076028a410c8a11041025609f82690127024c0068094844f0d7437892851111087e1138013043d02ee04c806105e202ea9e4c5850e214f1e135837aa78b21bc425488f86ba22ac44753c38ebe1602422c92510894e4634c9390a783093403c53bf88da1342934c32b24d14ef62c185aaa7770e6c0ee5379834a4de29dcc77f0f894ede68c8d090fa634729dac2eb06f54ece02b93b1807a022a1e1c32b087e0f0a9d7cb7f16ea1f4c5bd451d8e9a136c2a9851ca75b0cac1e153ab8e9a14729d4c69b0e214e9e3de85d4a74b093494753a38ec22002487c90f0de14e8688683a923254e7e00d822090af23a442b4831903201ee492883080f301ec0008078a73b038c419c9131065233648d88cca6db02649b685d70172136c2a9805f0a394e6e34d86990e214e6602b92aaa67f160c99f539780ae00ec0475395830e16aa9c9c60109a94e460f582968f7317e43dc47bf8f7e1762054c09700860aa4054538f8ef60f029c6c4d1271711bc388538983ca08729c3c13301194e1615492c4913b241c44e5383826603da434c869124621ca9c0c09926e2003405c537f8b0617629bec5830bda17629bac09726e94dee04d9379818e4b329bbc09926eb015c05c53738d2e0a5a9b8c09926df062c051536d8e9a1d242ee536b8e9a1d242ea536986d61c343255367901a22d29b2c18d03b94d8e279875d0af5212648388488f731ee42ec47938f261e74388536188b211941bd535f865e0cb4015535d8d8a4aaa9adc3a916614d663b0857a90f3237c43c5357a46a17849175355803e004405453538d2a13429a8c1ab035a0dea96fc22d0c6d2b4626585d68d7f1afc2684ac98226146a443c7490882221a3e2c7490f8929c61d1827494db0ca4075839706a10efe04d809d06560efa228cac908a229b43e68a7088a31f543ed8ad085ab0b542284ab5815e01cc411c8231246205a534ca69156a4b7c558534b813602649a2c36506c206f2982d30512e94cfe2f785ac877f10fc1df532f940e051c4e649198136027448c932f12f24d140e781c92696)) (q (ReplayFast.packedGroup 6 0x2282a67c1af03b553362c185d6a99705dca64c5890b55531e26585aaa98b13bc279946ea987062ca4454c18b120592098c14102620dea424c849102d05c60b881a926f114de23d85370a5e037aa5fc1af017152f616380bca977047c06f54b98f3e16a20ffc1e103fd52de18680b3296b49dc43954b38bda16b2a58c169044d52be0b48462a2eb45d426854a38e72528aa56c00700e952ae9e2814ea9531dec9d641b9837202e2a53c4af0119145628a8488a94b12e404954a384320d3aa50c2d30165248e02e848b12461222a4fc05d08d612bc960549d870a1d52a4dc2d724f5526641288450295525e2d685ab0e661ddc38854958f02110622087c2a9274a5c9fa549183324abaa47c17f0145523615d92a2a90b234445e527385ae49caa2bc2a3254550e6484882a8a6f14dc292847aa85322ec42353d780ae479c12d93d6a81317a42d453d782724eca9e3c1170a3d4ed612e93c6a71b160c2f485ab0b5a13cc277879528de4e328f3c0b923ce4aaa94ac39706a149b64f68663150547be278946ea3db07941558220a3d7015c9d851e985ce4ed28f3c44327ad478e27193aaa34f05ec0638164a2eb05943c183c0a26b160c2d450f98a2e139a857c20b0055417602f806106f53f662208781078120a6414814a9e47006c1114863902a218c1294e6f88d64742736c17b24d939ae033837a9cd3031c01e84f5027603da445c50f09cd18fe3d284f90b5d141e347809b252903860f58614815f092c947404f809601ca026d4291fb25224a45822723d2038413880af20ba4dc4026804f014e00348f182b1125624a495581ad018308cc17b40afa8523f64113948b291247a40708271226a469c791824728ae02ac057804b0182124424b800d002601048f1892b215e47bc412882710b6206c03880d322ea1a54158848d85220a5411983ad887a0bf2060d4291fb252248d382271e46012ca459135048e515c0508299056245d416481e1075a2094413885b0016206c0fd80c100e20cc408e80d301ea42ba1d6d4291fb2089c8cc8f2287570b240584333a8120a42113c03b01450386a148fd9291247b4246905d26e2029c00682b1009a013c8f189292556122c0d6863f0c860bda027cfd911123c8c02884971cdd01367ec9429014e0ac48ba92c3215e0a649b8800d11123c8ca2b948b226a39a47368491290a24a425692ab033206bc0d28e6b23ce0b1c8f590f9000a013402784eb023e50e441b884b116a038423983330e4a186c283815107560eb411345078a0e222aa1cd4291fb2522c89a81e1287152162488fd911123c8c8f180511cdf4e04735d4291fb2522c89a80a7056245d40f092c3215e0a64a4491a7048e515c0cc81a521f2030c405800b1012218440c884703f601dc06a814a891b3f644448f23285252248d3948b226a091c8f694571cd639bc055804b015e124424b91e323de2094413885b1036128403891e70bfe5114a4680a1001a004c02090af01a645d434a8291052a1abc367843d0f2a0bf49d686430b121234a4285550b55034e0f0829b03f6034c404548da85202bc7ec88891e4652248d3948b226a091c24b91e323de20ac43c8299056245d4164830c815f50a47ec9489234e2224791804b291644d41239457015d522e1608043014147b67ec88891e4650a4a4491a723da0934a4584a3163502bea46807523c6205c93b80af286602841589174a91750a47ec9489234e222479191ed049a1244a45948d20ba018c05380a525560a641589135058e45d40f0928710b24a84140548d9fb222247919457009647bc4118074a8af3f64a14802d006202841609134a3df11aca148fd92912469c4448f230096025c9fd945723a247baa45c889097d522615d80a6a90f190c24654858d4e1a3249dc72f07321d9a057c013002250a4029927b286602bca2b82c705a645d40cc816123de43e449d9372a83300fca0c54838a1211e26d1c6331b4552061cd826ea8ff0b64148547d833602caa3dc0f50e7603daa3cc77b078551de0d79376a8eb02eca39d35126ed51c630185ac88f318cc23c546f8d261a44388546d81ea03dca35c73b069d51a639c8354a8cf0874110862d06a1519619880e0a8c7142423d53f583c24fd207fc0ff03f551869e487110d261342a2fc661182d5176357879f0dd9144628884e6a8b7164c1de8164a8b34fec4118070a8af160c2c491eb288243e2a2ac2711635514e0128220a7a34f441a840ff866203e607f801101f151462c385892759513e34a82a50521510e3168627288551363ca87108d471a8c268544b8b221c42a24c2ef25b1511e3d293bf8f2a4f249df8710a88b18a43119443a79216b42d58795263551060cd80aea87f154427e53ff83324ffaa1ec00708f950ee12d808aa87321bc14046798af619e42bc543788821e043e454358c1a192aa19c2c924f550c6031942f85ba4aaaa16c0b900be0deaa15c4db0a3550a67ec818b23d1509e36f862ea84b1b7ca12427d84fa002a93ac13d24e9509631786aea847079414a5421887a4eb2a0fc1eb0e21507639987aca83722dc40b42b380860acc050541984ca022aa0bc4df019d505602e808ca787181c9e154138f0a0f0aa08c37b022b044408a802a909349dc0574829909220a4057540f834e05941e088a10e0e1bd4a06c5ad0b5e502e2ff84fea4e7) (ReplayFast.packedGroup 6 0x584e26683970b5616b439d87ab06a15846235846d2ac9583e4b6896b0055583611f82fcac171eec0d885d8a6674a6c029933327d9563625a958ca7c31aec9f085bcac1309bc0495607a55a4adc04948e1905a2382b02d2b5255a022ab01c0b3296b52d41875601807e0cf4131821cab5b00ecad655ff811a1a2404555fd83c24a32afdc7a90e2157d62c195f4abf349a42ed55f1823e57c2afbc063005557d62f585d8abe70784142417982f2118aaf8c4a500f157be9fd82d32bd557b6021936eabd752d418655e98f625722af2c0432bc90af602182bd2545579e26486ccabcb0af405053e98c660b2c9f455e38bee1352af0c1af2701577e32a8b26abbb0e5c1a655c9ab9202c2ab8c5132ae1576e0088164abb3017404755d787520a12aeac05327d9574e02092a2aba3132401542dd85460b7209dc13b0125573e2b992acab9b51ec27d80f6ab971ec45c7539f801a4e7aae4c82b12121ae2ae3c01b2596122aae2c8bf12121ad2057c031015d4fa69f4847cab87199c59255c18d6e21c6438890aab7f12acadec05d091556ee2698ba6ab73183432455b78ea2367a418c07710620372adad41b00ed56ce00692a2ab6300ec951528f80a21274947941b27d94d9622e93648347212c43782848197032c0d18160ab5f0e541a655ad83120282ad5c345043956a615392d2ab4f061422f8420ab4b095c0f1821cab170afc34a958aab4718b43138710a7cb02e49558199058e4f92ad0c1c31251567e22f845d0dd956761cb80f10285566e11686398c1618e2accc0630c8a122aa2bc03b28ad565e2828578ab2b1eac300818d0d5e16b431686272791564e1559422ab231a3ca7093b909a10b7616e92a3001a4aaaac7c2c3014d56362f884d4a97b210c950814d04fe0664a5e558b83ca0edc14a558989961a7c2d755878bf6561625384d488fb014423e55838bd61352ac0c1e5051d55fe05c81db00be01849b0557d863a04c40ed557b8aa2146aabcd281265955de33792a8aaeb06bc49445ed8b0617b4a5c52e38b062442474c38325c504a608388e8824304a41ac8120a90f0e143ab4e6b80ce521a032c0651cd555ce0bf94c8983b0cd41508c1caae3160c2ea556f80a2125c039556d849e55ae97c875889db135c276556988d61342ab3c0630911559608793aaaac70144a3148d591aa245a791c00d1e45558657b853915e1557e0b281612abb10fc1e0555b9e46022aaacc33516bb18745ae5521aa42555e3448270aaab001c0fd555383364abaaa8caeb15da11c4579554f8bf61352aa6c18b014d4d260c980f8a5db15cc9a44d338b9a34b622387c698431cfc1c88103100d0fae291851b11fd0f961f283eb07b2357260fcc1f1a5230741e58c209a53307c1e783d51a512126025884900e9349e194832f25d9307e60f8d2707c234b2698c18d083934aeaa68d331a560f2c698554daa9a34b41eb8d28aa9b0f441f18d26a9e3125c90453d99e861284914454981e21522086c10d021200aa6e0c6c509150bb617482ed06f536a60c687a30b613696155862e9b43083439e4bed898e13349ec4beb84920cd41014be990ba211a5efc62327912f76089802a97b70cb40f593c887870f0ca7a81da926b1914247479b8e961d2436645498e760d4a2a2c111005514ce3cd87370b6114c63b794f10f1e237c49a452b8a5614c42998bdd0a5a2f7a299c5350a5e36a2298c52b1b422f6c2a38da48a5714ac2988be90a862faa298c5490a8a3702295c52b0a6214cc5f6554b90261bc2aa4c5b511d1551e3fd81dcaa8b014c05a5543894612547974d7d87de0f546be549d8e365272aa0c891124d54fe3af84b90afd54f624a8fe6aa77012c03a5539899602840098294aa6f011407a4db59b6a05ac0265535aa6a126424e8f3caa6b48242528f2e9b7b030c6da4dbb818605ac6dad47d17c749c499c48ff97c623fc6da852f0a5236f26dacdbb0a76370247fc54111fe14d46da55338a36148423f8580aa6300ec046552f852a0a4421e82e906f554b601d948caa570594a6881608b831ec42e05529832a0adc053552782ee4b32a92c50908f7014c23d55238b1e06a42eb543ba4ea50eaa90c3172555547e34a8294aa3b0b1c955551b89561352a8cc60708be0772a8bc1b103b55456099803d08aa1174230946d279a0314a1d5513834a02e2a88c1a526ed503ea078160aa1f0594a86c02505292286028847a880b0a3420288a0aa1712bc048856309112f9e10e82210cf64b92345c68b0ad22f9aa84c4971e79541e3629505847e192aa81c7750b921fc2341c68304dd54062c78162a9ff00ac9af823906f553f626d855727551dde3bb877909a11ed621887b485e70bcc0d680bca9f70b2c141492b8962017449554f9831616aaa7bc71b0eb153d621a93aca9e7018c95554f18ede1ed2996c71f07120f8c99654ef8fca111436382faa9db1bd437c85c90a360dc43e254eb8d861f1a35fc6bf0f8553a6379870109fd539e20c8a6c9b5b14e43ab4dab8e6a29b21e1c155078533ae6d58ced19d619546744dab9b5a198c32e8daa9b5b36bc32c8daca9cb1f6c1c58757114f229c22754e38eea1f12a70c58309a1537e31994daa9bb185c33454db8cd2203445f54d98ef60a52a6bc4470f91241e0218906a9ab2b442ea84470f8521964328880a9a705942d794d1887e))) (q (q (ReplayFast.packedGroup 6 0x12a432541b980be06e2b43c46b097e258ab42c45d0841479e03091e6ad07018c49481ab23cd5a063a5874d00c6123ab3fd5890d5d50be257813f04b54f5e17181ad017d096e12d8092a76704cc9d9413984b653cc17182e1125211ac02b8099007a50bc9d9935f02724f5ca85967d8e96123a12dd4f305c624a4b18805704d2099c12d808709161224381811724d5096e133826929e60b8c170892908d658c402b809926be248ca85848f0e964b2c12d557b89b655eab3dc0512cbd59e6197832b02c9371e3d885091b8d59de0bb81a5259a59d600c80b8ace70794b35567184c6022ab37c73709fd512e2c9944aacdb015c9c3566b852a508414856578d2a595ab34c4cb0d5d4f760d393f327b9599e0d780bcaccb018495556638f561072b27c739069d58ae37a87050c5d50b69a8942caa171d3408b837a8a8b1eac0c6933e84b7015c04c825b010e1512a17c12d27654db602b942e97d700d45f54d2992524db2227c7db089d0f961f28d288e370174a854385870a1c6a20bd2a7082d582e2fc960aa9e31284a78550989265422aa4c5252a9136b638c8daca40f0aac9035627855e593ab0bc5252c5556962ab9626ab3700fcad24e93885e3a4aac9c6592b3536a63018da8a9ef0e14a7b488b8b16222a487c659121d521e2059616a5db1034a4347f58d2a564a34cc7f525d9038634c80e08a930e5c2a454e78e6a539aa7ec10f29f92b263a68ac8a63f1cac98f5271a4e205425bfcbbb16fe1f6c5de53d1a7a2087ab30c5892ad1597e24a93ec9cd305ec734565d8b1205dc2d6565b858e4b62b2cc2650125595e1db950d02bd4b0623592c09b5700fc6d5565589564e4ab29c5ef0b5556ae02295aaa6f705ec9bd565190b24a84142414f905e210c0a754098b065022b27c69507660a4ab26c2c325454e1e01e9386aa4304cc9d8527d807e49f2a4ed37727324c5e22182f6a40f00fc13281e51fcb18ac1104f2d9e5a3f928ffc057262d47c60d693b4a0cf04fc25d4f2da0ce527479651b38c660b5c6a6513f85620282859c85d10d9419e8ff8fe500d6062ca6190b3291646cc833913f048e4dc4aa6800d23e2180426a95210dba1aa4903861d1645592e02593ceac930394015564789a24e2e236938a851b05fc2c480970146029c0088015259a059426881b5051a45d2b22c2c10d5d590e34b8292ac831cb43b1563f90ba21dab1ec5cd0f8905c62c78170a8271a54148415d82ba504a859d1f1216647fab1dc247009600c4b1cd28300e958de15180a6a507205c8c0d277075542ce96190b3006e062caa6888901460a647968043009644fca6182b1236646040f092830dba481a941c24709464a0c943563589b61462b19c1c7011958c602b82e4a4e70784939549d911247fa38dc71b25de5272b17c0c702bd4fce235806727e558b63b8878cac5716dc09456298e7603c494a49a981d626a2b13c4db1219589626681c50bb1588e38b86630eab0e3c3aa561d8e2a1d5ab0dd2db124d584e08b81bc84a701bc129468b8e5a1a2a405c861101522a63908338889f0e2c38a83d10ee222a422755958d0e4ada38dc71b066d521e1c993418e6a0d3a945c7f7073e4a2a997c71b290d36ae1308220942b1ca43b149d1813602746d549cd8ee24d0a48dc4450f8d1ede3b787b6902710f41e344178042003c49d92b704451006409934087ff4a8414142d587fe0f2404b809b1f2202647b7809d05aa3ee21ffd59507fe025c7ed841512990ffe4a09595012e274420083ff2616246c80043ff88020ffc0ee440193a2584c20089d1012e026c7c883ff001e007c0b5932f1f0110062009595012e026c7c88fdb082e281c0a389cd0fce28543d09008942b1f2c49d8a14ac27274404b83ff001e007c985932f81ee168480049d1812e026c7c880991ede02747dc961b2c3a1f2c49d932f0752400499f900303364c14b0981c913a14cbe04b8fdb2c36565404d8f912c46584c20481c9265d588eb0e87cb12764c12b0ed61d2c35588621594e4ac3b025cb0e9008ac3f237c48b561d8c064002b0dc097099a16b480048078452201ab0ac6db0ecd270632e89c0ab2b025c04e8fb92c2a3f2c14d8fa50532133cb0d8e1506524004aca8ff4ac37025c04c8f6f013a3ee404d961b1f2158563729614ac370b547ed54e58e2a5392b0cc5ef03ad3a5e3d185ac9d271dcc3db4e8f8e764b3a4bec3950e7208541a9493d8e5e24f24a2c39906a124f61cc87688f730e64397834e877f07840fd42d587fe133404d809d0752256444292e908020efc4f7843d12fa25744bc894512a21d0416a87d103360b5c7498e970f723a3a16ac93d0712026c04e83d112b222141df89ef087a25f44a289510fa2040c16482d4ac2f1cec07992f692370ffc1c984cd0b5a246c0ea8439129a0c7c3cf8468ac270fdc97443ffac2a0ffc07580f1012e400426692fd8c0216aa6d5c43d13dd26a604d80971b550ffe04b961507fe05a480086012c250ffe4a089a9012e026c7c880991ede02747dc96150042003c00b801f039a106420583ff082a06fc4ac960f129a25e44ae89450fba09ec0cd900920061bac97e49a9812e026c7c8809d1f723e041cb83511fb61bd41d4816b078a26a46d5c1cd1b56065a97ec4cd037e07344a892fd0bb1585604b8ff49b5703ac2668397031a0d446d5873b0b51) (ReplayFast.packedGroup 6 0x1cd41aa42818d6e2404481886b117650f414046ffa8de5c82335c80d0cd511e69e293ee8573117415c9662867f1264a4142e1ab82501a134ca0503ee283a133c10f0a3d068e0b583a903c20a7c0d193ee84030cd41004149a78a052209cc1391fde127c7f44139892a124c8024095812a1b94a968fa31c2247ac13082b528620b84b9640958dca07bc02b952d012a04e49c393b304ce09a425d95a11fed096e37f862e812b015c9eb94772a5a58c49b6939905c2096ca1780950c9e1b8c3e38ffd012a3fdc7fd8ff91fce3ffcb838633062e1ec4b9d8d4484b754b4b188ffd0dbe096c9bb81a527320b84163936d03de015c9eb94772a5a3fdc7fd8f7f1c2238347db8ff51ff2187493a84eb08f25cdc7f388b510de501cb9d86e3067e4d9212dd52d0922096ca9e539da73a21b26b8c3351ae138067008dff06f55cf67da829f1fad5cee7db829f00995ce63d88bb6ae6f11cc01c8fa2ae6b20d442f573389263f9ab98c4eb0c3a11ca23cc03709d6142423c8472ad0b57740494d419a82328c32e8d42ab435c1c9fc543180ae4f5c8f5803f2e3249d2304c57b0b0a148219fc2b92d025a0c230943108d60264ad086090f5634c4b4283c7067e1c1c3829460ae5f119c30181dcae5b015c05f81c5064511e645688b708f1576e3d595daabf7172c28d47998f3257ea54dc6fd15355cae27880c901ed4f760c287ab2de531760c393dc84bf303c62e865d18bd095612f825506f55ca646193d4ae4f4a84a034bd9a9fe08f41bd40dd823e13ac5ec406d83f6001403680dcae4b01742559386ae470174257809126761602a6cd4d92cd5575e0f095d6aca71a54b3555158b06061cb294dc38a1217843d88dc2a66f04cc99b9514a50b00f494253bd8bd64ef2b13c2db2c4d5c863d586ae8b83066c2e0571f8f6216f2b8ec7ab2cfd5c6e49d87670e56088a09dc4b902755bae19796eaae330ca4196821cabb312acaec54d1849607fa8d3d37b234e53449d456dd86525b72b8bc821009d5c563d793af0faa1f5c5d3571389463d1ab7ed0b303fd419e0459067011d3a967518ea526a155b6195832d052d48662ca84d0a30f461c25184951e15461e7888497230d096e02b93d72c625a04a79825b09160b84381927485c7599c17185f5035e227ca5f80612431533e1c7956ca43304c4a168461299d485eb7e84a1092e48527a6d2171e9a124c79d52178942486279bcf37093e125490a4f37a482124c90e4f31a42e3cdc24f84951e613cde90b8f4b09263cda90bc4a30942125c90b57119dfe124c77d570f8036004c046570d8e724a52b85c13103b95c2631d80e0ae0f17fc09f93649be737cc6f8837a8a8315043ac5337a66e4ec2b82c6010b592ad60258ab4ad7717fcb725439a8724f529fcc137030e13d4b5d96f2a50b061c94253dd8b12032c0c38045013616249fc80c727b94826b82849f092a4822b82d2290926483a085c1dd02160762b81c3e3165d5c0641388bb2a494b5609992d4adff16a498dc4f326355bf67a484931e65576e2c481810b594ea60bd95daa6d30a5c9b493a8a26b17ac89a40ff800e03fab62c0572ce200fca3b846b2d025a34b6256fb80ae49e2b7cc0572ce251d2491c4af12455bde25c9278ad2f05dcb4b56f5887a0a2417b56f38bfe13d42d856f1831a16b2b77c1870b61075e09b85ff030e16c40eb92ed01f103160628520ad9f04dc27a96cea47709349475211a42248eab76c46f03ce00aab75c32901f5484624a9210add308fc32756e78bfe0752b72c18d0b615b8e0c380f8adc31a6c14856df8262075ab6ec39306f549e601f9278a7b34f6424f84a31e795b6e031848b2db353cc11f9316adaf5b5c9f347bf8bde160c3df56a9875253ea1fac0c302d60cd40a583f5108e0474b5456d7801a544ab6ac3a915d15b4e8ea91b70c66475a44fc74d0e92176a1fac16b018607540ee81990892052c4258847113e20cc1fa80e30f1213a42d856d1807612e48ff53b5891624a432181ad03564ed493a8092ad9f061c07b56cd8fd20beab65c1a52a4d5b262848a8aad8f58a41a887350b615b1604c846b29e624a40d6935129fe08fc564848eace300fc09e9670ad8710dc23456c184ba12e49da950b2d7f1d1c2bf56bd8e8e15eab5dd34101f12476946886912395ae621d87c6ad6f1e0c1e256b58c8e123aa56d4ad03f55ace0f38614a967160ca5947bd8f7a1e1a48ec2cb053a0c3a479c8f3123923c6256848a91d723ac478890e867b0794153833d0449105620a822297c300fc25c8be0ad630dc41ba82f6870b0f8c1c256af86520cb411156ad8ae215ac2d456ab841a0e5420a834cad5320cc06e56a78c665a4ab52c26304ae0deab51c2ef25555a86085837aad3b0794b4e569f805603148f4412d825a031408d569d854e56aab4dc11728555a662e98800aa7300fc1319538aceb0bbc9cc5509836e59d40b354f1a9e25424797433385961ae2156c195055a0ccaaedc5890b5d54e61a0821ca4573d14250922a82fb0ab41db817d2a72576c05056978b12058ab4ac5fd2d1d4c5e494931729e55a4e16586b6aa87550c90784971e8554f6a9e8ffaad231adc46188728f535a3c2d587a927915a3e2d685b109e64f228d3c589234d5a3604c8057007e4d7a857c21b215d514e0089452ad170ca41968224ad13173c2475267a4ce)) (q (ReplayFast.packedGroup 6 0x187479683350406218445a91d908e60ac42c492cd09d2534ab41c17f23b155060529132a85f1c1c2c591550bb1425684a85d6a6af06bcb3381b90a3a34a484ac5db0b1a45526b1c7710f1a55049a143858cc607dc1c24d5d872a4d0269fc233212934f6083852d033e50bc3ab4d3b86520e541bd46718ce250d21f6c3ed07b63572648c5b3191f4d5c9124c8d991a34ec64785bb1a7d323669e8c8d0b6a324269ec5b70b7234f21efc3cd07ce0f7c6b1466b8cd622fa794cf292cc3091cb2bc24d08093ca679482491df1248eafb892283af13d40eb55fd813659829e7c2af2cad499e11f9266a4035a04b41444f884a113a89cc5ef2401361614d95fc8f7f189c89c4727873e361215bc189056d0cee393833a885f10bcba841b183621efa096c1872de5016602c812c91e3018c47851e3822e4f3a089c11323c545d604d9174906300bc41854978996525ab7ec033247559663be84d0a6bb5d1c031935caac7126cab14e359c6a57f2ac2c4992665283e0188a0ea78314246d1c4991b45480e0d28928a403160ca7c51f98b6e3c9a179c0bb05e650b28d6c6052b0945ee02e92788c5312e4b2c40758062091c03a46238c4618a289cc1e70c8a5d62793cf270099418604b82b10d2a4a8c268801302ba0a527efd4d90d5d3c9e8fc90611e4e22247ef5061a0c2480a858d3fb10464f02830cfdf26de010c89c954d031642c4830917b291246b28bdc29927f6209443593f5056245ea858d0b10dba4802858d0b122f63f7cb19c2b12a9942c6b1990b1005e3f7caa693710532003402192ab22720b1c30e940704965bf2b19d2c31fbd57ae259954ea4071b4c90153c189464f02abbc6c52aed542e2358910a84707540ec839d02854f3e2e5957aa2c30a9ca11515da6ee015cb194415882a08828aac6c7088a1f0a8a6c0110032023a8a2c01b0026023a89dc4eb1f05449621b844303b5436e17c843d05294256221950a86330c641cd96c2a077181426a4503a68a140a7d5d5eb01613c0e0bf958f051910167d592c3212a1014892903a9053126c028956328364f2a202d15d229a3eac9619095006e45548a28053012e20a48b0888926de4e4c0c5954d0c023c0c008801509224f3c422840521b6066c061814b02d60b0c89d44058b12549c26881652e0a069c2025155a29a3eac961909510524584bbc84910956129c7819155006e047cbbd903b156a06640cd90db22ba5df69b780112a4d5dee7d592c3212a4496b6b90db22ba062c892958f02d644eabbcd14d27264572307c0670c1d5dde22d81dc82f716240bd85aa8d931b2411f860ea8e31e7ca38577582e6089abb9c5210af55dc696b81872e8a4bb4b79576f80ba1834245576d90f20c3a414cfab10524574bb5c1952b1d20a6414819122b920a68ae909522765dac2c185ef03165784444936f29f240ec7818011005a13a4025976921b6030c414819903aa047406f807b279e1244af1914c9053012c414576b82d205ac05190db00225da60d49526aecf06dc2ec5765a546004cb3556d580765932892c1450146563c053800d22760ac4ba9912513de5b52bb1c057017d0ffe1d483ff1137226c1f9569f81320794b4f4339867205b442688829b0b1ff433d876490cb15cc49d43858fb60e12128c33710ca094219dc38301b20cea6b6c6730ec6439c37b83630c9530f633d92a691d71d0c30588ea983f318c6c283d51ad90f9660f83e5187a30c41e68c32987b0f7c1e98c3caec301141a28224aebf4d5c5cd8ba70a4e2e4abaec7cd16f95d6eb8a8baaaeb31a4430a541786ea0d8c0a141538aaa15a424440e78222054c0739416aeaf125499957559fc21d447ed5753a556110c05c57518ee60ebaba7c183044d5d362718113019d5d2e3968766ae93015c1b5836906561fd417b92aaae8f018c2455745830e04dc27a80f8a4df49bca035743848e58e294fc03d253d059e2c7832b065e059aba0c36b06be09d4b9b8e1cac73012cb1c573f8f565b92b9dc24b049237aab9bc32d0652010c160821cacc70afcb31572d8312563ab93c2d71c9d57de04c832d065e11acafb55b582ee56d2b63c68f29c14f0e30e8e3e883704fc25c93c2856f0cac19482b708352d6e5b48b5b07ae2ea2700c29b1c01106e22e841a82cf06a40b3406d800e01b2ab6c6952ad9598e19583290f56063420f5631a51a38d6165886990d20c32714ce3505960b4c71455f3810601f40154e599cf609247204e359c6a0b2472c55d780960eaaae2c2af2a3f0cb4195951e9ca30a8414d8e508d2f0dac1b4832d06560a3c14a869705f92d8e34a95c496af2d5c5b183d716f95716196832b05620a52ae0c85d03f5501604b94048403078401a8200a80b00eca0255b9865a0cac152951ea80b0cb4197846b280954262c79508989b31341eb8c3c831f063c23155b58b1259e2314c62928c1568608b851aa9b716b4abd85ae8c1f183c3254bdf8c522f7a13bc2772b724b2c11054838c6659ec3d895c495732ae4ad54b2f853e2cbaa1ec4ef28c14d6e14f935a901307844045431872e5b1a287c5e90a1e5352a17d30110a94fb6a04888b0f314f1628495630f6222f645e88db0b794e1e020948c9013030c1d4880910da57ca9b6d72710b14d9614f95d6a3d700c4125928e9a8b536c23e4a0f893a014412595b527d9093e1c7824e940b) (ReplayFast.packedGroup 6 0xb7c00b80210c220c8418e845504864a92308c2df2bba0e5cb27896f069e1be43dc83212c52074409b82d51146198c3328ab115262a04292964315450b7e1cb834f0dee1bccaee80eb25da1ee4b27865301520ca432096dd08ae10ec16f83210c222cd636a864a8c23184459a8d8918e637446e98dd507b22fe63e68f2c966b2fe45d7461198ee3cb430886592bbd18465da86631a2a1f3468b45318a62195c33286611a2514c6298865b0cbe343a298cd0d0cce374216fc3212bba03ac1cb834f0dee03bc97687b92c9e194cb1485310c9a192c235831f05be184484f8483166a350c65186671a692cd659a8665162114c618f80a11a8214c4b3f8fdc8c83577407780eb072e593c3dc80e52c5202a4976834f0dee19048268a9b063e02841b786f518c63294b2b85319a5e195433185309a5f351c61583dd1a5d329663b86d5023a074409b96ef08ce3cb43e18ca5276e198c32c8ddc994b3cb432992ff2eaa4ae43e78d1a98f731ec32c8c169897310c62387d3189531de63b83db07e230243318c4698ef31dc1ec8c190cc631fa63bcd8f0cb2335a631c31f03a2119c6a08c63170e319e1f883d91b15318e79686d50f8630a45fc8bac985337646eb87cf1b952fe632e8b22970f31dc62283db18512a6e11d8a9a8c830c84014801d0c820c741214641805200742358653047e192436c8641026e12fca9a926d14f902a69748435015257741cb834f0de65b7437a83c103d2302ca7a86f901d6039407787b92c9e58a45fc846903a2071409b813302e21f2c9bc9565098e413436894370dc21b6c25f8f31170a2e3c5c38b8116362e0c5c585b52c4614e4a824c0b872e0ca42358065213d2fe621a839701520d3c37996dd0dea0f040f482d9289d2a6e120909e8433093c38a82188a63305465283f11a2910c654d8bf90cbe197462a8d4f1b66367c69c8db108621acc38f853097f32e243338bb495372c9c592865b196230346778cf1194210c435987150a630fc42984219a5f21d4a063c9b9133e26d44e489c50e3e149c97d40a983a207148d780ef01ca04dc054843525d2227c63393f32db902a6b1481d1038a46bcbc080ef072e10d405496dd153653d49f38e1881532fe4b1481d1038a46bcbc0813701ca03bc0e58397086a302c97493f3018e53d44f780a904325b8411e909f051340047f58c012015086605482892c923dc48008feb20163e4c0cd8509160d031e1bb834b06524de426387850b22318c84f80c70e22086412080e098cf05c463393f729e9319e0b895f898c7131c265909f018e08f49694c018a1225a25fcd1af0396071421a874d234a5b725fbcbf717f2318c2dd8c7097f316e42db8c6697ef2fe45fb85b518015e2e03080b8af034decb77877b29e947ce29291f2ac93018405f51af872e0d4437a843507820aac8d74641848619043239066ac8711fc9d55505922a247c96d88e70252178c5844913871e244a8d7c435072e0d4437a83c10de65b7439c91af28a608cc96c51af838a072c1cb83510e721bd4a7a930b2cd205828d5d265091614828d2d2e901de03949f985210e0e13849bc94f49817078c0f28c0aa24f42bcb27509f81de5922826c2352f013f16a82848e9e2f46ac02696431f8a41348d2936f0086449caa6818b1e2e4e4caab84a9235e092c30e909f0d52304a9edd3db08e5529609f94a4a94f017409f94a6ac87590c7e2480b83c2202c0ff468387461a0ab21c8892355547609f805d095e54c28d4c6c705ed459e462854ca13f05a4a8e948b224e089c78b8463014e1b7484f8299056246bc8b384a30c3a468c43088b5235611ccac384eb235157d6251924aaa3b00e47e2948b224d44d635585b09a5317ac2c181af2cce57d469494ef226946c627a9514a09b013478b80a52c86449c45c886b23564dbcaa6800d05320ac4369916723624fd4a03951d2099590e36986dd236259ec8d742df85be590abc4c08907421a2418d8274af0f1cdc317578589a612eabc1c6e509895e06118802aaeff247c47385e4aef71df43e0577983265c7209dc2650275152e28485e10a955bce11982fca3a302648e856578dca0132b23c60329a71e7c2d854d18f76110c2ec451f925202e402f851ea95b00c443a887710b6206ca5642038d2a0a4a0fec03100e1000e101800303f950be3c2966aa4df486489796571e01486690c91d5048e3d4290cc24904963c6a6c9c46b098135be6b783cb1b2547862e593c6a3b31c2c3828594a34700c4a684613805207b438587050c26486288fcf2d223e0ea48d14611847618440f651c78cca45d60fb8404818f27bc1e080c70b2645d28b9c36f06c209b2899c2c907560a6c93750f783362122856c7950d3e1e94b234fd58bee06bc0dc80bd212a50bc9d543f587ea42b47ea819123b1416697285809e3f10e423443f5ade63c7c8e383f5094647821fad1c723b23f54b798f1f07ea4164025803729a643dc061818b0c02028c05380432266592c00581e1056245caa69d1c71faa5bcc78f94d323c31b748f043f587ea471aba8c0c302d6037a1fad1d9006e59dc30090f71faa062c9b893812a9a010c0cc829922660fd4b968f2cadcf04fcb7356f3a3b222247ea568389265492b39c4f32811550634a9672a9a70294a69824b2265534eaa08179215a00cc2519683014e028c008958f0532)))) (q (q (q (ReplayFast.packedGroup 6 0x18464d08611161e16d4583445782d258a41cb83290b621cd49a0845703ce33aa22bd629017a04cc22b93948c2316dc2dc8ba088af0e5c0b496290b624d0439a8457298e0ca426687790b0a4f2484f95a30c2a01a4241863b0c8a13543764543872e031cb6e81cb03a211a4b1486f306a2534c2a14467818e58a41cb84372d865b740e881cb0de60d44233854388c63862233c7fb0b61115621b823d2db90c561cb80e50c21093eab285d6818f031c09b80c702661b7cbc1824e8433270c10c82d485670f6c61342778f9a31c212ac0672d6908664d985391375031e0e582b3049e09dc17f80a92c520e5c19495dd06a24c2c0f786f30e261cbc06381d1028611540e284670a461584098825504521ba410c831518fe2ff46328c2b18da311c3b8961707b6586c3c84315a99e302460c8c0318220f6c3ec8f2c8433316462f8c0f18c21f6410c40c78a860e5c1a886f9019e1ce439786f3049e072c98595dd056609dc17f9629065201ac044808500fe115409f8aa324ea0c54104822925a2590c063802b1366270c4db852705a9150e054854301d62e1a374c1ef05fe0c543744543872e0d4439c86f32bba02a41948455038a072c12a831f0a850ace13b81690dbe0acc4a08a85201925064a0816901522e1a159c31f02d20aca4a0c31f02d20acc13b86df03a205a4b1489410ee640324a0c32104ee1b7c0e886d701de115418f81692c52387cb6e900d0a7a4bb42d846d782d250c459a4543ac5e057ca2995dc85670acc05080ef2bb914f60f1822088af131c2d543d98136025c59a434f9dda0ea4786424f849e26a4054894112b2025c04e831f063a25344a883d904f63eca127c27705fe02a4b148397063e0c741908457069e0d4453681ef0dae074423381371276093c29e8b6b14aa14e42a18b808a7b2bac576853d15ed295659c83d916d1093e3748a55165a2dac1278b3707b22d9a5b5cb3f07b22db2596cb4707b22cb252acb1107b22c5a4e3c22b299d1ba65718aed15ce2bdc127c22b049e0e3c38c956a8daf0e5c22b834f14da0acc13b86df1fc1115e39c8a55138e03bc18f80eb014209dc22b8fe108ae1ba402644578de61cd4397873914aa271c077831f01d60284b1486f50df20c84054845708aa5b745b581d1038a119c09b86e90dae1a3432187c3153655942ed900b192232341ec8a4c970f0714b174b6b94aa09dc0e884d52461271e190831f015258a4aee81cb038a0acca29815f166a554222bc9c708ad2d266278c550fb2315a59acc631fb9295652a81cb150b0744a184a558e7258a439a831f01d659fa4e3cb8708e2309462083db18c104a62dd812893432eac5cd85bb161109de329827711471ff4972445798ae30fc1ed8c2284ef194c1cb84570e720d4413b86e5026e04cc26247738d4e16c236ccca30cba2bd2298c5db17ee3c9a218c25f0a7231ac32e8c1085bf26845098a5507b2271a13bc2df08ae1ce4536839706a202a418e831f2b022ebc19096290a621ebc13b86d90f961fec218427788ae194c306827706de2cd213bc2df2c52194c0e884570e960e5c39c835114da086c105831f175e0c8405482768a63074416f84570e7229b41cb83510436082c054831d063e56045d783210ca658a4298874b0ee62d2413bc13708ce228c60586d504ed228e16a875111461a9c796866713422a125a4c36f087210ec4e58d148ee71d2c1208d2e8a6314c43f786d9826e1b6432d95c28db31dcc5a486d9181a19746294b499af2197466747739942197469b46d987b23cb43a8917704f62d22298cb8f0cb6199c68b44e789ce1e1c388445781520b7c18e831f175e0c84298962906521b6407780eb04420acc0f18c67176607445d18b6b0fa6194c3b98457182630bc62d838f0cba1c6429c875718e62454965933d0d621ed222bc31f08ae3cb41ec8b3a88af115c3fd8c7698cf1d2421d96dc8db30c7c16f832128a602a45d78531072e0d4498586f5038a1b6432081d108aa072c23382b302be50c45798c671a7234d436187c29a733cb49818f889a6b1f4c3ec8dda98cf340c3338da68db30e5c1a886f70dea1bcc985831f05be0c849cf80a9063a2ebc2988653065234d40a181d108aa072c23381310ac20acca1892d115e61b6425f8c670c8e1f0a633c5db1a72402c6338c8c9a733cb45d987cd176134d61cb83510de60c7c16f8dab03c634be22a96dc9a2b0394b76909f08d61932689c07f090602f40344baf863a2eba686c4370e9608fcb6e4baf81522db418f8b3f175e09ec5a84baf975e2bdc05482df175e0c7cac082b307b23eca5d7c53114da1ce45d74531864214c2675d3c90b5531de2d88e1898c74c0c7c14aa3872e0ca41a881430de649d40f18daa8a63072c16f82b308ce071422a81d10c2e194c0548397063e0c749cf853106a24c2ca1886f30dea1bdcb6e81e325a236ac0a18c631546158463b86d98db2129c3244c778ca612fc32387c318ee198c651804c99af1f346854ca3994632966048c1907b6300a651c5db201632341f883d919ad31de5dc8c7716da2e9c5dd83dd0f9e3cb263bc5db17ee30ac62383db1e4d318e3328661164d2a8e5c5866316352a4e606866318a914c69cf865301de04dc099822103c65b743a6874b091e14c42608cea8c8314c4675461186a21be406742df872e0ca4aee834f0de6) (ReplayFast.packedGroup 6 0x1a41b784690f9614e412f8b6a80fb081c1cb80c700d20dbc0e8807d08d21f2c0e2819d0e3e0f743b882b3125a249c49793011122213c10c83510e720ec41ec834b1916588c64b43d9838a2c2a1d8c42d07610d2e5b58dad06ae4d0c0a38afc843303440b6814715fa2c245b58b0a833b07445d481c5161a01f41038327085a2ca405481c503960744b1485b1033a58bc09b89b2833b02a4063839700d20dbc0e281cb03a258a42d88469045257741a887130e720674a4586d6833b1f2c0af8011003202e40518bb11772198cb11873f04320e3c48a8815033a3dc2103d629172e072c0e896290b622e4c03e8397018e01a41b784690f96072c0e280a92c52081c64a8d83085a051c1ee8771268643f444c962f125e0d4438982b2840f01f41cb80c700d20dbc23487cb038a07441bb80a92c520ca438a8207071e0d2c331865d08460f741598f17125a09241269301226e3c943ab93cd007e04cc1a883d90df21ce45f287ef0ef1108eb1483971492291c6bf8d810e722a6c1a843db8b7210cc3db434b8f961c543aa891711be2d9c159c3dd2c59081e6448cd1085a051c1ee8d6280fb072cb148aed072e031c034836f039607441038789175e01f423487cb161e2bc457b85390ea6097e48f88e70bcd086629c977f0ea5081e5d7807d018e01a4054839706de071423481cb03a258a457c87e915e22bec5fe407d872e194c03e872f127a04dc1a8407d80fa072c579407d8ca60e5c063806906de11a43e581cb038a07441bb80a92c521ce4b27820b2946086c1a880e5026e24f410c93f30fde1fec5fb834b0482081c03e8ca4840f14c479393ab0b16176203ec25f07b60acc218977f16d501a63b9865311461dcc21181cb062a115c06380690ca60e5c13792c7010601f40448215040e11642338661138a270c0154467937e25bc0154459935e26c401540698ee6072c22b806915e5079e0f38c7b18e9079e0f38c130caa30520f3c65d0cc631ca034c4231526072c0f3962903a216c43b98653062a115c2a1843906e6119c63380a9072e528c22c86bd1282139c03f80bd00d2120429886d907b5139e1cb873906a2593c10d820b2c520ca4893834b2dda131c264856109cd25064e189c113391af639c832921be1834a1a846b090611fc35e9127099a139a22cc3970e720d440e881e70ee6072c22b813708b22d2457b866715c5079e06381d126161dcc21181cb062a115c2a1843906e6119c3fd86a72c5204dc10c8653072e04cc13a8aa31282364c26280ef072e4d0439a96290652079c4db4773872e295439a930b14da1dcc0e584572c522bee576871915ed29b63fb8ba28ee7074458381cb08ae150c21c8c67015258a45788a6d15d22bec57641e78b5613549e487732dda079c6899758960f115c0e58af694ab58a40548c670a8610e422b81cb072e2fe4a5181d1175e29546228bfb18f2316c63a8c690b722c3c4dd4a55975e07440e584570a8610e463380a92c522ffc52a8c4b160e09de596827718d92956b14845703962ebc5ff8a5517412ffe38b872318bd2956b1480a918ce150c21c8457039607445d78a5517fb2ba45368aed15ee2bee4dd8afa94ab148c62c872314da29525d0c1d108b12c1e6418c61160e31bc4dd8c7e88b3072cb1485b10a86116492281cb2c52115c2a1845917412fde2d9826717ed2fe654981cb018e2fe40e896290b623f325fcc0a908ce115c54981cb18ce2fe4b148bfd053a07442d88bfe937714e43e989ba97ff080c7dd4bfd88ae072c5724bf9975e2fe436d8fe097f33cb457c8afb0f9a2bda5dec30115c52ebe1cb872f06a21ff45d1c1370ecd0f6e6238c7f07b630aa587c7190e3e31fa549c1cb1525271e18089c695272c3c0c88a9296d70e3c6d64b0f872e2c3ca73948b26812c3e22b8c672c522c3c0e881cb16d62e865768523127655825c3c53915ed2dae0e581d116d62be449d8af1165a49125b5c13715252cb63ec87cf19012c3e194854306e64d82583cc6f17fe16e464142b398860acc6374af395e62bdc3318ae295472a8c332945e954731d43338c129527522caee44238a8610e405484230996072c0b144238396108a542c6530c9a1902536caf115c216e457d4423884602a42a18439072e58bc1a887392c52115caa84a5598da310c63889bb8ea624c64988e9292832a4c62844238152150c21c815f072e58bc1a887390e5e1c4c06695dd261654040a2845718ce4994357820d0872108c0e88bf715ee2bc45778ae115f22b8c3ec838f1a79115e0e8845686970d2c07280ef0652427cb7684c709925844273477982d250c4aee9501062a2cd405082090056131c2ec445782d2150c21c8c6701520e5c22b835128621be43bc815f2a0200440518ff709aa49943d6c61120151de60b494312bba522c59a46e9a22e443c3a8911a88af02a40638c6708ce150c1b9843908b2115c09b893b02d258bcb1487792c4a176cb0887ad0dd225044d989b78eee4baa4d9cb6f172e2ee40a38539221d25064a083dd16ce2db429c89a18fb249124a0cf2d21fa1f640a38b6c8f5b24ec5b48ba7175617642c692eb17520f745fc4779826e05a4b17877908c6402a3bcc61124c21be438387ad0ef22da45848ba9028e0f7487e47798dd216e45dd8b71177a2e640a383dd0a7243ea374cb0516162c3c29c87d32489)) (q (ReplayFast.packedGroup 6 0x6740e8853108160fdc20683c9046a084c808823117522ee45cf8b6f161a08ec159423184622e9c5908b6916122e6c39f838f0f9a08ec193842d0ee2041c5d5934318ce201c44a42318fb22db45ce823105662c2a109c6bf04262be211ac07d072e04dc97081ef12fa148c034845f038a06740e885310812102c1fb840d079215ac16a823515f22bdc5748ae315de2b8457287150e7e0e3c1938667020e10b43ac89c7122a2b9c40a8d0d045a2bd211ac23516da08dc808423584ba2bf45858b0d0cce08d41c787150ee2118a12ec147085a0d1c2568ba7175209745904347963e2e745cf825d8cce1dc4267419d80b60744298807d00d2102420583f7081a0f241cb85b10a9203c4ace820b043615ac2ab81c508a6117cb4b825d033a0f642d6419dad2e09742d884ef0a46086c10a87390652005c00e819d2e0a179cb6e84e700ca08a416a954303de194c31287110eda1b5c1a384cf0d1a2be457b8ae30e2a533a267c147099d0d1e5988b6d162e2dbc1a38b468daf2bfc57e8b0b16020d1c58644cf8762225498084cf174e2ea4590838f0e2a1d62267c42d095a2c7c5ce8b9f071e1f643ad42d596ca2e0c5c28b03099e2baa159c42d09590676b4b858327720674194944280b7074403e806908161034099813f00b616c439c84ff0b0a16b202dc133027e13f4034807d0a62074422f8133027e1024ad6839725c2082c10d82b312fa114c0e2840b07ee103402d900105aa2bc45c38aec80b70ca4047914d00b64f340af8c6703390b5603f86d7160a259c5ca8b9316ce051c33e802b0a5a1ba416a8b908daf1b5c5d3960f16d22c24293867d028e2e6c16a86e88daf149429c8977173a00acba682d589c6540493042b3803e005c16a84fd05651afe5768ae315f22bec57b8ae915e258b4b0f8b6a8d7b12dc317468d95ce2ef4572464388da16b4280463d8f0e4e2a2f3c749033916deaa18b1a8aef1f3459545438f9a2d0a29ecfa71f9a0a6c7dd453180fa1ce4393450b88761f12273c43708aa53fa256c1070b6e12b2267c5b7028e10b408384ad833e215442988cd1126142c37783b0851300fc14444638f1e587c3ac4423887210dcbb1428f884607a411e828e88af319c0ce96dc88632d0459f8b3908622682211c1e908460a52218cb39167e14e459b4423899e57421ecc4cd098e00aa13dccd904f632fa1a5c5890b0a033a1a3c715138d0a2612b853c833b227c0ce425dae9a033c26f8576843300fc9cf808e80fb01f46338069081a1024b34840b07ee07440e2845308be058c10c819d2db9090e34a82f6833b1d1c3a686111c763a7c054c23b046101f6034845d00f9020e1bb91e680fb01f4034840d0812102c1fb8083114606740548242849f3ad47e8824b1f39090eb8e958f03a259a40e2845f02c6090c7779117223643bc1268b29164e1f645904243846208ec80840a9833a01a4206840901060744054959c833b01f40348409033a15240f1803f04410676034840d0812067434786ae847708d411b814715e21f6457c423796de1f645b4423596121f64586423195ee2db40a38b0a84272bc43ec8af6833b01a4206840908160744041971d06de031c0e2845f027e567cbc586af09aa133c265869309561afc2ec819d247e41f492791d32436561492840c789921aba041c06908160e5c206840906de074403e837706521b6c36e86cf038a031c29e85492e3a084c9e6808f096204cc09f934d06a61be437a95650f86086430880828427031c034840900fa14f42a4840d072e0dbc36d840b2e3a1b740e883770652084c23580670c86122c24784ad028603941a486af099e51bca7f8517191e2c8459c8b4d060246fa109c069081a102436e840b06de1b6c0e2807d018e14f42a4971d0d9e074410980e5026e24ec25e868d04760904b078c8f04321f0c3bf8707049d084e034840b2b1e10242a4971d072e071420681d106a61be437a87c3043214841094219acd21762109c5db0f59031e1cb836f00d2102436d81c50d9e102cac781d100fa0ddc1fb8329001a003c009801501de02e406383470fea00fc17c8143048618f410995a5287a140438384dd0f86175c3d642138dba563cb8e8ff6818f01a4204839706de1b6c0e280ef0d9e1b74205958f03a201f42a483532e3a1be437a872f0f86011c042813f0d1a190cab285db033a020ebaf923e80fb01a403e808301de084cb96804680fb01a42068409072e074403e854901e2095c12c8143015315ac054407d80fa022412e80c680fb01a4206840906de08cc11a92ab08165c74190839703a208dc08e81c508be01f43449557068a050c2b0848f097e1b4c35784cf0992132c3498ad10d7e18448e9907d1e9e493c858925080fb01a4204840b2e3a028403e80c780d2103420481d101531abc26a868f2b3d01f636e8ff680d301a40e881c5039601f4063821912fa5774106821301520c5435784cf09924132054c0a900d207440e281cb00fa031c10c897d2bba0834b348162843358a42d88231046a03bc072813704320a2401582d50567583c4ba853912c90a2623184c72c22175c235828884331ee412c893c818f01a41cb80c7043101f61cb80c700d201f410cc36f040f1fec234419d8b66099c308407d872e031c034836f08d21ff4103807d01522db40548b1703a202a45b480c7072e) (ReplayFast.packedGroup 6 0xd7c37d86e10eca1c0c12e870d06d64c7413a84632ada4aac00684ad046e0674317823106d21c240af82130dc21f0c36e825d1cae058c2024237846e5aba256ce5b1d463a049f48df688c70d7c1b582130dba09d437d86e10eca0da4384815f0f86097419582f716c61fd4a8f95c5033a1aac2348e2505ab337c9db87d10fb61f746e7416789a61b841b58369035e52fcb338167212a3f546949357001a0bdc2b096eb16c657140cb81d484bb02040af836b06d2380c12e939916c60bda12ec2130102057c701836b1bd60b5436e8b63014a398c98b8e3f2e76097216ac6dd014a4f0c731426d9a6a30a212ece5f0a6212746a240818102057c1b5836905fa084c38486fb06be1b74370956d0e06398c3e183f50eca179c231408186d60da40af82fd04261c2437d835f05aa0974329826d01021b843e1876508c63a9a040c15f0426020416a825d095a56fc136836b06d20bf42678e070ca61bec1af86331972348c37086a90eca35543318d58899f057c16a825d04da0dac1b482fd099e084c16a84ad2b7e0974329808106d60da40af82fd0e121b84ab697370f863a047298e411cb2058a267c633169d09b61b5836905fa09b2256c2d504ba194c040836b06d2057c17e82130e121bec1af84ad1bce1b84ab6824d0f861d9471b85e7197e133c65d84d30fa632d2256c2d504ba02041b5836902be0bf4256824d2ada179c58944ad85aa0974329836b06d2057c17e82130e121bec1af8df505a61b843e187651bee118e26784d308af2d345a887d316a50b560af82130dba1c0a12ec21304ba1b74719426daada38a212ec25d042609b436e8df084db097410986dd0096057c75082352e82067212ec2132b7e097436e826c857b15cc3b3426d86d60da40af82fd1d4238cc73d84052ada395c6c2886f10564a6a12ec081007e097411bc6a92e310206109815f06d60d7c122845708c609d4adf84ad046e084c0af845706be0dac23182752b7e09bc01f836905fa1bec196832f05aa134c0408089096a0af413687690bce139c3128e952c1e2d442a38ad68c4b18cc70345319cca18cc72f42d5846e0d7c1b5846304ea09bc0af845706d20bf4109853105aa084434b85e79c523994b938e2a85ab56fc01f968b054e38a416a453182be115c10986fb0dc24cec26742378426057c22b835f06d6118c13a95bf04de09141b482fd0df60cac37087f5267608dc25682d51c52133e26785311a42353c35486551a9514c632b865b1a4a1aa46ab44cf9a9a348c6ac86a90cc2355216ac36b06d20bf47328e2b1cbe393c24a91b2846f0d7c1b482130dc211a423186fb26761c240af87c306560dac13787f508ae09d4adf803f048a0bf42698081046e39941fa8e2b1cc6397c7278a610c660b5c267423786be0da423487090f860dac17e8e29046e139c16a8ea71ce6112c9d742d58c663a047168a6105a9139e51384cf94524d7a256ce63046f3a8471982371cf5118e36e821284db0cb4195832f0d2e497c14b421384da084a22bc6770e05084e730815f1d16084c1228e2f05a63eac02580531bde10c673b94051c1909b60af821306d60d7c218834704d910c604c8e611d160dac1b48057086238345b1803b05ee254c9af4431858e0b2cab68e5484bb00fcb5742139cc2084c12e8def048e102e7218347814a383212ece871112383211dc329065e4a7a109c2131cc108de029823585a63eaa109c15f1d16084c36d8e89046a39545b18e0c846b057c36d87030f961bec1b5836906be0cac194827905960bdc6558cad193232e435586a9197a32dc38e83d70ee2195c32a878d196232ec49687fd0ed215d42b4887f195e2efc9968cb28427057c384836b06d20d7c3e18e8b1cc23a3410982f71caa0b2c0b18c991c860afc234823b0099084e7468e6106d20d7c19583292b8a547c234804d0d56112c6608ccd07ae33820b1c15f06d60da413c82cb1b0a0bdc64c8cbf25421aac4398cbd0fa20c2a0afc70d0df60dac1af86cf046e08d436a86d30da22d8c10980a504ea39843b28e551d120674721815f0c9a39dc057881910b6468c30b823082bf08dc11a86d50d9e0d7c1b5827502c61b4c11b82350daa029472186cf1cc2067474486d106be1bec3b2836b04ea084c5b1815f00c60d1c955415f80623954730836b06d238bc0af82f504b90d1e362823084bb5d0c65b8661197508ee2258cae846b1b4c11d8237280a1b3c12e80ab0da63a2473b815f046a014c7d542d592a63eac024935e84bb08dc36786d304b90ace4bf828f8faa25da12ec2ff0076025c1b5835f1c5e3a2402b935f014a08d4137894a84771b5473042378da6383211ac32d065209141248e43007e4bcc10e4231964e2c9432a8b2284271b4c6f7419dacc20dac1b4835f06da37cc1248de882c71c3437d97370c5d057e196832b058e4dcc71782c91ca903be93d844b296902a65af83cb16dd01f62e98447022e1f14383852080d32e9c5d487cd1755016e03e80690812102c1cb805b057a028407792e080b701a422f8453038a11740ce805b03a214c4204840b07ee10341cb80a92b3a050c07780e5068a58bc218853d051e115a054c069038a06740e8853100fa0e5c09b92e104261d3422f840b07ee103480880a907ee102c1948f9302be058c06685932b45084e03e813712fa148c034845f038a))) (q (q (ReplayFast.packedGroup 6 0xd6caa449c18b4e50724cec0d9133926fe20687fb07260c74b6149b783ca0a9cb0049b386c20d8c1af836706ca50ea4d7ca2f0fb628b24d6c7db0faa3472131c263007e024c8a283970439163e2c7976689bb137427d49a1887210dc05e48ed8e321502474c737259d203e38a87d90ead0fbe1c180d50e420fbc40748818ffa4c4a121c529020a23a20a1c1172bf504361d0810d2be6050a0aac155087e090a393c20d2b5d1c963958726866f0e1c30581f70e4a0cdc44088ed0c41225e2c185ac82db27340b6884d112d267e3968624833f051c0cf40bfa0ba02fa4cec383115125f606d80d7130925be39281f704a115261ea83d718f910262a3875884370e4c2048468825704ac02d420b89a619f425d407f8a922434105821b09be0434857807f2b39218e213822b070e218a4b2c051023e01da48ec44b053a24724a2d399046652722bfc03903fd15e62bc93470afd25063a696be8dd31ba496c49378f420d1415f95a6925f08cc27346ff857e1bfa473c6031d2d191625786452b79237e3e488008c9f06ac8f842418c9e276412092aa8f5350b409897768f335a3c3d484ef0f31233e3d584e92dc923363a6874b090d188e15786951222188cb9048cb8e0e1bd43c284ff0b5d229e29384ec8673036c19c48a3add64f24b95944d0b5d188e2c284cd0c4522661c9839b04451e9e15f97608f2f1e5c3d3938a912707a4173941290d30ac434a809705de504c149801b005202fc0ae935290af1cd41a846d785361b5a42ac2470062199a429c36f06c209d20ffc61d03fd173e2e795a0909f08bc359863681d703acaee410f821e46aa0cfc42d2686067c42b8896870b14a41c2483b884e5392403c44b05420c3a0bac175279d100e20183c70d2a1aba3d6c77107611e3e0cd92712aa51ba611986e904e91e36aa9819b0186526234bc6972a75016608c80588ef31a6c1dc9160832703240228193068a13c407e477380ae2fb23b4c58b09a11d5695494128e7f5d4c17b4703849a57ba377c2d30f621aea374c36105f9191e033864709151b6631986d785960b8235fc2c70d7b0ac4a09428185960a0234bc82301611a364348d848cef0ac4ad84667809654ec330c8232531193602e84af24f91906022969e82531c64293812911961d5a298c7df0a6118961cf87648bcf1e140ac94f48adb10ec9dc45318716229c6d6450d88865042273c4432d41133e39083e3066d12b62b49640874b1cb41d2856d0ecd118e39685550ecd102e19d883b11d10fae2c685d487b310649754127820a049a1c2c5bb086604a43db88cf126d0db63f4840d08d10af61d282bc865b1cbc4a242b78e5e0e641a9411982322f7213dc10d00b509ce39685650ecd097629d810311d1049608284d701b2143493f81248487101ca5441c38bc2070a11bc3351989084e0de81d48387126c9e2419d839202e2040c1c3033a020473186dd1cc102060ce80810532547c109829b1cae1b7472a42138426067420286dd1c85084e05282130dba3832109ce1d033b084c11b819d01020a64a8f8e3d014a37fa11bc1c31c06029471f419d86d2070c04082992a3e0dac329821308161b4c17b8703033a388411b95bf2732381c6fc863300a6597c9e99692846f194c109840b0da6067471082cb1bfa1b84712835f0df61d941b487090f86070c04082992a3e0dac17b832b065209d46f1821f049a1a9c13d8cbb0f9a32f20cec65306be1bec370876506d21c2436987c30386020414c951f06d60bdc19595b104ea02947258e4d033a0b2c13d8cbb0f621d443e98e491c8e17c465a421381020a64a8f8213038602047288e5d053e393a109c0810532547cb9681c301020dac1b4835f06da380470141c38dca02040e195b91caa390c14f8e0d056e01320e1c1ef038638320b3c5ef035e4dfa0b1c0632ace19d4247415f8cb245d2040c0810dca057c040952d1c19057e0b18e0d01021b7c0af870301021c3437d836b06be059c3b2821303de509c13986e505763a2430e8d40842702040e1c6e5014a390a0b3c6e30101058e372808182be084c36e816702c63a843708ea706be1bec3b283690e121f0c12e80810e1a0dac0e193992e920bdc725826f0c5e547cae28249150a1aac23484d305a9070e0b3815f02c639fc10986dd1d421b841af86fb0eca1c0c12e836b1bea09d4126849d046e134c0e142378c821aa465041c382ce058c0af825d04261b747508df5049a0d7c1b582750dc23a9c37d876506d21c243e1870301021c3423192ab001a08dc725862f0c3a35046818d0f0d5634d20b3c15f04261b7438180812b7e5d1c269846329e5058e10986dd06be1bec37087650102057c1b583690656058c0b38275038602f417b8b630fea0cb20e1c35f06d61b740b3827509aa578c9c986fb0dc21d94384870f034a070c2ca8243014608dc196c70d0df60dac3178a851c39090e04c836b06d2003400a92ab048613420b3c4d506d60d7c9bb9749038e58220b1c08104261b741af86fb0dc21d9404c815f0e1a0dac1b4832d0e1e0ca419784d302ce058c25693772732015ca88974905ee09bc35e8b632a3e57149d986ab08d213fc1f5935f07b2022c4b885a9037e2cd44d389c5133e27241c289ac87d71bec38784ff06da02141f58e12895b058c10982318dba13020b1c15f0426020426984910dba) (ReplayFast.packedGroup 6 0x1ac12846818fb611245598a3f01aa036c5708681152925f64be8a3501aa2632537c6430aca13f2531cacb14e629bc3e78a62960b03f4580c3a501e92bfe263846d0b5a16bc396856509fd2bf615b95e506592bee39a8aa295a711bc236926906922b320b2c4c7004e05945788160959f2b3c3ed87d515a52bde3a4877501024e2a57ac46b0d0a15bcbc24ae5888a1b1cb7944158052005433d8687082928f657281f08b9311b423585c8946f11b42358a39148628f451984770b9228da4e4c1f1098e005423680270b5a27242d787db138a15941d2893b0e5a2bce07a84fe8c87131c39686428817040c2054af18b9a221a577c015004e03d42b380fc95af11bc2358ad695db19744b9443793fe2a1c56091c71481085e8338216833b00740ce4269886e0bda0fac029002a3f920f9c26903e607d451d49e793ce2a1a565cacb15a61f5c55b4acb8fba1f4455d4ab395662b2c3ef8ab695d7005400e92dc95d31ccc27d4acf959e1f4456542fb888e0bea573c1f115661f6c3e88d33159d2b963ed897695671f6c3ee8ab295c326543ed898895af1b0c3244ac586c64af255cc46f08d62af499389f68b93156c2e4851895471d243ba938a899f0dfc2674aa186324accaf34a9b8caa25da549ca750cae2a3a50dc7cd12ed26be4d78a1a93d727ac4ff465d8cba252a542c4bb097e15c40454a6788de00a400a8be70e5618ba4feca67158d27ae4f587db13f9299e56287db14cd27e652d8a830fb62a1a4f3c06f132d264e2fd96fe92cb148c236846b12ee151c296893f2aca25a2459c029002a0074013960e8eb71b7480d465d8cba25da2eec4c70bb217742ae96108dd31cec1aa46818ace13f229ac0152546103c05141f183e200547ff936f246912ce09f84b92a610f0e2358217aa865a1a0f8c8b308d6085c1e184d5096611bc3698649092207c429a82ff0d02389c7f98ec72036407412693e923d618cc7e18faf13f21ba404084d5096611b400e846b255602e4a5f81ab05ce1edc53897728d030f0c10b84d509660bfc235846f0c9214d400a936f014a555c7aa966113f2487c92b863324b1097e1268666842f0f0c12f8aa30d0213ac0f890111f12061c10b46818786097c551900884bf11ac29a8f4d078607c453a8a8d0982194c4b28681152a097c34489f084bf0e3c12f875a8d0300a400a92b512761a044f88a3504462a3c0fb915892cb14d423581f11e9a29d426083c30d0a2a821e1c6050c0217dc235921f08da11ac28c92451802494a0f8c1f10c0a07c41e188b38dca0fd20f8c1f1116640221e1c3c3096613521e1c53512ca11ac36983c31fe63b1c80d923b20390f0e17f8535002a11b496180a327ce4dbc951964d09aa14043558f2d0ad61bd439d80a50786555c7aa966113ca27fc1eb89e692cb00cc01b8ec725863b920f8c52303e222ce00a92c326de13f20f8c52303e240445428e271c4a1324263846f00465c1427c93be83e314d4763803308d63fcc02885231e9a13a4014801508da05a48088177030e3e647c484ff0186047c06f87370e7620bc41a8803116620742398965048a07c41118fae8a6b11b42359391132618042fb8519153614d457084fd09f63fcc80b8a9301e61ccc2848185039e28dc5538f2d07c6297a54dc9930c024e44922453588da4e4423589930bee146430080150a6a028c5498ff3202e2a6cb64453588da4e4423589930bee146400a801d15ae0734545808d0116263495a853515292a865468aa11529264e9c88ab915c2264c8044ae1a7224b0c44484fc95734e4426a84b715c22ae42638a8d152a2a8480494f924892b8600a801d2c092a86236846b0a8e14b44c695651515264e80884d5096e4e44237846d08d622247f9901b15c212b4369901d0c9218cc5578ac50a8e14b44c9956515412b867138081098e008c85685a895734e442748aa320122b5c10b8ab8954713a426394f915452b5e9c884eb157222240c38f8895734044551d2c31537491427590ce95270054236802702665732542c4c708da13f427f87332e09085e26392fc8413082410b802a94db17742ec85512755291ea42854c944f31341e5c3cb07c63122503c09b0b1239ba492c5ef25a90ede1db82af2a1d0cbe315900d065e189c31587ab1c3e18b470e93c92de218047fd432f8c5640343158a271c3e3874313862d2792281c04d817714da0cbc52396cb2ed21a544928f752026209c45d8ffb0c0255a4a218fef2d064012536c7070f2a5032523c32f2abd24960bb862b1c3e189c3168e1d27921fd496c83bd058e0cbc0b096cb03323dd4aa280b51fde012c4928ec2940f18ac70f86270c5a38749e48fe1144e3e1430b8f9502d6291c5038795150a3e1453684e909d616a42ff900494db00dc2398ffb09224e4a503c62b1fc23e545238e1f0c4e18b470e93c9271629b47df83c51ff61aa434e84d1140e1b9414e8fd0950b22b442193ee94db189c316862b03ca3694b294a47874e0ea43fa8fbe944f1a9c3158e1f0c5a387451386272792291c0c385ac948f289c3008a4694c316a407985ac94ab01141a282bf030a2ae2523c62b1ff5228e09b84f5030e228a197c32f019a568a517c0532cbd28b62ac848e944f18ac80649cd8fee1892445d31b1115271eab1849b2e2e2302497c2b125451ede1d0892e86b716d499e92db0f6e)) (q (ReplayFast.packedGroup 6 0x1ecc4474243810205943d7815f059a07440af8a35002a007412181ef03f207dc50589f1063e1a1c04682708487057c1cf8a350486156c5458015004e03ec0b6846f08d60af44f8868726562a4432b8477216e25f40e789b4857b263451a8029002a0074235824500de088c0488efb238e11dc3398a90848726340148015003a11acaca971b13e202440fb806f2e21071e53d815f14e904060f887cf010205941cf87af0e8211b423584e908e229ec12186530ce61a1c53f89ed045a0b345198325070207dc0e38a770ab64eacb0891e10202262c4e9833b08664a020e3c1f10f9e11c453d871d0ede135c15e81c703a2262a166c7470992131c00a802710ca1cbc9c5878707ee073c07b832c857b182c3a088f50de2213c1928327143e28cc522831d07ee5b0a121c4710e3a4aecae792e50a46156c4c58a3314ee03640e388c909d9071e420824282df0c9430e86192a960cea0b2c7af00fa07c4531815f14ba05b457a8a6508e2296a03ec1f1089201f43d787d114c62b3c57a815f02da2a1c54b8471158101f603e897a82bf00542368027074a1cb4139856502ca0e645794123a5ca2b040148015092211c454b872d2626088c21b40db8d0a12b203ec1f108de11ac3ee80db147a01f409189bd15961b2c8aa816d155e1bd43c08aab262629344fa815f07a20e1c11686590d0a29ec31b83a5131e01bc4b78a39073203cc1a8841506a501f606d8a3d038e01f40b7835d057a2bd40b68252857b17245788d3307de1bd43b682bd15ea05b435882cd13da29d453e8a77148a1b0c38f84d7064e23ac53f42cd8d86109c2388a2513ee2af44c88a9f149e0c143a1865f0599109e51089f1152226345498a8b14920c143a182cd80de0414166435da63e4d3c12983ef0dea4c4a129ca89158611c454c407d83e21f74237846b1596288c03e8427153a1d14129931f262a1a1caca933b26562aac51c872d155e0c941bf8a8d045e11c453d8575131e0414abc425383e22b2c4fa815f070e08ac18286530ce619ec3428aaf155629ec31b8477074a18e44c788f510ce094a0e3ca3d03e21f740918acb144627540e389f506ba057e0af8aab02db1aa40b6435d860a07c4565846f08da194c3398685155e29ec3a18637074a1cb44c78acd020601bc52682cd864e218a0afc61713ea00a400a92e515ae088c51c815f155d071e21381f10fba11bc235931f262a1a1caca933b26562aac51c872d155e0c941bf8a8d0e8608bc2388a7b0aea071c4c74123947a048c14c825182da031a0e3d32d02064a020b7c46d0e5a15940b289c909f505b698f867b14cd048e06d8a3d00520054236801d004e2bd40b689c9134626c4354846708e2048c4da416d947a2bd44b18165129e259c23886a912e1059623685a302471cb42b284fa81b707c43ee87db08920054013816907d2036c068825102462acc5678165038e03d44ca80f715a60e245298327084a05b44eb844715ce478c2e694eb0d8e2a944fe8dc5135e04140b7855d045e148c52b41c782d207c43ee825102462acc5678165089203441f487db08d6071c4eb835d085203c4a7e8a3f0ae62a94192837f1152294c3a2810710f621f43c08887102a214445291550b66068422682cd135d0d7606883e902d2005401380fd15a6294c212816d828e05b2091c169002a009c09183a501fa24ec43285750c6e29ea091c0d102d207c4237801508da009c07a947b01ee24ec29185650ad21554565898f0af22a745668673071227d43a28105149a2abc1168123064e1094518425182d20054013825106ba4b94580435d84a203441f481f10fb61124237846d15662b3c56b89fd0e8605bc2ae852309ee159c2a88acd132a2a945298389020a0c9c21281231072224440a87ad045e275c4d786c715cd05be3a181f115662b3c22480d107d21f6c237846d09f22b345298327084a15cc0788995071205b40a389d715ce478c3638aa5135e0414117816f06b915ce06883e902d200540138a3f01ea0dfc454887b11221eb42b9455d8e8607c45678ab308921f6c23684fb25621ceca769155147e2a944d7832506fe22a4213822f10f6205408389d707df111cb1e425182d207c43ed8449098e0054013846b0b5e03f407b92e515662b3c56b89fd04a23cdcbc289f884a305a400a846b0ae215744fc8aa508ee028c7f540db82d2131c06d872b0d0207c455987db07de21341288a3e909b0fa41bf88a9110605be426816e87df110427e943f147e148c2b38aa5132a04141f746818b5e1a02395c0db02d22bfc340c01501463e0a31bca8d0cf611c455540db82d207c43ee846b01b628f457f92e512762bf431b93150d0a3fac5758a7b092e3afa31bc16915fa24ec3028ff6888311b439d850084a305a40f88ab3098e11b42d7873b2815036e1f4816903e21f6c22484c708de11b423580db0b5a16bc57f8acf147e0c941bf872101aa2b84a7e8567154a13fc3a286f50e6e455455f89af084e09444f5932b13fa08bc3408815111e21ec49388f5099e18743c886370ee21ac42208a528d03041c2b9c1c713ad0946213837f03ee0c14267887d114a113206dc3e902d207c43ee868114de094451c80db151909464be846b15ea0af42b995cf0e261cacaca86530ce6094427580db146e4852128c46b151e28d453a89f115220dfc90b81f7045a) (q (ReplayFast.packedGroup 6 0x2043cb92b280df01bc00a801d0486022c09f806f002a0074121808f02be11ac36d86e10975090e0af86db0dc20f0a075c5b30b6a03ac4b441f79296255c0fb8970845b16e44a341278b76402a03ec07d05a60b2c822407da0a20b5c8b5406f92f601bc370807c820b0d941ba827481d711b423581170a4101f603787cb081211ac0148015003a009c03e87af01d6041425d85230c0e2004345855f2c1e259c4b485b5024d07ce11992aa824f0d6c47185e2820b01f4204846f08d64cac040810482430be421e87f4820b1ebc2648015003a11ac4b989630786023408281210f6e1b344a986b3242104864b987af08da007423589470bba043c4b484770b764832082c46b0e9a1d1c4b4897708ee196c73e40eb80fa1dbc3d7806f0f961024237846b265602042638029002a0074013839b0ffa1ffc07583c3011a25cc4b189772c1e1c5432d89650ea6245499e82bd020a251c4a98d3f0f6e25a42ea85b51d3903ae03787ff0ffa0e6c03e876f0f961024237846b265602040148015003a009c25f84bb01d601ac291897312ee583c49f8391101e245448f933d10220af4082894712a634fc0938968820b1acc3da407d80de103c03e40eb88d6022425f407d80fa25fc037840908d61fac3f681f301d612fc04484bb00d6148c0148015003a009c4bb895f2c1e254c49f838b1076203c1e483e707c6247c4a78957102208341ca834d01a20482075c1f300de1fb43f5840908de11ac995822d0052005400e8027020a02344b9896312ee257cb0789530cb625948e1883b06060f241f483e3129e250c4ab820d01d5041620483c280fb10240408015003a4aac05c807d020a1d243db808d0785041600a846b1512550c8ff920880fb08b42048415003a4aac11980b900de11ac12184bf097601ac291897f0fd61fb436383ed00fa15ec13c81050fea09bc1be83af084a297c552844f149510960938989130e113c4ca43af80de1f2c41c884111222484b0e8a6b075e294a082c4c908de11b456696f502091056037840f8fde25fa204c97b0db601ba1d7c771084a0f441d743fb846645cc17e407d80fa11b42358117275614842f9969887f32354310422d92f61b8c037422b88de11ac115822d12a61b2c4b9419f8b0a067a1fbc4cb29a90fbe11d933687db11148d443cb87c20f2a1dbc695076d0f6e019956e86b71f3c1ad43b1812a25121ccc29d2d510e360c688e6870f1c644534383872210221c0c46d0ed10db61c8854086bb10ec1b64353812e4d4a193c2e72cc90c9624e93e8862b457426a42cd87ce0fb215ec7cf07b509662a988e884a30e44476410982120c52121c2332f1108be39489cc84530fec2f341f989c2173a0fac43b2d9901be3c4806e83e70c6c57240d384d65b02036c85d01a50006000806c838f0a7c404419f8e0e143a0b7d5b518b9037625080dc82cb0a845f5415f80de25ea0a3c15f024b05b457a80c6820307cc4fb89e503f2277a063c97112c611c44b340918ad25d2a037c07d0202131c1cf809102be073c2d780c700de049437d87090ece17d43f8406f80de25fa092c45d08a60f240e7802702be00540e880f7098e07240b0839f0e8e00742e4811b06f608a40a3895b024a4b9410d82b704b207d20a3c4c900520fe43c094952a5e0f1a092c027002a03dc2638161024a273c4c289a7146a051c06b908a824b009c00a80a3098e05840928f93028e251a092c327136a266c4c089b9085a0e0c081899d0e8a4a02063c1cf004e00540e880f70146131c0e481610bbe2cd40914091820201bc263846d08d6031c1b88369087610e421a809108a62aec52c89db0bb21cbc2908a4315520f5c8fc40c7818e04041cf8469002a009c092840f04362c1429a840f0202190c01383f902da05941e48029002a00740b789a708ce26ac4da87210ee211c43c88459125a4d3443f899d130105be0b784d51fed05be9a6897d1f05059626396f0824b094408040c7820205b418f80c680fb01f44af410180fa257c0f889770fb201bc0148015003a009cb0781f10fb2048c0b484c7004e07240e88161128e25fc49f81250202256a092c10308760c9c3b883dd085a0ec40cf88950b663084b5c94eb0d8e25cc1178952824722cc0e789428203040493441058e6e1aba080c43b099200a43c083f922aa0a441e3406f80de25ec50d81f0812313242638373086a18f2037c1650f5e131c00a802700de02449a6876b15ea1a1406d89970abe2adc9728a970b522a9c2ea8a4101f616d406c90c8812305b40378ac102ca0e7c3d784c7002a00742358a8708e2048c54b82430ce61a1c1d28463156e2b1c4ff809113ce2a9c2ea85b508ee3cd2037c16d010205943d781f10f9e0404555815f059a07440b68a3b15ea29f40af8a8f002a0074013846b132203ec29f80d9020a19cc3438abd012227dc0378edd1db2156c23b8a9e820b057c547899101b20e0c53e853f08d64aec2ad8a9f020a2ae423b8125094642da082c015003a11ac1228091155904063b781f10f9e05943a084c7002a009c38e8101269a1dac57a868501b6263c2af92e5151a16a454e8a3901f6135c06c816f219504060f887cf02ca0e7c3d78741098e005400e846b0202071c1218a8d074a1cb4231898f0c4a220454e85d50ce627d40488105155e01bc1c68477045a564c6f68f3511ea) (ReplayFast.packedGroup 6 0xa520a2c785078904a61cc83a908f1049e17792890d790496ad982e4824705ac3c64107853e0802080c44b062503d6165824705361a32075c695052d036600a891081af472427590a681ab1f443ea8bb8818f469c3d593a880df0054a4a96c7110d00a600a93b92cb21f12013c5d1277100761f1801c80470d9c1b98468803b1c8420084ce802b008c06a801d024a007400a80ea803b00a4011802700dd0056014846b0046134c25d8015003a12f4aff961100d61a24329810112ee25a44b380c712961c6429380d704560c1497d40d780de0204551873529de008c269802908d612ec00a801d097a57fc0e686750d12194c1058101142e28a451289e3134a0f8419b402981aa008c0a3802912ce020403787331546031e08080d5056607c2014c10101aa07c401480c702da0362063c02309a613a4063402989d200a4037802301ae1a64075c0eb018d035e014802301ae156c07a80eb09d2040406a81f112e2094c23887d5150503d606a802300de11b42358775264503ae08080d503e20366147806f0e62049a06bc02909d2035401181250af900a62918101004615bc2ac857100520e241c58994805301bc01480d70e6225c206bc10101aa07c403780d70faa1a9c55f40d7810201bc55180eb158500a62378015003a11ac0148653097e022c9958a9b12e500a6391810100de03d401480d9132a1aac3ac8983122e21f4931402981ea034430b806f005200540838a3f132a1cd406b89c50d56106442b8355072a0882083c10101aa07c43ea812301aa07c408087d5020d048e040806f130a2bec4cc410781aa008c03780d712fe250c4ab87750b4a0f6207ac08100de03d44bb810702462a8a083c0d503e204043ea897e81eb25dc391810100de1d6448b887d118e498c1c386ab141903ae353806e81ab008c3fc806e804f168406a40238046257c075806f0052005400e80272c1e03d43cf81f081eb01bc0a287df045903ce3a696bc81d701bc00a80eb0d564a8a075c10703e203d4037846f08d61fcc3f2810103ee4cac079802300de131c236801d01d605540ed85d9045e043c4bb897f128e259c094896881d700a400a801d004e583c4bb896512fe256c075895712624cba079c02300de1cd420c94e71aba03cc0ed821502aa00a400a801d004e583c4bb897f12b603ac4b3897112e61c5c32a89ba82530e2c09441f7820e00540f8801d08d61b6c3708216833b135437384c081e703cc0ce4107804607dc4af810712d907de0378729028a25b2091c73512ad03d601180f503b90406011895e81eb04040408029004e005400e960f024605140f8802312be0f2403784c708de11b43c98aa30e8e4dac4bf897712ca10ac07585311d22259c09b844101e90516011895f00de1f5c093caf712fd048e011895f00de1e7439481f1020f1f7c4bb4101804601bc263802702020514a95967928b6257c4a1810712ae0dfc1f081230e261ccc19c8966824700a40138015003a583c03784c708de11b4551871112fe4dac0758f26820f00a40138015003a583c03784c708de11b439a8aa30e2225fc9b580eb1d310406011806f0052005400e802703b251e44ad895f1286583c1e78b35026e584406a896923e6259a06ac46d15d1008e06a806f0202008c1c9820701aa01bc011839306ba25fc080810712ce58a409180150146131c236846b06e210e453681d5128e14842d0812712d1008e037810712ce1ccc0918015099211bc0148023003a009c07a85a12c1e07dc128837306d2511a0fbc029004e005400e806f020e259c091873301ea1684b0789570f961fa43fb897f12ca03acbbf81f684a30404037810712ce1ccc06a81f108d20d7c1cf8aa312ee1f4c4bf410180de041c4b38733024610343d580f5802a11b40138501263213ea06ac06f0ff601bc04082510e662a8c4bf833b06420c7c040806f04a21ccc55182bd03e20054091846f005211b401387d312ee1d1c0b683a5251615545f3871107d64bb408080f5127e03ac4ab894301aa424a19dc96d057b048c0378029002a11b418f832104a21684399850109f62bbc97892ec845f03b41174251820e259a117c733033907de03781f1265e1fdc4bb41238382073c037841302d2041c26387fb12ce048c4a389c1290e1dec3ba89570d56256c4bf85d9129e16e41e98f26833b11b42d3850082bf0e74273410782be01bc0148015003a009c0fb81f5020e0674b07422d8e5225da0cec6b100de1dd43a4824508de11b404086c30e2225cc39887290e6a19744b8897712ca255c48788f329ed041e03781f708760674a7185b303ea057c12284e90fce540c4a38969020e0494361897715da244a0fbc97f00de1a9c274819d045a25b4092897702be091400a801d08d625c4063866309a607dc4a9822f109e25cc33a8a84845f13a40ce812512ee057c4b8866311de245412881d1127d07de274819d024a25dc0af89710cc61c64122806f137e07444ab81f7127e0cec977836c845b07c403787d312ee05b41178685018d06763fd806e81d703ac116415f89d2252c0af806f03ea25fc19087fb26221a9c0f88977018e1f4c344896d09a61bb20afc94b00de1324237802908d6020499587fb26222a840f8897707fa104414a819d02be2a8a0cec97f2bce1f4c990819d12d9090e3bd843507fa0f020afc06f0de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x126cab1941b2a75028617280a122963fe401d817f227e0d6c8c640a1aeea3e8c7fa80a12eea05dc2c494711ffe014c0c0804d05421b3c7fd849904920404a3188b710e502be347800b015e0f0c04b825103160edc7a0914b244e00c4123849b2a7658ec40b918d24ee14d489f43b78d1e002c05783c308ea0f841f8804d2c9a00b436783b70a7e550c0cd857310923cf21f8c3f10a8216da1f8c053076e510441388bb07e20a6c0aa43f1a312558c78643e18d1e002c05783c30316014c23a82b1227e12f436880130d9e1af4138853f2a860b1c36385cd181a02c467883f11056209c1e487ab2e4221e445d8cef254e0c44b41962119d90f0e7d18ebb1fea3e3c24d85732c763fe42d28fb6815f002c4448fa31fea3e3c24985731ff20a3c050c35b1f6d002e268868f0d9e0f84138853f00162524128400b87c21b3c0298475075602847a0914b246e441c7fc90bd006202bc061806d1032205c00583c32319028623a83e10d9e0eac2ff853f04e21a3c23885652a8612fc6068ce70b4e0a6436880a100260fc4b90973f2c5613cc317860d081e32c436683030a16336a207c053058e45540588cf1081e209a1f8c299009a15041f894d919dd169e23a8565097e550c29f82710b9a328416185a68b9b0ac4aa184bf194115967d18ebb1f1e3fec05788232aa50f86367868f07c2094414780971f6e3e8c7fd829b0ac90f86367805308ea0f822dbc5b721ad0f8605585ff11123e8c7fc8f8f1ff600e4a20953d0c3a209442d88af08e613a4b9f804d07c217260b28f7e8b4f169c02645b9806201b22d3c053076e5104413881b0b4e16de0aa91208b4f4a441ad8f0c876f014c77690d7076e4382238c16903163aec7c7878d1efd03160c396cf018a11c22b9c0530ae5169604e82508b47126c24e9228875712fc2ff812d2e8a04dc27a879f20b101c631582bf030a0094bb0406d848e0eac941882700da01c22bec6bd002644fa2bac6cf0a1d0bc6b3a82f105d9143e28786d5237d15ceb8094408ae3470c0578f188ad30624a44450f8a1e3fda2aac4bf2a8615a2287c50f246114d693d80130d7d143e052850f05fe1552287c5350a1d15bea5681008ad309c429f8b1a8a6b1b4402996d5009a56c414c82c1056214d41248fab0592462a29ad1512242112c29a4567ac56159a29ac29d0a69159e8ec85950df218ba293c52704923ac22b2c24900a60b247d54551a5b23eda29ac053082310441d5450f8a6a1544287455d9e523c5a2a8d2c30aa1155629f827108ea12fc2db453f8a7e15747a1450f8daa143c2a886d30aa9157629f8f1904923bf21f4c3e9199115562aa886905da11d405282f1097e550c937945485e3026402b939926ea00ec11382f102ae51dc0d586130ab700ac2acc4e5019d155623a82c32b6212fcaa180a504e249bc65045518da63fda2a0c29d0542448229fd6612386092c8954531a3160a748df4527acc2093a287c6d50a1e14c429345358da641ba298c6d300d609c423a84bf2a8646fcb308b1a8a4f1b4c7fb82992b623cfa287c6d30a1b02947fb45079eca3d9c14e8f68867b0cf48f495a8817f0c8405f4185868a0614a9b450182664a1404984f5097513ee39f92aa89ef044c47f44ed89f247ba26bc2bd003e160c34784c70c4e12ec9f685e90aa64e9c98d44d18d1e133e04d84c98b1208ba263c2bf2e4111de2788187270511c62ff812d2e8a13d43cf87a506821d942bd4059807e0274155805888df596c7e0446d874a1abc21e87a505fa5bcc1b193d088d7082c7b243b38d260eca233c6912d65118e270851888b31d3c400444d8a8a10360bb840c82f713d40bd83e0888317f4a694437818605ac07144358b0e08ba219d41f29b110b627e913b170110ae008952a885306343cc4427830e0fbc49244259cd24f74b3683e082eb06940ba441985d606b4bb1441586ba0772209c17f0b12576c2d686a526aa54aa208c82b05925db2207c8bb0b6a11ea206d7690bde06a4a8081131fb2176a204c5ff0f51101e319820a88070ac405344018c66085a1f6c0a5225d07c6a46801305761a540f8976487d7101c20143e7a0fe02547a8416d80a605b2062d72b01890f868d881d7268a4fe21ecc2b10d2a4a247ef43c3a4ee077c35f927a87730ea4a5e43b7a5064a421d9c58d045d0ebe7cb937b1f0d06062c48180874b1a541579720830306041db43678bd2160c9b5822f06da1b6c1b3439d8c2a4f221c5c69105250e26a6285a8870f00d40e3437f859636141bec87127a90db63d2967286cf067ca37435d87260d321adc0532265049615d812486a70bbc148421780a6085a104c3b90529005600a8208867700543114339802a1a8a03fc01500fd043600a810c822b005408a4337802a1432190c01517b109ee00a827a8233005408c431f802a0d4a189c015224d0bb600a91d085d3005483042e5802a141a15ec0152d8d0ace00a8640852f0054b464293802a5182147c01525c50a0600a959084a700543bb4251802a5382117c01509a100ae00a802a845b0ecc1758292845716142c395a32cd1085e16b93ea84170a741404207803654e2100c29f27e907dead7968483e3536437a8705284905b65f1944082ab0b24004c3a9033651f4412884510d600240a84059802a4b640f2953905d20bb428680588013002413f4147a85e) (ReplayFast.packedGroup 6 0x30240bc9109094602ea0bcc3a9208a42643c6918c817743ac870963b2055027e02680c5055a01b436a853f04e21a3cafe80971cde02840a2809f2242435c1d4818b181205ac961908e813f0ab404b8e6f0d1e01b4afe80a1028a013406286d50a7e09c404f8179193a02ec1e783d507ba327c64d92ed194d05e62a081788177062c601409f855a025c737868f00da57f40508145009a031436a853f04e2027c37d870d1d1238e472a862f0c3a0ea4669409f855a025c737868f00da57f40508145009a031436a853f04e2149c04f84a3221213448c7409f85320ab404b8e6f0d1e01b4afe80a1028a5a04031804d018a1b5429f82712702062c0d680bb25560b1c04f850f098a17fc09881dd089207b4140816b217e07fc84c4281a2124384184857e83db428c0b590ea813f0ab405d806d270206b40c5968105e6028406286d50a7e09c434795fd012e027c60484c50bfe04c40f68c1103ba4e84140839f18361f4c60b41edad02018c3cf96950882154c49a409f80c6025c32395992ace30340f6974d013e00aa287d681012e1a3cacc8ccf288e0f74677406d8d9e031479f82ad2e5a01b48a44179853e45aa036c2ad02f2025c737868f00da0ac4944814680db143c36a8535009a031429f806c8a1f0ab436a85352ba60ac4287906f237e58ec8c54535855a025c7378179018a1b5429f82712aea159c591861d2461149e96182ac82f3149c15686d5009a05cc062853f02f201b489f800d00261af416385350922370229ac03120de14c6025869680db14c401884a320e6463c8e1806d217d14c6018906f2a76206442d9231231614c42bf417982f20ab2293d6d70559143e251923082ab0a740aa44d78b0e1092268c3a9162d13263c283c088e3018c5169746884b0ac4bb2440f8fba0f44796400190c220cc00043e187c233721f8c44b082101b6025806c855b3e8c0048fe70d9e0ab21f0cd090fa2342a156c0c51fee1b541388ebb1ff6281c7c786d51f92128c125803907c20a6c1508fb7009a0a3c7fc82ad21ee3db21f0cebb140e3e3c251824b00720f847b688491292066c15e8ff887c33aec03183e12d463eda1f0c61d234621649509407058e53ca1e1c29f03ff00e40f081ff075259421dbc7111116145c262848885e3174c24740c5818a0edc444822703060bc21dbcff705ca03140048431013239bc2c396811256015c9bb9475255604f41e18e6f03f20eda1e1c4af0c8a17fc049931b074616021dbc9352a0e123a184d63f06110d267fd8ff50ea23ffa198d73d1f41031606283492a3a0cc21a4c0c50076089c0b4964d2e9e2224bba952d069224ac02691492462489488290bb237e187406184eb04110d2606283319112002490540c585ca24ac198949f095e3fdc50384250daa0314040835a818b01340628fc886630b947fb8a07066215143d586d50da20634495805d1c1a3db47088fa31ff63f247fa8fff1f1e3fe401c861d0492127c3a885e1033619b447c88f7115e223423985bf09d213ac28285af1efe24d49e4813306924d22198c2e51fee24ac02686d50da23e8c7fd8fc91fea3ffc01c861d093e0a8412487510cda23e442d88af02ca000c2398f7f066213a409996e2875709249ef435b831a17fc2578645119a1e621a9c2c7074e080a177c2a1053e3ec2172c0091fcd0a0e09f951884fb149c761425b8de6096a005c1770015082601a833502ca5cd40714101855e0822062cf6d1f463e3c7fd8ff91efe18740b580c302ca2fa499c40718b120bb202cc2c725bd002e2c4940e80131b5400580a500b20b9400440599f1e00247068fc91c22002c23a868f0aea094414780991f6e3db4a1982c9104a21ac02c804d0d9e135ca9e896080b3016414e8282801300242ba4059874e0ea43fa8fb68013002475d800b1ff209f40228475092e00cc0808f6d00b23fd425e85090ae6271c5c18f8f023a58d49f840598d9e0eaa004cff904fa38347e48e110016016409996f91f6e3db4a1982c9104e22ec1778f8f018a143c038804d053a0022062ce0d1c225be47b68133008a3fe423a96831fea1b3c06242ef8016383470896f91eda3f2413e80591f6e50cc41388bb0aea39a4b418ff484fb3f24005868f0aea3dfc1778ebb005e09f4080ce0d1f923844005868f0d9e0bb4a2486d11ff616142c38fb71ffe09349d295a3103e131c43c804d053a0402177c5751efe38347e48e1100161a3cb7c827d9eda09f42678f8e84fb014c061819b288205b4412816b108a01340a887ab057e0e9c69887f508923edc208803704f9002e0058574855b1a3cb5182af00360d4a057c3550e761e942d7400b88ea002c7e48889015d06061d482712a8612fc667400b801611d4057c6cf0aa9028634782ef055a21a2005c00b11123db47d186cf1ff600e412480572cea4aac7db82c705364db40ff400b8d1e002c7e480970992002c3478fc9012e09448e0912b00a643aca2088271036222436785708017002c05782e5014206047a0914b244e3fe40188247093605fc424963b033246349668011227d06060c0805302ee06441ad83b70786451a1dbc3e12866209c45d9563076d0f86786882921310f0e79e91890b7242e21adc2b1227e4d5401692cd0332493441388bb076e558c1ad9146876f5a0c79e435b848e125c42441819f463aec7fa8031048e)) (q (ReplayFast.packedGroup 6 0x157c3088f2716b605e491c420f809a2d6c0bc857716b20f5c5b24205961a2d7c56e840b172d05e63e78b6107ae2dc2082d3c925ee4bd4737406580da027c10982ab0aca281c34784c7018a1b440328369020a05e43d289f3041d05e603283610aca027c368810521ce01b436a885306d20dc410982ab0d1e131c50381790df21bd428d83c5098a121c1b986c301aa15da0bcc06d0aca281c06287bf2792083c737926913a211444a8894912ba0c141fa41058aca01b404f86d500ca214c1b4837104260aac503868f098e031436887bf0d62148c2ff83470df21bd43d284f3078a04b4b4785a9019e1334082832d002a0f540df817906e612042418205088a01341e883d3090a0e3a102c1ed0c2248e20bcc04d0aee0f4424283d2820b01b404f82130aca1b54503868f098e01941b48853068e1e9415586f5078a05e2032c06d013e084c1608e0d00da027c1098565140e1a3c26380c50daa1b443df806506f208340828255040a13342c293c92772511c28d873d0aea13142cb95670a05081603682ab140e27bc102437980ca01b404f821305561594503868f098e27bc06286d1041e1e9426283430ae2439c1b9cb6516e62e342278b8a86871be41b283430a363c8c244420f80da15943df93c90ec60816737897512b2257422786ab12f10196036809f0426159436a86d1140e1a3c2ff8065041a041410782052e8a14d428181bd0aea14540ed94e327725ab2032c5650bfe027c03682130556281c34784c713de03141a387a509e604b42d4835100ca13340bc80150696042408881da86a31d741a1873c868f17fc0368a070d1e131c06287bf279239bc00780211146088c1a892952696076a109c06d0aca281c34784c7018a1b5436887bf0d5e169c0409447001e008404b822110a6538c1ef409f8aca281c0368213018a1aa404f42f58a1e0132062c37305e9027e2b286d1018a084c036862d0f7e1b5495f809f08d25b0c1b493c90d4e149c737409f8f7e0d7c1c993c91cde003c04f40c58d52084c036862d0aca1efc1a3837306d24f247378379098a03121bcc56506e601b43df862d06d24f247378021001e0d8436a88a310a6519a1a3c06d0aca281c109834705eb1a3c1bb86fd2d021e6c9d686d50fea0bd21a3c21300da15941a3806d0c5a281c3df93c91cde03644f7894d12b225741e6804c85e74c6c00f8510842701b43168565140e1efc34787ab2cc60ed4229845b05e6160410984c5119a25849e49568842706342ff85152d761e642b5837904250ed603685652cc606343d582bf0c5a281c3df8d3108420d142dd837106e60ed421f93c92b4616bc0e984ef2b3916ee0c687ab0b7617fc26288cb119a0f1c2dfd3c901b116ee0c687ab2e7e16b42c293c909fe0de4b4088cd0ad606f40ed45b9a5ca4adc10f45b780ba12bc41f412f825e016cacd9274859b145c2c585d72ad2175400b82cc8b4f4b9412a821e8b4b00cc01b8eac8a2b191c46685148b031244466857085e75a0422d82f28aff4ebcb8a975b0fbe2eea2bbd713247915d6429810504ea49ac11986cc8ae31244323849127b21456032851506f51596286806c8aab4c7c38d8c3c803b282400e8a128a6b0264031855b05d9149e4a6891912920c044a8450f92b225541eb897889af11a40e944d181aa3cb41568b332e062d0212aca71256e09542af8646890b1f7c3ec8b7c87a32da45ba83d11751111e36392d91fb1110eba6802a87bb110c6be8d5f07ba35aa221cc57187e0f5c61a441d944e30c461c83d118650f7e04e92bf129a4c2415643d5a24a076c22380d50d9a120c242852b0b0248b21c7c3f5071e2ca45d88b6f0cc6447a1c7c71507aa0e3c3ab891511de0f7c5bb890f16f10f7e18283d1168d0f5658b844f16310f4e5b68bb907a22dea06acb7f01aa5d745bd43cf83aa3c7c0ee439f97762c2c2dd8b9c869f2ca42bb8b2686134edc66b8d068053111c01442ad87ea0ab479642f18b1a1ef2166c6c305e107fe05481fe84ef09dc57c42ad853a3f0a140c74d2cf907fe79681edae2a2dfa0cad5f72df1063e0c78d6f1b0d063e0c783e307ae35d20c7cd6107a235920c0cd1919aa0f5c6634179809a02a65ab80a907a20f8c5aa412583ca0aac11240c5a7b22582050ca27186e30cc61c844f1861027e010821c80e301c469582cd1ace0f4c6bb407188920f7c695406d80121a3c06282ad012e01b404f8071031e0b0c36881950daa1eacb9092130d9e02ec138853f2a8612fc0378cef19e21f443e68cdb0e4a33b2038c6cf009a002403682ad013e03147979141241e092c03890690946530c8da8271054258ec2e6918280e300240369141018a3cbc907824b009a027c156807105da028409290ff028a06048c1409f8012482c036c6cf055a01b4bb5809e8177107c20e839325c1027e06282ad00da1b5429f82710d1e57f404b82bd1cde013404f8eed1e823c6405d8ecf09ae066c7868145069e32141648cad2652110cb09825481770134062809f055a01b436a868f2bfa3bb429f8271012e39bc0508145069e062c604816b25863b6a04fc0c5055a01b436a868f2bfa025c15e8e6f013e135c0a280bb0a7e10148959037224200cc2519638817701340bc94af017607b40b584a3217d07b62519108817707b405d816b204258ec84c4179809a14fc13881910316) (ReplayFast.packedGroup 6 0x8645f08299057e01240468410842b0854a3e43d580121bb21e9c27b111248ca1e8c4e928110f364038fa2876f4ab449d92b7254e556a095c12b2ee1034e09f80d329490ed616482d323390e3e96c81212c190e16084821e86fb1224ae3844286f354f499943738bf206a4bb481772cba044c0ec87e90bb50da6a8e8343a46648948c5910521764524180803709d63614061939c84d700241138189014a5dd4026888904d648c4919920b111218cc24a820b231509ae09f804d0076025c13584b3068601248a89193070e44321afc05709625a049da420f841e47b21adc19b1f1d0d46828819b21d50d1e03e949284d700ec04b8343294a12cc861826b0032060ca3643438c0e04fc25c841b2a7e5c3c26d800e867724a40d5803f12465b12196c55b045d0c169e3851e84fb598413e430384e22c42180d149066a42ea17ad5351e86168c90742f3a9be0cfa178c823279503fe08e80fe802b009400a42e5896245ea000c03100010b7ebbd87c10efe08ba0e3c5ff294a04fc135864f038e076a166c4af2db5071e211846880030cd414f81c7075205ac9f7884b0002211a156c57d00f908961128d8484f700247fe426d85a6012cae44263ae5221ca12cc2d706fa080212ac04b070d05ee2ff817a844b21c435c4223a86e246c101421baaa6085647085c084271ec489e42118696033c26f85aa8257061c2ff9745026e0d041e740fda82e4b1a064c1872e560324278812b01f9083e96c820d82425bca102c4c913de026c11741d18f8e1f041b086f50ec9054e3878152839f0a6c36c401d8656007200ac0110029072695385b883631a5420941478996051a0cac0572831020e1b5808282031a6c080406f910a01ba0c2c62708cd05e604090ac82a71c04445411b87d64eb208cc00928b90316ae2833a8143177c136408386ea020a04fd5751fa901fe2b5807e811f04540de408d88960132036c03f011e098c9e6400980da0294004402180423f5a02dc03f06ea0d8c12b959b00b64ff2032cb3f0a862d02010cfc7053a3ed2004c00905c900763c284e50e210056271800f82321482004c6cf0012003c2188565002a0af4007806d003a1e543d2801f0b06017414087bf0d1e1c4487c85a1059900762b2806d002a003c147805d140e59c436881b10a8a1b5423480c4802b0204007805d050201b401f85650f7e1a3c00a801d0f4a1e543d594470e22007c01086a70d56089497b812b030e028200ec6d100da003c01f805d0502159400a86d50d1e0074737801f00ca4ba4a539671257611a4b618371087610e404681d1039e022ca6d809f041a0bd204fc2df13963c9c796930d073d023697485ad0b520134a43850e80cb00fc15f84c7031a114c2d785ad025e07240c2808b011a096408d96a4803b0054007805d050201b401f85650f7e1a3c2c385852792568c35794a7257600740e885971b42022a00ec06d0aca003c00a805d0502161c2c295a3007e529c95d86d50d1e131cb38846906e2146c21c96c30d5e0aac2b681951112184491c845700d2027c83882c923190056007805d0502159400e87a500da1efc3ca8711002a008400f8065007e1a9c355822504420e5423b8856814313c407b401d8da20054032806d001e1a3c00e86af0142054c10681791e5a25744bc83e312a905e6036841708a2111c17a415380da15940078065002a133400e802100ba00fc111808b135258a42d741098b52298474740a1807e529a00ec06d0c5a005403286d5001e15943df801d0d5201b4316876300421b54007805d0aca281c0508215021201c49828f2c8213025c04e926909a10286b38803f266a519a00ec097013a0174140803f03de17fc09f85b72e46054c534821504224c6c1568a030eda007200ac5650d1e003c02e828100da1efca2395690b0e1614ad186af0da24f24032803f140e529cb3890e70142083400a8109011502862b28a0700da1a3c35782ab028a591436880a1009904167c8816b1f01028639e859d0b2e13e4050818f020a3e640b58f88820b3fd42f08ff8813f3f2c2f091c080cb1b54007805d050201b42b287bf0d1e0afc26387ab0da218b49e48e6f007e155402e818d06b634c421085af110e0d1410a92cf08a2123c1fa86c500ca027c4ee830313c1027e18383051401019650489e906022862007c081020a159403282bd0daa005c1408021001e007c03687bf0d1e027c2a292e905e20edc31686d1113206c423441058aca281c032828f0102027c062c2bd0a8a17bc0d8896b13de25644ae89790da2103a04fc56500ca0af400b8281003e01b43df87a50f2a0eda032c56500da1a3c04f84c70da21b5403280c506be0da423440c5813e084c3558565013e1b440328179257601b436a868f098e4afc06286f90dea142c262834308d20dc421c851b0912003400b801b1e4609ec39d93d9171e2c0c5c68b8b17022e0c56c87cd0709031604f868f0aca05e403686d5098e1b4403292bf0426281c06287bf279204147378187002e4bd426285af0b5a086c24483712af505e60368565140e1a3c04f84c7018a1efc0bc87a50f2a511c9e482f30e2105e62b285ff013e01b436a868f098e1b4403292bf04260aac50380c50f7e07bc096968f0396070408286f90dea13cc1e2850b06a211a4b6183710d9a05e4a99857a82f3148c1968205041e))) (q (q (ReplayFast.packedGroup 6 0x26dc19b43e782fe16b20f1c1e31b565c34acd437392723a4a0d4c3e7080a014c209411386e65da40d48257292a044c2ed4331a2da44b485281a321d90b861988fa11fde3df47eb8f6b1f6a103c01a833505ae105c0f082e110da1964ae0440f881e3daa20bc417040110668a183f72309105e8598106882747ec8cd9117070e432a207cfd71f4208047da43f784920fda1d7d01528820eba205c6c9045d0eb61d68ec0881307941558695074a1abc3d293d087ef078414d963087d709341f1c02f0ccd0f367ee82a11f4d0f0e2ff818725ae13d409b9771008a4c9407b81d51cda009421c808e87830ac403343bd855e019a1ddc2af074a03144499434875b3ab475b8eaf072236f2033c6950036019c14a83ad28250dee34a82b10d5d0d0e04b8583045e1a441d9818b0bde51c41fb936b068503fe3fa92d901b210f4a284075848e01d407f807885b30ba4494412585561fd496c91ed024a224c21e8d3a836f06dc49440cd84ae0eecbb480cd004a17bc0d4889f02ee160c06581712992513cb2e873305b213fc098837b08c258621c8ceaf02d63ab21c6c6950b06061ca8a863f267e13c43ca843286f3123c33a848886d34d849d142b3808a4b64092834105650d7e2c4817f291e10ac2d6434784960f0a1a1c517292d0cee04b818b27190b960bb85ef0352540499f824303b10b461258234859f063420442cd8f5e17a4ab8427b8e664b3a131c11f141d096e08f95630a12291a12bc1a92d2d08de8cd82d724a908d6061816b066a20c210cd44f004a549a0b0cac90a3616440b0420585ae4f5209fc783027d080e1e087830409071e0f58290832b0a94101413f8f0a08ba094c6af0f420f52074c16b0251034ea9294292671024e01f96a50115015602a8fc9111246fa046c6a1045d0156046800900aa0ceca3b8057046a22247fc8fe71ffa024cb7d819504325bdc90386db092204747bf8ff51f6e3ffc275850905964f542f091671205024e11a8889011a015419d8e1100ae59c401f808120ce095ca39408d80aa034c172813f01a608d44448f6d01263edc16480551fce00247fe85450db63fe47ff80e9011a3fd209fc0d3046a22247b680931f6e0b2402a804d05ca3f9c0048ffd0db63ffc0468ff5092603a47fc844d1f1e0e64436886f10d622ec415890108f65514199850503321ebc2f785da81d35a0c9e993d481a708d444480931f6e01541ea80e9009a002406940e98c0622247b680090f3e3ff4b2e8f8f073221bc435882b12020ccc3d782c9016605540cc937d1ff1024e049920700a9024e11a8055007e002404940d38f3e180c04082bf0a8a567c1c68d31286e161c2c2966910021d1cad1409383ca02041ea86030d2a0aac96c879f0232123409082fd0c5a189c9c4837706c64f24530838d28cd01560498055046a22240698fb71f463db40f0829b00123ff49fa86d710da18c442e92871ff612c4ade40d380ba0204a3b94f306be24a400496b107aa0b34b6c86030f3e123c28d81f909b616a2049c09300aa08d444480d328ee002436d8fb71f463fe47fe837f1ffd034e02a823511123edc7b68fa31fce0a6c0298009068e3ff2049c23500aa22247db8fa31fce3fec0e7827a80ab08d4444808104b6015ca3b96a308320154b4094f306be24a417383d501b250b493a86030f3e098c2c384650f924b54400813f0ec20e8c0fc8093091e19c47d18ffb009a3dfc30e8249046d015612d823501a6015420c888901020e94157867d0cfe224c0498e1124e9015612d80d3046a03a402b96a30db60864a3b88891ff2383c7058fa31ffa3f9c0268f7f1fea3ffc01c844b09d6178424985090f6216f446b88dd11b222bc48488d31176231423993d50fc21f8ca31854d0c36187c16882cf0f160e440028055111e136437840e981a6096c11a80810db603a2069c25b00ae08d41ea80d3046a096c02b96a307aa1e7ca3b88891ff23e8c7fe8fe72a7a3fec026861d049218cc17986691fea23e4096885b0b9104fe1aa87b9069a0e4c37a88de81d304fc2ff81c709722502069c0d301d1098e02e8262850705dc1de950d28b5098e14180e884b7002411a825b11121b6c7ff8f6d1ffa0b4c1b4828f06863fe4026826307990da67b68ffd05a638447f380c525360134415887907990d0e25883a50cde56f212dc009046a22241ea83691eda3ff416988891f463fec124879f0c0659747c7834300ba0a3c0748ff9009a066c15094b681d31e7c301809d031a0e94157838d1b52117c12d85330b0a108427f8bdb01d200f40154369846a00241ea888901023db47fe879f025a22247bf86032cba3e3c06182d30686527c1418db51ff10d0e7fd83791fcd0a0e09f8603095e25043cf818d074a5dbcb4740d38bfe04fc040818d05065b9c0ee83d508a6529425c80d3022e15e2135c2c905a63f0211acff7046a5b5402642359fee08d413596d12e9e5b5c01d80a5001224bca58834284d70f543e58ff7046a5d3cb6b947700760294004892f044e05a41a1803b125e547413542359fee00ec0049775014a593449782272e9e01340b483431fee0024bba80a5007624bcba7964d009a089c0b483690a825294259906f048a012411a923286d30da4918906f2466482c3198495042e462a1efc7f92a8d086602b803d026657fa046c7cb07aa18ac132813f0972) (ReplayFast.packedGroup 6 0x381c7be8e0905a601fc010806d1fda0be45a686e1005902ceac2844280ef1b94002402d8bc23fca002c0051fee4b0c0029231244a00b479f84a520de012c85d93cb102e49dc94c82d0805b00147fb803b291a0152002c00525863db47fa8ffb005a3f2402a8ebb094a017612680330ccd00b67fd8ff5005a017475d84a5098a0ad4371834903922e2a02ec14304c21402016cf6d1ff63fd47d1802d1d76012c25280310496492c0598848805b3e8c7b68e11030e1ac4099842707de5cbc0ee8ff903a63ffc03b8d330f6204e425d8b8e800b0014444805d005a470c85f907324523d0c9fd804b104e206c9ec93ca805b062ca45805d111214fc0168ecf20da408481b84a5005e57c440c88af2e6100b644493d91112017429f818b005a032c06f866710aa00bc84740df8d62020485191bd0686047c01791c1156a14c40cc8351058e01f4a9380250d79032e444853f04e2062c01686b11e323b6c79e8def1dfa0d0c01a83f71e1a44fc1588695098a004c08c8ca109d60a5415083d50d4e0ce4a1b804d0c06117c22c402d89860bd4a4582710a7e037c0168ecf20d241cc8f59036805b14fc01691c31e862154202402d819644fc016928f0cce46d206fc6b10661032e78c93331e5d017617f81e2800b3dfc7b68ff51ff610ec002805c8167205c93b80b1058e0b5c7db8199289e0a3c0128ff92a4e0d6a02ecfc900aa3aec12684a507c500167b68ffb1fea3dfc002805d1d76012c25293cb102e49dc05882c705ae154202ec0051eda38347fa8f7f0d62072c01f8ff90dc613ac7ff8349076e06543d88b5112362eea002cf6d1ff63fd47bf8fa3006a001475d8151094a047c1258ff9156a14c40cc819b058e0b5c7c782191f6d00167bf8f6d1f4600d47068ffb1fea1ac402e81cb1ff213ac24f861d032a11cc00288ad01be49dc7c780b30b12032c0cc94712a4e0584b4b8fff06920044a1b87b113662e643088273073d10ee7fd8ff51eda3f9cac28fc908763f9a241cdfb0dca160c2a2828f277a4cfc28380db0d5628440bc4481a5b23ec2235c6e50c02381415c8f8b0b06151414793bd267e3c5c4f9846b1f6111de3008de505723abc2c18545051e4ef499f8eb713e63acc235c0db14a205e2234cdcf15620b7a18dc58302f24cfa0a1c05d2a4101de0c88ff51ff6127c01c861d0dc63ffc1a481431d76012c125866d11f223dc47e88af111a2084239807709d214a429d95152e3e3fe20a1c1911fea061c37183491ffe3844358803d02660484213805d13660fbc045972b03a63fe4873831b028634cc3d88dc91ab62fcc294819488cf3b7c7a4803709d602947a8849f1e020ce43a884658dc23d5222bcf6901fe5d447b2883710de0e621c8cead1d5e030c75b80ff07223acc1d494ab07310ce6124861d0cda4d9c239433185f201f465842e5812e00ec02e84ab2eea0df2168d225237e3fdc918906f2176127c05294892a5a5cb48a481731e7e0134882811f00960b42021c0970d624dbcaa6818b0c020034021828129865dac1a186e105721aa435582b11e2e0b7c1fa85b10662590413b82e5064642a40b590f286471d4430e8c2885cb42340b590d48573026c2c481792cb9078e9b7954d0086530cbb582b1214641448e1912b1e2e105c8b541519ff63fd475d84a5023e3db40258545051e01341728fb71f1e0b5c1d482d11f460ad437181c9098a0d245408d4f1af60ecc40940df806e030c0cd80df108e20cc45884730c2e18747d18261056a4ec410f811d28c9037e061814b02a205ac1d382b9009900160b48177031a10847c7804d000a4ce44238833086e037c19a811d27623e8a0e5ce1100ba3fec7b68f7f0b0617bc2a2828f009a0b947db8f8f02d6105c7d1803f04c20ad49d886e303960edca188349267e270c19c821e8397151413082b52762072c0df81e324ea0c8c2228932832b01747fd86b1058e0b5c7db86e3051e513c0ca92d91ffe0d247fc801303d650dc7d187b1136618748738dd92f0e36fa210c16902ee3e3c061819b015a4ce217dc6e10c02160c2a2933f079e4c1c0bc422185f6175210bc1910dca3f2c7e88f671f8e1b9424c82168243061c210407f89d600dc7d0861d049211cc45a880d0cda1d443708ff280db00fc04e92d903ca0aac090820d05fa4e24036822106c6519c9fe807f2e7d0b8630e824911f611ca010cfef1fd21ac42c18545051e1b8417c82e100423fcc01f8751076e28ac0468d2488a71514147846b1ed111362a2828f1fc211347df80e91f2910ce2468c9a84c7110c79b845104c6414c85391d501ae0fb4aea80370865098e052952d0dca489491890bb2292098c79f44519fee113e3728fcc8887110c22794c3086246d2227c443088f3f9c3728fc68887110ca6184470862470a223d4c3014a10c48518055237a44ac1318f18888704e421d8fc91fa23d9c10bc6332baa22fc48482171f9e1b8435a87b107e9085e2c180d9042e3ec221dc43b0dca3fea21dc6e5087510feaea833f1ee510ee31981390d623db47bf8ff5097657542758037117222bc239861d1f460ad43718349039236bc10b92cb2dd2513c7db44339172187445784728863222426093928857047c11a436781320d9a211d6811c1110861f792d4882f187420b441b866a10da209c5f52a2d0f9e2c483e6881f026401f81e505ce)) (q (ReplayFast.packedGroup 6 0x58427b80f6829b35b45d240b5a4ee210c05a8353029905be300858326d60bea0b0d2e52c8203e20a8cdc31e59050e0d8822e827300c4025824728b1043e01984a304bd02cea94938702fe1624a47977d014e004415194c12a56232caae40798dc20fd2020c5eb112d008614f9272800b001401080b30dba489483786df237e015479f8079217601040c1810f02334fec412886b1b0a44fc8c5410f814a452207ec387220902ce0108ff70dba001203cc4a100f1010e9de88970e664b3c03b4021800a010c24880212726222407e8889092253c40c5948b29861ac4059810f27f62094415886b1212128474291470db60d0c6c2922d244e462437783c10c62122a087c4a1237902ce0c5948b298622243588def1e323bf436d834305a63d1c0598f4081fb3b3c250906c8043010c00286dd004101f616982d71f6100867fa802109423aea027d2970401010e0028043009e1b7403e40ef9db23bac78581a31e4101f6961807c80ff078448e8f4680fb01fc810818b26de5534a458011053240dca6186db2e5a0ac48289077009a01f4822800b08960cd481580c982d60ffa03fc18b00fe012ca61948b019246f485193cb102e49dc05880df858e0ab2065d08907324262064c855211e01e48a3407f831601fc7a094c329161b6c78c8efd1e8e0b4c059c7b1044a58cc786407f9bde062c35894c30686522c2a286db1e323cbc77e804d1e8e0b4c15080ee809f001436e804e80ef08842eb405d831a1eacb82404f800a013c7b680431d76012c7fa8e1100ba3fe436f8fc925320b4c42a88271f4622ecab18fe702de3e3c05980738db63ffa02ec1871eda010c75d85ef00661b7c7e4964b10aa21ac7d1854502e23e3c7068e11009a0e647db82ab0719013e00280431d763fd47bf811f005e1b7c7b6804b1f9219840394043804200b625b939280431b7c02a4005804200b40218005248212847a84005800a00840168043009e4b0c37284a300b9013e8069001094a3afa021c02d00420014358804325860b9479b4043a01a127c800402d80420014358802d00864b0c03b907f219649047a8811f005e012c027881724ee4a6405891d5058e08dc949944e80ef4b0c27e86e500ba01dc811905320f2047c12692c915b603f458e407780ba01dc38183eb10aa0a64962909080ef017427e90a72392035c08f8adb282e4b1c1f69219163901762338f1a80873dc48068ebf0dca01747e6402d80420014358802d2586089cbba82e502d20624021907f243a432c920911700a6030c2b9924f0bee13f42758037172601dc8ea929b104a209c03d88bb0a6d01de035890728ae06a2021c005005a56c411381890d624b0c172802109fa54b402190b5242a41ac8db84eb05a62d2c15882f88087008431982632666417c10582b1208d00b600280211ee2403401697251fd64ccc227402d80424004002802d095610b2016c021201a3dc47f5933308a100860028021031600b4aa6936f001a4b0c04b86010d6210c4140808106865dac15c86e10d560ac416f97050b6216140a284ff2c821bdc39d81ff158a192c247810f03f20752016d2c305fe020402184308043001401086e5005a3dd47e8900500fe01dc06f407f9c3e40140c3807f1d86012c9fd8855104a209c202886b103622ec02280330cce01cc122811d019205bc7ca832f14aa47b47f083991f7d03267618e1f200a18047f784c108fa2284ab186310a0a14bc8098a79063501fe0c386010d62595496a8fef2536209c45d847b2a4a14148098583267e07d42ea402d805a01dc24f84a31d7901deb2a8138805b1b9430086b1005a01dc03f80c91ede3aac12686e11ef21d440658f730bc21ec423492b7257628540e883e0819737ec0c385832a2a4cfcb20817909062a02064c02d00ba0b4c0c386011d7a37940648eb102de3abc9c986e11d8e1d4423b80ca81930b4c12483f700721874759828f01b23b042c48eaf28fa066c41294b7115e0a8423988cf1d6d01fe372802d030e3f2c7b38eb51c0a18049c986e105720fd47c5875108d63f3c2f0821a80ef01dc03f8eab2dfa3daa03fd33300ba3ae203bcf671f8e3ad4aea91eb11823e74416927b29360b1c240402d830e180401e965525aa04cc11d8449019207540cc8439005a01dc7b78dfb1ed61b8417d92bb1ef214647b987510a122e7203bc133007a0b4c99994a12c063824415829910f20c441228249266a4ff41038fa0805b595410b4021800a01dc010802d00fe3af4251900480ff00b403f80df89423b0a03fc49f005b00b47ba8fd11f0a4014761807980960bc49fd402d805a3dbc7b38f5f1d56047c017824d00f2206440e88af11a213ac239861d1ec637ec30086e105723de47b0875108ae153c2a285e11ee500b60168ebd1f020fac7e5402d805a037c03f8eac81bf00b41f584eb0b4a379416986010dc20ae47638eaf0ea20ce475883910a8a032e76080b38bc20852016c02d1ef501fe2d2825e805b3ad402593cb005e13ac40c8817115e49dc23980b10c3a0b1c16b84811f39008603b80052caa00847ba8fd11f0a04e4b2a8fef2536209c45d90052a4a11348094021800a595403b81392caa180435880211bf23dbc7b38f5f1bf63dac319803709d60b847b1806d08a63d9421f93d32d4d0086b2a80211f964ccc7f44021acaa180435880b31f8e) (ReplayFast.packedGroup 6 0x1343c787ab05860e9c2d680bb2cd10d161a286e51f3a00747d293911d621b740ca8fad021e10121a2c6e5032a0d0c1a8834527223c021a2d15f068a44ba1a8c19506a2458c1a988891e090d4ebb5913d0686064484b85fb0156048c86e821b06bd0d460ca834311120d448988ef7235a1b7489484050dc2520c1fa4351911206541a180ab2b0e5dac36e8405021e3be477d821b092a0d26319820b1de90d1608786dd08090d0e00e80ab000a455a19cc58d0efa08ba198ceb3021e3efa18dcec7021e1d6a189c7032cf63f5c1508fa085f7065480342f585e23f2213ec33504f90bce437882b27f50bc616993fb28fa015477642e5a9160ac434a8c1d05c32814a3486ae838f4e6c0e3871085b3127420042d1832a3ff47e493fb25360ace75d8283a93e3f9a056d40102960b1c056427d9f4602ac7e482d3048e2c541fd8b4484cf125420042638bf6576a00bd2c1002e500c960860f04a1093e0ca8f2a84773d4c7a88f011e360fdc787422b80aa3d12112cac504d1085e370804c82df41bc0b782ff012a3cfc7fb82dd2316085c90580512dae0a0c8829149258642ec1c385690099085e9018ff7270e42ec88282dd2316241c8a481a303fb5cb4026416f82de5cb47fb41bd90523fe205fc099017d05be2868125229205bc02680551fee46fc79f920b2dae4b0c123849b00a2441421590ba82df45240268ff72dae4b0c16c91052176068c8c54161a5863fda095c0632aea53cc49491d903f23f12092d06d02433fd40528ff5244a451caa6972d2dae4b0c158804d220642e40d1918882270114159805f024903de9db8d1d1a12267c3eb8ce0805b066c01640d3acc23d2c1248efe81935d14bb883450255031e9c88054816309f4127406da45e44143c78f3e80734034afa8fa6805b128c424401d803a00b40258195044a128401982d100720344961900f1f5a3f4c123963b2a763f0440b828f24ee52441d7403985a200b400e81fd01621b74036802d03fa148c2188038816301ac0fe8195044a02ac86691d7201e047c10d826280db07f4016806b032a148c05586010dba00e404b818b2a9a5dac9b7821b06be1b8435086ab001a0204ab485b10b0a13fc37b834304c2123c325837506de06f4a114039806612840258195044a3eb47c3901909d6492c30e93da803b00b40fe8195044a02ac052900f0dca3f4c01c8f87030e007437082f904d61b7480e8523203205843a88b5080731284052804b032a08949e5881724ee575c23780b0805b0654112806d25863b14168806d007a04cc0fe9725018e4b0c0ca8225201e3eb47f88fd30c02061c016816f047600e4370901901ee1874274826708e5031e03692c3032a0894762813303fa5c949618195044a148c055900f1c463fc4300818725aa0484370821703aa0bec7e9901d05f209ac9e390150bc214246a9406d832a089429182d100da3d4c27e90cd09d6403c112819523ae02ac33b82f9076a2d2a036c06d05a2065411280c71dc63b1411281951e3a3c140fe860101565534bb5821b0dc20a641af8f2b1e263d7477983350592112c06440c7911207f4b2a8195044a3e1c7d68ff100a6124c1158fe3018e3e5c061838702d63f04069828f2029031e1128889032a3eb47c3822b1fc60cd40fe96551fe2124c300852302ee1624a648113015e58d480a80c70a1212dc6b4422b911207f4b2a86dd05c101b61688195044a0294036900e83a318043d582bf2cc60634b72970529d208aa036c1fd0c0202940ca82250a4602ac7118e211d8a3f4cb2a86dd00da406417c8fc104d60b847f180c70dc2103480e81d11f2e1d441d48a2b028a3522063c225032a08ec06381fc85c308940ca823b03fa1514063c6e1018d0b4637281fc818f065411290151f0e406480e8ff109d61d4406341fd844a06540fe90c125863ff20fec225032a48cc112819505a23d147fe85232456047c02594c303164714a45914f279607f440b919124ee1a54158913f0162004c9c742d1832a08941e942b9a01a18747d342b58e661372156c61d049233da151c41d07960fa2130c1f909c2146c930836506e2135a0e6c03b044e09840e6951a828b5adc0a2822e8507241c8df428196422c9c29c852d0a8e2c7458f94fd15a909ee02a8f1884e701547a040d78a4613f41fa80d72b6d099e45a88ad101a22dcb418fa90756405a063d683290a152a021c5830dc2010a04dc5890136036411784ed018d098e7a9915f03fa4672130c4ab282908f62c1823c808717ac021423d8bd601043d1823d00ed07f602581fc84bf1464133972a83fb091c94181fc847b4ef413d80408477124c24f9222846f423c0f09098844b148c0558004841f5c842769778816b210c99880b4803b011404e869505561fd496c81e5041e10f410686270c5a0bf4b4e821d06ee0d8c11e8313003a08ba110c2d3040d086eb96869505624a240539413052a1b740b990db275a0866b1583d8842f1a5415581e5091a5a7407f4215a68a0f3a103d6611625080634a842480eb00c403a41ff80720b820fac039067107a605281f083c7126417941d3805e52ea0e8c03f076d0586956816083970aacaa041c98d360a0a0a9c70702a506a60f4947e81070d8c041401f900a48b200ac01f00290656369800882df04cc0c3816f1249060e163853082e318cc33540f78a46)))) (q (q (q (ReplayFast.packedGroup 6 0x5974a6587a50f3e28142778059016209c403680791d6e3b0c75682a10c3a0cd464d86ad198901e603b81ef027221549fd811d0922209c4a088bb28de57f418984971fdd01b67f18ec51f0e407480c82a1066a128c2b740598dba0082027c0210dba013c7e7807700424e4475a8031009606547e98fcd010238143028fd100da0834b9f82630e161bdc382807909d23e2c30e84a31f62066c23982af00b2071a036c021272201dc0f782710162013c7e78eb51f9a06547e98605015605ec78b8f7b066a048c7c5965d0f3e4c3c50283f50f62332a029c2e11935009617c8024809f3f340ca8fd300424e4403b81ef01561b742a2828f016209c478b807d05f20bbc012c2c51931008603b804f004a3fdc0ca8ffd00423f2400e8ff505a220944358d85011d00960ca8ffd00423f24169801d1fea38447068ff703de3fe40128f8f05ea20944358d851f6e17fc06397711d763dfc6dd804b02721084026811d074a5464a2283d4804b3fdc2c4801d1fea00840ca8ffd03de17fc063977102ee576c75d8f7f015e09f402640219fee00747fa81951ffa07bc2ff86e31ffe00840cc81d71efe00947fc819b0f623e3c36f858902ee5974aed8ffb015e4c3c353804d0c3a35c2012c02103321b8c7fb801d1fea17fc7068195004a05dcb2e94cb04ae0334a4a82430bb6155cb0c4025803a3fd401081991fee07bc0eb8f7f0a8a013419a805306da00d47088e0d1f1e030c1c38fb700da00940ef81eb1006054c388882f0f2a0f4421b406d8d2a0a940d485ff05220b6cabe40218dc63fdc0ca8ffd00da151402680530042023e1478fb680a700747fa804b00a60aca036cff91fee00747fa85ff1c2206547fe8e0d1ffe1ec404e8fb70d2a0a940d48223011e01b40bb965d299607240d387a509de09940e3409d9fee00747fa81951ffa0964102804d12165c1c41692af1d75023e7fc8f8f032a3ff47ff87b11fee00747fa85ff1c2238340f780ab0d2a0a94111806d268a023c026817b1efe0d3401a80c302d60cd499c80b5015a30ec422882f0096014c0df88d701c63aec7f385c509d212bcacb408f813a4f7410697072c4e07ac023808e80db1a5415281a90bfe384470681ef03ae3dfc036818d08ba589cb6f406d83de013419a82e11925013e03b8195009e48cc00e922500da462c05d91bf018e36141798f3e8177013c036918b2a5a15a496194891e7e013485d8173009603f2036c06d0ad252240b981e880db1a541588195009e48cc00e922503de02ac8df80c705a63cfcae982472176032c88280c300da062402680bb06020a8468f83fb193501b60ca9233237e3cfc42a8491003a4894055811900260a4414a810f092e436c1d3923124160bf403685131cd5032e02791bf003a48940638f3f048e02ac15895d30d2a065491981ef02e605f408c804d0176004c18082a10865013e0c5840303fa530c0ca804f238a08ac8c881910542012c018824703c2430419a81fb23022162027c18b298602ac06f80cb04f645ac025804e81970644444818b29860a84065807f0277091caf7407f80fe3c32065c0ab000a17fc3cf844129665974274807b104a04ea03dc07b10d6361406590e1006a106a09dd3fb05e23d0205dd469140a0dea03bc077017604ea132c31d2e1504ee09d80a51fee00747fa80ff1c223834132413b814a00747fa8ff71c22383409d804d04cb0af4106c5ff085104ee0558195041a02947db8ffd05ae3fdc00e8ff502763fe41328fff0f3e17f41e1965d1efe36ec7c742659f9206547fe801d1fea1ec413680c71d7504ee0528fb7041a3f2414e83c9003a3fd47fb836d04ce3fec19786db1ffe04ec75d804b07e104ee25c8265027649e431492951e45099e00e8ff5032a3ff40878ebb04ce0a0a106c0a51f6e1b7c7fd80a51fee00747fa86e31ffe06547fe82d704ce3f9c3268ebb00964664ae49439059a3fe205dc077014a02ea0cfc19f070102ee00e80ab0176060e00282fa8177065405d900f0dca1b747e6900d021e4e4475f40bba7221b940c180bb1d6a1b8436e8ec7041a561c75c42bd8e161bdc31386fe841b3b0c3198a2f04ce22fc1988909051e1bbc7604183832a02ec9c88ec48177065405d86e51fa61b740ca80bb2032128c019824d041a1a54155818325a508360ca9019049a09ac29840bb8bf6065405580bb065e050c15e86dd1c3a387c37086e5041a0afc263966907110af6055819501760cbc0a1879f0f561b9436e820d80963f447df901b1fc2112c14e841082871a5415592d30fea0794372846c8177065405580bb0d2a0aac96987f52a3e10f4372838f041a0bf40c2837706c6102431685be8177194c03580bb06621b947d840bb81761b94087807985ae012c7e795e900f102ee3298195002e1b9408782d91f8d005e253801680ef02ec0a180771f4e1b7414784051f360cec15e8eb0867700747d281951f5a527c1338fa0857b00747d281951f5a3e9c251958708023e8203bc0bb057a050a020c5830be2578c0c591390082154c2b583df00ed0af604b82bd032a17c4ac686dd0dca1014040833b012e160c0c5936b27190af600e9153057a0d0a19dd12f22be043c78041438176390c7228fa3003a451c19d9148817700741a28fa32296451c8a480970bfe062c4448efd0322423c05d90d70b12050a05dc1230186) (ReplayFast.packedGroup 6 0x578cb33978b212a0bdc13485610825009e0319753125253cc34a82b1063e4a2417382e9052a029c0ab8101023650d4b448566800f4e649bb8057044e56c401d80972a224b0c0df81ab01160ec4143828b0659000e020803900fa000c003923123160fdc2869148800f000c02c805705fe1ac49cc83b12ea65ac417b823f2b7e001c02d8b3d0dc2009c319841880b71aa435882ff2732015cba982f7047e56fc1b183b10dc2009c20c8633164a2eb43318665176a2e2425a90e6804f10148cd925706fe51dc9274007a73208fc11c836b06ee015cba99377013200fc04981850056001c046815b09ca4cd40674007807e0dac1bb821d05121a7439c80e5045e512c2ac400380b2026435886770d2a000cae282af045a224c047937727321b841178027000e1fd402d840f07fa1d1c0328e9a800f0bfc8068fa7057240441248b3b16221a9ca40868301a9000e34a805900061fd404c80768007016433b8ff71f4e40349cc82c70c3a0924186887510e6216c45b928700063f7400383352cbe3e0cb928fea80b3007483f809d208e0fdc81c805905823dc202cc01d00b1027600e809c80fb007403e86dd20dd027633b8f7080fb010401c86dd003a05bc25c80572dee452403e8245011e38d48c5408f8cee3fda03ed3971fed01e600e8f70808300e4020807d1e1e0b2c187887510d6361403c8f0080fb3cfc17f80791e0201f475f4079814a3afa020c08f1e4a010415f80788083023c792803905fe3c0479f804105863afa047cf3f0896119203ec2b100831b7490c8302807300e4020807d1e020a8475f972d1e4901f614c8079a58a3afa020c3070082015c04c82990d6256c47fb8e171c324ddc9cc86dd2ea6403403c803f062a12ac7f596e90c662c941d896a503ca045203cc299060e0104ad88ff70dba403404c82ff0d6214f41e682b90d2a1b8411781752722027c09590012016078c7f54077a6ee0574117405b936e1de4ac58099007e015c0f2802b25b21fd434a829726ee1b841178337292a3a6c27285950b8e1d1c2bf4041803a0a6402c4039803a0a6401c804100b356c47b84041853256c402b80990d62385c70c8ff70dba4ddc9cc975300820ec41198695045e0164b5281110ee501667fb82ff057209bca4086e107462ddc80886a7004e0352020c057053256c47fb97531c324e649bb86dd1c2e026417f804116321b8480880590a7a0ae434a8b23045e1a9c3928027069d016601f805b02be022a020c0570d6256c436e93991c2e3864ba9900d04923e9c01f808b2bb23facb748633025e2de201ccf3f05320bfc3588ebf0dba4b1411d926f04e2029c9448b190d2a0c7c1148294805b02cc2fd952902fe58dc1af402589961a44349869f2dfd00860d884ce803b00b401280210156007435880050bf600e413c94c32e5a01040c5835f0dc20164036856b09a901b6aa6818b2269016610a81d4809f1aa4aa64043ad1e1a94a234039804a00b4bb58021015601dc0f7801d000a17ec36e804b06be561c0c886b10072530c17c8271008645c478491eb22d1010e0f7822101de5d5c788401d807200b4010802500ee07bc021801d032a17ecbb581910dba012c789917f06be427402090e50246467a025d76b05621a5494480a70d7a0a540bf8219284100760ca8043004a008403b81ef003a02ac0259196808700b40128021003a09e4027976b032206548fb94c30c02062c8e7835f0086444c0aa9246809f00b401085fb004a065413c803900ee07bc055976b0322561c36e835f2986010417c806d00b2013c8688155215501661388f1700b2093a036c271015609e417c90f51de601661648206809f05ac06182551e7205b47ab4039805a2224012402d8042013c9c8804f032a00b4012802100ee07bc0558f5300961b748d680391e1e3d440e78f32809f00740558195000a490a016c06b004a008403b81ef015600b402581950dca467436e82f923ae0b24138820680970654025402d804a008403b81ef01561ac4016804b8dca086a016c02d00730094010807725861b94b9690a70dba45bc78b841723a900b6055800500d6008403b885527f620944358d85005a46b436e9186805b0bfc03b81ef0042009435880ab0435009601086e5003a02ac0c180210dba0084012803904c615149c8819500ee07bc058804b1d8a40647cb9015006200b2025c0250072063401086050f5616b4266807703de4e449ee804704c6151402781950156012c7618ec12eae3ae437084a706fa0c6c1de837f0661012e02782d300424e4403b81ef04e202c40128039031a18143d585ad099a5cfc2a2819527f620ac370887906360b7c18880f708921f741f04039809e00849c8819500ee07bc8078ebf00964fec413881b0dba00e2012c04f00424e440ca807703de009480783cd02763afa012c05900da01dc0f780ab02f6013c0109391032a02c413880791fc63b147c38f970542048c80a828f04d6009203cc06d009e065403b81ef05a601e442a93fb09222094413886b1176361403e8fe11f661c0c18982992b8e051ca85407d809e0b4c03c8021272201dc0f78271016201b4055817b032a0a8438180251f0a3e541478123202501e6010939100ee07bc13880b100da02ac0bd804f032a3adc1508025051e0eb2036c07703de02ac0bd804f00424e4430281952b6a)) (q (ReplayFast.packedGroup 6 0x14c37a87050d2602441d9972d009a3c9c0528253045e164c3bf80af07b21abc15d8217032a1b7478b8f2d000e09c42ae807923fa1ec468880b3044a2b1431294f30ca2346c32a8d168167338c68e87dd135a342c68d86050ec502be029972d009a029436e962a8123014c38286f50e121c1c37e80970525014e0298091044502b633f827081231b94029888900a6000cbb586e11e5a0a3410080a5015a4dc49c0954d272618040c5800d032a1b74aab94d70d564aac27d855d0b6208941b1809105a902b6af0800280a7014c34a868f03fa5cb405686e51e2e029489b91fd22f20fdc8fd40ad8dba07f2054d4d70f92029e22280bc813b440488c91172906446a046cf3b1e0e073c78a405380a607f2002c063000901e6202917d06fe4812029c1952e5a001c8fe802d22f23c9405291370dca03d478b402d812e08bc1589289052a08040ac80a6800f001c0014011a3ae46dc89791d523d63c6a005c0411ea50016b6c848e80070654002800303160462002c02d00060044110800b01a20014a45972d06ba577437481dd09a6181406e811a805b000c01681eb2ed60462016c003014a033400583c9066a014c09782bb005a2cbc091402d8006001405281f1005a0462029c003014a03340088221048e0bfc0058335000a01e458a40118016000c00295b1044e54b433b829905820b0c0b48195025e048c06681eb006a0cd40f0808d013a014c00883a701c609240fd885f113a0fcc22586e10255027622480032b620b0c0ca81eb00160b0406683350cee048c1138169053200ec04e8617020e217c44e83f307520464a4781e8813b000c002800b2b620b0416181952a5a04bc04681eb019a556436e80e2811b033411395b101a251a437496ab03ee12d425b811b01c613ac15640538022038c5ae86ad0151004636e80048017065400181190322054a002c0090229000e02986e5011a027400280032ed602ea002c09d0022001416580ae8007000c0028053013a0234358801105f2002cad880ad015f5dac0c640ad848e0a6c03c8c98813b0234008800b000a55340d380bb031a0a841658003000a0044046800b2a9a02ec12386b105f23264029800b2b6201e4046c00b258901f604b8099002d019604a807c8063338c3e78ce08023014c35880a50435000e00580052a9a000a002c005014a05fa002c0530dba1ac40f780530022002cad8820704e206a412580310c3a128c07783c100ca129c0024065ab8e122c3aa8ce8806356c48f582068023043c00595b1040e014cb9680a71e2e05cc0ea83470dba06a2005c0530062002c10381cd11120192005c2c1006205fc02982b10586002c07791ad0009002e9618205021e3c5c028838703aa4f9c008800b042900c602992c305820ac41618299000a1b749c891ad011a027401880e5020247ac07e403183c23614436885d250e035c0aa8031048e0cd4116409d82fa05dc2028325019502360bd819b0222073c08940798dba09c2033c11d07b5014e05a94c3016a01f405780b304321ac405680a501aa091c00285ff032204ec03395db2ae60f9c0d8804d09de13cc3ca82a1066a03d40c482b1038e0fec02940678316064406f86b103925cb409d80ad00fa02bc05280d5048e013419a816b05ca027417c8c050e4e30b200bc079011a06540ba80052722057c37280cf011a06540ba8005048605b4251815b0dc205740a18183002e129c09c87b100ce055c17c82cb143a0b7c6a84067871e0aac033848a8287090c0b6819502ea0934067808d094659ec3198325117e055c40694dd0285033e04686e5019e090c0b640cf82b601e406782490c3a08cc0c18495011a06540ba8633039e055c334828f11ee04e437088c3047508ce03c82332b0e0232121c6dd011908ee35a87b102b908ce002819502e908b614f83be841f1b6c7fd4193857a083c0c9862d052508aeb408e78845302641284223aed60132092c5ed1fed007600e812482df00740b74221803a3b4a10cc01d1c61068600e81a0842b00748294207803a3b32102c01d203d07ae00e906483d3007481641d5803a40a20e4c01d205506a600e9054834f007482f419b803a41020c6c01d208d062600e9044830700747b5417f803a40c20bec01d205d05ee00e903282ef00747644175803a3dda0b6c01d1ee9057e00e8eaa82bb00747bc415b803a3d9a0abc01d1ec9055600e902482a70074813413b803a408209cc01d1ee504be00e9056825700748434123803a412a08dc01d20f5046600e9080822b007483a4113803a416a088c01d20c5043e00e903e8203007482440fd803a410a07bc01d210503be00e904e81cb007476540e3803a421206bc01d1da1035600e9036819f00747b140cd803a40f2065c01d206902ee00e9038816b007483740b3803a38ba057c01d1d9d02b600e9050815701f404a8054813b07bc60e80af140a51a4b344093834643aa047c2a11f4501f603e8054811b00747b6407d803a54b47b64077ae6611ca02dc62b022501660a081db03aa116c0cb4041803a000c020805920a646fc02d91c90dba475424f80772cda1b84b0380d680ef46fc2558065803a414c8df86dd0d625b4c9cc96e9236e016c8e493770dc251dc1fa8d2d23a60c146e3405ba72246fa02cc01d00820254a968f708083000c78d86e51e7d00e60d7809f0bee) (ReplayFast.packedGroup 6 0x16142c3809f2cc6131c6f295a2813f005c0018eb0802f025c36e80bf016a07bc04b801700ba1b94138819500521804b9f84e90b0e1eac00c80030dc24e4c05480db09223b0c7628ec101623b1c0fa87b11a3a1f641844017802e000c75b409780063aea00bc003002e3aec04c81ef00063b0c30e80190dca00a40ca827101620a8437080031d8a3b0476382df0f6232a43548d1080a71ec405d403980721e7c4c94049840606d421e80bc80533ad4001c02900f61b940018f1a805b001c1e48695063e00b42c9809e800700a403d86e50006029477b8007079206441468ed7013e3ba4784816b01860ea41c381e1053e012495580b9058e06640a4827e8097595c78b4029814a00a402980971dfa57ac202954f0922561c77d8007032a012c1a48f04812f00a40528f0080a7029401482ff1e0202d40528efd000e0f24146809f006900a605f82ff016a00a4029807b04f200d6370800707920064aa6939303161b740ca86ab09825c1413080048053001c1e480b5012e032c0c880350dc20a3404f8ee71daa3c540b580192a9a4e049c98601031600a435585b101b609da04fc0070792027c18f40cb801602d40938f0e80a7001c02980bf832a002a029c07b0dba09e41e481ef0dc206441469587032a014c22580cb07520784150828510da217494380bf1dc1032e7758ef1039e3bca05fc33502d60ea41dc889a813f0ac4944814681230534add401980320166001801680730db40408583045e067c1c54019835e065405f808101aa17dc04894bf019606e4b33889f0032003406e809f007247a40a0805903b6115406f4039813e033c06a80bf032a00e204fc0d5017e027a06fc0fb01aa599c0dc85f72aea02fc0d784d50a3a425206ec0d5297e0034b3380bf032a4a8c18b82b10071035605f81950132035419c80a681ab059c04940bf810217e40d780d5017e05bc06e889f2aea55fca7e85ec817f03740d785f9113e144c05f94fd2afd02fe06780dd0a26148c06a80bf0bf21f2ca3b81af0b66037c36d853f04e212fcaa18ced190e339c67285e511ca238c98088511b5a0d5c1ac81a081bf033c06e85130a46035405f81af0bf21f2ca3b85b30abe1d7c2b1853f04e2550c6438bc519ce339408185e511ca238c41e885104ba0684661835725ce0ada06ec1af0bf2227cabf80d5035e17e4a66816f0bb61eec44f813100c252fa06ac1af0bf2227caba81b92cce55fc06a94d1088a037c2ed40d58bf206bc44f978b2afe04c42fc957528ee067205fc1af0bf2227c05f80d52aea5e2c0dc80812afe4d840ec80df2c161bac06e40df8b1613542b093aa81bb52fc00d800d0032599c0dc81af2f1602440ca809902620bdc19092a5021a4e141cb821d2dea0a9ca84819681ab020406a80bf2aea53f40d785f9113e55fa06ac0a50249033e04082e2817f06bc2fc889f28ee53342ed87bb019e0204a5f8019001a018c030805f017e03540ce816e81ab04c49ac40cf81aa033ca5f40d7857e1b6cad1812881ab17e40d794cd0dd60204171816e819f17e40d785d70bb61eec067858b0b1a2b44a669523113e0654b33805f00c2006c00682f701aa0a54b35832b2b460cf206ac2a701021fbcabf81d901da065a067c061001a065448392a32cce0aa417b4037a02e03dc06e83f501aa459401b8f5901ae496c12580cf21a600bc16e85692dae4684796911d03c20a7c0b5833503f60ee442c40dda02e033c86980f72dae447406e816b000d037680b800701aa459406b925b0c3a033c86980f7202e5b5c88e80c30542082406e84eb2491037606790d301ee405cb6b911d018648e406a9165006e3d6406b925b049600bc8d6922100a218748f5880b24ba049c8d040d78dba48e201bc03722ca03560529016806f48e407b80cf21a6035c25a924909d61b7492d80d52442125401b809507ea187423988b510c20594003901681af48e407b83150076405a06ad239039a405a067d0170322494a018c0310fba1f5c68e40af8bc21ec405740cd813205e42d440b38f6202ca057c491015d032ea8494950b1d02ee3198dcc816b000c0af40b38a1222f419f40a78f8606ec05340af9756134c5c740ad894e5d1a049c07b1fed019613980651e810246694939280ff5e2c05e826903b101ee9618035814a00d202ac0c3006e053cba84035815a024401a91212292001c04690d7075205ac004914f2a9a530c14c912b08f253ea01ac09100aa462c05680070122023402a90e102d600248c8833500060f249b8818b2a9a2224a61800d1e1a45ac12380352326591c36d86e904e2301a01ac299018605ac01a833508961aac03f843700f620bc43a884306164ffc0a5407f89d213ac2d885ff024101560568035000e0cd4048808d0012015444494c3012601fc88580011e8901fe0f0829f251a21b442e81fb0a7e091c36d807e80ab02b4004800700aa46fc0018007011a02441e482bb291a00349eb89ef26b6441202ac035066a0bfc02a8f3f048e08b442c92a11b0a48ca056c091011a001c84c82372112423c9b2829f10da217405690a3250e42fc85d80912132002486080ad2146000caf086db217a0dfc86140ada98642ea048c0a50562000c16e8677011a001c1e4954d07b23cfc0569149237e091c1508b10811b5b5c00140799e06000a029cf5b011a3d72003c003012e))) (q (q (ReplayFast.packedGroup 6 0x53c0228601006a053c2238021000e00b4052817f0292068c09340758dc2011201ac829008a00d437081b880e7040c0808053022500d60398195006a044c01a9483020501ce01a807308a257ac0224073806a0432036c49709d6025a01ac03500cf1b740224043aeb2010a01ac06b032a0114370972d005a029400893930c024dbc0c5803500da00342b58125041a077201cc1950071016e08581d903ba046c09a92a503260184092401582ce075434a821880130054004807b1fcd00260048161030e019c00a821b00b606b42ff9745025a13d431d94c7065207c202dc1870322019c05580030032018c00e808106f201dc03a812103420b1c0d584a100b601ca03ad42b0a365624270816680b7019c00a821b00b6031406c804d17be023c2259709061e4f2443a887709f2216c40d80751f4501de0c8810e80e74b0c039806782c2019c96180151fcd019e03384f5030e591c0ba40678156032a022c07b021d00560b0818700ee00540419646802b01dc0c38067008a006423a8175003a13d42ff8137025a5b3c69394c701e607c400a8679030901de0c8818700ce01140558003003211d4291849b04be12f403b800901ae180c27884f90a46061c0c694710f3e24dc2c3804d03960f141ee8341121a088c2954077830e591c10e40678156000c23a8161030e0644054801d044a558c45c88c1115e2084078807709d2019c07c407788ea00240558003006601dc7d180d70c3a083a078c47502c202a400e8191015612f400c82212c6a03c40eb86030db624f4295422580323fe2111d6151279088623a81610152061cb23801d043b06440ebc00901af02ac00180191ff23ff40e18ffe8153061c00c84f50bfe04dcba281d727ba16ac09087b90c11020e27a801c806300c41f040598152016203ec08301ad0016041800500b1005e03e80168093012402c40a7814e016210dc22b00b1086604184fb00b102b605680588023020c008407f810601fc02c409f80fa027a01ac059010600d2066c0cd00b1085e03e8338842b0c1402c405b80b60162063c083018d009e0138058808701f402140c981060322106c0830449082e0418260828b01f40a24209859e0162103c42300b1081603e825084070eec02c420180fa0df20fec083290107ee03e82de83ef020cb6c80588047020c011400f80fa003a0fac47100b107ce1b380588183020c06041f180fa511a0f7c9a100b107ae03e832082c7058c02c41e9aa2601620f0c32700b10756176805882f301f40bc41cda6ba01620e4c51f00b1071e03e95688377020c93741b981060fd20dbd74700b106d6ba9805883673a9402c41b181065b6c02c41afad0201620d6c8f100b106ae04196b08353020c98b8058834f50b402c41a580fa0a4a0d0d29d00b1067eb3b8058833b53cc02c419b8106555a0cbd3e500b1064e8f48058831b22ac02c4189a6a201620c1c08321e10186030805880bf017c02c417f810643a20bec08323b505ee04191d282ef020c8e5417581060f520b9c08323bd05c604191c882df020c702416d810647720b3c07d045d059604190a882bf020c855415d8106473a0adc08305ed05660418f8a82af0b9c02c40b7816e01620aac08323a9054e1758058829f020c8db414d810646e20a5c083214105260419168828f020c8dd4143810609ba0a0c08304e9015e02b8058827f020c138413b81063e7209cc083225904be04191308257020c897412981064232093c083225100ae03e802a817b02f402c40b981720162092d2ab00b1048e0d28058824306ac02c411b835a016208cc0831f9d04560418fb08227020c7e9411181063dea087c0831f9104360418fca8207020c7e8406380c60162076d4df2cf502c605880ed020633d2083cd050a5e33fa081c52919f502ce059810317ea1f745eb41038f9e1f5c5ea41018482016207ed01d1fe60c947e140fb8f62345a07bc1712cf503d667e8d110b6a340a077c0ef179e2f0c1eb8bc081df2f445e58bc9178616d41b9842e816302c45e540ed8a7614bc67940b181622f1a072c05901060dd402f84fa81c7016403081f281bf01644ec92aa81bb03743ec87d30fbe366a06ec0dd0fae1f746f040dd9b2e1f3c6cc40d3a48240140c58059010649048028191218e0374146911123ea05ac8e6948b044e09c40698ae281bb4014bb5924081b701f415f819281ab01f4155819301fd033e2cc81bf11fd032e262809580b201f4ab3974729e624a40fc840a81071b94049807b01063f9c02c807b00323fe40048ffd012a000c37186df1ffe520c7fd408380fa016403d80191ff200247fe8e110102018c900892929e6020c2308199058e1b8c7ff87b10d724f9448285df0bc2236c7fa85c5062e00940a08505045e0774ab3848f0b3e19c4b3440bf80fa1f243be8434817724a402c40b580b2017c0d980b881672fc45f787d117a502c62928bc8815f06dc02c403980b201f411486910766160c2f5936b010200e204cc4ab0005025e2f0825a80bb1c2c37b84fe805317840594017827e0f1a001c097000602d2005c495080d000e0ca8099235a1b7437280292076124402e801700063b1475b8eb11d723b0c319820b1d6603fc00540998dc2026400c819505be000c00593931d8a3b1c76080af1d79027e15f82bd032608340e8405d8006025c05f805d0996) (ReplayFast.packedGroup 6 0xd408180f7042a016c7f695cb1fe5016e06493c10ea200da01ac00f09461ac402c86e10dba006c0808605006a3fac064874f2022402c029c63300ea1ec40298d171b2a0e6c08a40358c0a01d4358805901b21b8401a81e10202020403b858500c2081c7f68ff31efa069c09882090f620d9407f8fd70a423e84045805a80c301d425180c523d618cc30b83a501fe022c7d780fb1f51017e06c80190042003c35880590dc200d40f0801b0dba020470f90131fde406c0d387b103860d9408186050262403410480770b0a03fc7f08f850a425984045840500b74d8c19a8355199500d60a9811b0179006e0ce82c700c607a405d81af001e1ac436e80810dc246b408180950036180404b808f2cc2022c265858703f200d400286312596499c6b680b52cd6033c67c829900ba016c22496910615006e8d681030dc2018c007900b2022178403c400f832a1b7480780a9272603dc03b81010c02388c040802502ce161403081e1001e046c0908189041204c41a5852101fe51449b1804717b64da405b802a801f07843008081004a059c2c28587033e02e405e800d0036017c0a98193001e0824098966b26c61aa407081a480c318047118081272603dc01281670b0a1b8480e81fb0202406403a80e50a4201841b78361023607bc079807f0b3e00c2030cfc10c02388c040802502ce1614370901d00ee3e1c0cf8f97024e049403081a7041204c47f19363000206940c28fac824f059c072834b0dc21804040810d018207ac023809f030a08340f880308153403c30090150dba018c05d9587036a02fc054800503f2023a054d587020602ec090819d00c6406403a80a91f0e13ac09386310d2a00d2093d587094607fc04b8fac8153388c040819303c2040c0da8601030e4a9402d936125760e6c1c9901d002a03e42f080a90611045e7f5819f1f19045607180f282271b1c05f4111818206fc00140ed81da1352029c7b10c66014c3ef8dde821f051c0be80d302e6134c6e140ad833a02ec36286c1015a00d2086c36306c2056a085c0570249040e80080fd82163fd408184d50dba03f407b410b9fea040c26a810d1c26385404c80df1fd2034c0ca900702163ee400581cf1fb6027c7d2410b9fea040c26a80df01a602647f48057032a401c31986e100724024057828f2e72400a081c6011fe903f67fa86011fea018c36e80d301fa01d400c86e1012e400c04780b9033a065401c8fa50116132c01a81f92552187407a40fd8132025204bc0190c02067c0ca8097011d01ae03584c481ef01ac260404780d6011a079c06b0281022e035813e8007022c00140f1827a000a044c0890005021e043800281db12d40014085810a000a06fc4b70005036e258800281af04cc00140c7818e000a01dc03b000500f601e8002807f00fc001405780ae000a068c0fd0041033e2ce80ce80ab05ac02a40cd8032082a065c2a313f5032603a80f6818b01d407640b58e96080a01cc03903f502be33a80de809301240a240ab80ea4a3a054c59b0569029e19280208117015c04540658032019204dc0091efd02460d78e82810706bc7334075849a0082033c063091d009e0ca81f28043019c34f8021002202ec02280630106123c08b807500d606dc0cd84d30952019c26580270032146cb4d86f90b521a740aa81bb02e2187467b8d030a7614e45e68d011a1d008603a8011010606dc02284d30952019c2658027033a02ec03180150dc21a7c349836322aa439c01081c12e0a04aa041c067099600440ce8063047e0052033c067004e01d4008819d058e02ec0358045006a18c4abb80830136194c251813f012218741258ce91a1e19a423f84d311ee33f468188c30a5a1adc0ae4091808a1b8403a80270272004405d80350136194c0dc8751012a02442f080a68123011426980670c62009c04840a7803204ba04dc0110176009c01a8067002206743188027058e02ec0cc80450dba1b840b980d3037200640be87b10bc24f8c35d408380ce009c02286e11ad900d6031803480cf009c008819d0d82019a013c011008a129c0e68045002202b40fb958700ea1b74013845080eb004402291ad002201d404180a508a1020e0ca8063036a06740d78083012e542c0bc81c7000a0304350869d0709025e05d81af00c607e42c3848f000a080c0e5408f832a06bca8580cd000a0394a154083832a06bc2c480af016a542c066942b000901d602280110dba134c04a4067833a02ec03186c5006b123c0fc81c6804320040f681b8802301ac0338035014a0654010801080b3016434d877f02cd00e610b80a6806b1144010c0450dba0654022806b0042064408180750372111c24b816f0102044c080863323d6026c09d815901aa036c08a804b028a520c1d481191af200e42604021808a008401a86dd02c900d601081110296020c01a815e810747ac052812880f31ec40cb4077819204b43fd92d6806b1b4c0224021804200d400c817a806b00d4010807700f200640bb4079832a0114af5807902da05f48f5812f2bda046203cc039008901de010806b0a4601dc02280790462560a03cc18300f2046203bc021032a01dc061811f09d6148c0688033008a074cba88169009608f4b96811880ef00d408f8835103a0f6a01ac02100d601140a6814f2b0608c40a78045004200e40a64021806a)) (q (ReplayFast.packedGroup 6 0x1140818195033a025424884eb001e019c00286310d9200540ff8fa2801f02ec00d969b2971003600581950dba00640068fe701b6058c00d80d90361003608186dd0db6075a005c00b0dba0034007801c801b002c36e800d1fce125c0ca8ffd0db63ffc04080271ff21ec400b8045003e047401096b91a5a076a010c65317562e3c33e86750d0a1a245d98bb717762cac38b86350706091c1fc401f80161b740068fe7092e06547fe86db1ffe02040138ff90f62005c028809b005e01141ed881f102e242445b833311423edc282801f1f1e030c40181df00422e3c56f86110d0a07142bf4021832a01bc48d80ea803f0654b2e8123261e184200bc00b0dba003c2ff801c801f002c36e800d00323f9c0de809a801b002c00685df02c6141436e86db1ffe06547fe8045033a02ec16381990b963fe43d885c311ba242419986bb1f6e18c406c81f503f1003600581630a0a020436e86db1ffe06547fe8e110012067405d8039058e00340138025035a3fe431886730c761ec49f081f12d1e070406e400d80c606d405d819d032a07e40b380d902f2042434e86a1035203042d685a9043e08e407380470055002e001809b032a3ff40ba80090042002c0d78081001a17f401284cf1f1e003c00b8fb7000a03a42a9973f0099005e0ca8063036a06bc04085fd004a081405f80bb033a1e7c0ab812106d2069a00ac1670b0a161c0d7808100fa03fa007c063032a06c40db8201016a03fc023400d80d60252005c033032a003c7fe8ffb01563f9a001c00b00ae02e409080c7003200049c98099042a06d4085811301be18040cf86e1032a000c0718089010e4adc06080150b0a00342ac802900560c640ee859f019e07b400f400d8016015c0da810b000218040ca800301821b849c980df018e4adc04480e3048a00ec00c8113017202040c381dd03fa0e6c18c81e501aa1e9c3d586171c3603f400681b31d52078c048400d8bc201a2001c00b001a00f406b8002801b000400580c7001a005c06c858503c218040ca86e100324e4c04c821500ae06d408581130172020401494510062004c143800301e206fc0e295dd09ce0f940418e751e4e05447384031801a03640058057036a000430080c70b0a00a4a28819f017204842ac80170b0e1a5413c819500761b849c98099015e006410a810b0226037c01580852cd61aa435580350062406c07e81b900b602c2018c00b00ae02e40008601001a03642c3819f0d2a031c2c280292cd61aac00c939301be02640da810b0226085405786e1032a00ec13c801728a204842ac802b010a1aa401a85b1038200c40f680b3056e00dc0c7803f021e034c225853b0a5e364201fc0fd0a7614bc6dc86591b6d00de793804b006e09247cf403780a6034a01ac59d095a1ba401a80371e4e03f401f8053a40a370c8f2403f8bc20c8c3a882131b9d00de13b8105006e1d440c08c290cb236342a48d72806f404c2f08c1f0a123fba01ac0371e5a406c0dc805b03ce03bc07a8181020a19540834029ae7e59bc1d240178556079407f95ab03a100360008601032a002c02b80b90242042c0cf82190472003401f80030056035c0df8210801b00049c9800b00ae02640578601032a08641bb810b0472015406386e101be043487381b5033e005c00c8113001a014c0f68d311e5a01c41a6946b030e00d2006c00d00024e4c0058099032a031c37080df00760164014901b00b709247d74029803200a480982491f5100a601484051f7e0dfc80c40298492040c7d680291f41016600086010016065401d805704320ddc9c98099015e042c11c86a900aa031c37080df021a439c00c8215036a044c0dc810f0232111c03980a10bc2187409c405581021e9434f86a7073a05e2029c057036a067c00b810b032a043437080b90382071410697050006107cb34803d25c1003600580c70dc200049c980df021618040ca810d21ce00ec04c82810205002e000860100421b840ca86dd001e06440c5936f2a9a5dac003802d014a002c00686ab00920104b308125041a032a020c34d072e1052005c11507424eea000c0410a46014c02091ad032a1b84063805500420064961808d000e00b4052800122b6486c8f592508003194c04e800b219a4674000915e80170164074800b216901668c291eb2245015602080c700421b740ca800f24aa4b0c0468007005a432c88b80e92335010602a819500760104807405580aa4b0c0074055801e0294016808d00421b8402c801900aa445486c90e32116446c036837f220202b488c4055814a00b4003802100321b8402c805521924244867909b06fe06548664055894200cc275811f2ea2015441b83a910c2448c12382a1066a555411a403b80ae02e40da810b007600b408880a280b3016c0ca805880b7016c88790012586001c01680a5218a4654000915280b7023402940598082490a029c103001e031a01ac03d01ae000c07c80e3072a050a00dc1f90391003e00c802101021b7400780350036387c8098fbf05961b8480d837f27aa40342028901033e027c4358f9507323f8200dc00f09461ac436e801b02021b840fd80d100b20324053874f0ea23ef402986050205016604082071fda3ed43d8837f06663fac08b8fa11202027c43583991fad00d60108019001e1ac436e801b02021b8402c805f0946) (q (ReplayFast.packedGroup 2 0xb402486e1032a1b740c880a5000e02042fd958701da0044080808b2cc2013caa6818b26de1aac02080130196008c02140038016031c001800d001606540ba80190c06003c004963508c652e2004cffb02063f9c24c80650a12026c7fe8009097613ac6d18d9d00ba1922007c00d02ea180c00c8ffb0136) (ReplayFast.packedGroup 1 0x6000404980038006065401d800700f600b4bb586dd0dc20654aa6818b27261aacb8280cd000a03da003c07b2ed6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31225 : (runProg 6 (evenMask 217) (s31225,get4 s31225 0) p31225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h80 h98 h103 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3313,(R (R Z7016 u6 6) u46 46),(R u1 Z3 1)⟩,⟨Z908,Z4314,Z7723,Z908⟩,⟨Z1533,Z5072,Z1533,Z1533⟩,⟨(R u80 Z2476 80),(R Z6052 u6 6),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z177,Z3568,(R Z7161 u46 46),Z177⟩,⟨(R (R Z1065 u5 5) u53 53),Z4578,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1800,Z5191,Z1800,Z1800⟩,⟨Z2687,Z6598,Z2687,Z2687⟩⟩,⟨⟨Z512,Z3820,(R Z7364 u46 46),Z512⟩,⟨Z1202,(R (R Z4770 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2168 u98 98),Z5394,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2937 121),(R Z6800 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z707,Z4052,Z7587,Z707⟩,⟨(R u27 Z1396 27),(R (R Z4859 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2275,Z5675,Z2275,Z2275⟩,⟨(R u121 Z3144 121),(R Z6910 u6 6),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7045 u40 40),(R u65 Z29 65)⟩,⟨Z932,Z4388,Z7790,Z932⟩,⟨Z1552,Z5091,Z1552,Z1552⟩,⟨(R Z2563 u54 54),(R Z6094 u6 6),(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,Z7229,(R Z294 u72 72)⟩,⟨Z1106,Z4632,Z1106,Z1106⟩,⟨(R u34 Z1833 34),Z5317,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u120 (R u118 Z2783 118) 120),Z6694,(R u120 (R u118 Z2783 118) 120),(R u120 (R u118 Z2783 118) 120)⟩⟩,⟨⟨(R Z587 u16 16),Z3864,(R Z7493 u40 40),(R Z587 u16 16)⟩,⟨(R u120 Z1245 120),(R (R Z4792 u8 8) u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2222,Z5421,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z6830,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4130,Z7626,(R Z749 u16 16)⟩,⟨(R u91 Z1428 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,Z5761,Z2367,Z2367⟩,⟨(R u118 Z3199 118),(R Z6950 u6 6),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3439,Z7096,(R u65 Z66 65)⟩,⟨(R u91 Z982 91),Z4464,(R Z7819 u46 46),(R u91 Z982 91)⟩,⟨(R u91 Z1592 91),Z5129,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,Z6366,Z2627,Z2627⟩⟩,⟨⟨Z406,Z3651,(R Z7270 u40 40),Z406⟩,⟨(R u118 Z1140 118),Z4688,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1868 u98 98),Z5341,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2836 120),(R Z6726 u6 6),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z3978 u8 8) u72 72),(R Z7531 u40 40),(R u80 Z610 80)⟩,⟨Z1347,(R (R Z4811 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2239,Z5494,Z2239,Z2239⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6858 u40 40),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4170,(R Z7662 u40 40),(R u80 Z806 80)⟩,⟨Z1495,Z4939,Z1495,Z1495⟩,⟨(R (R Z2406 u39 39) u45 45),Z5820,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3258,(R Z6969 u6 6),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7123,(R u65 Z126 65)⟩,⟨Z1027,Z4526,Z1027,Z1027⟩,⟨(R u80 Z1649 80),Z5163,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2661,(R Z6462 u40 40),Z2661,Z2661⟩⟩,⟨⟨Z483,Z3757,(R Z7324 u40 40),Z483⟩,⟨Z1180,(R (R Z4751 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z5371,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6760,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨Z666,(R (R Z4010 u8 8) u72 72),Z7557,Z666⟩,⟨(R u91 Z1379 91),(R (R Z4837 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2258,Z5591,Z2258,Z2258⟩,⟨Z3097,(R Z6885 u6 6),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z836 1),Z4258,Z7684,(R u1 Z836 1)⟩,⟨Z1512,Z5021,Z1512,Z1512⟩,⟨Z2441,Z5872,Z2441,Z2441⟩,⟨(R Z3288 u56 56),(R Z6988 u6 6),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R Z7021 u6 6),(R u1 Z15 1)⟩,⟨Z914,Z4326,(R Z7769 u40 40),Z914⟩,⟨Z1537,Z5076,Z1537,Z1537⟩,⟨Z2482,(R Z6068 u6 6),Z2482,Z2482⟩⟩,⟨⟨Z187,Z3574,(R Z7180 u40 40),Z187⟩,⟨Z1070,Z4588,Z1070,Z1070⟩,⟨(R Z1813 u103 103),Z5199,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2692 120),(R Z6614 u40 40),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3824,(R Z7373 u40 40),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),(R (R Z4777 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2175,Z5401,Z2175,Z2175⟩,⟨(R u121 Z2941 121),Z6806,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4080,(R Z7605 u40 40),(R u80 Z711 80)⟩,⟨(R u27 Z1400 27),(R (R Z4863 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z5693,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,(R Z6916 u6 6),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,Z7056,(R u65 Z33 65)⟩,⟨Z936,Z4404,(R Z7799 u40 40),Z936⟩,⟨(R u27 Z1559 27),Z5096,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u118 Z2578 118),Z6118,(R u118 Z2578 118),(R u118 Z2578 118)⟩⟩,⟨⟨(R Z298 u102 102),Z3619,Z7234,(R Z298 u102 102)⟩,⟨Z1127,Z4648,Z1127,Z1127⟩,⟨Z1850,Z5326,Z1850,Z1850⟩,⟨(R u120 (R u118 Z2792 118) 120),Z6712,(R u120 (R u118 Z2792 118) 120),(R u120 (R u118 Z2792 118) 120)⟩⟩,⟨⟨(R Z591 u16 16),Z3874,Z7503,(R Z591 u16 16)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4797 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,Z5432,Z2227,Z2227⟩,⟨(R u121 Z2973 121),Z6835,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4142,Z7636,(R u80 Z754 80)⟩,⟨Z1455,(R (R Z4887 u8 8) u72 72),Z1455,Z1455⟩,⟨(R Z2376 u102 102),Z5771,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3203,(R Z6954 u6 6),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3446,Z7103,Z88⟩,⟨Z1002,Z4480,Z7826,Z1002⟩,⟨Z1606,Z5136,Z1606,Z1606⟩,⟨Z2641,Z6382,Z2641,Z2641⟩⟩,⟨⟨(R u65 Z441 65),Z3715,(R Z7278 u46 46),(R u65 Z441 65)⟩,⟨Z1151,Z4722,Z1151,Z1151⟩,⟨(R u101 Z1899 101),Z5350,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2845,Z6734,Z2845,Z2845⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z3986 u8 8) u72 72),(R (R Z7540 u40 40) u46 46),(R Z639 u5 5)⟩,⟨Z1352,(R (R Z4816 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2243,Z5529,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6863 u46 46),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z813 80),Z4184,(R Z7667 u46 46),(R u80 Z813 80)⟩,⟨Z1500,Z4944,Z1500,Z1500⟩,⟨Z2414,Z5836,Z2414,Z2414⟩,⟨Z3263,(R (R Z6974 u6 6) u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3517,(R Z7137 u40 40),Z139⟩,⟨Z1034,Z4542,Z1034,Z1034⟩,⟨Z1654,Z5172,Z1654,Z1654⟩,⟨(R Z2670 u56 56),(R Z6501 u40 40),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z495,Z3763,Z7334,Z495⟩,⟨Z1187,(R (R Z4756 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2117,Z5376,Z2117,Z2117⟩,⟨(R u120 Z2904 120),Z6767,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z671,(R (R Z4020 u8 8) u72 72),Z7569,Z671⟩,⟨(R u91 Z1383 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2263,Z5609,Z2263,Z2263⟩,⟨Z3102,(R Z6890 u6 6),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z868 65),Z4270,(R (R Z7706 u40 40) u46 46),(R u65 Z868 65)⟩,⟨Z1516,Z5029,Z1516,Z1516⟩,⟨Z2462,Z5974,Z2462,Z2462⟩,⟨Z3294,(R Z7002 u6 6),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R (R Z7026 u6 6) u46 46),(R u65 Z21 65)⟩,⟨Z922,Z4358,(R Z7774 u40 40),Z922⟩,⟨Z1541,Z5081,Z1541,Z1541⟩,⟨(R u121 Z2529 121),(R (R Z6072 u6 6) u40 40),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z191,Z3589,(R Z7209 u46 46),Z191⟩,⟨Z1091,Z4604,Z1091,Z1091⟩,⟨Z1818,Z5221,Z1818,Z1818⟩,⟨(R u118 (R u101 Z2732 101) 118),Z6636,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨(R u91 Z550 91),Z3841,Z7379,(R u91 Z550 91)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4784 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2198,Z5407,Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z6814,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z715,Z4100,(R Z7610 u40 40),Z715⟩,⟨(R u27 Z1404 27),(R (R Z4868 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z5717,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z6925 u6 6),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,Z7083,(R u1 Z38 1)⟩,⟨(R u91 Z964 91),Z4418,(R (R Z7804 u40 40) u46 46),(R u91 Z964 91)⟩,⟨(R u27 Z1571 27),Z5115,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R Z6140 u40 40),Z2594,Z2594⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3635,Z7243,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u118 Z1131 118),Z4662,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1854,Z5330,Z1854,Z1854⟩,⟨Z2806,(R Z6717 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R u80 Z598 80),Z3880,Z7507,(R u80 Z598 80)⟩,⟨Z1307,(R (R Z4801 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2231,Z5452,Z2231,Z2231⟩,⟨(R u121 Z2977 121),Z6849,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4152,Z7641,(R u80 Z760 80)⟩,⟨Z1470,(R (R Z4892 u8 8) u72 72),Z1470,Z1470⟩,⟨(R Z2381 u102 102),Z5786,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3219,(R Z6959 u6 6),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,(R Z7110 u40 40),(R u1 Z92 1)⟩,⟨Z1013,Z4502,(R Z7835 u46 46),Z1013⟩,⟨(R Z1631 u16 16),Z5151,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2646,Z6406,Z2646,Z2646⟩⟩,⟨⟨Z459,Z3727,Z7285,Z459⟩,⟨Z1157,Z4730,Z1157,Z1157⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5354,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u120 (R u118 Z2887 118) 120),Z6744,(R u120 (R u118 Z2887 118) 120),(R u120 (R u118 Z2887 118) 120)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z3994 u8 8) u72 72),(R Z7545 u40 40),(R (R Z644 u5 5) u45 45)⟩,⟨Z1356,(R (R Z4823 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2250,Z5550,Z2250,Z2250⟩,⟨Z3069,(R Z6870 u46 46),Z3069,Z3069⟩⟩,⟨⟨(R u80 Z822 80),Z4206,Z7672,(R u80 Z822 80)⟩,⟨Z1504,Z4951,Z1504,Z1504⟩,⟨Z2424,Z5854,Z2424,Z2424⟩,⟨Z3268,(R Z6978 u6 6),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3525,(R Z7147 u40 40),(R Z162 u8 8)⟩,⟨Z1038,Z4550,Z1038,Z1038⟩,⟨(R u34 Z1726 34),Z5177,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2676,Z6508,Z2676,Z2676⟩⟩,⟨⟨Z501,Z3786,Z7338,Z501⟩,⟨Z1193,(R (R Z4761 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2150,Z5381,Z2150,Z2150⟩,⟨(R u57 Z2929 57),Z6775,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z698 80),(R (R Z4028 u8 8) u72 72),Z7574,(R u80 Z698 80)⟩,⟨(R u91 Z1388 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2267,Z5642,Z2267,Z2267⟩,⟨(R u57 Z3112 57),(R (R Z6895 u6 6) u46 46),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z887,Z4280,(R Z7711 u40 40),Z887⟩,⟨Z1520,Z5041,Z1520,Z1520⟩,⟨Z2466,Z6014,Z2466,Z2466⟩,⟨Z3300,(R Z7007 u6 6),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R Z7032 u6 6),(R u65 Z25 65)⟩,⟨Z927,Z4378,Z7781,Z927⟩,⟨Z1545,Z5086,Z1545,Z1545⟩,⟨(R u34 Z2544 34),(R (R Z6080 u6 6) u46 46),(R u34 Z2544 34),(R u34 Z2544 34)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3596,(R Z7219 u40 40),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1095,Z4620,Z1095,Z1095⟩,⟨Z1826,Z5313,Z1826,Z1826⟩,⟨(R u101 Z2745 101),(R Z6656 u46 46),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3860,(R Z7386 u46 46),(R u91 Z558 91)⟩,⟨Z1232,(R (R Z4788 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2217,Z5415,Z2217,Z2217⟩,⟨(R u57 Z2949 57),(R Z6821 u40 40),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4120,Z7617,Z724⟩,⟨(R u91 Z1424 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2359,Z5751,Z2359,Z2359⟩,⟨Z3194,(R Z6931 u6 6),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3432,(R Z7089 u46 46),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z973 91),Z4444,(R Z7811 u40 40),(R u91 Z973 91)⟩,⟨(R u91 Z1585 91),Z5125,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2618,(R Z6262 u40 40),Z2618,Z2618⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3644,(R Z7265 u40 40),(R (R Z348 u72 72) u103 103)⟩,⟨(R u118 Z1136 118),Z4670,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1864,Z5335,Z1864,Z1864⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),(R Z6722 u6 6),(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨Z605,Z3886,Z7517,Z605⟩,⟨Z1330,(R (R Z4806 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2235,Z5470,Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z6854,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z768,Z4160,Z7655,Z768⟩,⟨Z1482,(R (R Z4901 u8 8) u72 72),Z1482,Z1482⟩,⟨Z2392,Z5791,Z2392,Z2392⟩,⟨Z3245,(R Z6964 u6 6),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7117,(R u65 Z116 65)⟩,⟨Z1019,Z4512,(R Z7842 u46 46),Z1019⟩,⟨(R u80 Z1642 80),Z5158,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2651,Z6442,Z2651,Z2651⟩⟩,⟨⟨Z475,Z3753,(R Z7314 u46 46),Z475⟩,⟨Z1175,(R (R Z4741 u8 8) u72 72),Z1175,Z1175⟩,⟨(R (R Z2086 u33 33) u45 45),Z5362,(R (R Z2086 u33 33) u45 45),(R (R Z2086 u33 33) u45 45)⟩,⟨(R u120 Z2895 120),Z6755,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z654,(R (R Z4002 u8 8) u72 72),Z7551,Z654⟩,⟨(R u27 Z1365 27),(R (R Z4828 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2254,Z5578,Z2254,Z2254⟩,⟨Z3076,Z6877,Z3076,Z3076⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4250,(R Z7677 u46 46),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1508,Z5012,Z1508,Z1508⟩,⟨(R Z2432 u103 103),Z5861,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3276,(R (R Z6984 u6 6) u40 40),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3550,(R Z7152 u46 46),(R Z166 u8 8)⟩,⟨Z1042,Z4562,Z1042,Z1042⟩,⟨(R (R Z1786 u33 33) u39 39),Z5182,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2681,(R Z6572 u40 40),Z2681,Z2681⟩⟩,⟨⟨Z508,Z3794,(R Z7345 u40 40),Z508⟩,⟨Z1197,(R (R Z4766 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2162,Z5387,Z2162,Z2162⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z702,(R (R Z4042 u8 8) u72 72),(R Z7582 u46 46),Z702⟩,⟨(R u91 Z1392 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2271,Z5667,Z2271,Z2271⟩,⟨(R u121 Z3137 121),(R Z6900 u6 6),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z901,Z4296,(R Z7718 u46 46),Z901⟩,⟨Z1528,Z5066,Z1528,Z1528⟩,⟨(R u80 Z2471 80),(R Z6030 u6 6),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u120 Z3304 120),(R (R Z7011 u6 6) u40 40),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R Z7017 u6 6),(R u1 Z6 1)⟩,⟨Z909,Z4318,Z7725,Z909⟩,⟨Z1534,Z5073,Z1534,Z1534⟩,⟨(R u80 Z2477 80),(R Z6054 u6 6),(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z181,Z3569,Z7166,Z181⟩,⟨(R (R Z1066 u5 5) u53 53),Z4580,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1801,Z5192,Z1801,Z1801⟩,⟨Z2688,Z6600,Z2688,Z2688⟩⟩,⟨⟨(R u27 Z518 27),Z3821,(R Z7370 u40 40),(R u27 Z518 27)⟩,⟨Z1203,(R (R Z4774 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z2169 u98 98),Z5397,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2938 121),Z6802,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z708 80),Z4064,(R Z7597 u40 40),(R u80 Z708 80)⟩,⟨(R u27 Z1397 27),(R (R Z4860 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z5677,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3149 121),(R (R Z6911 u6 6) u46 46),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R Z7047 u46 46),(R u65 Z30 65)⟩,⟨Z933,Z4396,Z7792,Z933⟩,⟨Z1553,Z5092,Z1553,Z1553⟩,⟨(R u118 Z2568 118),(R Z6096 u6 6),(R u118 Z2568 118),(R u118 Z2568 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3614,(R Z7230 u40 40),(R (R Z295 u72 72) u102 102)⟩,⟨Z1124,Z4638,Z1124,Z1124⟩,⟨(R u34 Z1834 34),Z5321,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u118 Z2784 118),Z6698,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R Z588 u16 16),Z3866,(R Z7495 u46 46),(R Z588 u16 16)⟩,⟨(R Z1248 u72 72),(R (R Z4793 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2223,Z5426,Z2223,Z2223⟩,⟨(R u57 Z2954 57),(R Z6831 u40 40),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4132,Z7629,(R u80 Z751 80)⟩,⟨(R u91 Z1429 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z5763,Z2368,Z2368⟩,⟨Z3200,(R (R Z6951 u6 6) u40 40),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3441,Z7098,(R u65 Z67 65)⟩,⟨Z985,Z4468,(R Z7821 u46 46),Z985⟩,⟨(R u91 Z1596 91),Z5131,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,(R Z6370 u40 40),Z2630,Z2630⟩⟩,⟨⟨(R u1 Z411 1),Z3699,(R Z7271 u40 40),(R u1 Z411 1)⟩,⟨(R u118 Z1141 118),Z4692,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1869,Z5342,Z1869,Z1869⟩,⟨(R u120 Z2837 120),(R Z6727 u6 6),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z615,(R (R Z3980 u8 8) u72 72),(R Z7533 u46 46),Z615⟩,⟨Z1348,(R (R Z4812 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2240,Z5496,Z2240,Z2240⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6859 u40 40),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z807 80),Z4178,(R Z7663 u40 40),(R u80 Z807 80)⟩,⟨Z1496,Z4940,Z1496,Z1496⟩,⟨(R Z2407 u39 39),Z5822,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3259,(R Z6970 u6 6),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,Z7124,(R u65 Z127 65)⟩,⟨Z1029,Z4528,Z1029,Z1029⟩,⟨Z1650,Z5165,Z1650,Z1650⟩,⟨Z2662,Z6478,Z2662,Z2662⟩⟩,⟨⟨Z484,Z3758,(R Z7326 u46 46),Z484⟩,⟨Z1182,(R (R Z4752 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z5372,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 (R u118 Z2900 118) 120),Z6762,(R u120 (R u118 Z2900 118) 120),(R u120 (R u118 Z2900 118) 120)⟩⟩,⟨⟨Z668,(R (R Z4012 u8 8) u72 72),Z7559,Z668⟩,⟨(R u91 Z1380 91),(R (R Z4838 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2259,Z5596,Z2259,Z2259⟩,⟨Z3099,(R Z6887 u6 6),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z859 65),Z4260,(R Z7697 u40 40),(R u65 Z859 65)⟩,⟨Z1513,Z5022,Z1513,Z1513⟩,⟨(R (R Z2458 u16 16) u46 46),(R Z5954 u6 6),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨(R Z3289 u56 56),(R Z6990 u6 6),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3325,(R (R Z7022 u6 6) u46 46),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z918,Z4336,(R (R Z7770 u40 40) u46 46),Z918⟩,⟨Z1538,Z5077,Z1538,Z1538⟩,⟨(R u57 Z2490 57),(R (R Z6069 u6 6) u40 40),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z188 u72 72),Z3575,(R Z7182 u46 46),(R Z188 u72 72)⟩,⟨Z1072,Z4592,Z1072,Z1072⟩,⟨(R Z1814 u103 103),Z5201,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2693,(R Z6622 u40 40),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z544 91),Z3825,(R Z7375 u40 40),(R u91 Z544 91)⟩,⟨(R Z1223 u56 56),(R (R Z4781 u8 8) u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2193,Z5402,Z2193,Z2193⟩,⟨(R u121 Z2942 121),Z6809,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4084,(R (R Z7606 u40 40) u46 46),(R u80 Z712 80)⟩,⟨(R u27 Z1401 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z5696,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3162,(R Z6920 u6 6),Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R Z7060 u40 40),(R u65 Z34 65)⟩,⟨(R u27 Z941 27),Z4410,(R Z7801 u40 40),(R u27 Z941 27)⟩,⟨(R u27 Z1560 27),Z5099,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u118 Z2580 118),Z6122,(R u118 Z2580 118),(R u118 Z2580 118)⟩⟩,⟨⟨Z300,Z3620,Z7236,Z300⟩,⟨(R u118 Z1128 118),Z4652,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1851,Z5327,Z1851,Z1851⟩,⟨(R u120 (R u118 Z2794 118) 120),(R Z6713 u6 6),(R u120 (R u118 Z2794 118) 120),(R u120 (R u118 Z2794 118) 120)⟩⟩,⟨⟨(R u80 Z592 80),Z3875,(R Z7504 u40 40),(R u80 Z592 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4798 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2228,Z5441,Z2228,Z2228⟩,⟨(R u121 Z2974 121),Z6837,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4144,(R Z7637 u46 46),(R u80 Z755 80)⟩,⟨Z1461,(R (R Z4888 u8 8) u72 72),Z1461,Z1461⟩,⟨(R Z2377 u102 102),Z5774,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u118 Z3204 118),(R Z6955 u6 6),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3447,Z7105,(R u1 Z89 1)⟩,⟨Z1005,Z4484,Z7829,Z1005⟩,⟨Z1621,Z5137,Z1621,Z1621⟩,⟨Z2642,Z6394,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z443 65),Z3716,(R Z7279 u46 46),(R u65 Z443 65)⟩,⟨Z1152,Z4724,Z1152,Z1152⟩,⟨(R u101 Z1901 101),Z5351,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,Z6735,Z2850,Z2850⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z3988 u8 8) u72 72),(R Z7541 u40 40),(R (R Z640 u5 5) u45 45)⟩,⟨Z1353,(R (R Z4817 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2244,Z5545,Z2244,Z2244⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6865,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4186,Z7668,(R u80 Z815 80)⟩,⟨Z1501,Z4945,Z1501,Z1501⟩,⟨Z2415,Z5840,Z2415,Z2415⟩,⟨Z3264,(R Z6975 u6 6),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7139 u46 46),Z141⟩,⟨Z1035,Z4544,Z1035,Z1035⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5173,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2672 u56 56),(R Z6502 u40 40),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z497,Z3776,(R Z7335 u40 40),Z497⟩,⟨Z1188,(R (R Z4758 u8 8) u72 72),Z1188,Z1188⟩,⟨(R u34 Z2132 34),Z5377,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u120 Z2905 120),Z6770,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z677,(R (R Z4022 u8 8) u72 72),(R Z7570 u40 40),Z677⟩,⟨(R u91 Z1384 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2264,Z5615,Z2264,Z2264⟩,⟨Z3103,(R Z6892 u6 6),Z3103,Z3103⟩⟩,⟨⟨(R u65 Z875 65),Z4272,(R Z7707 u40 40),(R u65 Z875 65)⟩,⟨Z1517,Z5033,Z1517,Z1517⟩,⟨Z2463,Z5982,Z2463,Z2463⟩,⟨(R u120 Z3295 120),(R (R Z7003 u6 6) u46 46),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R Z7027 u6 6),(R u65 Z22 65)⟩,⟨Z923,Z4362,(R Z7775 u40 40),Z923⟩,⟨Z1542,Z5082,Z1542,Z1542⟩,⟨(R u121 Z2532 121),(R Z6074 u6 6),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z192 u72 72),Z3591,Z7210,(R Z192 u72 72)⟩,⟨Z1092,Z4610,Z1092,Z1092⟩,⟨(R u34 Z1820 34),Z5246,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 (R u101 Z2734 101) 118),Z6645,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R u91 Z554 91),Z3854,Z7381,(R u91 Z554 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4785 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2201,Z5409,Z2201,Z2201⟩,⟨Z2946,Z6816,Z2946,Z2946⟩⟩,⟨⟨Z716,Z4104,(R Z7611 u40 40),Z716⟩,⟨(R u91 Z1421 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z5736,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3188,(R (R Z6926 u6 6) u46 46),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3415,Z7084,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z967 91),Z4432,(R (R Z7806 u40 40) u46 46),(R u91 Z967 91)⟩,⟨(R u27 Z1572 27),Z5116,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,Z6154,Z2600,Z2600⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3637,Z7247,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1133,Z4664,Z1133,Z1133⟩,⟨Z1861,Z5331,Z1861,Z1861⟩,⟨Z2824,(R Z6718 u6 6),Z2824,Z2824⟩⟩,⟨⟨(R u80 Z602 80),Z3881,Z7511,(R u80 Z602 80)⟩,⟨Z1321,(R (R Z4802 u8 8) u72 72),Z1321,Z1321⟩,⟨Z2232,Z5462,Z2232,Z2232⟩,⟨(R u121 Z2978 121),(R Z6850 u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z761,Z4154,Z7642,Z761⟩,⟨Z1475,(R (R Z4893 u8 8) u72 72),Z1475,Z1475⟩,⟨Z2382,Z5787,Z2382,Z2382⟩,⟨Z3221,(R Z6960 u6 6),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,(R Z7112 u46 46),(R u1 Z101 1)⟩,⟨Z1014,Z4504,(R Z7836 u46 46),Z1014⟩,⟨(R u80 Z1635 80),Z5152,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2647,Z6414,Z2647,Z2647⟩⟩,⟨⟨Z462,Z3729,Z7286,Z462⟩,⟨Z1158,Z4732,Z1158,Z1158⟩,⟨(R u120 Z2054 120),Z5357,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 (R u118 Z2888 118) 120),Z6746,(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨Z645,(R (R Z3996 u8 8) u72 72),(R Z7546 u46 46),Z645⟩,⟨Z1357,(R (R Z4825 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2251,Z5559,Z2251,Z2251⟩,⟨Z3073,(R Z6872 u46 46),Z3073,Z3073⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4216,(R Z7673 u46 46),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1505,Z5005,Z1505,Z1505⟩,⟨Z2427,Z5855,Z2427,Z2427⟩,⟨Z3270,(R Z6980 u6 6),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3545,(R Z7148 u40 40),(R Z163 u8 8)⟩,⟨Z1039,Z4552,Z1039,Z1039⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5178,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u120 Z2678 120),Z6526,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z504,Z3789,Z7339,Z504⟩,⟨Z1194,(R (R Z4762 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2155,Z5382,Z2155,Z2155⟩,⟨(R u121 Z2930 121),Z6777,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z699 80),(R (R Z4032 u8 8) u72 72),Z7577,(R u80 Z699 80)⟩,⟨(R u91 Z1389 91),(R (R Z4849 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2268,Z5644,Z2268,Z2268⟩,⟨(R u57 Z3118 57),(R Z6896 u6 6),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z894,Z4286,(R Z7712 u46 46),Z894⟩,⟨Z1521,Z5055,Z1521,Z1521⟩,⟨Z2467,Z6016,Z2467,Z2467⟩,⟨(R u120 Z3301 120),(R Z7008 u6 6),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R Z7033 u6 6),(R u65 Z26 65)⟩,⟨Z929,Z4380,(R Z7782 u46 46),Z929⟩,⟨Z1547,Z5087,Z1547,Z1547⟩,⟨(R u34 Z2551 34),(R Z6084 u6 6),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3598,(R Z7221 u46 46),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1096,Z4622,Z1096,Z1096⟩,⟨Z1827,Z5314,Z1827,Z1827⟩,⟨(R u101 Z2746 101),(R Z6672 u46 46),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z560,Z3861,(R Z7387 u46 46),Z560⟩,⟨(R u120 Z1234 120),(R (R Z4789 u8 8) u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2219,Z5416,Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R Z6823 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,Z4124,(R Z7619 u46 46),Z739⟩,⟨(R u91 Z1425 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2361,Z5752,Z2361,Z2361⟩,⟨Z3196,(R Z6946 u6 6),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3433,Z7091,(R u65 Z62 65)⟩,⟨(R u91 Z977 91),Z4448,(R Z7813 u40 40),(R u91 Z977 91)⟩,⟨(R u91 Z1586 91),Z5126,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z6276,Z2623,Z2623⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3645,(R (R Z7266 u40 40) u46 46),(R (R Z349 u72 72) u103 103)⟩,⟨(R u118 Z1137 118),Z4672,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1865 u98 98),Z5337,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2831 u39 39) u56 56),(R (R Z6723 u6 6) u40 40),(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨Z606,Z3891,Z7518,Z606⟩,⟨Z1331,(R (R Z4807 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2236,Z5481,Z2236,Z2236⟩,⟨(R u121 Z2982 121),Z6855,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z770,Z4162,Z7656,Z770⟩,⟨Z1487,(R (R Z4902 u8 8) u72 72),Z1487,Z1487⟩,⟨Z2401,Z5793,Z2401,Z2401⟩,⟨Z3247,(R (R Z6965 u6 6) u46 46),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z7119,(R u65 Z117 65)⟩,⟨Z1021,Z4516,Z7845,Z1021⟩,⟨(R u80 Z1644 80),Z5159,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2655,Z6446,Z2655,Z2655⟩⟩,⟨⟨Z478,Z3754,Z7316,Z478⟩,⟨Z1176,(R (R Z4742 u8 8) u72 72),Z1176,Z1176⟩,⟨(R u121 Z2093 121),Z5363,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 (R u118 Z2896 118) 120),(R Z6756 u40 40),(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨Z657,(R (R Z4004 u8 8) u72 72),(R Z7552 u46 46),Z657⟩,⟨(R u27 Z1372 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2255,Z5585,Z2255,Z2255⟩,⟨Z3077,Z6880,Z3077,Z3077⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4252,Z7678,(R u80 (R Z828 u72 72) 80)⟩,⟨Z1509,Z5013,Z1509,Z1509⟩,⟨(R Z2433 u103 103),Z5862,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3277,(R Z6985 u6 6),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3563,Z7156,(R Z167 u8 8)⟩,⟨Z1044,Z4564,Z1044,Z1044⟩,⟨(R (R Z1787 u33 33) u39 39),Z5184,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u120 Z2684 120),Z6586,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z509,Z3799,Z7346,Z509⟩,⟨Z1198,(R (R Z4767 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z2164 u98 98),Z5390,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2934 121),Z6797,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,(R (R Z4044 u8 8) u72 72),Z7583,Z704⟩,⟨(R u91 Z1393 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2272,Z5669,Z2272,Z2272⟩,⟨(R u121 Z3138 121),(R Z6905 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z904,Z4302,(R Z7719 u46 46),Z904⟩,⟨Z1529,Z5067,Z1529,Z1529⟩,⟨Z2472,(R Z6032 u6 6),Z2472,Z2472⟩,⟨(R u120 Z3305 120),(R (R Z7012 u6 6) u40 40),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R Z7018 u6 6),(R u1 Z9 1)⟩,⟨Z910,Z4320,Z7728,Z910⟩,⟨Z1535,Z5074,Z1535,Z1535⟩,⟨(R u80 Z2479 80),(R Z6056 u6 6),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z182,Z3570,Z7168,Z182⟩,⟨(R (R Z1067 u5 5) u53 53),Z4582,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1811,Z5196,Z1811,Z1811⟩,⟨(R u120 Z2690 120),(R Z6602 u40 40),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3822,(R (R Z7371 u40 40) u46 46),(R u27 Z522 27)⟩,⟨Z1206,(R (R Z4775 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2170,Z5398,Z2170,Z2170⟩,⟨(R u121 Z2939 121),Z6804,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z709 80),Z4072,(R Z7599 u46 46),(R u80 Z709 80)⟩,⟨(R u27 Z1398 27),(R (R Z4861 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z5680,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),(R Z6913 u6 6),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z7049,(R u65 Z31 65)⟩,⟨Z934,Z4400,(R (R Z7797 u40 40) u46 46),Z934⟩,⟨(R u27 Z1554 27),Z5093,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2571,(R Z6098 u6 6),Z2571,Z2571⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3615,Z7231,(R (R Z296 u72 72) u102 102)⟩,⟨(R u118 Z1125 118),Z4640,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1838,Z5322,Z1838,Z1838⟩,⟨(R u118 Z2788 118),Z6700,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z589,Z3868,Z7497,Z589⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4794 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2224,Z5428,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z6833 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4136,Z7634,(R u80 Z752 80)⟩,⟨(R u91 Z1430 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2371,Z5765,Z2371,Z2371⟩,⟨(R u118 Z3201 118),(R Z6952 u6 6),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3443,(R Z7099 u40 40),(R u65 Z69 65)⟩,⟨Z989,Z4476,(R Z7822 u46 46),Z989⟩,⟨(R u91 Z1597 91),Z5132,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R Z6372 u40 40),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z434 65),Z3704,(R Z7272 u46 46),(R u65 Z434 65)⟩,⟨Z1142,Z4700,Z1142,Z1142⟩,⟨(R Z1870 u98 98),Z5346,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u120 Z2839 120),(R Z6729 u6 6),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z618,(R (R Z3982 u8 8) u72 72),Z7535,Z618⟩,⟨Z1350,(R (R Z4813 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2241,Z5502,Z2241,Z2241⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6861 u40 40),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4180,(R Z7665 u40 40),(R u80 Z809 80)⟩,⟨Z1498,Z4942,Z1498,Z1498⟩,⟨(R (R Z2408 u39 39) u45 45),Z5829,(R (R Z2408 u39 39) u45 45),(R (R Z2408 u39 39) u45 45)⟩,⟨Z3260,(R Z6971 u6 6),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,Z7126,(R u65 Z129 65)⟩,⟨Z1031,Z4532,Z1031,Z1031⟩,⟨(R u80 Z1651 80),Z5169,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2663,Z6486,Z2663,Z2663⟩⟩,⟨⟨Z488,Z3760,Z7330,Z488⟩,⟨Z1184,(R (R Z4753 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2109 121),Z5373,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 (R u118 Z2901 118) 120),Z6763,(R u120 (R u118 Z2901 118) 120),(R u120 (R u118 Z2901 118) 120)⟩⟩,⟨⟨Z669,(R (R Z4014 u8 8) u72 72),Z7560,Z669⟩,⟨(R u91 Z1381 91),(R (R Z4839 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2261,Z5601,Z2261,Z2261⟩,⟨Z3100,(R Z6888 u6 6),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z862 65),Z4264,Z7701,(R u65 Z862 65)⟩,⟨Z1514,Z5023,Z1514,Z1514⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z5956 u6 6),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨(R u120 Z3292 120),(R Z6991 u6 6),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R (R Z7023 u6 6) u46 46),(R u65 Z19 65)⟩,⟨Z920,Z4340,(R Z7771 u40 40),Z920⟩,⟨Z1539,Z5078,Z1539,Z1539⟩,⟨(R u121 Z2516 121),(R (R Z6070 u6 6) u40 40),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z189 u72 72),Z3578,Z7203,(R Z189 u72 72)⟩,⟨Z1077,Z4596,Z1077,Z1077⟩,⟨Z1815,Z5214,Z1815,Z1815⟩,⟨Z2697,(R Z6626 u40 40),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z546 91),Z3830,(R Z7376 u40 40),(R u91 Z546 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4782 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2194,Z5403,Z2194,Z2194⟩,⟨(R u121 Z2943 121),(R Z6810 u40 40),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4088,(R Z7607 u40 40),(R u80 Z713 80)⟩,⟨(R u27 Z1402 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z5699,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3180 u54 54),(R Z6923 u6 6),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z7066,Z35⟩,⟨(R u27 Z945 27),Z4412,(R Z7802 u40 40),(R u27 Z945 27)⟩,⟨(R u27 Z1565 27),Z5102,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u118 Z2585 118),Z6134,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3632,Z7237,(R (R Z321 u5 5) u8 8)⟩,⟨Z1129,Z4654,Z1129,Z1129⟩,⟨Z1852,Z5328,Z1852,Z1852⟩,⟨(R u118 Z2797 118),(R Z6714 u6 6),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z593,Z3876,Z7505,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4799 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2229,Z5443,Z2229,Z2229⟩,⟨(R u121 Z2975 121),Z6838,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4148,Z7638,(R u80 Z758 80)⟩,⟨Z1467,(R (R Z4889 u8 8) u72 72),Z1467,Z1467⟩,⟨(R Z2379 u102 102),Z5776,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3207,(R Z6957 u6 6),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,Z7107,(R u1 Z90 1)⟩,⟨Z1008,Z4488,Z7832,Z1008⟩,⟨(R Z1627 u16 16),Z5146,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2644,Z6398,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z450 65),Z3719,(R Z7281 u46 46),(R u65 Z450 65)⟩,⟨Z1154,Z4726,Z1154,Z1154⟩,⟨(R u101 Z1902 101),Z5352,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2858 u103 103),Z6736,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z3990 u8 8) u72 72),(R Z7542 u40 40),(R (R Z642 u5 5) u45 45)⟩,⟨Z1354,(R (R Z4819 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2245,Z5546,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6868,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z816 80),Z4194,Z7669,(R u80 Z816 80)⟩,⟨Z1502,Z4946,Z1502,Z1502⟩,⟨Z2418,Z5846,Z2418,Z2418⟩,⟨Z3265,(R (R Z6976 u6 6) u46 46),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z149,Z3521,(R Z7145 u40 40),Z149⟩,⟨Z1036,Z4546,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5175,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2673 u56 56),(R Z6503 u40 40),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z498,Z3780,Z7336,Z498⟩,⟨Z1189,(R (R Z4759 u8 8) u72 72),Z1189,Z1189⟩,⟨(R Z2140 u46 46),Z5379,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u120 Z2910 120),(R Z6771 u40 40),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z4024 u8 8) u72 72),Z7571,(R (R Z694 u16 16) u46 46)⟩,⟨(R u91 Z1385 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2265,Z5625,Z2265,Z2265⟩,⟨Z3105,(R (R Z6893 u6 6) u40 40),Z3105,Z3105⟩⟩,⟨⟨Z878,Z4276,(R Z7708 u40 40),Z878⟩,⟨Z1518,Z5039,Z1518,Z1518⟩,⟨Z2464,Z5993,Z2464,Z2464⟩,⟨(R u120 Z3298 120),(R Z7004 u6 6),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R Z7029 u6 6),(R u65 Z23 65)⟩,⟨Z924,Z4366,(R Z7776 u46 46),Z924⟩,⟨Z1543,Z5083,Z1543,Z1543⟩,⟨Z2537,(R Z6076 u6 6),Z2537,Z2537⟩⟩,⟨⟨(R Z193 u72 72),Z3593,Z7211,(R Z193 u72 72)⟩,⟨Z1093,Z4612,Z1093,Z1093⟩,⟨(R u34 Z1821 34),Z5282,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u118 (R u101 Z2736 101) 118),Z6646,(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩⟩,⟨⟨(R u91 Z555 91),Z3858,(R Z7383 u46 46),(R u91 Z555 91)⟩,⟨Z1229,(R (R Z4786 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2205,Z5410,Z2205,Z2205⟩,⟨(R u57 Z2947 57),Z6817,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,Z4112,(R Z7612 u46 46),Z717⟩,⟨(R u91 Z1422 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,Z5746,Z2325,Z2325⟩,⟨(R u118 Z3192 118),(R Z6928 u6 6),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z7086,(R u1 Z43 1)⟩,⟨(R u91 Z970 91),Z4436,(R (R Z7807 u40 40) u46 46),(R u91 Z970 91)⟩,⟨(R u91 Z1580 91),Z5117,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z6162,Z2606,Z2606⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3639,(R Z7259 u46 46),(R (R Z326 u5 5) u39 39)⟩,⟨(R u118 Z1134 118),Z4666,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1862,Z5333,Z1862,Z1862⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),(R Z6719 u6 6),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u80 Z603 80),Z3882,(R Z7514 u40 40),(R u80 Z603 80)⟩,⟨Z1324,(R (R Z4803 u8 8) u72 72),Z1324,Z1324⟩,⟨Z2233,Z5467,Z2233,Z2233⟩,⟨(R u121 Z2979 121),Z6851,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z764,Z4156,(R Z7652 u40 40),Z764⟩,⟨Z1477,(R (R Z4895 u8 8) u72 72),Z1477,Z1477⟩,⟨Z2388,Z5789,Z2388,Z2388⟩,⟨Z3233,(R Z6962 u6 6),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,Z7114,(R u1 Z103 1)⟩,⟨Z1016,Z4506,(R Z7838 u46 46),Z1016⟩,⟨(R u80 Z1640 80),Z5154,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2649,(R Z6418 u40 40),Z2649,Z2649⟩⟩,⟨⟨Z471,Z3750,Z7308,Z471⟩,⟨Z1160,(R (R Z4735 u8 8) u72 72),Z1160,Z1160⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5360,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u120 (R u118 Z2889 118) 120),Z6751,(R u120 (R u118 Z2889 118) 120),(R u120 (R u118 Z2889 118) 120)⟩⟩,⟨⟨Z647,(R (R Z3998 u8 8) u72 72),Z7548,Z647⟩,⟨Z1358,(R (R Z4826 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2252,Z5572,Z2252,Z2252⟩,⟨Z3074,(R Z6873 u46 46),Z3074,Z3074⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4228,(R Z7674 u46 46),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1506,Z5010,Z1506,Z1506⟩,⟨(R Z2429 u103 103),Z5856,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3271,(R Z6981 u6 6),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3546,(R Z7150 u40 40),(R Z164 u8 8)⟩,⟨Z1040,Z4556,Z1040,Z1040⟩,⟨Z1765,Z5180,Z1765,Z1765⟩,⟨(R u120 Z2679 120),Z6528,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z506,Z3792,Z7341,Z506⟩,⟨Z1195,(R (R Z4763 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2156,Z5383,Z2156,Z2156⟩,⟨(R u121 Z2931 121),Z6793,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z700 80),(R (R Z4038 u8 8) u72 72),(R Z7580 u40 40),(R u80 Z700 80)⟩,⟨(R u91 Z1390 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2269,Z5656,Z2269,Z2269⟩,⟨(R u121 Z3132 121),(R Z6897 u6 6),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z896,Z4288,Z7714,Z896⟩,⟨Z1526,Z5056,Z1526,Z1526⟩,⟨(R u80 Z2468 80),Z6022,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3302,(R (R Z7009 u6 6) u40 40),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3355,(R Z7036 u6 6),(R u65 Z27 65)⟩,⟨Z930,Z4382,(R Z7783 u46 46),Z930⟩,⟨Z1550,Z5089,Z1550,Z1550⟩,⟨(R u34 Z2557 34),(R Z6086 u6 6),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3602,Z7225,(R u101 (R u65 Z239 65) 101)⟩,⟨Z1097,Z4624,Z1097,Z1097⟩,⟨Z1828,Z5315,Z1828,Z1828⟩,⟨(R u120 (R u118 Z2780 118) 120),Z6676,(R u120 (R u118 Z2780 118) 120),(R u120 (R u118 Z2780 118) 120)⟩⟩,⟨⟨Z565,Z3862,Z7391,Z565⟩,⟨(R u120 Z1236 120),(R (R Z4790 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2220,Z5417,Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z6827,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z742,Z4126,(R Z7621 u46 46),Z742⟩,⟨(R u91 Z1426 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2362,Z5753,Z2362,Z2362⟩,⟨Z3197,(R Z6947 u6 6),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3434,Z7093,(R u65 Z63 65)⟩,⟨(R u91 Z979 91),Z4452,(R Z7814 u40 40),(R u91 Z979 91)⟩,⟨(R u91 Z1590 91),Z5127,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2624,Z6350,Z2624,Z2624⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3647,(R Z7267 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨Z1138,Z4676,Z1138,Z1138⟩,⟨(R Z1866 u98 98),Z5338,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2833 120),(R Z6724 u6 6),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z3974 u8 8) u72 72),Z7520,(R u80 Z608 80)⟩,⟨Z1344,(R (R Z4808 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2237,Z5487,Z2237,Z2237⟩,⟨Z2998,(R Z6856 u40 40),Z2998,Z2998⟩⟩,⟨⟨Z776,Z4164,(R Z7660 u40 40),Z776⟩,⟨Z1493,(R (R Z4903 u8 8) u72 72),Z1493,Z1493⟩,⟨(R (R Z2403 u39 39) u45 45),Z5799,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3251,(R Z6966 u6 6),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R Z7120 u40 40),(R u65 Z118 65)⟩,⟨Z1025,Z4520,Z7848,Z1025⟩,⟨(R u80 Z1646 80),Z5160,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2656,Z6450,Z2656,Z2656⟩⟩,⟨⟨Z480,Z3755,Z7318,Z480⟩,⟨Z1177,(R (R Z4749 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u121 Z2096 121),Z5366,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6757,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨Z660,(R (R Z4006 u8 8) u72 72),(R Z7553 u46 46),Z660⟩,⟨(R u27 Z1377 27),(R (R Z4832 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2256,Z5587,Z2256,Z2256⟩,⟨Z3094,Z6883,Z3094,Z3094⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4254,Z7680,(R u80 (R Z829 u72 72) 80)⟩,⟨Z1510,Z5014,Z1510,Z1510⟩,⟨(R Z2434 u103 103),Z5866,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3280,(R (R Z6986 u6 6) u46 46),Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z175,Z3564,(R Z7158 u46 46),Z175⟩,⟨Z1047,Z4568,Z1047,Z1047⟩,⟨(R (R Z1788 u33 33) u39 39),Z5185,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u120 Z2685 120),Z6588,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z510,Z3800,(R Z7347 u46 46),Z510⟩,⟨Z1199,(R (R Z4768 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z2165 u98 98),Z5391,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2935 121),(R Z6798 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z705,(R (R Z4046 u8 8) u72 72),Z7584,Z705⟩,⟨Z1394,(R (R Z4857 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2273,Z5670,Z2273,Z2273⟩,⟨(R u121 Z3142 121),(R Z6908 u6 6),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z905,Z4304,(R Z7721 u46 46),Z905⟩,⟨Z1530,Z5070,Z1530,Z1530⟩,⟨Z2473,(R Z6046 u6 6),Z2473,Z2473⟩,⟨(R u120 Z3308 120),(R (R Z7014 u6 6) u40 40),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R Z7020 u6 6),(R u1 Z10 1)⟩,⟨Z911,Z4322,Z7729,Z911⟩,⟨Z1536,Z5075,Z1536,Z1536⟩,⟨(R u80 Z2480 80),(R Z6066 u6 6),(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z183,Z3572,Z7172,Z183⟩,⟨Z1069,Z4584,Z1069,Z1069⟩,⟨(R Z1812 u103 103),Z5198,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2691 120),(R (R Z6606 u40 40) u46 46),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3823,(R Z7372 u40 40),(R u27 Z531 27)⟩,⟨Z1212,(R (R Z4776 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2171,Z5400,Z2171,Z2171⟩,⟨(R u121 Z2940 121),Z6805,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4076,Z7601,(R u80 Z710 80)⟩,⟨(R u27 Z1399 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z5691,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,(R Z6915 u6 6),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7051,(R u65 Z32 65)⟩,⟨Z935,Z4402,(R Z7798 u40 40),Z935⟩,⟨(R u27 Z1558 27),Z5095,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u118 Z2574 118),(R Z6100 u6 6),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3616,(R Z7232 u46 46),(R (R Z297 u72 72) u102 102)⟩,⟨Z1126,Z4644,Z1126,Z1126⟩,⟨Z1849,Z5325,Z1849,Z1849⟩,⟨(R u120 (R u118 Z2790 118) 120),Z6710,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩⟩,⟨⟨(R Z590 u16 16),Z3873,Z7501,(R Z590 u16 16)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4796 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2226,Z5431,Z2226,Z2226⟩,⟨(R u57 Z2956 57),Z6834,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4140,(R Z7635 u40 40),(R u80 Z753 80)⟩,⟨Z1447,(R (R Z4886 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2374,Z5768,Z2374,Z2374⟩,⟨(R u118 Z3202 118),(R (R Z6953 u6 6) u46 46),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3445,(R Z7101 u46 46),(R Z87 u98 98)⟩,⟨Z1001,Z4478,Z7825,Z1001⟩,⟨(R u91 Z1598 91),Z5135,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,Z6374,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z437 65),Z3708,Z7274,(R u65 Z437 65)⟩,⟨Z1148,Z4704,Z1148,Z1148⟩,⟨(R u101 Z1898 101),Z5349,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2841 120),(R Z6730 u6 6),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z621,(R (R Z3984 u8 8) u72 72),(R Z7539 u40 40),Z621⟩,⟨Z1351,(R (R Z4814 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2242,Z5506,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6862 u40 40),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4182,(R Z7666 u40 40),(R u80 Z810 80)⟩,⟨Z1499,Z4943,Z1499,Z1499⟩,⟨Z2412,Z5831,Z2412,Z2412⟩,⟨Z3262,(R Z6973 u6 6),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3515,Z7127,(R u65 Z130 65)⟩,⟨Z1032,Z4536,Z1032,Z1032⟩,⟨(R u80 Z1652 80),Z5171,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2667,Z6500,Z2667,Z2667⟩⟩,⟨⟨Z492,Z3762,Z7332,Z492⟩,⟨Z1186,(R (R Z4754 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2112,Z5375,Z2112,Z2112⟩,⟨(R u120 Z2902 120),Z6766,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z670,(R (R Z4016 u8 8) u72 72),Z7567,Z670⟩,⟨(R u91 Z1382 91),(R (R Z4840 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2262,Z5606,Z2262,Z2262⟩,⟨Z3101,(R Z6889 u6 6),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z866 65),Z4268,(R Z7705 u40 40),(R u65 Z866 65)⟩,⟨Z1515,Z5026,Z1515,Z1515⟩,⟨(R (R (R Z2461 u16 16) u40 40) u46 46),Z5958,(R (R (R Z2461 u16 16) u40 40) u46 46),(R (R (R Z2461 u16 16) u40 40) u46 46)⟩,⟨Z3293,(R (R Z7001 u6 6) u40 40),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R (R Z7025 u6 6) u46 46),(R u65 Z20 65)⟩,⟨Z921,Z4348,(R Z7772 u40 40),Z921⟩,⟨Z1540,Z5079,Z1540,Z1540⟩,⟨(R u121 Z2525 121),(R (R Z6071 u6 6) u40 40),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z190 u72 72),Z3579,(R Z7207 u40 40),(R Z190 u72 72)⟩,⟨Z1089,Z4600,Z1089,Z1089⟩,⟨(R Z1817 u103 103),Z5215,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z6633,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R u91 Z548 91),Z3835,(R Z7377 u46 46),(R u91 Z548 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4783 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2197,Z5405,Z2197,Z2197⟩,⟨(R u121 Z2944 121),(R Z6812 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z714,Z4096,(R Z7608 u40 40),Z714⟩,⟨(R u27 Z1403 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z5700,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3181 u46 46),(R (R Z6924 u6 6) u40 40),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,Z7082,(R u1 Z37 1)⟩,⟨(R u27 Z954 27),Z4416,(R (R Z7803 u40 40) u46 46),(R u27 Z954 27)⟩,⟨(R u27 Z1566 27),Z5109,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2591 u98 98),(R Z6138 u40 40),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3633,(R Z7240 u40 40),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u118 Z1130 118),Z4656,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1853,Z5329,Z1853,Z1853⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6715 u6 6),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u80 Z596 80),Z3879,(R Z7506 u46 46),(R u80 Z596 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4800 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2230,Z5451,Z2230,Z2230⟩,⟨(R u121 Z2976 121),(R Z6848 u40 40),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4150,Z7639,(R u80 Z759 80)⟩,⟨Z1469,(R (R Z4891 u8 8) u72 72),Z1469,Z1469⟩,⟨(R Z2380 u102 102),Z5780,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3211,(R Z6958 u6 6),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,Z7109,(R u1 Z91 1)⟩,⟨Z1011,Z4492,(R Z7833 u46 46),Z1011⟩,⟨(R Z1629 u16 16),Z5150,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2645,Z6402,Z2645,Z2645⟩⟩,⟨⟨Z455,Z3722,(R Z7282 u46 46),Z455⟩,⟨Z1155,Z4728,Z1155,Z1155⟩,⟨(R u101 Z1903 101),Z5353,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 (R u118 Z2886 118) 120),(R Z6740 u40 40),(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z3992 u8 8) u72 72),(R Z7544 u40 40),(R (R Z643 u5 5) u45 45)⟩,⟨Z1355,(R (R Z4821 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2249,Z5548,Z2249,Z2249⟩,⟨Z3052,(R Z6869 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z819 80),Z4204,Z7671,(R u80 Z819 80)⟩,⟨Z1503,Z4950,Z1503,Z1503⟩,⟨Z2421,Z5851,Z2421,Z2421⟩,⟨Z3267,(R Z6977 u6 6),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z161,Z3524,(R (R Z7146 u40 40) u46 46),Z161⟩,⟨Z1037,Z4548,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5176,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2674 120),(R Z6504 u40 40),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z499,Z3784,(R Z7337 u46 46),Z499⟩,⟨Z1190,(R (R Z4760 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2144,Z5380,Z2144,Z2144⟩,⟨(R u57 Z2924 57),(R Z6773 u46 46),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R (R Z697 u6 6) u16 16) u46 46),(R (R Z4026 u8 8) u72 72),(R Z7572 u46 46),(R (R (R Z697 u6 6) u16 16) u46 46)⟩,⟨(R u91 Z1387 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2266,Z5636,Z2266,Z2266⟩,⟨(R u57 Z3106 57),(R Z6894 u6 6),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z883,Z4278,(R Z7710 u40 40),Z883⟩,⟨Z1519,Z5040,Z1519,Z1519⟩,⟨(R u80 Z2465 80),(R Z5998 u40 40),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R u120 Z3299 120),(R Z7005 u6 6),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R Z7030 u6 6),(R u65 Z24 65)⟩,⟨Z926,Z4372,Z7778,Z926⟩,⟨Z1544,Z5085,Z1544,Z1544⟩,⟨Z2541,(R (R Z6078 u6 6) u46 46),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3595,Z7213,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1094,Z4616,Z1094,Z1094⟩,⟨(R u34 Z1822 34),Z5292,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u101 Z2742 101),Z6649,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3859,(R Z7384 u46 46),(R u91 Z557 91)⟩,⟨(R u120 Z1231 120),(R (R Z4787 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2207,Z5411,Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z6818,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z722,Z4116,Z7616,Z722⟩,⟨(R u91 Z1423 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,Z5750,Z2356,Z2356⟩,⟨(R u118 Z3193 118),(R Z6930 u6 6),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3418,(R Z7087 u40 40),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z971 91),Z4440,(R Z7808 u40 40),(R u91 Z971 91)⟩,⟨(R u91 Z1584 91),Z5124,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,Z6166,Z2616,Z2616⟩⟩,⟨⟨Z343,Z3642,Z7261,Z343⟩,⟨Z1135,Z4668,Z1135,Z1135⟩,⟨Z1863,Z5334,Z1863,Z1863⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z6720 u6 6),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R u80 Z604 80),Z3885,(R Z7516 u46 46),(R u80 Z604 80)⟩,⟨Z1329,(R (R Z4804 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2234,Z5468,Z2234,Z2234⟩,⟨(R u121 Z2980 121),Z6852,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z765,Z4158,(R Z7654 u46 46),Z765⟩,⟨Z1481,(R (R Z4897 u8 8) u72 72),Z1481,Z1481⟩,⟨Z2389,Z5790,Z2389,Z2389⟩,⟨Z3234,(R (R Z6963 u6 6) u40 40),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,Z7116,(R u65 Z115 65)⟩,⟨Z1018,Z4510,(R Z7839 u46 46),Z1018⟩,⟨Z1641,Z5155,Z1641,Z1641⟩,⟨Z2650,Z6434,Z2650,Z2650⟩⟩,⟨⟨Z472,Z3752,(R Z7312 u40 40),Z472⟩,⟨Z1164,(R (R Z4737 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u57 Z2067 57),Z5361,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2892 120),Z6752,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z648,(R (R Z4000 u8 8) u72 72),Z7550,Z648⟩,⟨(R u27 Z1363 27),(R (R Z4827 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2253,Z5574,Z2253,Z2253⟩,⟨Z3075,Z6876,Z3075,Z3075⟩⟩,⟨⟨(R u80 Z826 80),Z4244,(R Z7676 u46 46),(R u80 Z826 80)⟩,⟨Z1507,Z5011,Z1507,Z1507⟩,⟨(R Z2430 u103 103),Z5860,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3274,(R Z6983 u6 6),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z165,Z3547,(R Z7151 u40 40),Z165⟩,⟨Z1041,Z4560,Z1041,Z1041⟩,⟨Z1773,Z5181,Z1773,Z1773⟩,⟨(R u120 Z2680 120),(R Z6570 u40 40),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z507,Z3793,Z7342,Z507⟩,⟨Z1196,(R (R Z4765 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2159,Z5384,Z2159,Z2159⟩,⟨(R u121 Z2932 121),Z6794,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z701 80),(R (R Z4040 u8 8) u72 72),Z7581,(R u80 Z701 80)⟩,⟨(R u91 Z1391 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2270,Z5661,Z2270,Z2270⟩,⟨(R u121 Z3136 121),(R Z6899 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z898,Z4292,Z7716,Z898⟩,⟨Z1527,Z5065,Z1527,Z1527⟩,⟨(R u80 Z2470 80),Z6026,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3303,(R (R (R Z7010 u6 6) u40 40) u46 46),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,Z7041,(R u65 Z28 65)⟩,⟨Z931,Z4384,(R Z7786 u46 46),Z931⟩,⟨Z1551,Z5090,Z1551,Z1551⟩,⟨(R u34 Z2561 34),(R Z6088 u6 6),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨Z290,Z3603,Z7227,Z290⟩,⟨Z1100,Z4628,Z1100,Z1100⟩,⟨(R u34 Z1832 34),Z5316,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u120 (R u118 Z2781 118) 120),Z6688,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩⟩,⟨⟨Z580,Z3863,Z7394,Z580⟩,⟨(R u120 Z1242 120),(R (R Z4791 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2221,Z5418,Z2221,Z2221⟩,⟨(R u57 Z2952 57),Z6828,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4128,Z7625,(R Z747 u16 16)⟩,⟨(R u91 Z1427 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2365,Z5758,Z2365,Z2365⟩,⟨(R u118 Z3198 118),(R Z6948 u6 6),(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3437,Z7095,(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z4460,(R Z7818 u46 46),(R u91 Z980 91)⟩,⟨(R u91 Z1591 91),Z5128,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,Z6354,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u103 103),Z3649,(R Z7268 u40 40),(R Z352 u103 103)⟩,⟨(R u118 Z1139 118),Z4684,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1867 u98 98),Z5339,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2834 120),(R (R Z6725 u6 6) u46 46),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z3976 u8 8) u72 72),Z7521,(R u80 Z609 80)⟩,⟨Z1346,(R (R Z4810 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2238,Z5493,Z2238,Z2238⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6857 u40 40) u46 46),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4168,(R (R Z7661 u40 40) u46 46),(R u80 Z804 80)⟩,⟨Z1494,Z4938,Z1494,Z1494⟩,⟨(R (R Z2404 u39 39) u45 45),Z5815,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3257,(R Z6967 u6 6),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R Z7122 u46 46),(R u65 Z125 65)⟩,⟨Z1026,Z4524,Z1026,Z1026⟩,⟨(R u80 Z1648 80),Z5162,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2657,Z6458,Z2657,Z2657⟩⟩,⟨⟨Z481,Z3756,Z7321,Z481⟩,⟨Z1178,(R (R Z4750 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u121 Z2100 121),Z5370,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 (R u118 Z2898 118) 120),(R Z6758 u46 46),(R u120 (R u118 Z2898 118) 120),(R u120 (R u118 Z2898 118) 120)⟩⟩,⟨⟨Z665,(R (R Z4008 u8 8) u72 72),(R Z7555 u46 46),Z665⟩,⟨(R u91 Z1378 91),(R (R Z4836 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2257,Z5588,Z2257,Z2257⟩,⟨Z3095,(R Z6884 u6 6),Z3095,Z3095⟩⟩,⟨⟨Z830,Z4256,Z7683,Z830⟩,⟨Z1511,Z5018,Z1511,Z1511⟩,⟨Z2435,Z5867,Z2435,Z2435⟩,⟨Z3283,(R Z6987 u6 6),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z176,Z3566,(R Z7159 u46 46),Z176⟩,⟨(R Z1063 u5 5),Z4572,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1799,Z5190,Z1799,Z1799⟩,⟨(R u120 Z2686 120),Z6594,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z511,Z3818,(R Z7362 u40 40),Z511⟩,⟨Z1201,(R (R Z4769 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2167 u98 98),Z5392,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2936 121),Z6799,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z706,(R (R Z4048 u8 8) u72 72),Z7586,Z706⟩,⟨(R u27 Z1395 27),(R (R Z4858 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2274,Z5674,Z2274,Z2274⟩,⟨(R u121 Z3143 121),(R (R Z6909 u6 6) u40 40),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z906,Z4308,(R Z7722 u46 46),Z906⟩,⟨Z1532,Z5071,Z1532,Z1532⟩,⟨(R u80 Z2474 80),(R Z6050 u6 6),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u120 Z3310 120),(R (R Z7015 u6 6) u40 40),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31225 ok31225)
