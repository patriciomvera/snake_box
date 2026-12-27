import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s40801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2039929) (lf 1071944679626866720) (lf 57349)) (node (lf 88255274414894044227608610) (lf 3539297) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172895966150788) (lf 9371846792941266337816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264581) (lf 9298276022413756923988) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 96217938911367) (lf 69827243663455) (lf 1071964470836232240) (lf 96217938911367)) (node (lf 59927477755949) (lf 878294296514854936) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 8855392004271011168284) (lf 6376005711) (lf 6376005711)) (node (lf 57731273269289) (lf 135805524607024) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7895918115861830975622) (lf 9482761497348356702400) (lf 990900775847329862) (lf 7895918115861830975622)) (node (lf 516119) (lf 1080971124227833896) (lf 516119) (lf 516119)) (node (lf 14967038151) (lf 8855211866882985787432) (lf 14967038151) (lf 14967038151)) (node (lf 110016824881924623630630988) (lf 882783596853985294) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 122606352326799) (lf 3359035) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919622172) (lf 1116999922857476160) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 139103322218709) (lf 8412616116499787612212) (lf 139103322218709) (lf 139103322218709)) (node (lf 111225898279995991999184976) (lf 1062930883168305172) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 1335431) (lf 8389615723) (lf 8781641058972081029152) (lf 1335431)) (node (lf 8412490009117514285188) (lf 3260781) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899528773) (lf 6346436651858344083484) (lf 4899528773) (lf 4899528773)) (node (lf 128108474425509) (lf 9372026979807314968678) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5436219425) (lf 9408965512754617893054) (lf 1044956066809086000) (lf 5436219425)) (node (lf 16040583343) (lf 878288799225069596) (lf 16040583343) (lf 16040583343)) (node (lf 7583965261) (lf 8855464061865049227292) (lf 7583965261) (lf 7583965261)) (node (lf 128108608659625) (lf 135802840023108) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 85232590957989897477251082) (lf 3227925) (lf 1044957166320730192) (lf 85232590957989897477251082)) (node (lf 2023575) (lf 1116999921515298860) (lf 2023575) (lf 2023575)) (node (lf 15101239449) (lf 7379562412976084877352) (lf 15101239449) (lf 15101239449)) (node (lf 9298240007368015970476) (lf 8191237152325639897102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 35736342749209) (lf 3547567) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114341567) (lf 1026937276360065108) (lf 17114341567) (lf 17114341567)) (node (lf 69825364418591) (lf 9371900854828492554298) (lf 69825364418591) (lf 69825364418591)) (node (lf 958515) (lf 84666422263834) (lf 958515) (lf 958515)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 1153011673150652452) (lf 11074183301)) (node (lf 15503581351) (lf 3506547) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 7379472334386467536924) (lf 745551) (lf 745551)) (node (lf 8707908163813707907236) (lf 98416626106394) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 83418980732527781374738436) (lf 70926889525313) (lf 1044942872669356092) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 1080971123422527516) (lf 4362477613) (lf 4362477613)) (node (lf 51132995625029) (lf 9150341752166807830558) (lf 51132995625029) (lf 51132995625029)) (node (lf 136904835670185) (lf 135805658841168) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 51129237069845) (lf 3522845) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 1144021519413788718) (lf 12953526441) (lf 12953526441)) (node (lf 6241869907) (lf 9150593959243499175976) (lf 6241869907) (lf 6241869907)) (node (lf 132507192058031) (lf 720657307461222420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 123705863954589) (lf 3342667) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268288176160) (lf 1117015865977405536) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332690051105) (lf 9298167925027583557696) (lf 53332690051105) (lf 53332690051105)) (node (lf 1859763) (lf 8117450182627737239578) (lf 1859763) (lf 1859763)))) (node (node (node (lf 335897) (lf 141304224768237) (lf 1153011673150914596) (lf 335897)) (node (lf 127555698237606) (lf 3506557) (lf 127555698237606) (lf 127555698237606)) (node (lf 1925339) (lf 8855274910680699322396) (lf 1925339) (lf 1925339)) (node (lf 131407143297191) (lf 90167940087844) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7822230218758660702340) (lf 141304358772929) (lf 1071977664975962172) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 1116999920575774750) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832803989) (lf 9298113863140357341214) (lf 14832803989) (lf 14832803989)) (node (lf 16846282987) (lf 6051252710184853962766) (lf 16846282987) (lf 16846282987))) (node (node (lf 14832378013) (lf 3457327) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026781) (lf 954870335869190202) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 8264952087519248678956) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926084202601) (lf 1153002877057630228) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6644080675) (lf 3490139) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 1135039055815114819) (lf 1630403) (lf 1630403)) (node (lf 17248821471) (lf 8855464086054305038408) (lf 17248821471) (lf 17248821471)) (node (lf 16712114389) (lf 87964957147168) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 286727) (lf 13872496543863466164280) (lf 8707745996286051516448) (lf 286727)) (node (lf 125905424130211) (lf 3506533) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 9372026936926361485336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 9372026971011221946454) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 113261375774854) (lf 115457138711701987074490430) (lf 999907975236206640) (lf 113261375774854)) (node (lf 1941677) (lf 878304192119652376) (lf 1941677) (lf 1941677)) (node (lf 7449731143) (lf 8265105201110486532124) (lf 7449731143) (lf 7449731143)) (node (lf 66527500738633) (lf 107764152565820) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10330428900450345598996) (lf 3326211) (lf 1071965570347958342) (lf 10330428900450345598996)) (node (lf 1564857) (lf 878300894926897196) (lf 1564857) (lf 1564857)) (node (lf 15101255893) (lf 7379508369780556333096) (lf 15101255893) (lf 15101255893)) (node (lf 110016824868412175078228012) (lf 999877188910448654) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 122608365592719) (lf 3522875) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592303) (lf 963880284506996808) (lf 4362592303) (lf 4362592303)) (node (lf 139103053717661) (lf 9298239976024551850036) (lf 139103053717661) (lf 139103053717661)) (node (lf 132507192107241) (lf 8560280123490093989908) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1597603) (lf 8523833435) (lf 9445732852826087604256) (lf 1597603)) (node (lf 1368103) (lf 3211631) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7084306414808068325404) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706081112293) (lf 9372081032898448162936) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 1812127763) (lf 70927023841377) (lf 1044957166320730160) (lf 1812127763)) (node (lf 1071961176664227982) (lf 878297595318222876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 101553901350691461298487368) (lf 9150620974244193681436) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 136904835915977) (lf 135802974240838) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 102815008776339) (lf 3375385) (lf 1062977062656868432) (lf 102815008776339)) (node (lf 3825639465) (lf 878300895061114926) (lf 3825639465) (lf 3825639465)) (node (lf 16711950537) (lf 9298023796645367906344) (lf 16711950537) (lf 16711950537)) (node (lf 62129856929895) (lf 999877188910710798) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 53330676293663) (lf 3260741) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 1135023667417153620) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862871) (lf 8412724206189379584058) (lf 140202833862871) (lf 140202833862871)) (node (lf 111830139851395718072385586) (lf 990876586591256602) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 122887) (lf 70926889492573) (lf 7305793448880598712356) (lf 122887)) (node (lf 7046766631) (lf 3408249) (lf 7046766631) (lf 7046766631)) (node (lf 876611) (lf 8264925057125391384604) (lf 876611) (lf 876611)) (node (lf 1892455) (lf 135800423841824) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237060) (lf 70926620958785) (lf 990900775847247932) (lf 83418980840616371656237060)) (node (lf 62126769446953) (lf 878294296917508126) (lf 62126769446953) (lf 62126769446953)) (node (lf 12544308438262509879364) (lf 7379535385880762466334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9150634525732254580904) (lf 5903624714399380570126) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51131384602653) (lf 3178789) (lf 51131384602653) (lf 51131384602653)) (node (lf 16711622825) (lf 954870335466537012) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 8855464068462118993960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140203773452463) (lf 738671708118220820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 106113677893785) (lf 3260753) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 1035953271707844708) (lf 141300197695649) (lf 141300197695649)) (node (lf 70925010313297) (lf 9372026958916594040896) (lf 70925010313297) (lf 70925010313297)) (node (lf 8389599349) (lf 1044919782925271066) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 9740205152083657146372) (lf 141304224719069) (lf 120952453562416) (lf 9740205152083657146372)) (node (lf 15772016813) (lf 3408255) (lf 15772016813) (lf 15772016813)) (node (lf 7315529805) (lf 8855301932278463594524) (lf 7315529805) (lf 7315529805)) (node (lf 9076870068535266164902) (lf 7986446384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080579607) (lf 141304224686305) (lf 8781541999571487998020) (lf 2080579607)) (node (lf 101716973625493) (lf 878297596123529256) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 8855464062964560855070) (lf 134705007206597) (lf 134705007206597)) (node (lf 1941613) (lf 7305631307199385174030) (lf 1941613) (lf 1941613))) (node (node (lf 18144022454287) (lf 3375413) (lf 18144022454287) (lf 18144022454287)) (node (lf 33539064438813) (lf 1035935129162006586) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555767837) (lf 8265096202707324796972) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926084202545) (lf 1044916484390223892) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1368227) (lf 3277149) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 1135043458626453624) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101304993) (lf 9150620998433449492552) (lf 15101304993) (lf 15101304993)) (node (lf 16980549813) (lf 990879885126139936) (lf 16980549813) (lf 16980549813))))) (node (node (node (node (lf 548883) (lf 16712114361) (lf 999887084515360800) (lf 548883)) (node (lf 125905692598437) (lf 3424615) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093634) (lf 7822131141761518780444) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 59930162274341) (lf 9298240000213807661152) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 401423) (lf 141304358887647) (lf 1153030364848504880) (lf 401423)) (node (lf 61026184060943) (lf 963877532842246168) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 9298122869240100470812) (lf 7449731087) (lf 7449731087)) (node (lf 66528037642281) (lf 135802974158908) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 101715631349909) (lf 3383707) (lf 8707908146763358076998) (lf 101715631349909)) (node (lf 1564851) (lf 900827139401121836) (lf 1564851) (lf 1564851)) (node (lf 15101255881) (lf 9297969753449839362088) (lf 15101255881) (lf 15101255881)) (node (lf 139104396091621) (lf 1152999578522746894) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8191210140627843104910) (lf 3309885) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341791) (lf 1080973874818842696) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976811278492) (lf 9298059835337991585850) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153054011731837160) (lf 7231844337501482516506) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 303109) (lf 16980599019) (lf 882795691481890852) (lf 303109)) (node (lf 6912598055) (lf 3441009) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 8264898035527627112476) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644005) (lf 98415820537870) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161240211) (lf 70927023808577) (lf 1062977062656868400) (lf 14161240211)) (node (lf 3288719401) (lf 878307490923020316) (lf 3288719401) (lf 3288719401)) (node (lf 102157552558725185994768402) (lf 9298275991627431346204) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132506789388489) (lf 122057803939920) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 981886983952629915) (lf 3162395) (lf 1153051255569743952) (lf 981886983952629915)) (node (lf 4362543129) (lf 954870335063883822) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227720) (lf 8486403086197690269736) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 62129856897071) (lf 1152999578523009038) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6509830173) (lf 3211591) (lf 6509830173) (lf 6509830173)) (node (lf 70922862583857) (lf 1035945575126450262) (lf 70922862583857) (lf 70922862583857)) (node (lf 8265145767599913156766) (lf 9298167921729048674362) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2007251) (lf 1071941381091885082) (lf 2007251) (lf 2007251)))) (node (node (node (lf 10134610055) (lf 68727329366077) (lf 8707745998485074772004) (lf 10134610055)) (node (lf 7046832169) (lf 3506553) (lf 7046832169) (lf 7046832169)) (node (lf 1679555) (lf 7379508363183486566428) (lf 1679555) (lf 1679555)) (node (lf 108203214782563847118798886) (lf 135800424103968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117108525703317) (lf 141304359002353) (lf 1153030364848504892) (lf 117108525703317)) (node (lf 434227) (lf 878304192522305566) (lf 434227) (lf 434227)) (node (lf 12544308438262509764628) (lf 8855274911780210950174) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7449976939) (lf 8117234003248553295886) (lf 7449976939) (lf 7449976939))) (node (node (lf 10478164998020239958036) (lf 3309861) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11585104751533025091634) (lf 1035935128759353396) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853147) (lf 9150620980841263448104) (lf 14832853147) (lf 14832853147)) (node (lf 9372026984762365821102) (lf 882786895388868628) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 864779649745649816) (lf 3473749) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 140750441922720) (lf 1144039662764933220) (lf 140750441922720) (lf 140750441922720)) (node (lf 12987084341976450695248) (lf 9371900862525073948744) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8389566565) (lf 8560280126788628873242) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 11544002692) (lf 1153060609606975708) (lf 130849266171952) (lf 11544002692)) (node (lf 102266259734690) (lf 3539327) (lf 102266259734690) (lf 102266259734690)) (node (lf 14832738501) (lf 8412616103305648078876) (lf 14832738501) (lf 14832738501)) (node (lf 66527500755045) (lf 12013142064) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671562903) (lf 141303956250817) (lf 1062957271447371844) (lf 10671562903)) (node (lf 1098979476296319124) (lf 900827139132686376) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641470535) (lf 9372026940224896368670) (lf 52232641470535) (lf 52232641470535)) (node (lf 59930565189677) (lf 8707583856803861233678) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 52228882915343) (lf 3506485) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 1144021520219095098) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726983244) (lf 9298239971626505338924) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 62129722695729) (lf 8191237155624174780436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 55528088969251) (lf 3211615) (lf 55528088969251) (lf 55528088969251)) (node (lf 97926681079912863791333380) (lf 8264843990133075312664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 9372062992111659581512) (lf 6913040483) (lf 6913040483)) (node (lf 991351) (lf 1071944679626768416) (lf 991351) (lf 991351))))) (node (node (node (node (lf 1204357) (lf 16712016057) (lf 1153009474127659040) (lf 1204357)) (node (lf 125906229502117) (lf 3309929) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 8855148809891132719132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678058756990325784612) (lf 8855473108646722584676) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5436219407) (lf 9445881521099734106334) (lf 129749620490288) (lf 5436219407)) (node (lf 91277957943850287122137102) (lf 1080971123154092056) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845519) (lf 9150593952646429409308) (lf 16040845519) (lf 16040845519)) (node (lf 108807751488355205487591464) (lf 1112497972765573188) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1269787) (lf 3162383) (lf 1044956066809086032) (lf 1269787)) (node (lf 1564823) (lf 1035935128222482476) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 8855274917277769089064) (lf 14430052505) (lf 14430052505)) (node (lf 139104127590573) (lf 990869989521588238) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18144022470681) (lf 3408193) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341855) (lf 1144024264971190339) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701915) (lf 8486457139288823463994) (lf 69825498701915) (lf 69825498701915)) (node (lf 140753663525096) (lf 738675004505620506) (lf 140753663525096) (lf 140753663525096)))) (node (node (node (lf 4630814725) (lf 17114816731) (lf 999889283538354212) (lf 4630814725)) (node (lf 15503532199) (lf 3359091) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325892) (lf 9150341751067296202780) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307497435301) (lf 98416223191060) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 46731190542357) (lf 70926889590897) (lf 1153052355081388080) (lf 46731190542357)) (node (lf 7583703087) (lf 1008913529384468508) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 7084306415907579953182) (lf 14430134419) (lf 14430134419)) (node (lf 128108474212521) (lf 129754385449040) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 18143888236565) (lf 3293467) (lf 8781713156148537688168) (lf 18143888236565)) (node (lf 12953526453) (lf 1035935128356700206) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253129368) (lf 8265096200508301541416) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 110620845065368920025317422) (lf 8707863079980758712334) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 53330676293657) (lf 3195211) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 1144031966183538774) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371950412022486253726) (lf 9372062984415078187066) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2056419) (lf 990876586591354906) (lf 2056419) (lf 2056419)))) (node (node (node (lf 13356032135) (lf 114852675792889672658288700) (lf 999889283538616356) (lf 13356032135)) (node (lf 101166412513444) (lf 3375485) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794255) (lf 7379535384781250838556) (lf 1794255) (lf 1794255)) (node (lf 128108608643271) (lf 98417297031204) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 117110136283269) (lf 141304358969569) (lf 129749620490300) (lf 117110136283269)) (node (lf 1532083) (lf 1008913529518686238) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 9298059819944828796958) (lf 121510330785989) (lf 121510330785989)) (node (lf 15906726115) (lf 693632411967373326) (lf 15906726115) (lf 15906726115))) (node (node (lf 10537361557) (lf 3457321) (lf 10537361557) (lf 10537361557)) (node (lf 16845856923) (lf 1135014320561684532) (lf 16845856923) (lf 16845856923)) (node (lf 14698569883) (lf 9298275998224501112872) (lf 14698569883) (lf 14698569883)) (node (lf 62129856946281) (lf 999880487445331988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1008911880453079192) (lf 3408215) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 1144040762276560998) (lf 565315) (lf 565315)) (node (lf 12987084341976316379168) (lf 8855446071655795523656) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 7852564533) (lf 738678303845810208) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 112161730035844) (lf 2089087) (lf 990899676335603760) (lf 112161730035844)) (node (lf 128655344124066) (lf 107215269134347) (lf 128655344124066) (lf 128655344124066)) (node (lf 1810637) (lf 9298059818845317169180) (lf 1810637) (lf 1810637)) (node (lf 62129454243913) (lf 122057803939888) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429642899) (lf 9482770506747171700928) (lf 8707908145663846449220) (lf 14429642899)) (node (lf 466983) (lf 1026927928699289640) (lf 466983) (lf 466983)) (node (lf 12618104419007622332438) (lf 6641602578033813061672) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727060930637) (lf 738668409583337486) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88521357615247) (lf 3424567) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311901) (lf 1008913531800387648) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715324264476) (lf 9371846805035894243374) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 70926084153425) (lf 8117459186528457113620) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 29139809902597) (lf 3375457) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412670172896167502018) (lf 8855193843688383250456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772459235) (lf 9298167936022699835476) (lf 15772459235) (lf 15772459235)) (node (lf 2040055) (lf 87966299422752) (lf 2040055) (lf 2040055)))))) (node (node (node (node (node (lf 90117) (lf 13872528070710259515496) (lf 882793493264105504) (lf 90117)) (node (lf 88255274378863047984037892) (lf 3375461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8855401009271242670104) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 9372081013107238862932) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 113811198697607) (lf 115457138711704186634747998) (lf 1153029265336860720) (lf 113811198697607)) (node (lf 59927477723173) (lf 878296495538143256) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449747535) (lf 9150539909450900865052) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 130853897093168) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1253401) (lf 3162371) (lf 999907975236288582) (lf 1253401)) (node (lf 319511) (lf 1116999921246863400) (lf 319511) (lf 319511)) (node (lf 14967038103) (lf 6862972514117985091624) (lf 14967038103) (lf 14967038103)) (node (lf 110016824881924623630630956) (lf 891790796242944014) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 122608365609119) (lf 3391803) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899516968988) (lf 1135014321366990912) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890928797) (lf 8855337974269622157364) (lf 123709890928797) (lf 123709890928797)) (node (lf 111225898279995991999184944) (lf 1071938082557263892) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 1597575) (lf 8389615707) (lf 9445723845626832846880) (lf 1597575)) (node (lf 8412526037914533249156) (lf 3309933) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 6420223628153316507676) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307497681093) (lf 9298276037806919712880) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1204243) (lf 2105473) (lf 1062970465587003440) (lf 1204243)) (node (lf 16040452239) (lf 878294296783290396) (lf 16040452239) (lf 16040452239)) (node (lf 6510223433) (lf 9150611967044938924060) (lf 6510223433) (lf 6510223433)) (node (lf 136905372803303) (lf 1112516664463523908) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 85232590957988797898440714) (lf 3277077) (lf 1062971565098647632) (lf 85232590957988797898440714)) (node (lf 9076653869361316282518) (lf 1135001672419401772) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711852233) (lf 8265006128515753967656) (lf 16711852233) (lf 16711852233)) (node (lf 9298226494919463764140) (lf 8781532962685419290638) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 53328528793625) (lf 3178821) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819325103) (lf 1035944475614822484) (lf 12819325103) (lf 12819325103)) (node (lf 105785658228184424664186958) (lf 8265105217603160948794) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1007715) (lf 882790193923751962) (lf 1007715) (lf 1007715)))) (node (node (node (lf 13221666949) (lf 70926889607277) (lf 882795691481989156) (lf 13221666949)) (node (lf 15503515783) (lf 3539315) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 7822194192156302082076) (lf 876623) (lf 876623)) (node (lf 9003056068993060733092) (lf 135800021450778) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 83418980840616371656237074) (lf 70926889394241) (lf 1071964470836232252) (lf 83418980840616371656237074)) (node (lf 62126769446957) (lf 1116999920441557020) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995624981) (lf 9297915704756752678942) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150666052579048063176) (lf 140749501890640) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 51131384569883) (lf 3473695) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526425) (lf 878304193998700596) (lf 12953526425) (lf 12953526425)) (node (lf 8255152219) (lf 9298167911833444024360) (lf 8255152219) (lf 8255152219)) (node (lf 140203907735727) (lf 720657309608706068) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106113677910169) (lf 3178833) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268019740704) (lf 1135030259721961539) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329681) (lf 9371954901322555981888) (lf 70925010329681) (lf 70925010329681)) (node (lf 1728691) (lf 891797393983979546) (lf 1728691) (lf 1728691)))) (node (node (node (lf 598041) (lf 141304224768221) (lf 107756703416368) (lf 598041)) (node (lf 127555698237604) (lf 3539325) (lf 127555698237604) (lf 127555698237604)) (node (lf 1053962173398220994) (lf 9150422815860589019164) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9076870068535266394310) (lf 135800692539428) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822230220957683957892) (lf 141304224751857) (lf 891820483728162884) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 1135014319085289502) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416773) (lf 9298122870339612098590) (lf 16443416773) (lf 16443416773)) (node (lf 1958123) (lf 720654008926339086) (lf 1958123) (lf 1958123))) (node (node (lf 14832345237) (lf 3506479) (lf 14832345237) (lf 14832345237)) (node (lf 68723839311931) (lf 963877535123947578) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 8264979109117012951084) (lf 51133398294557) (lf 51133398294557)) (node (lf 62129856913489) (lf 882786895388966932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11208532131) (lf 3178845) (lf 11208532131) (lf 11208532131)) (node (lf 1728707) (lf 1135039060579942512) (lf 1728707) (lf 1728707)) (node (lf 15101321377) (lf 9150611991234194735176) (lf 15101321377) (lf 15101321377)) (node (lf 16712114357) (lf 882793492458635296) (lf 16712114357) (lf 16712114357))))) (node (node (node (node (lf 155659) (lf 13872528070710259417144) (lf 9445615759235775758368) (lf 155659)) (node (lf 99517413499043) (lf 3539301) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 6198817663272125448220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731139018789) (lf 9298185957018279116896) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113261375897743) (lf 141304358985967) (lf 1044943972181000240) (lf 113261375897743)) (node (lf 15906218149) (lf 878307490654584856) (lf 15906218149) (lf 15906218149)) (node (lf 5302181903) (lf 8412679153700431380508) (lf 5302181903) (lf 5302181903)) (node (lf 66527500738601) (lf 107760126033980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 88520954929301) (lf 3416479) (lf 1153030364848586822) (lf 88520954929301)) (node (lf 1515687) (lf 878304193461829676) (lf 1515687) (lf 1515687)) (node (lf 14430150857) (lf 8264952085320225423400) (lf 14430150857) (lf 14430150857)) (node (lf 110016824881924623227781164) (lf 1044913185855242254) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7010483411371519295630) (lf 3178813) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592287) (lf 1008916280780783688) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344076) (lf 9372026952319524274228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303419363565) (lf 8560289130689348747284) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 873787397950718084) (lf 8523833403) (lf 8781713116566119088160) (lf 873787397950718084)) (node (lf 3154452519) (lf 3260783) (lf 3154452519) (lf 3154452519)) (node (lf 5436416069) (lf 7379454319987958022172) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132933) (lf 806232303759261710) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10134659219) (lf 70927023841345) (lf 1062971565098647600) (lf 10134659219)) (node (lf 26941189365801) (lf 810733699330375708) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167571) (lf 9150666010240467468316) (lf 5839167571) (lf 5839167571)) (node (lf 136904835915945) (lf 1112511167039520838) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 120409073901723) (lf 3408153) (lf 1071984262045827152) (lf 120409073901723)) (node (lf 3825639449) (lf 878304193596047406) (lf 3825639449) (lf 3825639449)) (node (lf 15101141145) (lf 9371810772940340330536) (lf 15101141145) (lf 15101141145)) (node (lf 69826572574827) (lf 1044913185855504398) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214830105) (lf 3293509) (lf 2214830105) (lf 2214830105)) (node (lf 17114325167) (lf 1144030866671910996) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 8486511182484352008250) (lf 140202833862815) (lf 140202833862815)) (node (lf 2023669) (lf 999883785980215322) (lf 2023669) (lf 2023669)))) (node (node (node (lf 581639) (lf 70926889492541) (lf 882795692287361060) (lf 581639)) (node (lf 3288670245) (lf 3424633) (lf 3288670245) (lf 3288670245)) (node (lf 876635) (lf 8412499009715336232988) (lf 876635) (lf 876635)) (node (lf 57731273482279) (lf 87966299349024) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 99516071190675) (lf 70926084087873) (lf 999907975236206652) (lf 99516071190675)) (node (lf 7583703081) (lf 878296495940796446) (lf 7583703081) (lf 7583703081)) (node (lf 12544200348022960848916) (lf 7822257243650597011486) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9150666052579047833768) (lf 666610813397794830) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 51131384569877) (lf 3195173) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622809) (lf 963877534721294388) (lf 16711622809) (lf 16711622809)) (node (lf 14967087323) (lf 9150611973642008690728) (lf 14967087323) (lf 14967087323)) (node (lf 9372026984762366017742) (lf 8117306064141126238228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 123705863938201) (lf 3293521) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115624272032) (lf 1080989267981631588) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332555735073) (lf 9298276011418640646208) (lf 53332555735073) (lf 53332555735073)) (node (lf 8121131109) (lf 1062934181703188506) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 122891) (lf 141304224653533) (lf 122052099407920) (lf 122891)) (node (lf 15772115117) (lf 3441023) (lf 15772115117) (lf 15772115117)) (node (lf 6241755205) (lf 9298023790048298139676) (lf 6241755205) (lf 6241755205)) (node (lf 9076870067985174806694) (lf 16576380976) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5838675991) (lf 141304224686273) (lf 990899676335702084) (lf 5838675991)) (node (lf 134702322458773) (lf 878300894658461736) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 9298185920734395400222) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722712165) (lf 720654011073822734) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 52229017165851) (lf 3391797) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570860077) (lf 1080971125435793466) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 9298113870836938735660) (lf 68725987057693) (lf 68725987057693)) (node (lf 62129856716849) (lf 7305793440084505690132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1859747) (lf 3293533) (lf 1859747) (lf 1859747)) (node (lf 55531042021381) (lf 1144050657881211000) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345474209) (lf 9371981927318366765128) (lf 141302345474209) (lf 141302345474209)) (node (lf 16443547861) (lf 999887084515098656) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 548899) (lf 17249018089) (lf 1044923081460154400) (lf 548899)) (node (lf 125906229469349) (lf 3457383) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 7895918118056491204636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 9372026976508780085344) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 663567) (lf 141304358756543) (lf 120952453726256) (lf 663567)) (node (lf 11142112670088899641358) (lf 1008913529116033048) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 9371909845535072895004) (lf 14966972615) (lf 14966972615)) (node (lf 62129453998121) (lf 5369200691) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10805780629) (lf 3211529) (lf 8781713137456840015942) (lf 10805780629)) (node (lf 1466535) (lf 954870334929666092) (lf 1466535) (lf 1466535)) (node (lf 16711950551) (lf 7084387486198430908456) (lf 16711950551) (lf 16711950551)) (node (lf 132507057823917) (lf 882783596854083598) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 8191210140627843072142) (lf 3326269) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341883) (lf 1117002671837872200) (lf 8523341883) (lf 8523341883)) (node (lf 9298154428528259072156) (lf 9371846811632964010042) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 132507124990184) (lf 720660608143589402) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 565253) (lf 16980599003) (lf 891802890870849572) (lf 565253)) (node (lf 11342766243) (lf 3457393) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147973) (lf 8412471988117571960860) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474179749) (lf 135799215882254) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7748434236364146507923) (lf 70927023743073) (lf 1071984262045827120) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 900827138327379996) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 9372062967922403770396) (lf 14430150867) (lf 14430150867)) (node (lf 132506789388457) (lf 135804584968272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 981886983818403986) (lf 3195163) (lf 1153052355081388112) (lf 981886983818403986)) (node (lf 8120705081) (lf 963877534318641198) (lf 8120705081) (lf 8120705081)) (node (lf 1008923978503880856) (lf 8855337967672552390696) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 69826572574767) (lf 8191345238716696985614) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 53330676293661) (lf 3227975) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221944865) (lf 1080981571400237142) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918371161194654) (lf 9371954898024021098554) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2007219) (lf 1153006175592513562) (lf 2007219) (lf 2007219)))) (node (node (node (lf 11208351879) (lf 68727329235005) (lf 8781532974780047196196) (lf 11208351879)) (node (lf 89464347826477860678582308) (lf 3539321) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 8412526031313100505116) (lf 1794253) (lf 1794253)) (node (lf 108203214755541699262988326) (lf 1112511164489383968) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 99516071190661) (lf 141304359002337) (lf 120952453726268) (lf 99516071190661)) (node (lf 483379) (lf 878307491057238046) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 9150422816960100646942) (lf 14832804051) (lf 14832804051)) (node (lf 7449960547) (lf 8781316789903305113614) (lf 7449960547) (lf 7449960547))) (node (node (lf 88521223397525) (lf 3326245) (lf 88521223397525) (lf 88521223397525)) (node (lf 94905178124558541550665754) (lf 1080971125033140276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070931) (lf 9150666016837537234984) (lf 14967070931) (lf 14967070931)) (node (lf 9372026984762097385646) (lf 891794094777827348) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1008894837821505688) (lf 3490133) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1153027620231119008) (lf 1080990367493259366) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600452128) (lf 8855401035659521736776) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8389566549) (lf 8707854079378573721626) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13691486340) (lf 1153060609606910172) (lf 140746078781488) (lf 13691486340)) (node (lf 128654538801314) (lf 3309953) (lf 128654538801314) (lf 128654538801314)) (node (lf 15906480325) (lf 8486403079600620503068) (lf 15906480325) (lf 15906480325)) (node (lf 57731273498697) (lf 16576544816) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10268893319) (lf 141303956119745) (lf 1071964470836330564) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 954870334661230632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9298275992726942973982) (lf 52232641372183) (lf 52232641372183)) (node (lf 68726792478765) (lf 8781370833098833657870) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86441664369572614550798358) (lf 3522869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 900827140743299136) (lf 68723839311925) (lf 68723839311925)) (node (lf 105180088500219139439820828) (lf 9372080991117006307372) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926084186193) (lf 8560172037099036901396) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 29140078338083) (lf 3277151) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681115941660810297348) (lf 8855139800492854706200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181475939) (lf 9372081006510169096264) (lf 7181475939) (lf 7181475939)) (node (lf 1040503) (lf 1153009474127396896) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1335429) (lf 9445854497302812360888) (lf 8191345248612301635616) (lf 1335429)) (node (lf 125905692565637) (lf 3178861) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 9150296715071022415900) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304034852) (lf 9150621013826612281444) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 401441) (lf 9445881521099734106302) (lf 130849266335792) (lf 401441)) (node (lf 11745419407) (lf 1116999920173121560) (lf 11745419407) (lf 11745419407)) (node (lf 14966972559) (lf 9298167905236374257692) (lf 14966972559) (lf 14966972559)) (node (lf 132506789404901) (lf 107757508788275) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 32437673631771) (lf 3211535) (lf 1062970465587003472) (lf 32437673631771)) (node (lf 2023615) (lf 1080958476085461003) (lf 2023615) (lf 2023615)) (node (lf 16711868569) (lf 9150422822457658785832) (lf 16711868569) (lf 16711868569)) (node (lf 9298240007368016167116) (lf 999877188910546958) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2214846493) (lf 3440961) (lf 2214846493) (lf 2214846493)) (node (lf 12953575611) (lf 1144024269602144328) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701911) (lf 8855392020763685584954) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007733) (lf 738675005310926874) (lf 1007733) (lf 1007733)))) (node (node (node (lf 1220741) (lf 17114816699) (lf 1044925280483147812) (lf 1220741)) (node (lf 11745419427) (lf 3391859) (lf 11745419427) (lf 11745419427)) (node (lf 647245) (lf 9297915703657241051164) (lf 647245) (lf 647245)) (node (lf 134705543946405) (lf 98416223453204) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801155093) (lf 70926889590881) (lf 891820483057057852) (lf 46732801155093)) (node (lf 35737416605737) (lf 1026927927893983260) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 7822176178857304195102) (lf 14698569875) (lf 14698569875)) (node (lf 136905372803273) (lf 129750358917200) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 33537319477275) (lf 3326235) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622761) (lf 1080971124630487086) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867118911640) (lf 9298113868637915480104) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 110621361578709332567638062) (lf 8781713106670514438158) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 6510092321) (lf 3244363) (lf 6510092321) (lf 6510092321)) (node (lf 96716463925156082222497824) (lf 1026943873429831776) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 9371846814931498893376) (lf 1843297) (lf 1843297)) (node (lf 2056403) (lf 1044919782925107226) (lf 2056403) (lf 2056403)))) (node (node (node (lf 891803995751956615) (lf 114852675792889672121417788) (lf 1044925280483409956) (lf 891803995751956615)) (node (lf 1044936279962468516) (lf 3391869) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925327) (lf 7822257242551085383708) (lf 1925327) (lf 1925327)) (node (lf 131407277777095) (lf 882795691481915428) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6641530511650192507012) (lf 141304358969537) (lf 130849266335804) (lf 6641530511650192507012)) (node (lf 1466531) (lf 1026927928028200990) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 9371846796239801221150) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846266603) (lf 693632413309550606) (lf 16846266603) (lf 16846266603))) (node (node (lf 14832345243) (lf 3522857) (lf 14832345243) (lf 14832345243)) (node (lf 1126004372998078618) (lf 1144021519816441908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846119067) (lf 9372080988917983051816) (lf 16846119067) (lf 16846119067)) (node (lf 70926084202605) (lf 1044916484390125588) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1008911880453062808) (lf 3424599) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 581699) (lf 1117024657037197379) (lf 581699) (lf 581699)) (node (lf 15101321437) (lf 9298167929425630068808) (lf 15101321437) (lf 15101321437)) (node (lf 7852433461) (lf 7231862355198526914592) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1171471) (lf 70927023825007) (lf 999906875724562480) (lf 1171471)) (node (lf 1417261) (lf 138551552344075) (lf 1417261) (lf 1417261)) (node (lf 1941709) (lf 9371846795140289593372) (lf 1941709) (lf 1941709)) (node (lf 62129454243881) (lf 135804584968240) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10671546503) (lf 9482770506747171569856) (lf 9445777908613570691140) (lf 10671546503)) (node (lf 466967) (lf 1035935127954047016) (lf 466967) (lf 466967)) (node (lf 12618104422856248573974) (lf 6862963506918730334248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727060930605) (lf 8191093037137563779086) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 122606352326811) (lf 3473719) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810925) (lf 1026927930309902400) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766869) (lf 8855464071760653877294) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926084153393) (lf 8560181044298291658772) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 55528894308389) (lf 3440993) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 8855247886883911794712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007331) (lf 9298185950421209350228) (lf 15504007331) (lf 15504007331)) (node (lf 2089207) (lf 990879885126238240) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 155653) (lf 113643749955258445950943288) (lf 8117450185926272122912) (lf 155653)) (node (lf 88255274414894044026257412) (lf 3391845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 8855446045267516456984) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162520101) (lf 9298167937122211463254) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 95668115988614) (lf 115457138711704186634747966) (lf 108857020432432) (lf 95668115988614)) (node (lf 1417381) (lf 878297595049787416) (lf 1417381) (lf 1417381)) (node (lf 5436465167) (lf 9298113862040845713436) (lf 5436465167) (lf 5436465167)) (node (lf 62129454227529) (lf 135805658841136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214797333) (lf 3227907) (lf 1044943972181082182) (lf 2214797333)) (node (lf 93696104730989123072213014) (lf 1135014319756378152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430036119) (lf 6862999535715749363752) (lf 14430036119) (lf 14430036119)) (node (lf 110016382146554406048989228) (lf 78070694674446) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 122606218076303) (lf 3440955) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 1144021520621748288) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 9371846808334429126708) (lf 139103322218701) (lf 139103322218701)) (node (lf 111225898279995991730552880) (lf 1153002877057892372) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 1335443) (lf 8389615675) (lf 8707863089876363362336) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3342701) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 6641584557038233780252) (lf 5436416071) (lf 5436416071)) (node (lf 130307497681061) (lf 9372063014101892137072) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1812111379) (lf 70927023841401) (lf 1071977664975962160) (lf 1812111379)) (node (lf 131403384938639) (lf 774704900767711243) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 9298185919634883772444) (lf 7583965257) (lf 7583965257)) (node (lf 132506789404873) (lf 1112519962998456388) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 85232590957989897410068490) (lf 3293461) (lf 1071978764487606352) (lf 85232590957989897410068490)) (node (lf 1515577) (lf 1135014320024813612) (lf 1515577) (lf 1515577)) (node (lf 14295834777) (lf 8855301938875533361192) (lf 14295834777) (lf 14295834777)) (node (lf 9298240007367613317292) (lf 891790796914212878) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 4362346527) (lf 3195205) (lf 4362346527) (lf 4362346527)) (node (lf 12819325087) (lf 1080980471888609364) (lf 12819325087) (lf 12819325087)) (node (lf 105784551419033653416149022) (lf 8855401027962940342330) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1007699) (lf 891797393312710682) (lf 1007699) (lf 1007699)))) (node (node (node (lf 13221798021) (lf 68727732019293) (lf 90165322678308) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 3252619) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647179) (lf 9297933718055750565916) (lf 647179) (lf 647179)) (node (lf 9003074083391570215076) (lf 1112519960179884058) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83418980840614172431630340) (lf 70926621089889) (lf 1153029265336860732) (lf 83418980840614172431630340)) (node (lf 7583703085) (lf 1135014318951071772) (lf 7583703085) (lf 7583703085)) (node (lf 64327672045637) (lf 9150359766565317345310) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150666052579048063144) (lf 1112518865902731368) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 33537319477269) (lf 3490079) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 878307492533633076) (lf 16711688377) (lf 16711688377)) (node (lf 6241869851) (lf 9371954888128416448552) (lf 6241869851) (lf 6241869851)) (node (lf 132507191861423) (lf 738671705970737172) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 123705863954585) (lf 3211601) (lf 123705863954585) (lf 123705863954585)) (node (lf 96718788228420168508112928) (lf 1135030264486920288) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332689952801) (lf 9150666030031676768320) (lf 53332689952801) (lf 53332689952801)) (node (lf 9224480056518695862450) (lf 990876586591518746) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 598057) (lf 139105067180253) (lf 108856349261872) (lf 598057)) (node (lf 11745468579) (lf 3359103) (lf 11745468579) (lf 11745468579)) (node (lf 5436448837) (lf 9297996768450533867548) (lf 5436448837) (lf 5436448837)) (node (lf 9076870068535266394278) (lf 4026949680) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7822230220957885309060) (lf 141304224751841) (lf 8560181070686570725444) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 1144021518340046878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295802005) (lf 8412724190796216795166) (lf 14295802005) (lf 14295802005)) (node (lf 1925347) (lf 720654009731645454) (lf 1925347) (lf 1925347))) (node (node (lf 990879889489084564) (lf 3522863) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064504349) (lf 1008913531397734458) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767885) (lf 8265006130714777223212) (lf 53332555767885) (lf 53332555767885)) (node (lf 62129856913457) (lf 891794094777925652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1351843) (lf 3195229) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 1144046255204073539) (lf 1859779) (lf 1859779)) (node (lf 141302345490593) (lf 9371972920119112007752) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980549861) (lf 891800691847594016) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 286731) (lf 17249018101) (lf 891800692518862880) (lf 286731)) (node (lf 99517413531813) (lf 3359079) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 6862900449926877265948) (lf 127008023060679) (lf 127008023060679)) (node (lf 64328745918533) (lf 8855473106447699329120) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 927837191354310790) (lf 141304358985951) (lf 1062958370958917680) (lf 927837191354310790)) (node (lf 1433647) (lf 900827138058944536) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8855401011470265925660) (lf 7449862223) (lf 7449862223)) (node (lf 57731139051561) (lf 135802839924796) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10268893333) (lf 3514795) (lf 8707863110767084290118) (lf 10268893333)) (node (lf 1515671) (lf 878307491996762156) (lf 1515671) (lf 1515671)) (node (lf 16711868629) (lf 8855247895680004816936) (lf 16711868629) (lf 16711868629)) (node (lf 132507057873125) (lf 1062927584633159694) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 8191075032088930599054) (lf 3195197) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523358271) (lf 1026930679290298440) (lf 8523358271) (lf 8523358271)) (node (lf 8265136760400524181660) (lf 8412616119798322495546) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141303419363561) (lf 6051252716781923729434) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1089541) (lf 8255266875) (lf 9445804910420125663264) (lf 1089541)) (node (lf 6912548903) (lf 3285391) (lf 6912548903) (lf 6912548903)) (node (lf 7047028805) (lf 7822176177757792567324) (lf 7047028805) (lf 7047028805)) (node (lf 130307766132901) (lf 1112477078420455438) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403094675) (lf 70927023808625) (lf 1071978764487606320) (lf 10403094675)) (node (lf 35737416622125) (lf 878300893853155356) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 9298239962830412316700) (lf 6107603027) (lf 6107603027)) (node (lf 128108608430249) (lf 120958292295760) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 837756402579759250) (lf 3490073) (lf 1153049056546455632) (lf 837756402579759250)) (node (lf 8120639541) (lf 878307492130979886) (lf 8120639541) (lf 8120639541)) (node (lf 16711950489) (lf 8265042157312772997160) (lf 16711950489) (lf 16711950489)) (node (lf 69826572574823) (lf 1062927584633421838) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 1008923977362178134) (lf 17114325151) (lf 17114325151)) (node (lf 140202699579551) (lf 8855446063959214129210) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056437) (lf 1044919782925008922) (lf 2056437) (lf 2056437)))) (node (node (node (lf 4764852231) (lf 70926889361469) (lf 8117450188125295378468) (lf 4764852231)) (node (lf 57727649128485) (lf 3449251) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291233317385855844362) (lf 9150368772665060474908) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 61029942616135) (lf 98417028759584) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136283283) (lf 116061638510497148122693696) (lf 1062958370958917692) (lf 117110136283283)) (node (lf 7583834161) (lf 878297595452440606) (lf 7583834161) (lf 7583834161)) (node (lf 12544308438262509879316) (lf 7896044219945569435678) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9150666052578913616040) (lf 666610814203101198) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 85837127663781805736280084) (lf 3227941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9150449853405299277976) (lf 1008913530995081268) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853203) (lf 9298185926231953539112) (lf 14832853203) (lf 14832853203)) (node (lf 9372026984762366017710) (lf 8707601874500905631764) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 123708011454621) (lf 3227987) (lf 123708011454621) (lf 123708011454621)) (node (lf 140750441922744) (lf 1117018065000661092) (lf 140750441922744) (lf 140750441922744)) (node (lf 70925010313249) (lf 9372062987713613070400) (lf 70925010313249) (lf 70925010313249)) (node (lf 8121131093) (lf 1071941381092147226) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 221195) (lf 139104664527069) (lf 127550328635440) (lf 221195)) (node (lf 12550791331) (lf 3473791) (lf 12550791331) (lf 12550791331)) (node (lf 7315497029) (lf 7822320292945868685340) (lf 7315497029) (lf 7315497029)) (node (lf 1908841) (lf 107764152565808) (lf 1908841) (lf 1908841))) (node (node (lf 5838725143) (lf 141304224555201) (lf 999906875724660804) (lf 5838725143)) (node (lf 828761849185206420) (lf 878304193193394216) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002017000365523092) (lf 9150666011339979096094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727060930667) (lf 8117288046444081840142) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 52229017165847) (lf 3424565) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723570860061) (lf 1116999922454822970) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556749) (lf 9298167914032467279916) (lf 68725718556749) (lf 68725718556749)) (node (lf 70926084186217) (lf 882786896194338836) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1351717) (lf 3342685) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904130) (lf 1144052852273938499) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17248821409) (lf 9150666034429723279432) (lf 17248821409) (lf 17248821409)) (node (lf 16443547829) (lf 1044923081459892256) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956185273) (lf 1062937480238071840) (lf 77978150488493595035746308)) (node (lf 125905424130181) (lf 3506535) (lf 125905424130181) (lf 125905424130181)) (node (lf 8486430125394151096454) (lf 8264852999531353325596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 9298276029010826690656) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288604687) (lf 140204578824415) (lf 122052099571760) (lf 3288604687)) (node (lf 11142328850567662002214) (lf 1026927927625547800) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 8412724189696705167388) (lf 16040714439) (lf 16040714439)) (node (lf 66527500509225) (lf 7986610236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12416458905) (lf 3227913) (lf 9445795924111591833670) (lf 12416458905)) (node (lf 1466519) (lf 963877534184423468) (lf 1466519) (lf 1466519)) (node (lf 15101255833) (lf 7822257249148155150376) (lf 15101255833) (lf 15101255833)) (node (lf 139104396091597) (lf 891790796243042318) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 8191210140077751713934) (lf 3350935) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 1135017070347386952) (lf 4228243487) (lf 4228243487)) (node (lf 9298167940976408625308) (lf 8265096210403906191418) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140753663541484) (lf 8560009910810986151962) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 2483200005) (lf 16980598971) (lf 90165322580004) (lf 2483200005)) (node (lf 11745435815) (lf 3482023) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 8486258964412544385052) (lf 15638012103) (lf 15638012103)) (node (lf 134706081079493) (lf 98415820800014) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1220629) (lf 70927023743041) (lf 1071986461069115440) (lf 1220629)) (node (lf 4362477615) (lf 954870333855924252) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 9372080982320913285148) (lf 14698586323) (lf 14698586323)) (node (lf 136904835899593) (lf 127555362160720) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 981886983952621714) (lf 3244315) (lf 9445732885811436437596) (lf 981886983952621714)) (node (lf 8120639529) (lf 1008913530592428078) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227672) (lf 9150485872852442087464) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 69826438291503) (lf 8781641049076476379150) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4362346521) (lf 3293511) (lf 4362346521) (lf 4362346521)) (node (lf 70922862567473) (lf 1117010368419266646) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371954918371161129118) (lf 9150666026733141884986) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2056439) (lf 882790193923850266) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 68726792364093) (lf 891802891542118436) (lf 13355835527)) (node (lf 128104447402149) (lf 3187075) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925325) (lf 8855247889082935050268) (lf 1925325) (lf 1925325)) (node (lf 108203214782563847118569510) (lf 1112519960582537248) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 117110136316053) (lf 141304359002305) (lf 122052099571772) (lf 117110136316053)) (node (lf 417811) (lf 900827138461597726) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 9297996769550045495326) (lf 14295916741) (lf 14295916741)) (node (lf 8255299691) (lf 5903651735997144842254) (lf 8255299691) (lf 8255299691))) (node (node (lf 10805813403) (lf 3375401) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751532957909018) (lf 1116999922052169780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846151899) (lf 9298239969427482083368) (lf 16846151899) (lf 16846151899)) (node (lf 9372022478413690945710) (lf 81369229557780) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 8265006124671624773784) (lf 3539285) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 140750441873568) (lf 1117019164512288870) (lf 140750441873568) (lf 140750441873568)) (node (lf 12987084341976450695200) (lf 9371909869724328706120) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8389566517) (lf 8781641055673546145818) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13691617412) (lf 1139548161054703836) (lf 891820483057057840) (lf 13691617412)) (node (lf 128655344124076) (lf 107212584452107) (lf 128655344124076) (lf 128655344124076)) (node (lf 1679557) (lf 8855337961075482624028) (lf 1679557) (lf 1679557)) (node (lf 57731273498665) (lf 120958292295728) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429659287) (lf 141303419248833) (lf 1153029265336959044) (lf 14429659287)) (node (lf 1098977826827436180) (lf 963877533915988008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672326) (lf 9372062969021915398174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727060930661) (lf 9445453619753585475598) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 86441664369572614550798350) (lf 3359031) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738221912093) (lf 954870336271843392) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121531399715726917660) (lf 8264979110216524578862) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926084186161) (lf 8707745989688981749780) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 6346436649659320827928) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181492323) (lf 8412724220483030745172) (lf 7181492323) (lf 7181492323)) (node (lf 974951) (lf 882793492458733600) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1597573) (lf 2056315) (lf 8560280130087163756576) (lf 1597573)) (node (lf 6641602578041397330052) (lf 3195245) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 9297870667660967264284) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132963) (lf 9150666049822886068324) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 663585) (lf 9445881521099733975230) (lf 140746078945328) (lf 663585)) (node (lf 16040452263) (lf 1135014318682636312) (lf 16040452263) (lf 16040452263)) (node (lf 16040714383) (lf 9371954881531346681884) (lf 16040714383) (lf 16040714383)) (node (lf 136904835916005) (lf 107764152664132) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 50029859659795) (lf 3178773) (lf 1071977664975962192) (lf 50029859659795)) (node (lf 1368215) (lf 1080958476085649452) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 9297996775047603634216) (lf 15101239497) (lf 15101239497)) (node (lf 9298240007368016167084) (lf 1071934784022216718) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 35736342749213) (lf 3506497) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 963886881576763476) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001951) (lf 9150539925943575281722) (lf 53332690001951) (lf 53332690001951)) (node (lf 958563) (lf 738675006653104154) (lf 958563) (lf 958563)))) (node (node (node (lf 1351813) (lf 16846119099) (lf 1062939679261065252) (lf 1351813)) (node (lf 15503515811) (lf 3424627) (lf 15503515811) (lf 15503515811)) (node (lf 876621) (lf 9371702679952213475356) (lf 876621) (lf 876621)) (node (lf 9003074085041039229124) (lf 135799618797588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46732801187861) (lf 70926889590849) (lf 107757508788284) (lf 46732801187861)) (node (lf 3288703017) (lf 1035935127148740636) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 8264898036627138740254) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905372803241) (lf 135805524607056) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 51129505521691) (lf 3391773) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622745) (lf 1116999921649516590) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 8855401018067335692328) (lf 1794139) (lf 1794139)) (node (lf 110621361578709332299202606) (lf 693635709696950292) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 88521357631641) (lf 3260747) (lf 88521357631641) (lf 88521357631641)) (node (lf 96718788228421268288241712) (lf 1035951072684589152) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332690051153) (lf 8855446067257749012544) (lf 53332690051153) (lf 53332690051153)) (node (lf 2056371) (lf 1071941381091983386) (lf 2056371) (lf 2056371)))) (node (node (node (lf 335879) (lf 114852565098911132447113276) (lf 1062939679261327396) (lf 335879)) (node (lf 127554691580068) (lf 3416479) (lf 127554691580068) (lf 127554691580068)) (node (lf 1794243) (lf 8264979100320919928860) (lf 1794243) (lf 1794243)) (node (lf 128108608413863) (lf 1112496871106445348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7822122132367603810436) (lf 141304358904033) (lf 140746078945340) (lf 7822122132367603810436)) (node (lf 1466515) (lf 1035935127282958366) (lf 1466515) (lf 1466515)) (node (lf 14832804037) (lf 8265096195010743402526) (lf 14832804037) (lf 14832804037)) (node (lf 1941739) (lf 8117261024846317568014) (lf 1941739) (lf 1941739))) (node (node (lf 10805813397) (lf 3359023) (lf 10805813397) (lf 10805813397)) (node (lf 35738222026805) (lf 878307492936286266) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 7084360466799689891884) (lf 1810525) (lf 1810525)) (node (lf 62129856946257) (lf 1062930883168043028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1335331) (lf 3490135) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 1117024662070427760) (lf 680003) (lf 680003)) (node (lf 141302345490653) (lf 9371954905720602493000) (lf 141302345490653) (lf 141302345490653)) (node (lf 16980582645) (lf 738678305187987488) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 3154370575) (lf 70927023726687) (lf 1044942872669356080) (lf 3154370575)) (node (lf 33538393350181) (lf 878287699444989976) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695823) (lf 8265096193911231774748) (lf 1695823) (lf 1695823)) (node (lf 66527500755017) (lf 127555362160688) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14429708439) (lf 9482770506746634698944) (lf 8781713136357328388164) (lf 14429708439)) (node (lf 516147) (lf 1080956277062172683) (lf 516147) (lf 516147)) (node (lf 14967038163) (lf 7379472340983537303592) (lf 14967038163) (lf 14967038163)) (node (lf 68726792429645) (lf 8707601871202370748430) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 88521357582479) (lf 3506487) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 1035935129564659776) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733455517) (lf 8265006135112823734324) (lf 121510733455517) (lf 121510733455517)) (node (lf 62129454063665) (lf 990873288056635412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 55528894341157) (lf 3490145) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 9150395792063801491480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8634112179769926238370) (lf 9298239993616737894484) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2023655) (lf 1044923081459990560) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 286725) (lf 13872528070710259515448) (lf 8560172043696106668064) (lf 286725)) (node (lf 88255274414894044227608580) (lf 3457381) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 9298239960631389061144) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971973) (lf 9150621006130030886998) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 113260302033030) (lf 115457138711704186634616894) (lf 990900775847247920) (lf 113260302033030)) (node (lf 15906218149) (lf 878300893584719896) (lf 15906218149) (lf 15906218149)) (node (lf 6375989319) (lf 9371900838335818137628) (lf 6375989319) (lf 6375989319)) (node (lf 62129454227497) (lf 107756703416371) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3825410069) (lf 3318163) (lf 1062958370958999622) (lf 3825410069)) (node (lf 1515699) (lf 1144021519011135528) (lf 1515699) (lf 1515699)) (node (lf 9076798001593970114710) (lf 7084360464600666636328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 110016824881924623630434348) (lf 990869989521489934) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 122606218043535) (lf 3506491) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592315) (lf 954873085252239432) (lf 4362592315) (lf 4362592315)) (node (lf 139103322218653) (lf 9298167918430513791028) (lf 139103322218653) (lf 139103322218653)) (node (lf 111225898279994892218925104) (lf 8191345242015231868948) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1597587) (lf 8523833451) (lf 8781650066171335786528) (lf 1597587)) (node (lf 8412526040113757855876) (lf 3162479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047028807) (lf 6862945485923151052828) (lf 7047028807) (lf 7047028807)) (node (lf 125909316706469) (lf 9372081028500401651824) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570207763) (lf 70927023841393) (lf 1153042459476590640) (lf 5570207763)) (node (lf 131404458745999) (lf 878296495806578716) (lf 131404458745999) (lf 131404458745999)) (node (lf 7584096337) (lf 9371972895929856196636) (lf 7584096337) (lf 7584096337)) (node (lf 132506789404841) (lf 108863664291910) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 102815008792731) (lf 3326229) (lf 1153043558988234832) (lf 102815008792731)) (node (lf 4362543157) (lf 1144021519279570988) (lf 4362543157) (lf 4362543157)) (node (lf 16711852185) (lf 9150449844055423057960) (lf 16711852185) (lf 16711852185)) (node (lf 1957999) (lf 990869989521752078) (lf 1957999) (lf 1957999))) (node (node (lf 6509830175) (lf 3227973) (lf 6509830175) (lf 6509830175)) (node (lf 17114325179) (lf 1117009268907638868) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424664121374) (lf 9371909862027747311674) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 811091) (lf 84667764441114) (lf 811091) (lf 811091)))) (node (node (node (lf 1105927) (lf 70926889558125) (lf 990882084149493796) (lf 1105927)) (node (lf 1384489) (lf 3375481) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 7822203199355556839452) (lf 745539) (lf 745539)) (node (lf 9003074085041038983332) (lf 98417028497440) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840616371454885892) (lf 70926621089857) (lf 108857020432444) (lf 83418980840616371454885892)) (node (lf 4362477609) (lf 1144021518205829148) (lf 4362477609) (lf 4362477609)) (node (lf 51132995510293) (lf 9297933719155262193694) (lf 51132995510293) (lf 51132995510293)) (node (lf 8855486620552901755048) (lf 5682263785514463297550) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 51129505521685) (lf 3522847) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 900827139937992756) (lf 12416524441) (lf 12416524441)) (node (lf 6376087579) (lf 8486529186987256873000) (lf 6376087579) (lf 6376087579)) (node (lf 140203773485231) (lf 7231862348601457147924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123708011454623) (lf 3244369) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1144037463741677664) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010329633) (lf 9298239982621621616704) (lf 70925010329633) (lf 70925010329633)) (node (lf 2007157) (lf 999883785980477466) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4899282969) (lf 141304224719085) (lf 5369200688) (lf 4899282969)) (node (lf 12550791341) (lf 3383707) (lf 12550791341) (lf 12550791341)) (node (lf 6241787981) (lf 9371783744745506291740) (lf 6241787981) (lf 6241787981)) (node (lf 9076843046387410583718) (lf 12012978224) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1237015) (lf 141304224751809) (lf 8707755023276515573828) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 878296496611885096) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416725) (lf 9298167906335885885470) (lf 16443416725) (lf 16443416725)) (node (lf 2056427) (lf 7231844330904412749838) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1026927929907249210) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057749) (lf 9371846803936382615596) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926084202577) (lf 81369229656084) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 15235063971) (lf 3244381) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1144046259834699888) (lf 1613893) (lf 1613893)) (node (lf 17248821469) (lf 8855473093253559795784) (lf 17248821469) (lf 17248821469)) (node (lf 16980549845) (lf 87966299324448) (lf 16980549845) (lf 16980549845))))) (node (node (node (node (lf 286739) (lf 16712114409) (lf 990879885126402080) (lf 286739)) (node (lf 95119098552453) (lf 3408231) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 7379409283991684235292) (lf 127007083520135) (lf 127007083520135)) (node (lf 64328745918501) (lf 9150666047623862812768) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 270351) (lf 141304358985919) (lf 1071965570347876400) (lf 270351)) (node (lf 61026184060967) (lf 954870333587488792) (lf 61026184060967) (lf 61026184060967)) (node (lf 6375989263) (lf 9150548916650155622428) (lf 6375989263) (lf 6375989263)) (node (lf 66528037642313) (lf 108863664209980) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805780631) (lf 3547567) (lf 8781650087062056714310) (lf 10805780631)) (node (lf 2023609) (lf 900814488306286603) (lf 2023609) (lf 2023609)) (node (lf 14430150809) (lf 9150395800859894513704) (lf 14430150809) (lf 14430150809)) (node (lf 139104396091627) (lf 1071934784022118414) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 8191210140627843104918) (lf 3277117) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341807) (lf 1035937878545055816) (lf 4228341807) (lf 4228341807)) (node (lf 9298167940976811344028) (lf 8855337977568157040698) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303419347177) (lf 720660605996105754) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 172037) (lf 17114833147) (lf 90163980402724) (lf 172037)) (node (lf 6912532515) (lf 3309935) (lf 6912532515) (lf 6912532515)) (node (lf 7047094345) (lf 7895963154052764991516) (lf 7047094345) (lf 7047094345)) (node (lf 134705812644037) (lf 78068748517390) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14161191059) (lf 70927023808609) (lf 1153043558988234800) (lf 14161191059)) (node (lf 35737416622121) (lf 878304192388087836) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151123) (lf 9372026939125384740892) (lf 5839151123) (lf 5839151123)) (node (lf 136905372803301) (lf 135804450734160) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 981871590655615122) (lf 3522841) (lf 1071986461069115472) (lf 981871590655615122)) (node (lf 4362543145) (lf 900827139535339566) (lf 4362543145) (lf 4362543145)) (node (lf 16711753881) (lf 8412616109902717845544) (lf 16711753881) (lf 16711753881)) (node (lf 62129856897103) (lf 1071934784022380558) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 4362346525) (lf 3162439) (lf 4362346525) (lf 4362346525)) (node (lf 1581121) (lf 1026938375871692886) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194702) (lf 9150593969139103825978) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2007267) (lf 1062934181702926362) (lf 2007267) (lf 2007267)))) (node (node (node (lf 4764917767) (lf 68727329366109) (lf 8191237164420267802660) (lf 4764917767)) (node (lf 7046766629) (lf 3473785) (lf 7046766629) (lf 7046766629)) (node (lf 1695949) (lf 9297942725255005323292) (lf 1695949) (lf 1695949)) (node (lf 108203214782563847118798918) (lf 87968916832288) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 99516339658901) (lf 141304359002361) (lf 1071965570347876412) (lf 99516339658901)) (node (lf 91882494649641645491191848) (lf 878300893987373086) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308434414017740820) (lf 8264979101420431556638) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1925227) (lf 666610815545278478) (lf 1925227) (lf 1925227))) (node (node (lf 10478164998020239958042) (lf 3260709) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1531963) (lf 1026927929504596020) (lf 1531963) (lf 1531963)) (node (lf 16846135515) (lf 8855473075661373751336) (lf 16846135515) (lf 16846135515)) (node (lf 8855513644349823500462) (lf 81367887380500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 123708011454617) (lf 3391829) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231119008) (lf 1135032463510175844) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 70925010214945) (lf 9372081002112122585152) (lf 70925010214945) (lf 70925010214945)) (node (lf 8121131061) (lf 1153006175592775706) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 13758734493) (lf 1153060609606975724) (lf 129749620326448) (lf 13758734493)) (node (lf 15772115119) (lf 3506559) (lf 15772115119) (lf 15772115119)) (node (lf 7315628109) (lf 8265042150715703230492) (lf 7315628109) (lf 7315628109)) (node (lf 62129454243941) (lf 135802839924784) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10268893331) (lf 141303956250849) (lf 1044942872669454404) (lf 10268893331)) (node (lf 1098979476296319140) (lf 878307491728326696) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761367) (lf 9298239963929923944478) (lf 1761367) (lf 1761367)) (node (lf 68726792478821) (lf 8560009904213916385294) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 52228882915351) (lf 3473717) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221977645) (lf 1135014320964337722) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556701) (lf 8855464070661142249516) (lf 68725718556701) (lf 68725718556701)) (node (lf 62129722695761) (lf 8117450179329202356244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139809902627) (lf 3162463) (lf 29139809902627) (lf 29139809902627)) (node (lf 97926090784102505085681668) (lf 1144052856904466556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564941984) (lf 9372026963314640552008) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16443416757) (lf 1062937480237809696) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1106053) (lf 17249018041) (lf 1071944679627030560) (lf 1106053)) (node (lf 99517413499013) (lf 3539303) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 8412426952121298173980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598382910851810972958756) (lf 9372063005305799114848) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5436088335) (lf 140203773386943) (lf 127550328799280) (lf 5436088335)) (node (lf 11142328850567662002190) (lf 1035935126880305176) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13893165199) (lf 8855446047466539712540) (lf 13893165199) (lf 13893165199)) (node (lf 108807456308923179341512744) (lf 135805658841148) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 828750302635278484) (lf 3326217) (lf 999920069864292432) (lf 828750302635278484)) (node (lf 1564839) (lf 1026927928967725100) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 8264979106917989695528) (lf 16711868617) (lf 16711868617)) (node (lf 139104396091565) (lf 78070694772750) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 1144024264971190283) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 8412670162993851039802) (lf 1826911) (lf 1826911)) (node (lf 140753663541480) (lf 8707583863400931000346) (lf 140753663541480) (lf 140753663541480)))) (node (node (node (lf 4630683653) (lf 17114816747) (lf 990882084149395492) (lf 4630683653)) (node (lf 11342766215) (lf 3539313) (lf 11342766215) (lf 11342766215)) (node (lf 15638012101) (lf 8855193845887406506012) (lf 15638012101) (lf 15638012101)) (node (lf 134706081079461) (lf 135799216144398) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 29139004497941) (lf 70927023611969) (lf 1153051255569743920) (lf 29139004497941)) (node (lf 62126769446959) (lf 963877533110681628) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 6862945487022662680606) (lf 14698602707) (lf 14698602707)) (node (lf 136904835899561) (lf 129749620490291) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1286173) (lf 3277083) (lf 9445777922907221852254) (lf 1286173)) (node (lf 8120639513) (lf 1026927929101942830) (lf 8120639513) (lf 8120639513)) (node (lf 1117010369560772760) (lf 9371846801737359360040) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 110621361578709332567834702) (lf 9445723835731228196878) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 6509830169) (lf 3162443) (lf 6509830169) (lf 6509830169)) (node (lf 70922862567457) (lf 1135024766928781398) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371954918370892693662) (lf 9298276008120105762874) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2023651) (lf 84667764539418) (lf 2023651) (lf 2023651)))) (node (node (node (lf 13355901063) (lf 114852675792889672658419772) (lf 990882084149657636) (lf 13355901063)) (node (lf 128105521160357) (lf 3219847) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695939) (lf 9297969746852769595420) (lf 1695939) (lf 1695939)) (node (lf 131407277777123) (lf 98417296932900) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117110136348821) (lf 141304358969585) (lf 127550328799292) (lf 117110136348821)) (node (lf 1482931) (lf 954870333990141982) (lf 1482931) (lf 1482931)) (node (lf 14295916693) (lf 9371783745845017919518) (lf 14295916693) (lf 14295916693)) (node (lf 16040960235) (lf 693632411162066958) (lf 16040960235) (lf 16040960235))) (node (node (lf 121506840682651) (lf 3408169) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 1135006070465912884) (lf 12819325083) (lf 12819325083)) (node (lf 14967070875) (lf 9372026945722454507560) (lf 14967070875) (lf 14967070875)) (node (lf 1974385) (lf 990873288056373268) (lf 1974385) (lf 1974385))) (node (node (lf 1008911880453079196) (lf 3359063) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1597507) (lf 1135033563021803622) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450596896) (lf 8412724213885960978504) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 7852564565) (lf 738678303040503840) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 13691617436) (lf 1153060609204256988) (lf 107757508788272) (lf 13691617436)) (node (lf 128655344107682) (lf 107213658325003) (lf 128655344107682) (lf 128655344107682)) (node (lf 15906611405) (lf 9150485866255372320796) (lf 15906611405) (lf 15906611405)) (node (lf 66528037642343) (lf 135804450734128) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671546515) (lf 9482770506747171700960) (lf 8707854102468317904964) (lf 10671546515)) (node (lf 516153) (lf 1008913530189774888) (lf 516153) (lf 516153)) (node (lf 12618104422856248672278) (lf 9372080983420424912926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 62129722662957) (lf 738668407435853838) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 86441664369572614550765582) (lf 3408183) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311917) (lf 963877535526600768) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121517887267174711324) (lf 9150422825756193669166) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 62129722499121) (lf 891794095449096212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 55528357437477) (lf 3342687) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840344261) (lf 8412471985918548705304) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 9150593983432754987092) (lf 15504023779) (lf 15504023779)) (node (lf 974935) (lf 891800691847692320) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1204359) (lf 8523849851) (lf 8707854082677108604960) (lf 1204359)) (node (lf 8412526040113757855906) (lf 3244397) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 9371657643955939688476) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425541) (lf 9150666050922397696102) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 663601) (lf 9445881518900173848766) (lf 999920069864292400) (lf 663601)) (node (lf 12819226767) (lf 1144021517937393688) (lf 12819226767) (lf 12819226767)) (node (lf 7583965263) (lf 8486529180390187106332) (lf 7583965263) (lf 7583965263)) (node (lf 128108608659657) (lf 107760126132292) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 85232590831888008332066826) (lf 3195157) (lf 1153042459476590672) (lf 85232590831888008332066826)) (node (lf 2023591) (lf 1080971124496269356) (lf 2023591) (lf 2023591)) (node (lf 16711950549) (lf 9371783751342576058408) (lf 16711950549) (lf 16711950549)) (node (lf 8855504637150434525356) (lf 882783597659455502) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2214846489) (lf 3522881) (lf 2214846489) (lf 2214846489)) (node (lf 12953575583) (lf 1008922877850550356) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701855) (lf 9298113878533520130106) (lf 69825498701855) (lf 69825498701855)) (node (lf 958547) (lf 8117306067439661121562) (lf 958547) (lf 958547)))) (node (node (node (lf 1613957) (lf 9372081034554964132026) (lf 1071946878650023972) (lf 1613957)) (node (lf 11745419399) (lf 3473779) (lf 11745419399) (lf 11745419399)) (node (lf 647235) (lf 6641602571436743295004) (lf 647235) (lf 647235)) (node (lf 9003074085041039229092) (lf 98416625844250) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 83417800140907063963435012) (lf 70926889525345) (lf 990899676335603772) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 1080949679992627228) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 8855193846986918133790) (lf 1744981) (lf 1744981)) (node (lf 132506789159081) (lf 130853897093200) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 33537051025429) (lf 3490077) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 1135014320159031342) (lf 16711622837) (lf 16711622837)) (node (lf 6376104027) (lf 8855446054063609479208) (lf 6376104027) (lf 6376104027)) (node (lf 140203907735783) (lf 693635711844433940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 106113677910173) (lf 3293515) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 1080987068958376032) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 70925010329693) (lf 9150593972437638709312) (lf 70925010329693) (lf 70925010329693)) (node (lf 1859795) (lf 882790194729222170) (lf 1859795) (lf 1859795)))) (node (node (node (lf 335877) (lf 114852675792886373586534460) (lf 1071946878650286116) (lf 335877)) (node (lf 1044936279962468516) (lf 3441021) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925315) (lf 8412553052910864777244) (lf 1925315) (lf 1925315)) (node (lf 131407143526599) (lf 98417297195044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957885309074) (lf 141304358904001) (lf 1044956066809086012) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1080971123556745246) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 9150539910550412492830) (lf 16443482325) (lf 16443482325)) (node (lf 16040943843) (lf 8781343811501069385742) (lf 16040943843) (lf 16040943843))) (node (node (lf 121506840682645) (lf 3440943) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026797) (lf 900827140340645946) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817045) (lf 7379508371979579588652) (lf 53332555817045) (lf 53332555817045)) (node (lf 62129856946225) (lf 1071938082557001748) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2617548835) (lf 3539287) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 1135039055815114763) (lf 1614019) (lf 1614019)) (node (lf 123710025212065) (lf 8486529204579442917448) (lf 123710025212065) (lf 123710025212065)) (node (lf 16712114405) (lf 8117306070738196004896) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 81605370723245044522893318) (lf 70927023726655) (lf 1062957271447273520) (lf 81605370723245044522893318)) (node (lf 59926672416805) (lf 878288798956634136) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 8412670146501176623132) (lf 5436465223) (lf 5436465223)) (node (lf 66527500754985) (lf 129754385449008) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429642887) (lf 9482770504547611443392) (lf 9445795923012080205892) (lf 14429642887)) (node (lf 516135) (lf 1080956277062393896) (lf 516135) (lf 516135)) (node (lf 14430134471) (lf 7822194198753371848744) (lf 14430134471) (lf 14430134471)) (node (lf 68726792429613) (lf 78069352497166) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 105014166282383) (lf 3522871) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570745373) (lf 1080971125838446656) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 8265042163909842763828) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926083956785) (lf 999880487445594132) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 88253503491431971867082756) (lf 3514795) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 8855301930079440338968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 9372026969911710318676) (lf 1876069) (lf 1876069)) (node (lf 2023639) (lf 1062937480237908000) (lf 2023639) (lf 2023639)))))))
set_option maxRecDepth 524288 in
private def p40801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d42dd829f0646463495f83af06720b3c12592a0a57f04540ec52bd86860f2a95dc09f25694ae62df8574a56f0b7c10352b581364032959c167030205e495452b1804249d2957d25b03b14ab695681791f86050c09f8f77a202464c7bb52ad826e4a2c0439101003e005c0a180731f864aae229812ea4571114220922aa55311f42228443088210ec88391031f861c1c2468a1b22124a9e52a893125374a6c09052a5814a00bc091835d017d4a8e00b9296a5434154941c03d03ca4a0a94fc281220d4a7626e858ca5370d3c94cc2a30dc609e40108088a52f0a8c04452958a9611e40b185dd252713842c652918f1a222c3a849e594ae2792947c6e304f200a4231528d80a60144153925b0ffe076428d811511f60c8c3d98874a51749b4944c017010d4a1e5109285a30215d2941c28504394a062a585b4a4ff152c44885dd0b6949f615186e3237949ee2ef847902c2152c2da858d0b22225493cc7e710dd49de1ef8475007e18cc1fe52758dc609e2939c0ad24e3155c097526fa1a22244867526d88f20584039526b8ffe1fec2d7526988aa0a6c0f48272926f28b449b526783ca09e2932c8910b69498e40b8538a4c30794110525f8e0e497651189eaa4b70f1c1e48322a4b30b7416d802aa4af092c0ff52558cb610cc20a525392021d0c47d5251803211ec03c524f88ee1b74231524d82fa05fc191524b845a44ea511c9f5144516de23a807887ff01141ff45b38b6e11642d9524988b611842d851d38ff60e9c8e9489d8ff62272923c83510dd49161a48260a487207c3f988a70e662212920c2d7019e0cf4178523f861a0c240ca523d8bbe16424e0c9c1089947e64d289c4922b291448a4a65a3f2299291dca57143948e635e923086a70b4c08d8352a46f0b4c1a95235932e48ce5338a64a4631fe41a4881aa45f151c0b8811ea45b07341e8522b814a047a4d2ca57134948a64f78a551385267e4cf89a114c525b6526896ca44f02ec172498194ce2602912c6a72441488e19d8260a44308e4333521f93320eea90ec61d0f89486e07684ab09f148660c882e4a39f1fe41a491cea42f1fec2d4889d0632141a51cc0b714720b9290ac7f90d6e206a909c77f0eea1da489752118ff2473a907c0b70211483626987c4a3cb1fc419691e4a417044c06d52098ff20d243ee86bd1035481e35e91d8a40b0eac3a751e78fca479a901c34124030e841e651ff81aa16324ebc7f10f9a45644048973a3f2275a487c90f12e50b9616882e4a3fb1fec4178898939f29744e751fb85ae0ce43f482f092eb0c14404897523f3299c523490b9216260c1a84959946a25628fbc71710e547d64cd8a4b949a292a8f9c7e510e1464603e9190a3e3243452842f585ae0bd28f7c82f10dd47b64ac8a35149d47ae16b833905e147a638b886ea3cf1c4443751e590120b8c0c8c96b149106360c683190321478e3f48870a3c3243c4cf51df8bee18f28eec0b50211284e51a8a12a3b71fe43ef91d50616206a8ecc7f90fc60cfc40d4a39a3ae0422488c91114721ea28ebc96b125547562fb866692d729744b551d3907622728e8c91112ea0c12506ca671419459e18291671251473e3ee881a946728d451951cd905e1f128e5c997077524b6417887082030404191490d921a24b28e4c2d90ff620ec3e242ef85ae0bba179c2d705e5471e412835185a60d428e2ca6713ad470e417889aa3831b748de51bf8bd2044c0af81daa37b079413951bb87de46e60608c299352248e516892290ef154409742ed85ae0bb2439c8770f5a21ca5fdcc291a0e0d946894bf397fe2fec1b88bf2a36f1f9443a87b90c7d46d63f38874a3670e241e1830522ce265a323c7fd047a17ec33246418c821ebc32351afa35e46c6775809f1dc546be04d83d5813a3c121e8c3d506120f428d6cdc31c26231c70b4e239b8a388c4558e24a35702b409751a982c2469e01f8072a34b1fac31e51a391c20e8444e51a1868e09828cfc15d23354676068919b807601ca50cc5010825241e4838a18a3330a2c23d803d00e9465e50f89a7948a269a8cac317079913ee3fb84faa32711e401d816300e5454e01f9152a3230a644afc30512be29344bc441587c210528c7c03f08ea01d28c6c341068e07624b0ca3512c1098e11c866884bb09741858262a31709042fb8664a3131dc48c2518787b211b4303803307e1461623686070e09460e19c83cea30328b44f4517f87b211b4308803907e145f63f287c4a2f71b5c231517980720f641f8820522ef26ac4a8c9f512a145d61d48322a2e7155c2315171868e096a8b7c34307a545b652e8a3a935f29544d7516b8ebe1c128b4c30512d2459e5338974a2cb00a4010865b0829455e1d6882f22ad246652a8918a2c7295449851619266295c48d515f948a25328aec6090e0927f64ff89fca2b70e1c169835f06a1456625584f6a2af1fec2d588d3113945563fe82390645450e1d3883b06b508563eb86f72285082610482150055454e23a83fca2a30e2c0d483c2a29f1fec3a4914d848219aa8a5c73104620a528a4d1491c3e1a1c6a851498cde19d46a95147847219928a2c50701ea14ea8a1c66f0be218528a0c32705a207f41b782e29c0f1fd43fb8e069aef0e1c1c48d76a27f015c20c513d864e0d741de513b8be21942401c7f110052ff6193833117f9) (ReplayFast.packedGroup 6 0xec07186e305be287492b8ef88e8f11fc24584871e5205ec76d81670502110c21d847902c248f4420870714362954498922b0e8d24862ee8489091611fc1678f2f090e3ca4058847d124204dc4c58f270286052c76d92731d9d24862ee848b08fe0b3c796828109123cbc2438f29016211f422184410876262c79388550e0e286c50f8a2114aa291451689311242263c4f4857508fe122c23e84871e5212247978c071db616ec932838107060d3c3718a1d1df20b84767927f82ba044c0e9527b850a463a932c48b08fe111422083af03ae07640ae8103254a3b3a603c1550aae04c4932834f1e620ed41c04a1d850a28460f28276931749fc93d42cf81621774244848708fe11f4167898b030205e48928fc72546050c88b498b88fa177423f80b1251612241678087002e007c9548c6b223a050c7e642cf81621774244848708fe11f42228443088210ec1678167030205e489291231f8e4a8c4c5911710aa1c1c9538a1a859f02c42ee848908fe11f404582a3059d259e5268a10859f11f4043808b051a0144029928b0886110421d912f1d7e3b0488e828110aa1c1c50e8a2114ae28b44b389e90aea16ec14f8323257e0ebc1e48343059e21cc3ca8061180d4b561a183cc93170a044c5529b89661f1294ac103017d4a3e2ed92928163177423f80b101363fe2943d2870e0d28ee51d87a881631774243847f2196177423f80b124df026c80a51ef8dc61d42058c09b016146ee01d8159015a038a7bbc021044102c614080b10bba1224245847f08fa111422184410876403c775901710aa1c1c50d8a5512623ddc0b381851f26050c94d50d1826a433600f8086a1930a8c37192d49eef177423f847d09163bac2448c6b202d3a3e23e8c6b8546022a4a2c9ff128902c62ee848708fe432c2ed80b08e8f464c76740b18bba1224245848708fe11f4221843b21920f4423c87471e523cbc7968eeb1e62152c14083b310961c1c50d8a2114aa28b4498898f18d6059c0588137027605142c8858d1db63b3c3f380ad10de20d409940b1890e11fc2458f290a9612247978e351c6e11e423e8381069e3a3c0588eda9d1f121c23f848b1e52152c2448f2f08f211f49158ecf0dc6058c558846298d7152c23c85b518d60e0409b85910b1a1f9c8f74c6b88f20d3c371928f08c61d0c5bf4747890e11fc3a390ca8163056c6358ab10266163423180b10fce4b6a3a3c3d1091211fc747912f202a0ecc3a3898b84f609f493e905c8e8f11fc244912f0a9611e423e844508821d1c0b381851f9604ec7bb884124de0e04090916313153dde09d847f091244bc75e8eb908f211f42c8858b25da058c25f90f11eee3e023a3c5b501161d0c3a38b7f08c53a3e04d8e8e9eef02947bb4e8f8502122423f847d088610ec80c901710961c1c50d8a5512623a3c0b381851f26464c8664e8f8a9611e42da808b010e1d1c74750c98bba1224245848708fe11f48648eb922463cb4897854b24fe06240c2847925ba218c1ad91baa1931774244848b090e11fc23e844308760a0486487071436288452a8a2d1262263c23c90d11c6e38d47948f2f1dd6152c93f83b302ce4a54767814524560e0476d834f02b604cc2c88027016221a496f50d1a1a211fc946c4872195434621d844305021c1c50d8a551262026c868526f869e46ee151928ea1a3122423f847d202e49fc0b381851f264a54866cf43027e48aa864c5dd0912122c243847f08fa210423c90c91e523cbc2a592e0a19321042ee848708fe4324865c09b2021432623c848908fe11f496e8ff78136405a7bbc037087e10ec082842123753a3e01184628bbb17748668f77218e120486592f3219221248688e8f0bca3fda867c5731d2327944e24e8f8bba431c2418481219643347bb92f32192212493790d1090a3c548678e8f1d2211f47fb818125b2022c04385b30aaa4a3297bc18524e54bd650e8a5713894bce2ee90c7090a3c5424190cf08fa4a8c7fbc0a11fed4b7693f818925b94bc6489891f94ae247a977c31907954bb61ef858b09d2136496f52eb948a2482974ca4b13f54b9e4988a551345276e52689daa5cb0f943728462a5af1b9c37287c48bbb3ddc420847d013e441c96b884b0bba4b44881848f1e4a4a8c95a45dda21611e42a585dd0b22058495a52e38f1a204c47b52a3a54649b291ec54b24794b8693f88910b22162c2d7815b01fa062c1cf850d11f54b7e96d8462a5bb152c2ee88910b1616bc3ff84b30a1a137c47b88fb0f1a0f2c183830b25b6118c1f2866705461d5296dc6e10dbe1f1296cc18124c94b5e883885522014b5613c802101194b4e92d8323102a2402968d10f22121234881510f8906120488752cf82f649c2966c0a5017d47be2a5927f23de16d27bbc09f1eee024479252cb8aae04c2964c1eb04f149962f29264a58f1ebc3dc8874a58b23f42da88ff10664b0e3ee8874a56700f41428078a55b0f943e252ab8dc64a7a950c6e308c54a7e14291bc9eef027c863809f08fa4a7c956900d028a05247bb529f813e4a7c95d92a1256611f4043801f002e3f0c954c155255601ca950d2bb013e4a7c08c92a102ce060495452a1a576027c950498d94ae2632960cd1d06ba3442950c47d01160a34043805100a64a2c94f8443088210ec75491071d4e44043838a1d1442295c516896713d2)) (q (ReplayFast.packedGroup 6 0x60478b5303886a1052310c1e70c414c062f68538a5ff054c8d54999877e260e4c18998a5fb26245384a7382a629ca97dc6270c761f1297cc4c707e94bce2fb863ea523003c101525580824bca925ca2f0e7148be8b18545023e00444bd521b8a8a47be0528122a3cb193420451598812451639c8a2f136944f632488790e6d44ee0c090d5091a121c86d90c700aa4a5a88ac4950cb61d3a088c10b02220c8a310c6210cae17f2887c49700aa0232866c02104f129ce05680dc94cf196c20a4a5d80aa268252dc49700aa021a2eec49d0bb91d1e3da874694af1ffc8a24a558f9e4792526c6e1252129163fb921a948701b49174a418fea492a50cc493143128fe3fa913a8ca71fd432946558fea1952327c7f50c9d19463fa865087df0f641f743f387b20fca1fac3d907e90fb61ec83ec87e30f641f8435585a60d5227ac7f709e913de3fb84f6947b1fdc8ac48078fe2201a405c7f1101520163f8880490131fc440444f98fee13e2443c7f3110d22263f9888891071fcc44148858fe62212205c3db081504960368124824701b4091412180da0482204c3db0811047e036811e85c70b4417142e785a20b9a03fc06b00fd101e1ed840694770e1c89e49bd937a445251ac49d23dd27fe24d90cc937b11fc88749a1892a49524c4c9a1131125964d0896492b726844ad49479342251a4a0c9a1128124be4d0892e932b29344de4977949a25da00ac9950029264e4ca899292a726544a9493b932a24ea493c995124d26de52b89b69297295c4a5454993fe15224eec9ff13b9274e4ff89d2927f27fc49f4a07946a281a513ca5d1475281652e8a5a93eb2974502498394ba260a49eca5d12792576533895c93df27d4539499193ea2642258ca45096124165228904936729144d9497b94aa25ea481ca551205278652a8a26939b29544f747a994861ea24dfca410f5126f651e87a8937728fc3d4454993c21522258c9cd096111364de844c937326ec22649b7937211324bec9bf089925ee4db844c860b25f4182497992f60c124bbc979060924264bb8304802b242400a4905920a0052481c90300294b861ec842d0c0e00cc8b6c46d22d9490e1cb9242a4431ff491052258ffa48928e1c7fb238548561a4921487ff0f7c1ff51db8d3a476a8eac7fd23a9480e46f9202a3471fec8d1518b8ffa462a131c7fd04c5461e216918688330f8420c441187c2104289fc3e1227d22663fd889897fb0ccc5fe48a18ff6228244dc7fb113512f61f184bc90371fe440d43fb87be0fea44fc7fb113d02ce16e80b285e30b5c17846678ffa199a8a6c7fd229919ae3fe866a8cc71ff433151418fb245028a3c7fd228d19963fe86648cd31ff4334441787c2105a209c3e1082517f61f285fc87f30f7c1fc440187be10021fec3df07f9459624a91648a0f1ffc28352c387be4b82904c49d258547064719208a2a70a1c8e04e078fe2381a516c3df22a51cee39d85a7145728ac4f9ca2d13e54bce191811105d2036a970c04508e213a431d8400a5a7125423152738a9e49ca94ec47125394b4622784590b1928be4fa8a2ea58b187c31787c4a53307bc05f5287808208828d4c6d10e7545b61f89143a32e1c1248bc995122d444e23891a8a21b21542ba4e8f860a1ea48b68976816302c4889910d222a1d5c23e92872532121c7538e8f02f2450a747c0b1222644347479114a5333a3c0bc87572531089e12b8322843f089c00d821ea587014c1528088a5333ac423e9143a2864a62946c7e510e94a1e0589113221a4a340589113221a4ad2939c54d0f89450e8a191eea22b4b4424384892249443623f84810eee4432889c0b108fa49cc0c0808b2226445423f848905464a1a889c47d24e60604043805100a6022c96192e105461794058875708fa444c2448ebf225e3b0492d877122564b142f2925b03b2224c446832325a646341a588750f5e1f948a686c4a5c311f496cc181251549ce05892d9222a11fc04d9272a5b311f4058875725b24b82976d25d0e114b8696180b1222612247fb52dd85c2031a4bfc305134225fa96cc89123dd4b0e24f80b091fb23f496188fea593204c29d493394ae24ca8f7c2a323dd4afe142927ca54f4a9c0a181491f254a9e807813b1f894a961a083caa5471b9496452938d9a1b2c2fb866aa50f484c8995273a02a1dd480c5115a4e6441c3bf9114a4e71dd43bb910aa22749cc8838483222549ce3af8777221143362ab818521994996108825ca18b0f8c2314edd87be01141fe4ed1a17e21248624ec79da2050c0a58ec69da33b4409f8edc88830b648a1443f96f22e144578b80887700dc220843f0876131c2bb83ef13d327a451689a8a19b43340975257869e49d2915c8391139301e42a8706931f35646a188af1ab5253614f832292634bbc08b435b85b20e941ad49218886110421d8855250d1d1e3dc86e10cce1d522eec08b0e8616d2222c2d906b50b3e49880c114aa2472058c5dd08fe0b3c23e80b109163c5c24390d50302122463590da859f02c42ee848b090e11fc1678f291e5a24840bd8edb088a04dc09f81431d9e3c9c23c85df0a964a4a222c47f0916121c794817b1db6059c14084891e5e1114221844108761d1c79388550e0e286c50f8a2114aa29145168931129a27a49158121023e15dc767834f0146003c00284bf02ba) (q (ReplayFast.packedGroup 6 0x4e0602880530645479624491e493a3281c4e844f7895613dc26689cf13b14dfe27283faa6fb0084111537b8ea21a6c3aa537980b20c8a9bbc4fd09794dd60f585fca6e709cc13b823526e30e8c1544a67892a299a9b7c5bf0ae14db63158a2ca6d7196c36341f388f60a2c01e80788007000c0f9936988f64d9e1448076a6cb4bac49a536381b61fbc06e536189c2037a9afc33b05dd4d7636d86d98db21f129adc0db01ba4d663f782eea6af1fb417a535590d61c829a9c28d0c921d3a95bc4bf07d24adc06f5351a4e61f1436d8462a69f1a2461c534d854609e29a5c9b713e14d261ef847308c546262449188a50f156c1ac81328c7311cc31c8edc81cb4a1c17840df81ca006406f5347822a076a9a2c5590f894d0e23b871b218b21b44329273218a1f1294bc28900e921162358844a1a70ff41fd84630c4618d425a85550f8942f624b8088a08b131c0604f67893a4a5a67fc47710d61c6a422c4c707dd07ce0f9800308f605540b0815d21a63d9c4229199208a1b74144918f00ea42f400d84c704e609dc14f844520ce1eec3d687b9106a092c27687230e4233fc3598642a683011431c8400a67f10dc1fe533d920223fc99cc82f11414cce1d3883b11414876314921ca61317dc33249bb8c2a281c4dd50c7919e21c27dbc08700a20c8a78bc4e5080107ce0aa8fb702ba3d9c052806d02c2434c001847b04f604dc99990450dba4ce485e846b098e07cc86383e126123c5c24b8a5b00ea118c00d9335a65209da0f9c02f08424cd41f781f3267726a449180c6a67309ec8c75337926e113299ac3d90096108400a89ad07dd4cce8cc8002a663126c2da532f8a8e270449d811ea65b1b6c36c932b89aa138c3e253258a7e15ca98ac407260e0fba8c4c60b083e4622983c9af13454c16305842d07e146261f8864d134626bc204513b8746111286ec4730c6a1c8c3f38400a1b7035c17850d98fce21c286bd315262d000e001847d26123c5c89d800314b602c483350d5886228b2866c8910b5d12c600184b1260a436c0b0847908fa01cc00d801d0dc6118c2a8854b2652435413c848f05463c5a258c00308fa4a2c78b8491091e436c25890d48007436400193091e2e05e498391a7217a433436786d121b6127490482a320ce022400b802100aa01c413c90c7050a0d6c2208421208a1eb43dc8747146a1d54308824b0c8a48943528d2ea19b433486990d926123c5c98391a7217a11b41ec8003030243540bc8fb70a8e01b40b3844d137225f449b89a714464c5c7b3803b00e209ec142904520ce00e430889952312437486b83f507e212fc20d932382264b262f692c8a62f02940a0811ea19b43649848f17260e469c85e846d07b2000c0c090d502f23edc2a3806d02ce11e4936919300ee00b400e803d1ece09ec82280a50c224334833844d138226e4125893712a6269c103811f017a0fd2983c00326123c5c0c090d502f23edc2a3806d02ce436409b816102ba4c8c8698f67127611bc98b8fb700da24dc49c895107be11d48c7827b050a419c8228035219a113499282cb260d433636786d121b61274151846301124334994c83d06b54c1e00983db260e080a993c0f701f600aa98bd0bd07b24c5c4e053259272288c49b844d0e0a0f6c983d307218d4c8e09b815502ba3edc7b39321814a047a98fc16108f201da98ec7eb09d94c6e23788490eea1c2a98cc7eb0c894c5e263803708de24d48b189a713c64be437785768de7131c01b846f0de61bc42bb89e925f14c5697392f8a6230ebc0ea530d8cb61042985c9a30a8a25ea001c00326123c5c635c49d18d54c1e2ff8609145a10cc86b52898c121a5a8b9c49922e5458622292a29d2b1fac31f4aa5806a2a92749d16100fd2a9610380c70bfe12fc200499588de21243ba870693171404208492784e609d40ee834f120a24d40914845a6123c5a258c4991315000e86c90db262a4c2478b8a5b218e0f6c98390d321b2436c36884b1026e4c348d3827b217a21140018994908b4c2478b84b1026e469c85e930721a64c3413d884514b6431c1ed90d908de436c368897b14361c143088285208912c69848f1714b6431c1ed90d921b61b4494484b1234e42f44938003154a265614293172089249e86c90db0da24c1c86993091e2e296c86383db251212c48d390bd108a11bc4bd8a1b0e0a1844822884f807a4c42422c5450a7e3edc4ff90d489634a249848f1714b6431c1ed90d9260e434c23790db0da2065c0aa815d1f6e3d9c0368545014a27044bd893b1346048c08f84b1217a00dc26384f188420fba258c6d108de3c5c52d90c707b625ec50d87050bfe1c1c42788450722270449389b91d263a5423a918f007e100425f8351050a26144c39045128a00d430280c1132a03a425884f102ed4a2698390d326123c5c86c90db0da209ec8c790bd261601dc038844f25114c2e0aa815d1f6e3d9c036803726154c1e9848f1721b2436c368847902c2419c936928b22264c1c3af802d007a125c85e9045218e0f6498bc611084245b298ac75f20cd4c4e4f18572a6230a14038530f924e28928d3c475234d4c3609b807700e2114c00c803b025e3d9c0a08fb6a6170f6486c846f02aa05747db8f670a8a131c4bd89a313c64be437f8576a6130244833530784f609fc03c803d20894c16246849121aa) (ReplayFast.packedGroup 6 0x76ca3784390a71378610d91130c8103de2a581d30aa2006c78d819506420c54230845901ee086c6e992730bee1d2c3c591130f1a19026e9c8690fd6163a07bc1d30a96154400d8f1b032a03f4190831501ee3784a36857b1ba551b623084590e96163c47b87e124e6195c89fd13f2367024404f8f2aa27f3c2c04990969e370ea41d292749bc3006c0e985510a961184994927503b60a843a088eb032a4dd42c783150642375e26f927281ef074c07b858f10d251b46e9c53511ce076a6c8c90f0f5136362cd8a3c9b0748cc4fc4d8186360ea49e840f781ee076a258c2af045646ca07dc6091a5d03de26f81d30aa2152c22e83c728da065418a832101f603dc93981eb005600fc22c854b0aa20f1c0ca8321062a49cc696831d079215ec27082f109610136026848b00fd12c61e4866d04c212c2696c65f227d12c62a8854f285e19b42a584390a72236c478946f0bee52042588c5f885e10b421390e2896336042588d2d1b06317a696cdd71a5a1a1c6ec4d83894e374c2cd8dee9b0336046c18d8d18b20d9c63c4d839b061a1c6844d8d86fa0d946c84d819b1a31c41b28d8098bf3c6c04c906a98a73294629836718bd1a163428de0a9031184229878b0e354e963e793a4a8ff292c518547d930229626f4c6910cf637a233cc6790d1e1a4c6a8547b890a3c0aa3cc46108b251de3fe87fb0e954b760018ecf1df204fc01880a525b951d6230845300f2006c13b547380ae1052a38cecb027e3bfaa37c46108b2236c478874aa7a349d495182db24e5378e3a4874111ed010602080df01ba0b5c9e846859bc651bc34986851a9551be6f18d530d1a38726f1c68f0d2a1a246a44de1a8de378c6f0868b1bd9378e34386911bc551be6998d350d0634ba206c507081a14eaa36c7ff0aa2152c07e819526520c441d492a324e543262a7855108b20a8c864932924ea006c93650c983aa50bc864546b8da2120c4bd546982ce16c2a33c0551431165629f8481136d163e2c784530b295196230812b04f1518e1ab83591135518641a8714a8bf46042bc487782ae21da203c04d080d51762ab817b0b61516e23c816126cd516690d80c706ce15daa2bc8550aed4c5e2a29316a8ab1b7413b54538512463aa28c9e90aed513e4c989eca07740ec82d544d888249d2a25c3ef13d215caa24c48d27fd511e23d919aa88b11941f754438096101a81dc09f2075510610e82210d5e4762392c7cb10051c7638e84550e4950fe3a082410cc9468e41785a9234550f6015925904760c8a8bac7bd0f6a09048ba4833906220cc231543b872e2212a1cc671147d0a9e153817f011550de1ef847108c550d623c81610b1950ce3e78808a86320ac91b542f87361112a16c1cd079d3cde88f80931e6d42f602a90bca857207c44254298fa60cc41b99226a84f23441d58743238550963e6810923e2201aa11c8ab28430e341df541f8e7e227aa0ec38b077d506e07494198176042238ac12706b5161638a858510e5377e6ef8d351a6219c46974ddfa8321a2c33f8ddea83337a433a8de2a453120425492290b45505e45e8333100e47d41df5415902617b429a54138dae1c82a08c82f11394ae629f92b8a817152c24c846293ff419421c83df0836000c23f804b20da50448348467012602748d3918f1dfe3f8414489ff02aa41bc7d0806d276e41c437182a3093a118c044808b0042502a9dbc3db276d5046001809d22263f82a07c5bd095150363269408a8174ca493a54098d2e241c4da5407906a09daa02c3ad1141500e2e4876709514f762f393dc93ff151429f8fa113fe41aa9f5c15527d550065068650a7ff16342ca853d10824ff64bd8a1b0e0d4fee4ac896ea7eb094c9fa8614a7f3055c9fbc5510b194fd64fa8956a7e711842c653f18076058c03c53ef8aa204ca4ffc15513fd4fb608a810f06454fae0bd81d2a19b126486653e9a30215c28d5c15302f646aa9f3c7f90d891b66392871f10621b629f2c49b0302021a9f1c97b13854f864a98a24a76f479436893b6a7bf22442d953dd90d6162a9edc9b3138d4f662a289b6a7af178c2d8532f814a4cba998c18126614b7e1f092dea2db0f64303877122d945ce3719172a7ab1b5c3a853d3897e0fba9d8c7ed27614d36371934ca7a302ac191524ba49625f29e7d34b0b494b863b892e0a79b20d422253c784fe4f1a9e5c4e5086e0fea9e4c47b252d4f1e36893bf27254f168bb8202a78700ec23d8074830f061c04353c18aaa1b9c23153bf944625f29dec49b010d4eee2aa8462a77300e430883f4a76f26cc4dc53b58a0a104a9d9c03b02b201ca947c54b02c64a3a9d8c21905dd4ebe0ac91a6a72f13949cb52df892a4b7a9d4c46b27520fba9d6c47902b601ca9d5c46b098e21149d4c9e926494e9e42485cd0af14e961968804a74711b41f753a18b2216343f388310f894e7e21a8a66a73b0f8421a8a18a70b02949c2539b90760e9c44d49bf93fa26fa422c0371089419e2ad85590c47188c31a87c49ff34604226400380063fe404d9066a73313749cbc43107f54e563198222a72718448b553918bb6162a8b5c6d122d54c4e8b19312a71f1f9431f538d891a25ea9c5c33d05e10a9615282a706454e261438220929b0a6c4a653258b824c929c3c3fb07fa187c995538582d6151c08f53838bce162a94cd2991205)))) (q (q (ReplayFast.packedGroup 6 0x2612a9cc12f08b2021a925c48d249554de065802aaa6b140421a8f5aaa6701549cf553188c64ab61f192aca70b11e49f88163007602b42a891bb01ba164c3f4833d050a0bba97bc139270944f60ac92f69317124c280898b227a16caa97c055249d54b61ed853f090e25eaa95c5ab113954a621393b6a0e7000c04f90729e2f010c78b51ab8aae46aa9fbc6dd04e54d062399340a73311c49cc532988f24fda095c12b26514f169e283f0880f10842035527807e137496955258a0214ca9c6c53f2719548e21191e4aa43109c8f247538da21d64382474d838645ba22dc75308b61d320c8d4ff03224e92a8fc0ad0259508e32184730c7d267e40f899f284554764128858aa371f64172538b8b3a524206ac7ef01aa4e2aa8cc2310e6228faa8bc7cb0d16545619a8804aa270cdc6985511866a1a44405550f8e4e2212a86c4e105e153861c994e0aa17292c403550981fa0652a83c0eb021153be3e794eeaa0b1f243488804aa0708ac12955018faa0b924cfc99f10ad53fe3e782e2a9fb0ce4a7dc7e905dd4de63e79378a9f31ccc45a882b287553de4129236a9eb0eac44f54f3915653c640f8886a9df47d49bc54ed932e53ae9198884a9d30cc453891e10785539e4038859140a2922a0bc7c9282d53962dd85aea9c720ac44342f386761fb410982f2a9c320ac2cf8886a9bf0e7c1e754dd867e0bc2a6dc33f0fc60bbaa6cc7ef01ae47aaa6bc9a7137153561a288db240124c61a181c91261534e0bc8155255201cc00f844f010d534612082a88e7b1cf451585a2a99f056c03c40a9815203a408f54cd80aa00aaa65c45f0ea9519e1f09466a99300f4a63c28500e952a61da94a8a98b52fc83f54c3892e015452d841302ce13bc2d254c1863a0962a5fc09f21e14b6624d92d8a97b23ac0ed54bb867a0bb2a5cc4931315521e28094868b2b119c2ca54b78d6219029f1d3e3095152d63f19240a9670dd41dd4f77802e3ddaa58c0210c8e1052a57c489293145162449145293152b62fb8662a5e301a497880bea957040c2dd81d8a95321341c054a786760bb2533c05514cd529631b86250f891cee043808902ce0a3439d54a38382296aa50c32d05cd527e169839112fd5276116949b8be2194a508c287142126ee36886d5137544360a485c10a7e11bc8865445806610aca22546989de51a2a4cc04b0811525e0f282708ae30fbc4f48570a92b021c0ec805100a6496aa49d1692851462e34d918aa7bb060452d524f87c210c450c52238442089411c92229dbb152c23b93dc8f3f10cc76e44d18a96493a265c4d10f3e132aa0cc32b283152460768a3c9107207c4415379865a201a980c8132601015e02b9378a5a711d41fd4fffa5a63ffa9fbc15b27ed522e5298808987f0b8413e8c3ea90f152c24985aea8f300fc200547584a651be8f68808a6fb1a2440452d3876e4b4a986c4ab09994b4e1da8fee9fff3ffc1dc906ea5470f849694e8f8be23a3a929c055092e104a7d6c0ed09ed3d6e24a930c9d8b20244fa8a489bd3005c9be4de383220b9a6c0c471080134d624584069a631f344034c538b561c2e1d6889e8aff1fc419b80e912ed0fce97d80450801075e6f48d350cee34c2079ce3905c2395a03fc0f3292201fc230845903ae0f2446a88eb28f21d44087948883af01fc079886907e615fc0eb457d8b3a13da1f9c5510a964ca46c083f3054615f2381c0ed13ad15f6078819481e703cca4892a300fe153c2a8845308b2522c2be870b0a1e4acc107946f28ea0a2438181c32516467c0398017003649d414e8de304b210647ad810f0a4a496c3db87fb0c8a4b8ca438c531d893d6e26f948a98a740ec8d9907d20da3eb47ad8611027e314a381c4532546522c2be85510a9e51bc9298702841f0354107548798be521a385c11500fd1c0e93a801b00e503ce26e948b0afe469a077c0f301de00aa21ec703087a1c2aa48c2d90f660fcc151948fa91a38d40488e70a91b027c0498e30a90f377c3a08684a5471fe4406807f069615442308459021e149ca43927329124a8c220875111c6522e0b0858ea9130a741508322a90f203416c807f0a4e152c087855106220fcc151819502c2163c47381d6a90b09346a454838c3e195c9ba546f888250bc47d54138f16504a9e8c80d12014cd64128391148e26041a8517787e243268bb82069bc31ffc3fc85349ba703e4015407f82c201fa1f9c3f327a101fe864807e9a5b1dc43be90f087e7118422c87fd0ff61d5203fc55103a64ca403f420f8fde0bca03fc20f00fe152c2a881d3247e118413b81e503d20962107c0f70a9615440e9807f265248fc00d820f24ea0a7412c407f80fe03de229807280ff15440e9846100364cd403f80f703a6152c2a8801b1e360654190831508c24ca493a874926ea086e939886909be163a03fc0f703a6152c2a8801b1e36065407e8321062a00b40b3853d08c211642ff821b1ba649cc69685f71bc21e3430f874f051a00ec0ed88d528de163c36584bf083601fc1f99481a5ba51c683b80911e3d4b76049809f1e0101fe4d1891922c64b74a388485009201faa38d471013e3b5aa38c09f1d9651c4990546d827e315296ec9a91246268c48c946d25ba3b6aa36c04d012242126f0c54b03a6154400d8f1b032a0c8418a8dd324e617dc22c80fd1a5a15342a78de10c46) (q (ReplayFast.packedGroup 6 0x3e3aae2c49d08f2152c15192a100460222a2fc845098e051ca2f89a8ab87027cae0c09d1fdd56fe3308418a6ef02bc9bb522380aa14049ce9223083156f6959894d0bfb115494f41e783ce17f2addc4fd219956e6434858aab4f01b4ad355b78da21c1a930c03d050a4982adaca13149d56ce0369568941f289c5078a40ab63244452355af893a1fec3fe95ad85461b8c3aa55aba02e3f74ad4c6d10ebe565aad3c54528d556967c78f4102ce40b212ac2550951568e4d58a2308794cbe036932eab4318449e2559f873e0f2aacec3730321566e30890d0ab3318445e555978072184413f9142ab2b0b5c16d8222ab2714ac292858aab2311fc2409088ab1f172c84f556f841a529a9fed2eb017d4ad60788322a35326bc8f2513990f246a2868c6d12285416e3b7875d21653aa63b5877d227104960b3834f0249299e2d688fa825304a42d2842b08423aa22d2c4972add04a620d85a51356288c21581291d7239c421684211d6a3a9c53383e100aa3afc92c9393007a397a094c42b02524ad2822c42122124e4c82a4c07827a00cc08280a5208927ce1408c0693c3126c0c290d0825310ac2d289a31356288c82d812913e6125c20d8055082a1964533864908260f841ec846d27fa3f9c84d90350da218449ce84ff212a12341ac89e11f4d4ff620d8a671fee4e4c04d8fdc8253125c20d8055082a1964209939d0a0a13fc094505b885616944d58a232b1656349fe910f085a416c9c9912aab1b10b4894558b885a425a9fec4970836015420a83e724454c8604d9012a4af04e49904bf7a4ae04922d2c3e70b4a0c5418383130f661f042158eb91ce239342108ea707c2015492c803d0076397c32282591c76045c1258611020a2fda2d2c5a508564ad6ab8842125692896368875f27f9264e4c98a24ab131084883558790f228d2abdd10d000555c62109084a70b13849c254cf88f2533a9e7d16325ed4f1e1ec93c6a5db278c886527d88f2532212ad46b1385089e12a82269eef0a1412b8f7697e700e4308939327c2080a2d2d27d00aa10ac9ce85a513e50b3e08292f70272029416749f3a4de42622d2c4970836015420a86590c92104c2778a6707c20f642368bf31fce425484d86d1091a141427f8129206a4ee430884bf13c23e9c036816b0a8e270422693cf127627cc84992f70b4a11e47aa85bb0b8e058c2c69571213927863688003050627843ad909d2af6424c886885525d9497e511870893c31234368870524be286c84989e12af61cdc43e909c97e7432c24b841b00aa105432c86490826299c1f0850509fe04a47fb8bf301361234368846d07b23e4c7ee93932b0b0d6450d4bf38da211b41ec8bf30066000c140809b1fba403c12586112726286c50f938d2743457c0068202a4bf443442a925e97e71234368875f08f255ec0ad85510f2a118c37393a10f8a1454284859310821fa48dd800307a20a045f987071436278439b887d203204147c2557f828e55faac1c87d1b915606056815901b955ee23c815b0aa255eaabfc4c726494f3e29f85c1279d559e2f38dd686b301b4ab3412980aa0f84142803d03ca04a4015894d04ae088410e863105d21f1405986e706b104a602a83e1050a00f40f2812900550d66142803d03ca287412b8359044218c43e2557d8c2209fc382557b8bce55e69d08462aae748ec9c9527d885610b4ab95223850a00f40f2927d244617dc8a3863d0fda0872887c2a3217904a68878271074a04a40c75577885655d62168421220955ce809809b212d55c66eb886924e5375e2c88dd70b1d061e0288186aadf1ff43ff8055083140b642292e7262d409e81685c3204d40a62de85c920514d4623b9350aadb120c3b184a8aad71224a2155698902559e2a3897aaaa3012caa855658a8a14fc7e341218a8e05ac090556385ba0b6409951358b8a173c89a556192aa257414c555f90f2169a9a2c49b030a021a2adc55b268944ee13b913b04e5557624d81810115556e00e8029043955663f682eeaaaf1eb43dc86429f6f49347db55558ffe03f419153e78ffa4f9aa82c7e50c854f1601c93c4933f22ac4cf44b1865e12c29c3c437270d435e01b90d6a45f01b4917546b88d251aaa12c3372849506e195941aa807120ca01518980724622379c44b0de50b5601b82d4880f122c2034191865a06429bec8b92a0919e63e5937c83af19e40eb407f8bd601faa16c33928594c160189304a72711b49c952f9806e4be252ac2d114a91d361cf874caa3319bca8c54ff865a53faa79c38d29e5538e1c994e2a93b19d4a4e54a18f9e5282a41c6e529054f2e02193ca8b0b23a42c253b988da4ee2a19c32d286550c61c99430854f127415353778aa64dda947c479251d4e5e0219396a437050490d4a418cea29028a1c46d22860fc29f8c47927e1284636e8a10a5a700fc969547988ea51e29bac6e526e9083e19e820eaaa71fa492046218dbe188290ac7df24290396072821eaaa3107c8f2554f81e2064aaa6c41d0005055e2a881570b21552e1ce82a8aa931d7c39c55478a7e1692aa2c5ed0a7528661f08a18a40b48143a551478bee1a848a355438bbe16329bfc04326fd0b5616a82d1098e031a2dbc03f0b6d550623f842529314e4e13f9392a723152c9c851f9a3f212a29d5c147275554fe27785b0aa7b18b4110553b9496) (ReplayFast.packedGroup 6 0x3d7473f8e81263e17a40b0827b18a241ba394c48308ca534c9368faf214601b42a385bd126626c44e289f1185255b4a0190b1216e5134394872b2a82169c8468bf182ce296a499d06f0286065c4f289332baa15cc2ba8f5d097e2134089815d01be42dc42780dd29b617b40518bf11932047c0749424aa7342d473f8e810936060496c85e327ca061caae90a300a60a7c9f6906f255e42dc3ca88730b921d9c4268e10a89b17b423283d929a649b47d790a32ad216f42ca89a313e2511442284bf1eba044c0ae941503a613bc0b39546a753005c00c817902aa54e273dd3ed255d39e6981809f2752534c7b380211cf239ec3ab82a3289a28d273dc4810b2e3d9c02a80510042534c90482a7093a1194ad782a30dc649d416c8441088a4fb451a87550f761d1c35286a30a0e14dc29c84bf0b7647e4a224e799ece014401094d324120a9c24e92cd1cf639e49f68fb72b0e1d5c3b78773215242bc40c85ed255e496c040944d11fd561e936909f257e40e4835940fa2fe1844141940ea7531274ac380170076021c0b38179013e3ebc7ae902d2752428aac3d209054e127423294d324da027c7408e7f21463ebc9f68fb70a8a4b3485584810b7a574c4d189a9134e27348c089c709521d5caea8f5d02ba575c0b395870b4d575e043801f01b60ce40e855d58a8a131c0a08572a55f17b495755d3a4da428ca228845097e3d740ae80dd003e3d9a174c2e901bd570e97a84a8ab7b01b42a28a24ab0b01d422794d30302178c9f280212b0956ae2a295c2ab0b01d422984550b6a09dc41d913aaa7f1ffc3fd85b2a9cb4824153849d05ae0ce47db545f8502215421e540f90aa568a628c13f05c24eac08a810f08b6253462880890a4a4b429d5c13f014a074c0ed8167075e047c49c893513224bac1c180c7108212fc2c753a9a4da4c0e00b8f66a59b0a8caae52238da256128e1c115129946eea6b917ea2db057c06e513d90aa050c2ba4e4f892e4c0a725c6b1087130a6240940e937f23548e14543822a043c4a6445b81aa0bc43f4858e828b08d412d4129873a0f32086d4fb01bd0026094845b001242647f3846d021a40d48bf8611135626a45119181028a424c0018283221a052442a90950e1210f422586d10eae15d484d85cd146a224484e4145a13240d48bf89a9124618442368003050626fc019810505c205142a19178961f04ec08282e12599043600490991ce639c47f38033007a2c3c84a927d21264eac7aa8c291f4e02b40ac800302924ea425f91bb01ba0ba408695bc985311b41ec806d027a000c88689e322c604841a792bf143a426c367938c961f00247f3927d21264264236849b161e3d5489e8fa7027a000c42a854500da00f41f383d9257e0a140f29223213601d484295cd2b96114c22a848913c626c489d8a1d288615d441d84ef29c92c3e24d846d185221140a38fa7134606142ab89af14b6000c842885528be10ec2dd953f288526fe8c98f548c1b11b41f88125a32e1c22004c033024a026c80a846d0c1a56ac7ee849d22fe184413f824b135626b4ad08951122e00240ee820700d21b8c151827905be040c044808b003e005c0288f1b031e000c09382e101b63d0a306d011202a11b401983d90c1a403c29f80030502215495f8285202e1b443af848d22da450c51290130bfe2c6c58789958d7e49824a3c6d12719183630691931e85183680a846d24fa403c42289ab14464afc80b86d10ebe27cc0014603876a40622bcd119220254cc88e4543801e02fa092c09b24de11b424d85431e864a3c89e900f1f2615142bc95ab1fba45fc308827f0496268c9e29163001e077437182a304f204940454579813649bc2a18f43251e403c89e8f930a8a01b423683d90af2000c058828110aa289495f90168af30f9c91145439c9e392c23685972ba6403c42284c7135626a4511918100060a0442a814b0aee15e422585430a82265438485d70c1a180c4df40a9908a26a48c089231346458c263846d028202942a2902d243603042b9857701520e4442481770bae251c50055d3a4fa00cc7ee917f0c2209fc12589ab12a2081cae8c2e10005573e1a78a1cab9b1b44244897aab971b4424489b6a447126c9114c29908a30a460355c991ea0f42ae3c2812b872154512555f8742227a9bbc4d726ed116e094809f08b6557c241809d1fe1557e04f95c308b600ccaaf809d1fe23f5c3ae86d10c22450c1418fe0aabf027cae1845b08ca0f6401e955f013a3fac7f8875d0da249f47f485bd095227144e189a506b221147c78f41050a056403855c5a13e0d647d455919eb20d6479e555f807a00cc23283d9093649f404e8e491c8e3fc47f4875d0da2557c25485bb030e564450d89a3288a461c1f885671fda17fc383827b00ea115494f926104ae2532ac8c49b135e569c7c781850aae296c2d88fe509de510aaafc3d9138a270c4d295a7108a571a22dd5c3013e5714887849d08ca564404e8fe51fd64afc7eb917f1346269c4d789cd138e0a8ca4c86492b923fa429f85bd0952022c3ab81672abe116aae4cfd722fe0a8c4d1849d08ca0f64044801700424eb4ae483591f1d5716ae1809f257e443c24e846507b202747f28fd708fe45fc4d189af293219241518089011600840c28f8f00da57244bd85452b8a3fa2ae4c6cf289a1d52ae3cf41227a))) (q (ReplayFast.packedGroup 6 0x1d4ac2874908aa00dc054902d13e2130413b913b0b3e1bcc99988351ae5089e001926d223a424c7578ead0da21d7c140828500ea00cc970844f2286446404580870bfe0a7c028822724c11cae6358081810600242bd817901023e9c3958017007a3e748bf89ab14464e4c7b38fcc8e5705e4236926d1f8a1cac7e686d10ebe565c7ce800317ee3a0479f472b82f249b47e28e411c8605f40bf849d24124fb495f8f9d22fe184413f89ab14464c6c7e782a30dc63d9c2f6925b217a00840ed82790e2a1104526874689830f64422814b0876535a040c0090302059c041857b00da020400b803d0076130481685451eaa3d9c75b44c1810200ec01e802d00da00240c08167010611b42bd93030daa130488b9057223a151c73d44c18bd2130236ac46d07b21b52260d31f04f6058423c8123224a417c2a38003089a3e0a091c06d08da0f64368875f2b2e4164246835927fe268c9e94081801206040b3808308da15ec1ec926d024613048168e7901021b5684a90352136123439540818a8a059c816806d02f2060423683d91d6e467c089815d089e114422a807104f6000c0a188551d760204132802b0146047c49a89a722fe416436a905e9d7701c413d90bd011226f400f8021144a036c9ad827920be0cec1ad824b106a30ea75bc46d1efe3d247c18e7b891a4f1a73cc54500da060423683d90006215474087499eaa3dfc7c182810dab123451244c180da11b41ec9093222e44742a386d10ebe1234acb89c120ae24ec2608e811ef91306052811f027e000a091c083001215ec1518033024615140b3902d241212740bf846d0112007c01086d51cf24afc9f6874902ba037406d84bf29ca13041f7474988da3d543a48f489cf31ff43fd8e3d0eaa11548cf46d585ae38ec2a1c113098b057406d44c183b6000c4d485bb028621549424123a41249b40bf90931d5e3ab49f682a3006649b475692091d5e060488b849d02fa05fc044801f02463df40ae80dd01b601c492a84bf05be09ec82b93a30c22092c8644123893a0224010926d0a8e029495f927520ae000c1a7917f027e4b9c0914083801215ec75c8ebd0106005c9d48fcb098a059c0428087093a44bc260911b0bd205842a181d2898b15ec004808327523f2c00b93e52246151c01d8f81007a4174016902d22364c7c2f4816104f6000c226c0a5027e0b8408f93ab126a040c9fe40838af63af475c800929a649b47e5911b089a296c88384c50daa44bc2608053010639e47c0811302ba575c0e8839d1f6d39e60198489014a050442284c71cf226a482e89232ba2031a73cc46b0a8a01b41ec88451346458c4bd921b0d9e573a260ca5b220e11ac9f280872246113c8cf84c08dab534c7e5926d22360a8c262ca5b220e11acaae808b2246113c24e919f225e13067c089f1205a21142ce8e78889b15ec004926d223611aca698fcb0a8a01b475e8eb91d763adc84c83d902ce06040be902d22463e048cf811302ba11440389071225e123473d80810066213c82e824b129a099400183250056050c051811f126a24dc4d3844d07de4c1436986d5097e130426291291222037c40c8a470676202461c4e7ba33e113c0ae811302fa05fc936911b29a63f2c75e8eb90112007c02980dd01b64954926833b067239ea838c0090af6534c7e5926d2236059c8168f8102fa05fc75e8eb92132482492682a32412467c227815d022649b488d94d31f963af475c8089003e037406d925529ca0cec73dd05d03b6000c125851d028630aa73cd3072ad52fde3af86d1108a465c4f94749a2fe09fc12595a11346003c8b18bf68e531d0c3a486c48af710ac394440d88f217a40b08dd708c615ec2064c51a4ba10f2394c729001124ce3ae959a8e5701b42a386d123751ca6019846507b239e4394809f0e56005c01e803b27524f9462884811cf616f4499875d0da212a44e289c3134a2114ac849339f6240fc7af893322fd39ee0198e7b08961b447d890a5207e3d7c98f85e902c245fc052827b135241c449182e1027e4a549d54e7b80663144240846507b251343ae95392b8a39ec81b5539890200cc23283d9263e11e42f4816104f6450c3088f9900da0d649ff89a3097e5112a26c3d91f6240fc1ac8e7b934645fa628c3d9207242b47d5917f0c221d7436889a32286569c13d931f213d1cae04f87291cf200cc23283d929a649b439585970902314473d875d0da230a44e289c3134a569c8bf88451f325644740c15d109d39ee29f85bd090211941ec8fb120e201b442a81430aea278c4f3918112f6269c4e483f10dd630a2628c3d9214a3ea43688359134645fc1f890370bfe213c14281e524c2057403a82250676115417887ad22751cae93694d3013e1ca473c803308ca0f646288e810eba120c368872b280612a42dd8e7b1f5641acad388551436268c383884504f63d640ae80709cf7126c0c093e5030e5574ac2953f00a60a7c13d82852286184472b8e7b20813a067418e85215a41c424d81810bc64f940c3955d10aa014c4a68115255e1e5485c88730ee617247084c51a4da427c85295850eba1b4413d82852286184481b472b87b227144e189a52b4e21147d58f3d0302178c93f47299cf200cc232809f216a54e48558729002e00f401d93a9207a3d747d785470e56428c2de89f1908a24ce4f495d48e57) (q (ReplayFast.packedGroup 6 0x286a131c263295a191c110559788ea4f2aac8c83510e128be51789b4a66f21049c141218a8e4cdc090459588ce16544e28c28a807137421b92d2a497492c1f7445b867a116a97ac46728054346234940325ea4342a90c04b2a41554631583f8a8131084305864d049e5024aa8558d90aa000aa94c04b091254a2868c46f21a146ee42491baa95f19343ac8427049e1824a0494ae9327264c21e5589866a094aac3c7e905e91a664838698ab0b4f8438244d1893613424fbc93b13ed55d658481fb162d55ce3dd886ea2230b841024429885244a420f9106885310742149110830f126c0c34933807224caab8c3e508a2117c39095050e3d55a6491894e945f28bc39b5135801e08126f6c5cb2269136e2e69116815f136c05780dc9bcf075c6f68de70cfe34caaa2c54b1d7552ae42289a92302248c263902d014a57540b394ab018150f6a1e823f0645550ea03913aaa7320bca92c7dd10e1539621a944ca9a7152c0af9542a8eb24bc0845457909a4ae2a26c5e32a494ff62308592a7bf07a413c53d3815a054c06d53ab90c21f129d4c3a10ea14e8e3fe87f90d9505fe16b817ea6f71784866510b885610848854e438bfe390a9b5c2d905b609e29b2c6d10c0e1d648a1530b845a4c1e19a9474a60b184430653038b8612a294ac17b1d75487e4b5921ea4d3123c4bd50d19092434292ad1d90445435e32d939f092a3d6c86b86cb09fe18c440c92db240a015a925c9a912460322911d1810aed48360c185b0a37b4c2c42251bb8da21d6c3805185909610f28b6c6110c0e40ea086c11302be138408689baa2131844ad1917ea1af10d49b550d18eb656da864d163262d41c63fc87fb11fd411602b8a189f9b1b443ae87069f871b443ae87049d77140424985b09d6f3abc3f286cc9d5f1b3436585f70c89044608880409cf718443844e7989be4832721c75d21a135ce14d925a98d71b443ac9184937b131c29f9456937717a4270858e8e93044c2f4815f0b1e0754a7e80de869b20641a64739822613848b6472b890e0d62260c53b098214e2379c75f0ee244aa369c5e127bd15ee12086688af31f9432244c18966141a226c887081b360c2ea42278da626ea0bfc3390645048e35387928103206429c4009801202a4040841b0af60f64091840d213255c47388e731f4e426cac5846d07c2015424b93dd0826105452d90bd0da2425428284ff0c9209040bf924d051a12341ac822727da206439589a3206a1d6c9dc909d097e5512206c1230012020420d80a90af610347e58fcd08421b443af8fc307c2015424b93dd0826105485e8fc70a0a13fc324828d091a089c39c8f9d2ae628a2206c1230012020420d857b07b21034236844d084215e400b803d00764f942608497082a296c85e864902ce0a343a486d10ebe1cac88b90590de63dfa3a4c46d20be44747c186f38c221b562a290d68af3106c226842108da0f6400182810af21b541f08055092e16949ee841514b642f492c86490482059c0bf828d27da1bcc368875f0e56445c82c8545028627cc1258a1b17e6458c007811e8e5701b42a3924a8de7000c140803308da417c88e8611049615140a190d71f06057403882650056028c08f8939126a25444d392b727711b56236806d2202442482a80b10a8a4f1a2bcc003050201b405481e5050a01d4ac29269089e114422a91bd143a44ec14f82d90f6a1eec7db830d044e01548809109137a56aa226c46d00da106c1ec926d263e11e48c985e902c24b6400b802d003a00f413d80030842130424b841514b642f43248167051a09a4231853d1d6e113482f90590da21d7c92544c188da0f6488489bd2206488c822440d8012020420d80a90af63ae475e958d2b120f8402a849727ba393c2098a5b217a00cc891865d0cb2141427f816702fe49342a393ed1032089c82e824b081a446c260803b1f0202942639317028224d4975806301811306113905d000609f40a184c102ba3e0405282e1098e4c5c9b280c68983000c0a1846b044e417403882650056028c059811f1272458c4a889e3256e15dc2b9884d0b7644c41e481da881b4c7c134840c844f00f40f2884f00560574059412380120204054857b024610b42108fc92a663f0a091d303257e15ec04080090246127439380a924da0a8c3718f67011642f40108023000655d493a82730cda11041ad812b26f620d4950806f084215e482a814310aa18446524123ab1a54ccac440a9a752534a041c48d06b102062bd8009010611b404080a90246005c01e93a9010e3e747d3849d22fe184413f8fcd1356288c8b5412381520204041846d001215eca69926d1f4e3f143958fcd00062fdc79f919f0226057493f844f2bae07442f68129011502a6004808114b6020c236857b032e0f6403d806d044e005c016803d00764f94042808708fa113c24e86d5024613042a28eb7015240b44f888450b3a268c4d783590da2510c8844123a63e17a40b0827b03a6048c08a810f1d7e3b044a6422780da00240408a5b010611b42bd83d924da1cac11384c10a8a1bcc00180b1028621541408a2520be45fc4d491810aee15d426385bb24fe3e0a379c46d07b240d484d908522fe57344d144c1a0ae4474ad49092844f1cac08c806d00120204041846d0af6065c1ec807b0006089c2a2814310aa0794427828502ba) (ReplayFast.packedGroup 6 0x834abf54e5868e1afc1304233846600aaa33c7cb0d0620129f9c285143a115403a53ab906e2262100c78f040144d689a80c6a73b0b84003517b846a0aa287fd2fb07e61f143f7822492bf257c149471d893a45ea30ec14121fd081e22a93f2840308049ae88670c521c72100c71f0e4218a430e93aa800f081c0038200907b20f489d5377a6ee58ec81b5377849e092c850530588de15140369528a447488c51052ed866e541a942c46d22fe4a544d4844b25094a5601c9304a41b1eb43dc8644a17303c42d5818ea15f19ec6a54f1188de3c4270cd0af1c3235243388d4e9c331a2c33f8e18a16f592440250af8d2219dc3418d46a14f1aac9105083a1064276393914ca1231ccc841c8850f0a28cc53650418d1a3fce0fd903a9ec30c5c18482588e1f140424981130bc64ddc21a939d29ca52e429c84e70cb220643e280570aaa4832315c8650e1e21b4a984043808618aa788c53f2b9a4bb25f8d09d013a024c7f98f1117e23d840ae95dd0012469c8414bf197e2429cb2d90b92226420a7d9c5e30aae4a525f8d65117e202a4b2d4bf19f66427485b90412122024c788946724a642bc27784810b7a2fc44fbd31713ee551a820cfb3213a593c820909ca16f596c85c9083213a024c78891130152429c7d984312122410685b96532081596601f933b08ea12649dd5291a522030285cd09d2c9e59647f990b9214e5976a2d8008a173427421590b92cb73fccb2cc09d213942e60498f11015200247d9919921724102b2bc4df2721589622993bb87be4eec9c3533b88aa589285bd64f216e02747f950b7a16e420c20e8009217300e4aee907326763d8285bc3db28a642dc2a2806d08ea463c13d907310aa584c85c946b2cab286c7e65653a332002493d9082aca34274b27c0931e2159363f584ed0f7e4692b25c96714615926a3f8784a8fb51f491b56478d1607ecace557f867653ea42fc2352afd216e42d879b10bd543619f950cac8b1a0c39256438d3a4c22a1fc6a3287d4ce616b833b06450f161d5933887830834a6d42f7878a0bdc1e0564191ae583a90cc7cf24324e92b01c3bd23ea4e92711cdcb1c46580c6e4561d88f65872b1fc2892bf91a6634c89b4ac7b092cb1dc25120754d1e2f693469b9721e46e5541d866250728ddc46f2375000620f8000aae30f7cab8472b87b61caaaeac46b2ba93f0e2348fc28de71ddc3794fcd88d23f324f8c46b13e11d2627087489d531ddc754505b8eee416a614c4671851567e0df959e859f00bc16750298b9640a236ac46b0da958ce2ef9632abf70d14afd5395808a4e5270bc7db1c2d57ce1c995f29c9f0154727537d866a4df297cc46b25f139367238e4c9d73579475c473b891a1cea493c06d124d4a6601a9298a56f00e495b473d891a1cf2978c02f25e14ede24493b6a0df000c04f906eac73222c3a556378a2a16e2b1ac0430226139453956338a9650d2b18c113007629cab17c59d20d558b624e9209054e3eda9a3c3c9268d5526368848d2a9157361ed95cc98d71874635562b807e18aab14c43713fd589e40984370d9558963709386ac271274b09506bac3e41aab11c42b126558860aa91a6ac3f027c001561d85121b7403a8463003604ac13b561baa861c8ab0cc46f277f1b449df916aac2f1efc31f522b8e9648149155615877241cab09cf670dc60a8c010802308c6022c0959274a7ff12fc9ff561183ca550a8c5c741231552ae388938ea1ff00dca5550fba1f643e487f94698ef641fa87dd0fb20fa1db484150fb8eea1dc487d4d3588a6113c02694691a69583e3a183ab113558368a682410f820c8ab05c39d07520762b04c3a304ed5816b018e231c53580c7144dcb9b96388cb0196049b9722b445a88a71b95581e1d482a89c5323047145603918e22c4b015605915a22946e35603917a389aabfc3a92aa946fe1a08128945711acabf473794561cda4ddd1bf02be4d84a7e89baa1a70f7c00b90d2ac0319249ba46e58dba1b9431f49f38da211bc3af89f2abff06142da55fd80ea006c89d45fb847a17ec333548b81d2527ca4555fb91e21abc40d55f9816e5282acec8bd2b3950760d0941c9c2f0cac05d82e6941f1fd42f88a0e9b87370cafc8dbf116a385aafcc8b3119637326e1c8c7118a22b46e155f78a1a148c20955f581120ea404355f390560d4207cc4b901f202caaf8ce471d3957be1cd883eabdb12fc06355eb85b22842af4c055092e10529b0c15f02264d8299dc0a505c204fc263933b1089579e23a919eabcb566c04f8e7eabc7027c736520b85ae0b7490541358aae0b6416e8134abc310d4af044c585ae0b7401d84c4abc3196c36555df9d06573c71855dd88f6467aaedc2db05ae00f4145821ca99b0b6c16e83e12999576636b8477281518ae239862aabaf09eca2a55d3886e49da315c62b08660ff209ac17b026957460228224ab9f0b6c16c934ca8ab0b6c16c9454ab8b0b6416b82cd2b6f2d4c1ae8b6aab571c6432255a186e23412138c31306220b6c16c827104ee1b8c154559b8dba0b6c16c828904ed391e04f8e46aac70f7c01f9258aaa313949695111806a44429b6c43726d94e5616d82d727294d9623984332aa14d460ad91a89c8f027472349e18aae27828d4c5512ac5449e06e833d01c531ae31493508c8f447c2e0912680034d9463580012352))))) (q (q (q (ReplayFast.packedGroup 6 0x17042de8fe69af73fb47858097212d35460e795c899d340142e290ea9953326462e8c9d1913200c342ca6529c50a466a88c70846f159c0b4cc99192a1a2c61841499bbe18740bf839f2a3e499ca5d412d82fe0e7c30e8137029203de0968131003203da0a4c237039e04dc0a4845f08aa05a403c8017003641920b4c0d5046e073c1e888ed026e052477f845502d23e820a4c33d046e073c1e888f511da052414893b1081e179c654440f88f61c6a0a4c149052304dc7f0803d00e1052630e8e1f1bbe08dc0e783d111ea23cc0bf839f0bce05a4a5d82910ea20522148c137089e466a0b4c33d276208dc0e783d111ea23cc106852b0d09052619e80d5026e116c20793b104f60b7c13c81dd004202340b481490276050c7f48fdf20420a44776414999d232240a48f8c99d311b43089179083609643424169820e05a47de8ed91f360a463af82910c2235ea0b4c46d00da05a47fd8fd920023b942a28491278d05a609e8de719123c643af861102d233a2654cca920de05240a18f969beb37d42b4856b1bf537d66fa856f1c15379e7ea902102764382654d06f203e04ec7e94c899fbe3e7c09d904688b751e49d885b6881f116c207900502763f0222dd0bf1f6a04f47fa440f8292050c7c842378c3a05fc1cf8137046e547c069845b07a2377c06a833d2326466c038844f08a24ec40458ed529f623aca98820b0466239c836805b0d0a103c21a8c8919511a1634286cd1bcd3b56965931323da050c9538ed501323e3a989c19b036233742b78ce6a5974b2c0cd81b1199e339c1b69313020d4b2e7f4900f01323bb28f6c10700060264772423788b608da766c13729764b2c83480cb00f2082c015845708ba16d222dc17f073e377c30e8113026e116ca5d803d00e6113c229808b02623b1e766914926263b1c8f680991ef94c4e78c8099000547b6763813f01323f128a4c1071eae04fc7d44ecda1ee3b3404c81070296050c79e4ecd9d8e3b340a08ed8a1ef000c0a581431e7d434e86990df8122027c79350d39e0e024c84950af82863b6e76d8fa701263b5a76dc091013e3b6a836d61f020d41a622784530b6905fe19e817e9bbf0cf41ce817f8796377c0bf5065867a08cc08b4d4b88321b1421c40cb867a032c6a5502f80b21254adf501d92ce19427fec45108ba16327f0d4bb01a601c27e8c11329753e868cd94ba9f2b08ac9834f4f8456562419a87cd28dd3bfe22a93fc9887310c62d836b19093b462d094909cd739ac768906e9cd7213442590f698db31b463c856718dd379e6548ffd1f7604f486f4ca999523e540a1901c9a9f55dc872842521dd32a60a4813b1fa13166abb842f21d9310663c8c5906d631020ebcca91bce075c33e86951a9d31ce2d9890b20d530ae615867d0d2a30d2615cc2b0cfe31ca734c7110c79387e3fd83a102fd386e1ce87fd048205fa654cde703ae387c3408d5298ef31dc61c86811951273619e81c91399377e3d58c9382260bc2343c5ff19261a1a6a2c8a51a893546615868b18ed351e6a38dde9a970bc43d880b29a8f351c339868d0d1235426a3cd470cfa1a046a54d479a8e1a5470d4e65995219d461c4c13847a304a70ec45f005209e2649c68b0d062c02343cb0317ba1a1c5e64c899c32452470e90af1c3518761cd861d29760cf417787ad285e032c06983cb03864aa260fc56f0ad62e7a609c243046527feac487c923da200a30ec39b0c3a0cf41e549cd819e045a485c90b139a32242d08c9c939b167c2ce8c9292173054609859b183d242641a942e912320b4840875d20ed20b63bb875f21e51c3602980848dcf03b419a89d68c3b072442745dd90aa052c2638c8484ab146420a8506846f0cf408b423381a654da117c237046507662348254820f000cb1d8fe10bba418caf38f4f234e05547d080a500da00bc0ec906b222641a429f81371cd2399424085bd08ce534c96984bf0ae64c4c4f189e71dfe458c4d789cd25d647bc98b94c301820e440b79065020e0f6c02595410e562414117882d121624222eed54720d2000c215963b1fc21b9c422861d1e9e40bc0ae81f300121772373c1d920d6551c83480030b7a58ec7f089a92302024c77f80a900123e84aee95d51e9d1876001842b2a8e41a4b1d8fe1108a45fc7a7919f08f641ba0ecc00303b217760498efe83b358ec7f085e32c763f849ee906527ca18748318017093639ac73381d920da11d4152d3870dce4eea0ecd63b1fc24f74832861d20c6000c2128e6b1cce19b42ee94d30cda4f94aae823f0936061c0c093dd03b209847db82a52c160eac33485b30a36379a0ecc66d231a07646f391d50d0907661a2834b03b11776b1d8fe127ba419430e906327ca005caae823f0936061c0c08e6b1cce17744ff83fb0e1a1e643c9925b1122076428785b28e1b005c1fe870d21a5177622984730bba1e4a989c4670a8a290c2de9312ac77027400153a788de4e9ab14c8492571534e23a84312c5135ce263944a8c6f1384a69461d884239ac733800308ca18dc0498eff001202a4aee8fa11e9e551c83489f10c3a16f42e4906b20e655740c38d72aa8f18dc00180932cba3bfa31bc003013a3f82312d2052821156636e82871422079438f87210c6e1894aa18835255a1f142ac846281034fb4040497d92fa4f8c4bd8a2313461c042b383ecaa63) (q (ReplayFast.packedGroup 6 0xcf40698317079a228c1e581c90386073c114861d01aa05bc6fc8e011b3e338469d811b066a116c1b48d6b276237ec3459517148e293c919895929c2380c46f8dfd094e0b2c12981ed2976547c7d3445b9146041c1658dfd11be380ca7092fd286105be19e80d3062e0f2c0e481cf01aa163c0b483cd1146070c30e816f1a7237dc66e8d950f920e4408d836d104a48dc083898513120af45258a631ad2545c0bf93b11be905be0b4833d01a60c5c1e688a3079607240e1861d01aa15ac0b78cdf1b3a0e4408d836d104a48dc7dc89892a3e298c17887c702fd05be0b4856b067a034c18b83cd11460f2c0e1861d01aa1f240b7833508b61a2c33f870d02fe542c52f470d81aa0cf45b08d971b321fb460982f088b71f242b588a3038654545238a49246628140bf8ccb08b6237c6d086858b3e0e64a78445b914615ac3e49515149228140bf86851b3505fe1b6951c82df32ec68a839102360db4412947d2a3905a619e80d3062e0f3445183cb0392070c0e7861d01aa05a4429845b108205bc62d8c1118fa320c61687c92a2a291c52792331466538464388df19020b2c25381070f0e310c37a93b118fd05be19e80d3062e0f2c0e481cf01aa116c420858f10a605a41e688a30386065c114861d02fe05bc46f89cd0ace242c3868567100629444fe85d9094e128c60c8c750b3a146464649cd8452326464b8c31025a0b2c52789592b1207b47e8490b908205fc45181970ace1034386ccab18721a1625382cb2125103640192e90ba905be420817f114605bc6068c6718ba318c1cc868482df21040bf819705a620942068c151932327461883910fe20cd4a8a8a47130248cc8e8816f110d10362b3870d183632cc2cf840d29c11c362b3884102fe200c52889fd0baa176448584a30e1a146463d470d9216167c28c8c0e88b7214c0b4833d01a60c5c1e581c90386073c1e6861d01aa1c344e68c65190a32b40bf88df08b5273646a88eb190232ac6308c19192e32bc3e6859f046d1c364298169067a034c18b83cb03921c34148822901aa2b146278c85196230ec11f823b02fe08cc16594bb03da4c1a386c33d062e0f2c0e481c3039e0a343868291183a30ec64d807d0562129c7824853867a034c18b85f9079505a619e80d3062e0f2c0b485f98fc6324a0b4cc35067a034c18b83cb0392070c0e783cd01aa214c70d870d02d20a4608991fa82d33c6414881690b1e30bc4e68c23186630ec6058c2d0d06159c03e8c3711be14642fc85b31e6530d619e80d3062e0f2c3f68c9295772aec0154c17956600aa4e6c68b194a312c60b8c7f0ace01f44e64c2f990632c46268f8d1872159c4e6c2b11e0d214e4298e651945214e4298c330ce230d2429c67f0d16327a373c45729950a564b082948d271ccca1d46858b3e200c11b8a4718ca48cca7845f9987a167c605445b996a1a1464d8237196105be0b78354846f22bc644417f8f9a1f4c658416da466538a069c9cd01a505261558f9481a7034c23c91931db104c619a8d30825b1a44a8a40d381a6377c19e94fb0fd2554c0f9887510624a7a069c12d02fe0e7c6ef8e1f0c3a034c1e881c9039e065c06a833d0262316c6088c7d188e321464388a90b3e53848398bf114de310c15c82b113fa320461685d50bae083412d86bf094631b2098c3d10392073c19e811329760bc40f6803d0fc61fb40398071089e08340458149189e04c4624414982da04c46588c3b194a1a2c0a4416d82d230c464c814985623d3a098c5671e6e22ec4548cb281a73bfc069833d02620b5c0bf831b24b605240b68259041a01c20b6c2d702fe0c6c92d833d046e3bfc06980d50262052422d812d073e0e146ef8e1f0c3a17e4617816d029241a403945cb8006109485d416d867a03540a4845b288e05b4409869282db228c2e5890b0a321a140b68c87193a3104373416d8fe6214c64c8c5d18fa305464a8c4918de30c4392833505a60fa41158a4723a205b40b78f9090a7167c6088c0f182e0fa4373c56719d11a1664d8c1d0b3e32d22e5d06b0b9631643738cb118ca32d465286850e491b9e6368855298a10ac89145cb8a321b9c62c885510a6448c81285cb1951316684f809b20351b9e6588c1d187632443738c849883321c63d83e9194d30be47a852b11e61b34a2386938d2630ae0048d7a8d27401c04d907c8bf30cf49d88070846f3bfc069833d01aa04c416b817f0636496c0a4845b025a0e7c6ef8e1f0c3a19b48d082370fc6536c297852d0a3623c40f985b318e6242c2fc86932762477c03c8c41089e104462c4693986631c43498ca08bf317fc9304237816a035411b85ff1e320a44295851902d2242c2fc8c83183632c464787d71f2d17e63e5868b185a302c61d8f97185d08de33680d3016a0cf406a845b046e0bac0f985f91856477c78c8290985730ac63b45f98cda0cf406a845b0a56146447b890b19164ec431e91df00f217e422787550f25322e6518c1718fe32940b48c8b0f923e5e2b38fac846f19b406a833d2ab23c6463f8ca518660a449bb852b046d3e3660d807d18993c6678c868d269d3c66651869518653bfe19e82d702fe0c6c92d81169db34acca5d4149819e0592098c17f073e18740a48461139a04c26bdcd7b1db2025404c90129db33cac0508eee9dab000c08380a123d905264e681489bcf) (ReplayFast.packedGroup 6 0x9ec16d82d717f61acc01e822497f703cc13d82db05ae00f410e4271801209c210fc0f304f60c4c1838261043d2d5e01e93f29647575c0794aab81e609eca2a866d01e609ec60a8792843f1f043d982db05ae087410f80450c791f0e24d85df03024a022eec6751fe508ce4528b8481e708cc73885dd01e6303c18983071556303c0798b2304660c4c18386b30f860962591c313060e1afc555c7932bd6096a3e1d199145a002474e47058e2e22945c14233abca1ba411995e30c1b0024a464233862603cc1838c0f2bca1ba43c986bf24ee0962079c233013e03ca119c0f3046609441258eb51cbe4e5474e85dd2bb600222eec0911c6903ce7388e4701e638e40ae8e711c8e00ec90540f38eae303c73895e50dd21e543c981071d061ef43d987c305ae02d4591860d1cea21d442a814b18ae03cc9ca8e6d09da1772306c0b52bca1b442348e4709060b5c8d485eb1c7e01b4052813f08f200bc3828fcd143e4bac30680f315564ffc063460dabca4e546088e6d0bfe10ac3064705805e11e48d48e3f027e029405a95e50da211a416b88410b1e164425f853d16ae286c48e8705018e17fc60880f296af04fc036916328d647bc1b38aaa9647303c73881071d0608ec60d8e74847702d4af286e91c8e1ef43d982d70aba215443a8fcd1436055471f95a716ae2c8c14280f2846708cc0838c0f046639c4af286e90f2619b460c87bd0f662fec60d8e7510ea215411d4c1b9ce205847234233813e08ca11dcc1b184608ec6944bfb85b20b5c6178bfb11e208ec613836706da3092613c2d905ae34141be8c2690a3266c525880a8467566c1198851185a000c617c2d905ae30bc1b095a0985f0b6416b8c2506ba309a616c7bd0f66000c60d816110e921461198e4d0766000a119c003181e566c3c98eb9183208cc4288c2391e2238c69448519832566c75c8c0f0f2608cc33688a30f7a1ecc188831505b20b5c11d8d071a2634a469388e910ea23443e793a51a4615746958a4714a248cc4fe823729c217642cb8cb9032e4d440c7423b91460c4418382d905ae237c47588f50796356c68e8d111ab2350c1b293a51876291c0df923329c2330a119c66d11460c4418382d905ae21544288c2311be23c447a83cb032e08ec1b3837d1a3e345c61381bf046632da11dcd0b1a1e08ec4014c2385b20b5c68383671a25306e16c82d725820b6416b836306e6341260ccc0f0f2a1ba4af28ec31ce20c4418382d905ae51541e680030e2e0ed46838d1306ce34a260ad5cf04e1304e33e8bcc982300f4aca4c0f8e4e303c73880932bbd303e04f80912b9e38d2606c5ad075a03f444e87bb0a0d302e4d0801708663d6c22a86e107f60ff425992c494c30e5407491d094b31d3c44d49cdaa7620224a0cfeb1bce3fa2485c83f2559214e3cb862d0f291e9e1ef84510e42191230ec3350d2a20222fcc64328460fea226cc5f1a9d10360498f0686d3292440442918e4a08ee97485d883c7293c5248a07139e18643d384c882df40f48b6903082d3002483f40f78d9a455436140d388a2117c39140cb867a187406983170796032c11a811329760834a4b40cb867a034c18b83cb05220cf40698317079617e419e80d3062e0f2c0e481cf01aa163c0b483cd1146070c0cb861d02de032c07b8db11b6e335468e85690262291c52891c513fa4e2c2ea85d90b3e078a07bc169067a034c18b83cd11460f2c0e481c3039e065c30e856f01ee36bc6698d1b06d20b2c6da88df046636e207bc7d302d215bc19e80d3062e0f3445183cb0392070c0e781970c3a03dc68b8cb706d208cc68f88df1a32129c15c82c50bb2340c67d89fd1c364ec45288e19100508ce40f859f0732113207bc56f067a034c18b83cd11460f2c0e481c3039e065c114861d01ee10345b28369057a0b2c1588d631b5a35d49d888df1c3608fc11d8da91b6636ac119868b2a2e0e64a5d82f1148e085c3d88a0d24663b34a4d94f1080616842838da28e1b41e4849809300123c1a206c61d067a034c18b83cd0796065c0e781c30ade03dc4518131148e29448e289fd271617642ea859f08190da61b4811902264522206c33d01a60c5c1e6861d03c7129c25181e311be363c28c8da483c7364c28c8da681ef228c667813114a227f42ec85d5094e128c6688cc911be335c2cd85191999032e0b7833d01a60c5c1e581c9039e03542c78169079a228c0e180f70ade1f4c1b6882502fe041c52f8a5914c629845258981128227f40f182f10fda0d4c065840d197a545c67240cba976041c0b4833d01a60c5c1e581c3079a330457082bd05963314676821711be032c67a845b823250c21a9c39106a510360cb809f0bb1078e0cb80b502a103de169833d01a60c5c1e688a30796070c0e7822901ee38546a18ce70722044c19a87f1067a0bc43f68e0b2a2e291c8e880ed1c0a019428c8dda81ef0cf40698317079603dc13d811329760bc40f187ed007a088207bc16902de15a419e80d3062e0f3445183cb0386065c07b8cc719e6330c9d887cd026233ac528868b13fa10342ec84a7094633bc66c88df19ee166c28c8ce281ef05a40b7811b01ed032ea5d81e3019600ac0298ec681ef0cf406983170796044c30e833d01a60c5c1e581c30392073c06a858f0ad252ec07b91a723323f040048ec686d303dc7d4416f82d2))) (q (ReplayFast.packedGroup 6 0x1ea466ecd9319b3099c6bc4cd78e625464b25878499ab0aaca814cd38fbe57ea668c4dd0b1d333e3fb830513ba13ea666d3810119332e1959500999302f405c8a86998f1fd41188a60998b56d43284a398f9e28e2618c8bb0ad630c2661c0e9293d3306a1991f1021132f619c83cc8217042c06542418ffa090419149f98e9609043a845fb8bf6199c1f2802a8f3b1b5c3c4874a8c2f185c3ce861a82db05b44fc4cbb866e522a65cd3cd04f132de2a28143050631442ba4cb598d61c72659c235183532c62a788330b2508ee08984e5047532b67078e11117a36f2655c8a111f532a643e848d145f19345179520994f49ccabc4ca38ffe1ff420844d9808a4b0c31986211b0249cc26c92db286d328618683090325326e05e82e499330d1c1a48538991f0c2418681c1024e063a635c54d08b231aa526c451003a01d45268ee31dca323c64a8ef104020f7c773802922fe26ac51193931de6326c64c83ca99370e6c1ce9274993332641ef8c9507ca07b432287ed0fd63b9c01c8ef1050217fc647846d04020074013834301c23b24170824b22ed32661008c9b19423b8464c8ee307960d041258af8994300740148201193e32641e54c9f86720d041114c998402117c0148c9899373254778820107be3b9c22f8029003a18447708c9f04460ce464d4c9f8402327622f80290682326e1e58c998736325e1ce8278992b0a2464542019dd63b8c64a8c8f07be3b9c6498ee1007211941318451003a0b1c1008eef0efa0b0403a917705123b947788373221108061ef8ee704c632546478c931dc200e423282c71c5a38ac772827d076a3bd48bb837304023bc43bb9108840311441f18289040132561ef8ee719263b8413186110c163bc47778c970f1e325264bcc931dc20f7c77386111de217fc131845f08a238b4715871b10ce32567728ef5076a3b8a649c28519153236ad8880486ff0cb490c426387be3b9c1f08ee9191a098c6458ee307be2dcc1bf8c9316f60a14a5b4c9384c63bc464583df1dce1844526c2851dc10dfe1318ef116fe1ddc775426388be11742288029003a115c7168e2b06fe2c347718ee504c609f44338ee10ab209dc388862b106a478c112437f9dc60f8477483e519260dfc5268ef3192a1e3c5bf876b1dd5324e7168e2b0e2e219c5bf8ef50efe3baa526ce2d1c560dfc3c58b7f149a3bbc3be8eea949b117c228878b0e3611741f283e308ae18a43e28a4d1116099c41f486790c2219c956426386fe098c77082891dca2c3413e8ee284c70f847748451003a0f8c7168e2b05160804a098eef04c6324c7794c958cc63bbc649c64d16f932461448722991314a45b9437f86fe3b9477a8c8910960a24778437f9dca3bd477183b507a232244268eed161a0dfc1bd836b15622d145ae815b27e2304422082331701323e1ef8ee707c23ba4646c41d1dd5322e228801d00e9322677a8ee51dc60f441da8b82990f26a48c089ab1446052c42a857708961c02642c53f10924dba0f4c1e905364fda13acf61254904ae14486dd093a0a8c9fb8275004200a4046812b18cd0566144847b0dba1c8c01e81f322a628440f29261053e4f3411281590676320e3f482f0990302942a284c7108a268c4d4916312464604a2c4c7f906649e263ec46908de446263bc22b0566562263ac2310e6a28fa12ac0cf297503d607a8254904325144c347a984560abc12945f38fa220842f987a892fb0f64233897c98e7119c2de853f27c531c613f810698df550c3904c6d82b2511a633c6dd08f6118a632c34118c708d412c4c618c6610dc1ff4c5f84f6463c8048c5f00123bc262fc0992029317690d92e725f1316eafa818e8cc30164330841498b3119c86784a898af0a249fb4c4b98963e3a627c78f26a9313629f846f263621242df93e91441312e04f8f929893012c8c44c4788d635ca621c76f23f2461a620c06b24d130f6168838b22d2306261cd1f126f130d61be80bd10b130c619b87c929cd30be2c090d8874b0e9407885ab038a4ccc9048192985b1f347688973100d309e19987cd0342506c8eb9226860306b405c88bd282e0c04a124c23868a206a513c7cd0956289a60dc3a9256930663ea837305c5039619f87e301ca536a267c4ab0176133a537ce1723ae50623d2c5550b5d13363cd87a509990e662d083991da253c44ee8a6e982b0ebc47c960520e530463f194dc81ff03fc6e94c0f83fa1f5c70b8619140e25ba591c0e90346506242cc7d305ca25c448789d314c613343d28858955721547e6460d88425262138c6d10922270211dc4372591087e16c821f1cae39c4af286e9047638c40048e6d008a4fca11dc0931ce1087e0f68313060e09641388e7d1ce25794374821f04761834736423baac603cc18982db062a0b6493a82a300b610cc32d8f5b25a61434365421f843e09ec73895e51d06588c7368e47007e579c93691a71c7239d411d8e668c7f372cb028dce84e307b43e087b30cda09c431f86e9155509c61388609155509c61388aababca39c2138c31303da0c1c12c824f01e635243b78e70843f51548c7827081e7087c59180f304f6303c72b8aab04e309c47364aab9556087c73e80f304f60b6c16b86332ba1303e10f8b231cfe03cc1418106843f03cc13d9455043e03cc5fdceb904fe0a0472c421f81e609eca2a821f01e6) (q (ReplayFast.packedGroup 6 0x5140c58df30b0e05441058def274a294c8f082cd147633ac66e418b828a03646c280d51be236ec0c58d93020e099c0d6418b917a4e94523898106e905fe5259378828b37c406c8d85029a03540668dbb028a041c0bf818b1a6d085e2349228831736ec083818b035b0ad46bc418b9b7605446f988bd0cda1f3c19992651bca099c6c98387104a471c4c2898912da298c171860910ad05fe6f88ce90cfe0abc6f28deb231635e20a8c587042d05160a88df081b303546dd814501b105466f7822f18290516083866d056a0b1c6bc8d37067608340a240d9829a03540668df11b760ccc0bf81511be61f2445e880514a647840c58d37067655bc10680cf180206d406c418b858e041a0bfc14d01aa37c46dd83331bde305446395312aa634dc60082c910a250741de8cdb070e51846c9414d81aa03346f88dbb029a37cc0c58d85117a1f241998807117a1f2463d83331492294c50291e1035a30042908dd10ade05fc6c98267052506b645e833314a64784528890d035a0c0417b8dd10a123754a8380b52ade0b1c69b418b9be2033406a8c7b029a062c6f942939af20ad4675418b9b7622f4199818b1ba215bc61a418b917a1f249bc8333149225ac17280b70a4230020a6cc7b01aa03346f88dbb029a37bc149818b1ba10a4e11788c706661f344028a4914a625ac8f08c9b1b0a54c469b82c904bf06bc17b422f8d0608bc3f28de4845f19b434886830cee34dc6f28deb04221c64979418b918e0ccc2908c01035a062c6c295311a6e12c41648a5323c20bda0a6cc7b01aa03346f88dbb066605446c2814d1ba2148412f818b8a4214246008dd501d628e20a6cc7b1be236ec06680d502a236143e78333193625c44e9893f12d2260405e88e920e6085c2ae930d1baa041c1dc83b1029a04640c5822f1b260d6c66d8c270a2a3002117c4cd06a1062e40e883506a2364a0a8c71711d21d5c420827b0b760ccc5cd87e92a62491c4378d3708fa364c40e87cb0d160e1c4e6835081ab03346dd8df101aa37cc0c58c7b06c20dc46c98d85106a1fa411785811ba21f340a88def11d247a20a8c3611b26099c6bc83711b0a54c469b82af07120ccc463812d149e294c4ac91e102a20f0c12fc1ad180108be06a8df306c2364c1338d7906e23614a988d37055e0e2441a83330416085c0d98def1bca519c6708a4f035a25640a88c00831737c46dd80cd01aa37cc2c3820b0316554c6c2835d1b26099c41a94611af2336c1c481b31bca085c6f782b7034a338210bc8e923ed06ce38c928c831737c46dd80cd01aa37cc600818b1b260d746c2953100c234da0c5c0d51be6161c1058267106a51846bc8cdb03663614a98818b1a6d082e45188c710e61c5c6f741b381aa37cc9bc81a107120ccc5288a53121a4784a0d83c31ba20adc86c88e91bdd035619988bd06f20dcc1b18c7b1b0a364c06a8c01031634dc19d956f041a035c1778dd10f5a544c38a8a5119b62434105418b866606cc6f287ed04324ec417a830d0612035c6e89513148e294c4ae91e10315082e07481a123b906ce1999517148e294c4ae91e103660c34184818b99b20e24157822b0786065c0d08cdb024e062c03d82928367545c52991e1149e2564345833304ce35e41c482af0f520f0c0f681a105de336c3d6871481ab2e6c0e5833d019e095410b820b01de045a066cdf11b760ccc6838d85019a293c4ac822f067a097c6b380d5276237940a88df306f20d8c63d8d93019e55bc12a8d3703da1a2c3d48cd882a30cf49d88de50666554ca9894fb18f634dc0f683610d16337a06acd071b0a08bc19e8df1019a292449e8dbb1bba0bcc3f4955318f6035417881b31ba202d42b4815085e737c46dd8ddd11921e8212fc22f1be2341c6c280cd14a647846dd8ddd1192097c17987a191f641ca1bac387238d0bce12f955318f606cc179425f86ee0dd46f9955318f508be6728ddd1b7630040dc8df11a0e36140668a5323c2294448688c9067608bc1068d6704be0bce16082f684bf0ccc1bb8cf71be6336c3f480e923ba0bc2117cd071b0a0cec17787ef0a7503661df838918c635e2066cdbb1bba23241998b9b1a6237446858c010372201c40587cb0cda37942588d3705e60cec10980cd01b208bc12f44b18666201c3e58de50f9237cc405866d0f421e6c3f782d70fe2544433f8def1bd61ff48c585f71af252ac1c482af096208641e180eb1ace265c6ea89810966456c67d87c49a1736ec1998ddd119234c406a8dd09a0f37c46ee8dbb11924de46dd8ddd14a647846f88d071192342c0dd82f69a1737c41998d0714a6478446481bb077e0e241c38d791b26099c1608d669a0f2324199836f06e20dcc1ae8d6718f637cc6c9826728c235e466d81a926f2294c8f08cee9a0b16248da4cf786ee33dc6f941d989060762681c0eb14dd33ee41a8d9299ef0d7c1ba8d9328c231ea67ac8090cda1e62679d3a529fe19b40f6825a99df0ad41c483c299db0d041e64ce599ca34da2c2c1c9257911f6437858520de20cc21e847d1446000c4e58469095133ae1c483bc99d336146f88ce91be21a2c6c281fb14a933a6b238df303f61a2c19a837106ba0dbc63d8d931ace099c6bc87a912b6294ca8b88a31192231c6ee8def0b0e47da673c339079533960308c0099c70e741e54ce186660f0c8fa946699bf) (ReplayFast.packedGroup 6 0x55c422885589023325469b8bdc8db319b46958d9f068a2dfc33d8aee8d030a2c33684cd1b421fe48ec8d291a56367c40886d91b461a0433d88c115f21c6458246819b462f2c58087190d022f8c5c888c30a522efa6d1c66f0cea2c026d0c28b19aa3676338866f17b933561d784cd1b3a33526cfc3491a55335633683df07c62f7466e8bcd0ef6339438c8e6d1cde33526cec3af0cda1ba426683df07c6200446388b119ba2f2c5f387190ff620bcab894a51b2b579474e4d758ff620bc956428b9aea3654336828b01a6473c6098d9b87be0f8421c4d97970219c45bd428b8516365a60ccb47064e3062373d1bf24061b9a6a7cbcf0ce62e52609cd4f18262e326a7c6731a9d365e6ca866d04b936566ba866d07be0f846ca87171b2e19d434084391719365e3368029003a2be4339867115e22c0c29191d904462bac5798b0508ba11441ef801d004e14a4297858b15ee169c540856701763dba6cacd750cda0f7c014801d01a608846ca8d9715f219c458191d924222bac1a281fd15de36661b790429b2f19b41ef86750cfe2f348ec9211169e0d140fa8b7b057640c26cacb170cea2b9a6c9c0bb1e8d363e33f8681172535e621c8d729aeb1c4c6454d7397262e544528b9a9ad70974130830f294935a61728b2c9acf0f941f18d6916de2e0c1b788b116b2359c5f74d6987ca0f8c1bd8377114a2d145ae8b851acf1fb48e44d239a462c126b1c3e507be00a400e94411ab71f7c3214d5988722bc26a7c6711725156622b85589a870f841f2866307be3a647518ea50c9a1d845e94d3b805200748ec9215043934e65ea88ad17b134de33f8b008db311441f283df07c6556c32186d89a57117c228921110361f7c38d4d29860e1ecc40d4d1f9a3e2f5a693c3df07c21132691caef117a2c0a68fcbd5117a2df268ec40521c9346e5b98b93117a2e5268bc4cd23c6536c4178ce49a2b117422885270a5a162a66eccdd17c62f7445e8b7e9a27344c5e08bc511722efa689cd1317c623145f44d13917e22ec5ee4d0f97162e5445f8b909a1733945f388b117b9341e5a688b716b533ee5938b1f115a2c82672cce5116a231c5f54cf7915a2d02674cce9116a23045f74ce997ce22ac5f14ce5970a22b45c04cdf80ce2a7266eccdd170622e45c04cdd918e23045f44cdb918e2f0266cccd91172230456181cd170133665628be9039a231c5c14cd5aae220bca52420b8682082a665c45d08ae58dc2da4cb3957a101455b4c958cee19ec5814c63847219aa61ac7e90445133661a8c95099a40646318bf100120254798436596ba2ac45cb83652a622d1264dcb4506ce2d7263dcbcb15f21a445e64c63986a0f7c87a4c35986a2fc21b5c36b06be0d8c592436b961a0dac5c14b0986be0d745844c35992a13341ef80a12016002404c8a4c984f00a400e862d2711308e00781fe869b4fb41a644cd97e2065c22883df003a0f8404f90f524da467c039911f1f0a13347e790732216300260ac7cd1005300609f846b006e32025ccc7e50c792e5e5588b5d06da2e0a591c94d1999298e3b98767216929863d895728ae311ac29f85bf0ae128e6240930293131de45f8495d88d615c249ec9f923aa1d2a42cc46b28a24be242bc8e718451ebe2aa94a48f53579475a47a1915e38322f9c3170cce48122d3d4db01c115f623792d3145a12fc2ff8c510aed15b601784c708d610b4a25456988663d6a266c155203112c638b88e310e511f62449158868f0d1c65943b1905e1f74467886e86eb0e5c15c909086b7162486c434b865a519a180c0bb1995067664d819d243d0bce41a887485cb2cfc45e8b3c8593155c24d95fe85271a7ca5642498f9a2022117c0e907164742105c39d07a506b63ea81f505c64fec66a41a98dee41ba0c5c8f1247105360d3807d1dd5051646082c907790366075941881ab1f7c6f287e31b0a1f846e887dd1be61eb4406881101aa30040a68dbb01b20d9c1be8d9318f60e6c38a83cf19da336c0cb8d37028a07ec537414d8fc6361406a8c0106561f846e880bb101a203c16887df1bca1f746f9814d06e650a44b48971121e47144e981ad0a2637742b388c310b10356406880f0fc636143f08dd10fba37cc296851b1bba37540c58cdb2716277c8f0820b1b760c9c1c5837301aa06a41df420b8fc237443f18d850316336c3ee8df3101a14b46ee85670a3637543e381450afa02f463d81c907a1062e406818b0e9a36ea0c5c7dd1be6203440787e31b0a0dcc06a907281b3203c06c8d790fc6361416887df1bca37cc3e98c0101760cac172896912e2243c8e2890d13a6298c0c581ad0a2637742b384cd10b2217445f86e90f3237ba0d6cc010fa612fc5cb8b991baa14cc3fb84ab01d628f427c930d0b7617cc243853f0b4e15b49a5418ba38a1f8c6c2832b101e0b443d78cc7164637ac6ee85131baa1fdc5228a61080608a4333414da3b2361419582d1028a059c1c581a1029a37443f0851f0a1a48c46ee8dd50b6634dc3fb859d031637cc1b988c3283a44dc4cd824912ed062e835837106ba31ec6c985892b2105368ec8d8506561f6c5379419125625ac913942906de0d746f98d671b261f748e792471a6e1c640fd8de4828b03a40768c010a36375206cc345025103561a5852d242237744618df2819b03346f88dbb066603540a680d91b0a)))) (q (q (ReplayFast.packedGroup 6 0x56da6eace6d076a3a226e8c35d1b722d7c5b4840516c5342e1ef801d004e2bac6d78af70a5a2a0407080bb1a160ed47a84daf919622dc5809427160d342e1ef8f62981f0d7436cc0bb1ec5184e17c8c95056e367c06a86e9099a117c22883e507c2342c36c9427229e0eac38f86c50d865044a9885970c260ccc46488c7177e455c2d48adf176603b44eb851d1749184e2cb8bcd17ba2f545aa88cb0be21f645e0861322ae16a45018ae1176a471428e9491174d1b6668582f9192a0adc36c8d9f01aa1ba4266845d08a20f941ef845707c233946e880f30f121c5c8a68dd516062f345908bd517d61afc2f888b717262f046ed862b1b7210145da85150a122a6c5d38c0f16aa478c41a8daf16d9376e1ef83e10ffe3a642028bb49bab0ccc4588bd117b21f2c2f88ec50c25374622f84510e3e374c5ee4d0b85f2325436c84cd0e22342c64a8d9f0dd20f7c1f187fb105e365490e42f9992a0adc36c8d9f01aa133422f845107c62bbc6e88da505f21feca13882f0e3e515490e42f997021ba41f283e119ca2e145bf88af0e221afc9128b7916f62dcc5be87cb0be2184c50189f5141a29243e5880905f20cdca4d8a8b080a14545bb4dd18db22bbc64a8d9f099a0f7c22b83e10e2e2dfc6e88ce5170a1b0435588b316e61e745be8b790e5a144c874840516ed374636c8c9515de54c45a2871916f61f6415b80d50dd20f941ef83e10ff6453c4178b7d0be2184c4fa8a4928662e043ee8d95255936ae5f588ab17d1325664a8d9f051236aa6dcc3df07c241d41da90ba992b0adc36c8d9f01aa1ba426683e507c22bbc5828d23192a2304461914f16022bdc57d87890d761abc62994f515e22be456485970b521f442f88af50c2610140768a03238a13ea15bc6d91b3e0adc57784cd08be00a49b5827304f236e438b87051602231c5814db9899a2c1464a88c108822c043c494628e0b1fe422f845107ca115c41a90c52a490ade6cf845f07ca00a422b936b04f20adc3fc86bd0d6e36e49a188352a490ade22f802904f209cc8a986d91b3e035426683e507c60adc5c087050882474c8e494630b2e1e246d68b7f2afe1f9c4628b4516ea2de419691570b522b4c3818b768e0b2e046728b850e0a2dfa15bcd9f0db2374422f802904e6133415b8ce51ba62fac5ee88ab0e2e2fa26e9c8bd11622fbc38b8be6856f117c014827922a6035426683e507c611048e991c928c6165c3c48dad2afe1f9c15b8b5317ba2e944648bbf2866455c2d48a4715be2ecc8e29490856f11741ef88c711960adc5aa8bc120c640c48ab8db105c24bfc7a84dd188be00a413c84cd08ae2cb46e88b410882518c3c48b3b0e9e231c3558b3c9ba322d44588b3b0d7a2cf26e7c4cd1b4622f44558c5317d536ee2668b831702229445d8b8518a62de26dcc45f08a21af435b871a9b6f2cb41668b3a9b6b01f47804db39b62418c1dc8ff49b630ed41db8fe29b5f0d7c2e546d988be00a436c83411af136b622f845108ae1e243a786a10e3536ae22f84510e421acc0694da588be114435e86b70e3d1b666cc8da5099a0c241a28b0307a21b6458088ad118a2c1c57b8da98bc650426d2cd9f01aa13345828da50f12369c58188a511762c1c57b83a11136314c41d8ac915da480419c8aeb06ce4cd4a194da7868a36626d2cb05160222e44538b0329aa2c1a6d1c8bd11862f026d0ca9b117a2a2a6cfc0d507be367683e809f21dd366622f80291af304a42ac83cc9a8711345c54d37889a2dca2acc39b04f103562ac80d50db31c5c64546958e7e198a346c30b2329108e1f283e117b24884583428b87ca0f845be922115dd035606a8559051619b426683e507be0f8436c8d370cc61cfc2118d790d1a1a545e644238ab20f8433683e50516035436c8d370cc61d041ef87131a862cf459082ab20ea41dc2118d9b1725350e1f0866d07ca0a2c2ac80d50db234dc331873f099a0f7c34a8d789a6f19b41ef83e117aa1a5421c8b8e8db303542ac828b0cda133436c8bd51a3e2f5c57d88a524062f6236cc3e507c21b643314cd587ca0f845e4922115f11b661f283e124421cfc5818b05114a2c1a06ac5590cda13341f283e10db2198c9108667287e1cfc8ed830b062e484440d80d5079a3352695c439172933565c18aef16f62e1434688a916e614a45bc40d58cda476400e8029044613341ef8c9501aa2f3c59f82af206207ec5ac40d5899a230c4558bc717a214a434680d4992b2c144558b068db319b48ec855905160f7c014801d16a21b6438b8711239e1f741108b1915f6215c0fa8d9916f91b6633691d905162d4426683df003a009c1f08bd70db22f644548bbd0a5a147c2948a9701c22e8c5c780bb084e3daa36cc28b17ae19b436c94d516f91b668ec8b510faa13341ef801d004e0c9c4618373177a14b428f8a9701c22e8c91380bb12e23d4448683b901b2144c5d8468197aa1a0c5e4455987be133464a85588be7117c1f2845707c217ca2acc66d05160f941f08bd32442199c18583171a561a1c66a83cd16fd0a2e14586810db2367426683df0ab232563bd877920ed2966108825a8ab31334336828b192a1a0436c88110c921ba41ef8bcb17ba2dfc1a08a591b2a156252cc4cd08be11441ef84570e422f8c10888a52aae096c5f38317046a296264ac45f08ae51dc6a145598e32) (q (ReplayFast.packedGroup 6 0x18454c4b1780fa3c4a505c029003a1f9461a49f583fa29524f7c45f08ae0e749d449cb93961dcc3ad90f2939743c43b390fc921f1bd458b48cd88a2007403946958d2a0f4243dc7430f291a566d380790d2a21cc00e926c8e0b03a4537469580f2133422f8451005200743ca8db901aa1d0c03981550d0f110413c462b8b56474a2e5c45f005209da2a1c3e507c21a521e0c0790f3201e41ef90fb07a201e426683df003a49b44398e6b17c50ade15b876d0ee643ba15bd46921f109ce5828b95179e41045ac423397961bfc5f140e58d0e31ea03cc0791b3d035606a80e5178e22945e240e5915e22ec5f740d597d22fac4548bc080f301e422f802901aa0ce46bc40d5856e18a406a86b10e26039412383c104e608cc2a184cd08be0f941ef802907c609dc8e485cb1ae6185c13e8b2516422294593461787be0f84824842520950ade6858273846603543c480f30eae01e415b80e5048e133422f845d08a20f941ef80290046115c1f088410e2e1c4468b94fd131a397482590530c561a34826866b0b921b2420d92f5139627bc466887d209e09ccaa1839d268a0aa2119c0d501e6117c01482330e2e1c1413b423381aa1fe40798233101e4ab2119c2b300f1035637483df1b2a117c22880d50e3618a411980790ff24ab4159c34508be1174a6a95ef079908ce06a80791bba133206ac451003a01d403c845f005203541a28d7881ab01e434680e5048e1c649f380d50dd2133422f845107ca115c1f086c5046619ac9ea839d025232f418383250686431426182b317a22f2c15fc8ad17990ace1ef83e303f61f6430b8a0b13ea243c52482e7016a0acc15f87e709d9130e5a98b55115a2d6a15fcba7174a22b45d542b38176202454d423381ca091c38c93e700f2150c22f845107ca0f7c00e8457004e0f841d0882f229e32f41e683c1060e0d0c86290d901c20afc1598bcb16a62a641198ba4857f007401380e107be2cdc5948a85166208ce0fd8d9280f31144144801d07be0adc58680e5048e343c68b80790a860afc5bf878905562cb43a08b7d0fea03cc06a86e9099a117c014827704662dec39181f70be2185ca139543106a1c1472d905314062e1463694cf06b62e0443d8f47209a2dd43e584c3122108ce1f283e30d5e1c443148b81170647241194d1780520074a9e4d0f856e03942a18289161a0afc5bf824701aa133422f83df00520074860827d20765104110827717021c441a78d668e830f941f087412299309e2968c26993f0be4613c0671515150e6878d0b1a1e0f7c7378e6d01aa41f415b80e5048e117c22883e508ae43142a18b7b193e1c5c5bf8d17184e40c26eac0611515345e0f681fb1a2e2d1264fcb7b048e0f7c014801d04422c340fb90308a87343c072824707be00a400e85430e2e088481894fd131b55d40fa81f7169d150e1ef8e6d1cde0f44831845708a20f9422f90c51a1e035483e82b701ca091c38f827b1b320f7c83c884107c241d4014801d068a0ce464f86c5206219242a18f5120ee55040a582e1136226341c14d0f87be39bc73680d520fa117c01483e3243a343c38c94069a1f37546874de596f2377e202851316ed376e83a842520ed343e1ef80d520fa18a415b84cd08be0f9401483e305f2377c68786af0e2635cc8e482769a1f133415b80d507be41f417c8ddf1bb6343a6efc3df01aa41f426686b50d6237766898ddb87a236e6228801d1b47073403942f996e636e435a8cdc856f035426683df075e0adc17c907d1b4637546dc8dd119ba230435a8b949bab0f7c83b83df07c2374e21290749ba336e466e86b5172136e635886af1a35368e15b8d0b8512034a683ccdf1729325664a8bef116e2f1264ac8c311562f1a316c8c311922fa2309cda317d223245e242f9858e039215bc0d5099a0f7c15b907d076a430215bc0e5099a0f7c15b82f905ae1fa430992ad105e20d431682bb20c60d7c5b688b116e118b61d78ce50c5a2c8438b8bdc8c5b22c46e98b268c2739bc1da8e8c85f303941ef82f901ca091c1e082b7099a0f7c6d883b52062150c7a882e116aa232445888c7169a2d6c5a985e30f1247f22a1c01d004e150a15bc2b705ae1c1450894da85f30b1c83142b78fba1fe407282470dd213341ef801d004e0adc1e082f90a5214bc0708d95255a172c41783b51a0e3d44170903085f3039412383c1056e13346dc83df003a009c17c852d01c2172c1ef83b520ee3d44818842505c22d1a2e5d0630496410a1e0c029003a18b411142f98fba1fe407286e9099a0f7c6ca92ad0e0a20bc68382f907be232c45b8b7117ce0d7438b906305762c9a15bc7dd0ff21ba426683df07c2147c2918d95255a1c144178d0705f222dc5b882b717350be61ef83e117162d9415bc35d0b95039637484cd07be115c6cf82b7192a0be430987f90fba03941e0851f0a1a148c6ca92ad0e0a20bc68387a51a1636be6d78af69a170f7c22b86bd0d561e746e890c320c641ac3b4887d17cd0f060728db91a162bcc35e86c10d562e945c38ba3119610145cf8513173903963ee87f900520b5c95694db105e18b41e080e5160e1c5c45a8b0087830f046d24d0b8ff236e43ee83df08ae342c35e86c10d5636941338dd5255a20bc3ce8ddb2186418c3b48be717222f4c45b8405177e144c5d94ddb87be0ed483b90810ece) (ReplayFast.packedGroup 6 0x12b61d5874322f50b9615d858107be418c68381611e2602547fa42b782be01e41ef8217298a133442581e3056e2bbc35e8798856f0f7c1729042842f078c15d858102be01e426683df07c22dfc10b8b8319ba1bd48739051056e2bbc172c1fb29b62d1215bc15f099a2dfc03c83df0d560ada10bc58709962de20f1c15f042e2dec0f68a79057615742c08079099a0f7c1eb83e105ca2e0c3e884c9298a212c42186ff0dde1bf485d8e871d162c3430d8b8111762de42c18b750db20834577868b218212b45be86a516e6078c30e44ad8eae19242f886c90c32106c5018003122211fc25693e28db32dec0f683e5005200741f08b45044653fc912896f16fa281c33885f10c31186e17284c9042e0aec22e84510052007430d858b0fc2543491c82228c370f7c1f084cd02be0b945c180790992531442590bb0576160400e80270b062dd430d91d90a5a2d1454580e10db1186e35186bb16fa377c5b944c982be085c5bd8b830fa207b415d855d0b0213345bf8cdd117e1bd45bc85130b062ddc5ba84ab108e19b430d8a0913a61322423c079099a0f7c15b42e5842e0aec2ae858102be01e426685870b122de45ba82e516fe132e45988c5170a0ec45c042e582be2dec0f68029003a0b942658b81239e4952265c7d702be01e426688af170a20bc2a1886f16fa1fa43388b4503c650ca172c15f16f61f5c0f68079099a19b41728b81115e2e140f1882f286621bc3f48b4485cb19b45bd87d703da00a400e91c10d46088c5be8c110be202d430c89d10995085e15d858102be01e426683e507be085c2c387e510de2de431e882f170a22cc4578b7f0d5e2e0210bc15f00f213341f283df042e337490a87df1a2a2bbc64f863c842f057c5c181ed00f213341f283df07c60f84a62884b108e42ec74582170cda18c417c86b30d5e1a6c5778b8116fa229445d8335045a10145c28b7916ee4724606851505ca2d7210bcb8307be5314423884b0eae157422e845107ca430431e91a50fda1f7c5ba858b168a2e042dd88a529fe2e144b8854313a6176c5be84c920d6000c33e84ad0956085a15dc2bb02be272c6078b828d571af435586c116fe2df45b988bf1bc90b96569948b15150aee1ef84cd00f239ac60782bb05ca160269dcc5315c531ee3f686448c5b117c014960f107609da172c4cd17d222c45f7862d178a057c66e802308ae31ec17283ab0e8608d46298d1d810e0aa2172c4cd0c5a2f141ef802308ae0b9468e81c101122b8c15a8db49a3b13341ef8db1056a418a63dc4cd17d222c45f7862d178a057c66e807918f62a740e58d0710f60b941008ae3075a343e07885ab0325341e0118457010e02243a18c5298f7018458245a7960a133e0308a9c8577160460782bb099e536c26784cd07be007401383e116b2341c63d923124721aac3608be317ae2e544658bc50a5a147c2898a9d0b4e2ea45db80bb080a3daa63dc07912aa2f3c1ef801d004e1f845d48d0f153a31ec2d380bb1eea18244078f729a1f0f941ef83e1101e14bc28d9221172a2edc5eb86731a39341e5ac807912aa2f3c1ef8b0503f6413468384cd08ba0f7c22b852d178a146c2df85cd209e3f6c0de85b09a0f31ec2918d0698f72a741ef801d004e2ea42d38d9292ab0f941ef8d0e899f01e426683e507be133c90a87df160a18f435786b517c6232c5e2852d1a0d133e0f68029003a2f3c4aa8b5904461f6463d8bc50a3e2ea42968a9d1c2e25c44e98513099e2eda63dc4cd07ca0f7c1f088cb116e2f8c5f786bd247248943d687e117ae590459f8c7b0a5e146c5ca8d4f1a3a2eda63dcba916b20f7c00e8027153a038405d82b51ea1255626691d9041a52d458282c3178a232c5f186bb1a0d0b0e2948d068577303c03c83df005200745928c7b05762f3c112822123b21af45f182c30dee41fa15dc1ed164a13341f283e307c234ec90a91db0fbe19b43578b0517ae33a45f1832f057608b43fa91c91196094c5b78bc512aa0b4c1c3852d0a26474454e80eb176d31ee03c83e507be536c63d8d0f8fbe191263dcc0f179e2c941ef8b5906de07f48214c0f80f221ca58bc52d004e007428f869581ba30422c0c5810d29272e03c84cd07be39aa100c1a500fa08022c0c15f1562133422e83df0046115c01389cb0b022b0c46488b1118e2ae45638ac10ff6509c8ab882f01e60234554812f15424ab422087e9155e2ab41ae8b168b03057c55889cb00f213342c08ab9116e0ec4563458182be2ac44e587dd0ff20f7c00e80270b0214b406e8ab514fa17a4af892ad182220d45568c0f155d272e266845d08a216445628593117a147c561469580f213341ef88731cd62b120afc3d11b72057a1e0cbdd17ce22945f1415f8d2a133446683c129aa31ec4e5815f177e2f9c2c488a917c531ee1e094d50d2a01e426683df10e639ac5f18bc511662fba0afc3d1119a06fc22e8457078253542da81c90d2a0f7c0af8c1113962efc56f8a99174a2d4c5f380bb0b3e3dc24e5c3c100f213341ef8c7b13950f0634a83d1119a07240df8197078219b403c84cd1a2621cc0af858923f635e46878bc1169a2a4c56c8d67173d36560748d169a1f0f7c4628b551536343c5d34d7995be2a645ee8ba516a6359e074832d1a2f02ec6604d0f894e02ec7b64d0b80c22c0263dc69513de30d61a283cc964f))) (q (ReplayFast.packedGroup 6 0xeac3a1960f18a6227c3d6881d1076165c2969239055a0e9c1c584c915e62e8c5478b9d08522d82264c3e915f22f2454a8baf16ce10a6197822d01d610141698cce855b2bc45c38b8d151a2e245af8b8f065e08b43e980eb0fee12ac16983871d1d0a5e0b984cd118201e40fbc9d1052d05ce26688c1075e0f941f183e1242a1f7c8ed852d045e33a45d28b0115322f4c28991c90fa60cbc3fa822d17662dac25580eb05a60e1c1b191d1060a25a44ee922709f22d4c2028dd123b1034e26580cf099a230403c80d302e6147c15681f719d214a411781ac83ef1334460807908be115c1f085130c56314c64f881d0a5a14a40fb91db045e1d3a0fbc72703ee2e445788b87171a2e245af873f0fa612ac1698a0f171d07de21483e903ee2be2214caf3055f019c54742ad80f2485429481ad193e1eb491c923114062e420d6cb9b17a20fa45d54173899a230c03c83e507c2325430e8b35181a0e245d687f702e6485490386bd246248945dd8b4d0fc22ef41688327173e08c41f48b8b0a5e2a4c075949282e7133430e81a11929034e26580cf099a230c0698c950c3a2cd456c817303432bdc0d681a1177608be26482ae835b133430e86bb1716303c2938067152506862ff8af7005200748ec854304462d342ee8bbc82e70e2426688c300f20f941f09215240e1af4918922517762d343f08bbd05a20c9c5cf87f504620fa45c5852f035a2a4a069c4cb019e01e41f283e1045e14a40b9827b055e034c28f81a1240e1af4912852d055a1bfc2148b2f15aa2e3c5a38a8d0fea08c419381fd01d230f2156cba1166e2b6c5e48b4f152a0e243fa823105a20c9c0d6d42901d245a20d0c4cb019e147c117817304f60abc2948079034219b435181ad171a2be429681f780ce2a520d6c7d10dfe06b41f481f6835b2bc459781ad171d07de5988af3174606b6156832f045607dc2f893f48343132c117817304f6033c157852900f20f8429691d90a3e0684abb837717362bc45978b470a860cbc0d68675171d06865d08adb152a2be45a781a101d207d453742afa42a1abc6b1422f819e133446083e507c633a459d8adf0a3e144c1c48ba517661fdc45e8bcb242a1f7c580852d23920cbc11582af15322dac0d082d306c608bc8e548bd899a230403c83e9052f14a45c841738996033c03c8029003a008c013852902e62a9c55984c915760fa428f8ab482e7132c067852902e60a5a264c71309910a5e046852d052d0e9e56d83e915ad02360118457011a0ebc597820115a90a5e0118457011a0e9c1d78201052d05ce26580cf039605cc2948b2f074f018c54241738996033c29481cb02e62b5414bc06314fd05ce26580cf0a52072c0b98295953e018c5cd417380fa0ad41c4819702e505d61f283e1171e4894578417388be00a413c883b23a60e9c2cb889b088a1c9c08c829702ea25144b140cf899a22f41d7802308ae2b0c66e86130b02336c570838b019e2db441d91d3074e583c2cb85a9113635a40468bb50e4e1cfc0768d1f0462111408c8d1d032e05cc4a182b5052934761d78200819f336c26683af117a117c014834f104a0d8c6a78da11a3a0cbc1938d2316aa033cab782769a3b13346bc861305a60ebc2c08d6715c20e2c01184571aee0eaca7a85a9176a03b41a8898512ee08a468e4d778c26072c57083af0046115c6bb4d798c26072c5708581075e337401184570e8635de6b4808d0401353e1b1882505a60ebc26688bd0c2616046b38cdb15c20e2c66e8331034203a46a78977104305dc39f87431a3e08c46b44177845213341f283e10cd6347c1188d69075653d42cb82a900f605dc41083509acf133466e83e507c21fd43fb8d1f176a1cfc33585a9062e227a6a7c4cd117a336c5708363071626148e34cdb899a160430983af19ba22f41f083ad0382373c31585ab181a507c3a18b6d176a347c7038d691aee0b4c1b1823119b62a6c19880eb12ee2614a7b81191a2b341c0c64cdb899a0ebc66e86130b0216ac1d680f11a0e064a664c3ad038a42e264fc3ad2a55303e03c84cd0c3a2e7c3578a0987d22eea501c079242a1af44e8cbcb07d22e924e5c3df07c625be3f784ec90df2d3405e8b9e908f33245a480b7151d210e64a8b85170622a45bc46fd83c62e144598b7e8db32a745ca86ab80ce2c1230ec61d17c6232c5e2461d9182230c5df443f8fd235d210bc217087d186e2908a8a8267117401381330c5604ba2c0cdab117a22c45f7407980f2132e09b88cc89930f941ef87df0d5e18f20f1c1e3119622d45e342e588be00a4256827885770aec66d8bbe8577232c4648bdc80f3133403c858105760f7c0b08db2856f0e9c13c4217842e2f1c4588bc0842f232445b8bea83c72f9c45b8bbe82bf0f941ef858702be15e45dd88c91799057e4aa8bbb116e0ec45e8407982be01e426683e507be078c10b86450c8225543f282f919ba1acc0328aee842f078c15d858102be01e426683e507c22dec10b82b71706161c5bc84c915de48948e08b7d1702365c4578b85284e2cb41728231168a50cc5238a0d147e1c9c3ca44c982be2dec1ef81e302be0adc5c185810576161c5bc82e5168a07ec81881611fb6028482542e582be01e426687e929b621bc5c0882f115e2e1215bc07907be085ca62815f099a212c15b8b81114a22ec5c282e516f1) (q (ReplayFast.packedGroup 6 0x7443c818b01aa04a44528b811b460f42139cb0300c22a6c032852b172504a6266818b10f203540678451003a2e0c6d184cd031621e406a80cf170648b4266818b10f2033c5c1812906720354139829708ba114422b85930bde1444a6f85b884e70a5c5d480cf170604a419c84cd031621e413983c101e6035403c8d7307d22f3c3f68245285a0abc0e783ce855f1fb400e802701ba47aa14bc18b099a21e406a8521153a14740318d72848b117c22e831b0736242a094c18b17d2033c5c184cd10f209cc1e083e507c22d641968297244a2f5c094866d0d661afc5e78d730cf2291c5068c75237e2cfa094c18b17d2133443c827307820f941f08297244a2f5c06a8129175214746b9867d019e2e0c1a08b590f9e0cb416882450452098214bc1291752062c266887901aa14741d78b04848b1fcc290850910122a745db8a4701d6101450691d110fe1952094c18b16b2133443c8273078203542648129048a2c1414b86b1075d0a5e5828be9065a1f3c3368809149225ac5e786c903f614ac70b8a9c848b13340c5887904e60f0403c86b30d7e2f3c1f48d72825313245ac80cf170613340c5887904e60f0414b812904890a5e2648bd716b2062c5f484cd10f209cc1e080d507be2c1414b867f055e07b40fa86410e262c92157cb59065a1f3c4048a4912d60abca504245819e2e0c266818b10f203541a0825b03da0f440cb81c7039e2b8c3828a9c8253117c22b8129046a1d543cb4129861600a40118129048913260c58be9099a21e413983c100f20f941ef83e1244a1324582869b00ca34aa264c3e507c248945828b59005200745e7822307d21a2c0fd8b950d4a40ea1d7c0651ae50abe0678b83017a02ec5628a9d03960f42139c8ad114e2fa20c5c4cd031609cc28f82af075e01e4294852d172a2a741f48bcf242a1aaa1d7c4cd114e062c139851f00f214a42968b911532274490a806716010abe5d488a7174909ce13988a711522efa139cbe311662f120c5c879099a1174228801d08ae009c0c582730a5e14a435d8523153a145c5e291d91752162c5db85af16b203842cd80eb01760cac51e8f8713be1734a3a4273845e062c5e78079172a0fa41398ba90d7a149c36c418b845e03cc1d78879099a22a40c58bbb0a3e1804296822f169e14a45c6851f003a009c54a80e1055e1af40338af8855f147c5d08a9501762e3403c83e10a262ebc0338cd5080a10b47bd418b903e133445483af068a21e43f9807908ba114400e8457004e1f440c5852f0a521aec2918a930a2e47645cf858b175a16bc5a680e1095602ec2648f8b1f12168460f8ad92b3e2ae20c5c4cd11520ebc27c8581055e2e7c29387e11526062c0338af6855f03cc1d788790a3e1804296851f0a262e7400e802701c20f941f082af15e61af49128ba30ce610147bd8847245a2ad22c0cb8b0a3e2e1a27cc81f099a22a407983af068a21e43f98079097e0fa45c585810cda1a8c5c78601168e13e42898b8889f31334454807907d22e2c2ee84f91aa22a32300c7f908be117400e80270a5a1f8c956883f073650b434a45dd942e31d40948b2e8b0301e41f484bf0fa2133400e80270a5a47642898a8d168e03845c480bb0956132427c89d5261a21347b444f9925e03640cb83d089930b4430586011b22385a1d7c879019e01e42668b831086229c28f8b7f16ea0686117852916f605ce1f48b72819f01e426683af019e21e445588430b0233a4294851f045e2e545d483e9179d033e1d784cd019e2fbc0b98cdd17d206845e784c90cda19c42a18d1e8993033c5f784cd02e60ebc5f4833303422f3c3e584c90372283452388088993033c5f784cd02e6184c1d78be9066606845e784c91a3614445db87cb0fe2314c9cd8ae316de0e2c16980ed12ea133466e82ad1a461afc3cb44c997d201e4266868907d22ea433c8a4714a628348e281b918a62b8c9cd8b6f099214245db44c98fe203b4a4f8429899a0f941f082290cd6347c11884051ad213ec2cb94f48373337439387430e7e35a468f8231147d068626683af02e6033c5f7861317d20ccc0d081b91a46019468d42c38d36150a156ccdd045a08ac68f87411ad106e62668cdd07ca0f8435992251a3e06e41188d690e8618b4389879083732fa42668d1b19ba0f941f092251a3e19f415682c303722ea2161c67d0f9a20245238a0d238a14545db84050caa29143938d3a855b2fa42668d1b19ba0f941f092251a3e19f43f88a9d03722ea41248a530a6e0f842d48c0d23a62b8c6618b6e83731acc1f283df07c61fac8d291c90c861c4c5b781ed04260dac52a8b58834305cc26683af19ba0f7c1f08e4a82e7033c2668173242a08bc582861d0a5a0b0a0b9c0cf00f213345e78173034218720b9c0cf179e01e40b98bc5034314a45ca83e90a3e2ea20b9c0cf179e01e40d086bd0d762c145ca83e902e62ea20d0c0cf17de06845eb87f523b22d64168832704e62e542918ba9052e48e428b852f0f5a2edc54e964101d606e459f9419071208c48b3429796b22f3c014801d160a088c2ee4273a3b22f3c03c8029003a106c1f48ba90fc248e4111827283431a8c2a141738a4e337a069c7e1052d033e26688c30996033c0698173192a1874b0787ad2472068214bc33f21b505ce06984cb019e01e428f8173052e14a43a081ad0a26) (ReplayFast.packedGroup 6 0xcb445d8b790292474c5ae8367029e346c4128173033236ec66487430e7e04646b48d1f071e19f44e69236833305cc0678b81099a03540948b8501a62d143ea8cdd065a22ec5bc814923a62d741b3814f1a3601e4569852116ea0fa45bd82c31a3e101433e8a4512e620220b9c4cd019e03540948b8501a62d143ea8b81065a22ec5bc814923a62d741b3814f1a3601e4545817316ea17bc5a283e10b06138455880b72a9a3d920b9c4ef097e14da0a7c5110bde2ddc2ae852b0a3a2a2c5ba80bb244e4c344e989708293033c2668b8111762de40698b45065a1f541688129170a165c2d485ab16ee2b4c076814f16ba20941b38149151605cc68d819b147a06620cdc0cf17020cb44ec896b244e066628e8b7482e7033c5c082d1065a053c5ae80ed0fe213340b989df13ba527c52882ad286619b433e828a82e7033c5c080ed0fe2133466e8129170a01e427d8405083e2df4a45873f0851053e07680cf17021fc42668cdd02522e141f283e3107647249cd960f0e4e1cfc6b48d1f072a08c44bc830514262774a1c8a3d16f61fac5ba4149819e04a45c284cd170222ec5bc85a916ee16ac56980ed0b2e034c5a2832d0fe23374168852116ea28f44eb89d913be19b4513949f0a86192c68f40d38252033c5c287fb099a0f941f182d701a62e043e488bb16f205245588173255a472440e8b5d172e06e45bb819b0b2e16ac569814f06a603b40cc89851516276c2908a3d16e9066e0678129170a03540698b810f92133445d8b79029204cc66e819b1a2a2b4a0cdc3e307ca04a40678b8502e647240698b810f92133445d8b7902922ac40b3819b029d06e61f183e50252033c5c281732392034c5c087c9099a22ec5bc814915620f84606851515a6053c0cc8a8a82e7033c06a80d317021f2426688bb16f205245588129170a01e422e84510f5a1fbc3f68c9f16ea164c5bd8ad30ade0fa468d85110bde2ddc2cb852b01da13dc05c8a8a8293033c5c084cd19ba04a45c2817716ea052468d851116ee05cc3d687ed193e2dec56980ed05f2150c68f852b1b2e2a2c19b81b904910be60678b81099a33740948b850cda1afc6918335101206e64eb8a470b2e28340dc889882e72e0468d851116ee1fc466e82d70ff60f941f192ad239220745ae82d31b3619b417c86bf0d4a2dec6918d1f0be20cd451383688293033c0bb8b751702133466e8129170a01e41f2801d08360fa40b98b7b0a861fb42fc8d1f03da0864109867d161a348c0a48b2d0e86214a0bbc3df07c6035c2c1896e82e7033c03c83e916f61fb40b99241151505ce2668cdd0d66019c69140d3819e01e4266817701a62dfc45f8b790a3e14b42948b7515162dcc1f48b7b242a0daa069d1d900f208bc35d80d302e62dea0c5c3e916e905de06791d9099a2c5c5bc88bf16fe1aec5b980cf0a4e481c1b58a8a81ab033c266845d08a2065c06a817703162de445f8b7f0a4e2a2c2dc85910afe476490386bb072116e6067817701aa13340c58b79117e2dfc1178b7b00f216e48ec80d30d7605ce0b98b748b73033c06a8177099a062c5bc88bf16fe149c0cb85b90afd149e1178b7b00f2149c5ba83e90a5e2dca2bfcb45099a22fc5bf822f16f601e400e8027151615fc5ba80e10ace0fa405d8b730d76145c7c48b770c16340a2bfc7e10a4615fa2dcc0cf02ee0354266818b16f222fc5bf845d08a2162c29387e10a462a2c2bfd23907232dcc1b5c06715dd062e067817701aa062c0e58a8b0a5207160318b72831705dc06780d50a3e2dd403c845d08a22ac42c9856f0a5a2ac45ba801d004e0f8454580dd01723de4294842116e505de6dc80d5025211741f1845707c205dc18c831107420e7c1cd8245178e2dc457285b50fc6141c5ad8bb906ce58ba0bbcc3501a904be576806115110356266818b117604a406780d5170a2de409785e323a504be266818b1176033c06a8b7902522e1466e87f1032e0f845ae82d3104a04bc6dd81c1181a07143a1873f172e2ddc5458d691a3e03ac19b838f046225dc182897f130a297c4868a530afe48da097c0cf01aa2d7416984cd031622ec5bc87f1032e2b4c1c8814f03962a2c19b80e9025e0d9c1b58b4502ee24a48e88229055a2bbc19d84f9841a09620bbc4f9016a55bc0308d22825f03a419b8391104a133466e87f1025e261452f923702ee24a4523857f89f215fc0318d1a8aff0cdc26688bb0f9201e420d89f110ba1ba467a44f9866e04220bbc0e907220b4c09480cf170a133466e91d102ee1d0c39f8d69198e347a0a7c0cf15a62d7441284cd11762de45588b9706a6046c4c28987127e053c2b78b750c3604be1c882d30252033c5c284cd19ba03a4410857e81ab13340c588bb0046115c265812f1b7203546898ab9074206fc0438e1d0e861a3415444c98d661c4c1088640825f04a422e8027099213e40e381cd025e110456344f98fe2133406a8d13169a2ae441d939b05a20cb40e481bf2c1e1cfc5498ad90dce2cd45de80e915ee01f41ca82310562257a264c39b19790f0609b802708ba04bc1cd8cbd079a33b42208325160e2d6c5728a9f168208ac15882d101d201f41ca895e875f157427642af80c22c0a14bc0611535062e0678b8102522fac1d0818b25aa2a6a0c5c4cd019e2e040948beb1b72344c0309203160504a606784cd08a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fc202864e819b0de430b828f1926033c3c688a30d7a0f8c1f082b5019a0c9c199833116aa2fa459e8a9b041e08d425682a90df6332c5d38beb06322b842838399176903361bc8617051e0ad464980cf0f1a1af442383790c2e0a3c15a8c93019e1e340668843167d03366498617051e0de415a80cd019e1e343c788a30d661af433683e507c24894228801d0dfe20145238a0d24660ea442986fb16722cdc59985a10be2101443c94f30ca623ec2cb822904b201cc0e08ca08df708d4b0345a18f1e0f8459c8b3716822ccc46e8405166a193c2518611220d0ea633680cf1146324c35e878f0dfe201452889fd148e48cc30b828f06f20ad4066878d0752168425688dd159a2cd41c581a50946175ca0b859706c64ccc59545a190862d021d4c3790c2e0a3c15a8c93019e1e341f183e129e6165c4218acd0b422ccc283830d29810336067878d0f1e228c35e86bf0cda2e545c98b2f0dfe0ccc11a84ad05520e8c40280cd070a0ea45af8a4714a60d8c4c091e1107d0de630b828f1926033c3c6878f11461acc35e86bf0cda091c1ef837902ea2e545c98b8d0fea1bfc19985f1100a291c52991e10df606ec0d281b517162b5454688dd0a4222ac42980cd170e025c5c4881f095638bc48848aba0ee184484c46fb8666230c677838522f62cba1bcc3df07c20de483a8515885642121bcc617051e324c067878d0f1e228c35e866d07ca0f8491283df114e14545eb8bd50dfe0ccc4028a5323c20de44218b3886f32f541998bd7019e228c03e8ceb19de2b741bc8373036a214c6598b5104aa2a5a28ac3df114e101406788a30d661af433686fb071222ac03e885315c21454461c3330786266c52588050f921f2c5e74515837606940da8ad90a2a29fa455c38911462ed45db8baf0f920ccc4028a4714a628348f08c7507862ee40dd88dd17591bee067878d11461af433688ab176a2edc59987c9066608d415483a3100a0e1437d8b629157324c067878d11461af433688531ec245ec59e8b3f159a1f24199838b034a20148fa83c2851f324c067878d0f1e1acc35e86bf07ca0f849128b7b16fa2dcc147887f117a22ac4218b2c917b0f7c1f090750c224232455c3df080a2ddc4298ad300fa229e780841d1e09214e06783e307c2214a43fc3df07c200246ed428f8d7e2dcc1f283e1244a2df4067878f0d7a0f8c0118457051e0024043864f080a2ddc429c0fd0a0e1784533464f87be0f8404f90e2851f1acc5bd83e507c248945be85f10d7e2dcc35e8b81019e1e34451866d10a62ddc2028725148e28348e2864f0ca60a3c1148303165a13ec25682a907522e142d08ad290a71afc5b9885310bb018c545485397061174228850f0a2a162c5ba8b790c33159c86f46179926033c3c786bf10a618645b987e10c2e10ac42bc0911df1214e1ef80091043412c04f90308c33208464980cf0f1a1e3c45186bd0d7e18645c987e1056a211e4218b3c8fc30f7c1f090352066107481846198d7a1bfc3368333100a294c8f08a4f140e567435986bf07ca0f8491287e110862ca459c8b37165e0cec2f8861907d24d645984843846a3d84154483f877e57cc0d28ad09043324c067878d0f1e228c35986bd0d7e19b41f283e1244a03cc22f845d07c62f5c5ca8be9179e17c419987cb100a291c5278a531302281c8f0861900120fa45d487e1167e08d425682a904ce2fbc41f831b16de1f14af987ef06ba2d623f0c2b519de40d404b8ef6819f033c0698b828fa7034c0948bee8fa30f84abb479f9b362e3a33cc45f08a20f941ef86790fbe0844390863c8df7294c1b191e107791bde25290b6846708cc592890f163d08ce11986fb0dee2f3a382cb2f06e633aa37fc3e507be1f1c3e887c90c8a2f3237ecad106ce2b3a373ca85229a2a5a36cc73117b11b260f686e90c891aae0308a948d470dcc1b18b42828b01845458a9b065e4df452991e1025e0e1c1b181448d2b204c069468d8dea44ba344caeb06e62bba342c3df07c211346ac467987ca0f7c6ad4673960a01840328a9d0a562e521cac14b072909161d082448cc316ec37e465591ba341a325c77f14c518b63e6930c8c5711bc642461d8d2231da30dc46f2c510da645a83688c2703ccae2460191521a122fcc6330f3d177611a94e48b9b176caa245b9807656022d4c7dd10ad164e24a86608b070e844df40d39082034a2bfc01b2791048603681208adf11ac8de44f7a746435a214c0372495107e235944a872b11bc4de439188de2fda1b5d3a325250da63ab8e2886a71ff4b06430588da55f217cc031161d0b0e1ed95ca855b09fc5f94249838e2b8a0dcc3e507c2429a0d0c0651729066e0fd8bd081ab01842958a9a81a7034c06a83d0833301840328a8c82e714a40d64149931a2be457581fd15cd034e0678079099a05240b98b79117e2dfc117852716f62a2c06983e916ea1f8491c836a81a7033c0a484cd02e62de445f8b7f0a4e2a2c069845d08a22dcc291858b036e15fa0b9c149019e3224067851f16ea01e41f48b7b242a309c577414f8a3e2dd40d080788293033c0698b450faa0b440948b85099a0f8c1f08cdd170222ec1968b790292474c5ae8367029e2ddc60685070a2a2b4c284831915162dd444f941f244e1d0c68f8969198e35a20a7c4cd019e03540948b8501a62d143ea8cdd1702) (ReplayFast.packedGroup 6 0x2f745b58b5306ce33ca1d4c2b922950d5659d8b41167a2ce4594872d285619dc53293a4856f0d042f683ca83570ae4398867721663c3c35c807d2136129404b8ad5038e3fc208dc6b70cf1046608c802908be0ada08cc7fb019a117c1f2845707c2046c06988a30232238446d81ab0e4e1d3c44582390cce19b435686a11b5a083c1aa83a905722cf459b86f52c8a51fc3c043a981a6228c1f283e3043e1e1484c87c514621bd43e38a4b10062f321aac23907ca0f8433386ad041e0d0422b80230112114400e8b3b17220d5403e8adf071f567c039435587be0f8479284211e3d083e1078bbf09462e42107c4a5094e2e2a0d5c1ab266638720d5c11b01a60464446834108be00a400e802704f211141e5817b255105d6228801d0356426c797809500fa05d480b41ab88a20f7c00e84a303563c3c79180a1149a01cc9368155233e3c7479a8edf18023b4a0d5c451003a026404b807d1fe205d60ba8ade8327115c011808908a2007415c818d177a1cc484d8f0f012e01f47f8817515b1063615c845d08a2129c84d8f050e6201f456e959f0b222af42b5909282670f941f08c628233046c22b8023011203340dc8133041e10741e0821f01a61fec06683e507c60f4c1ea80d3114601f45698193031a03c408c8129151623640d58b8115621f241d48127148e2d744c08825071e0d5220ec0cd037204cc08d80d30c2e115c011808907c2107433e86bd1e06025c84246bd87be023c453467d88a2007433e441d87be114400e83e11fca3f8c7f3841d0cfb01cc22f83e50052115c1f0827910764ccc38a874f011a194e11c864f8d5a199a30bc0cd037203343fd821f07ca0f8c1e9c88d0f8a17849e8420f965a03340dc8133041e0f4c0d281bb159a16ac59a420f88ae008c044820f07a7115c01180890781083e0da81a5150a553c56641b99b6e0ad415c8b7e8267033408d80d308be0f9401483e30266240440691c904f104ce2f680d28237115c0118089019a2f8c59f811b019e083c1e980cf167e2f8c15c845f08ae17b448081b90e9e04cc5eb43d3894e17b45e2420f970603345f182b904022b8c10783c1949a024c7f3420f836a06ec54e8d0f1789046e59f80cd17c60ae422b802301120d0408d88e1178a129c782807d15c60f2c228801d02eb06fc039411b86822cfc0668be30572115c011808908be114426683d302362fa40dc92150e9e2f5c38d864b02671cc484d411b899a2cfc5f182b910f220043f88d13039a073c0e38cd902662b8c1e0807d16de046c76b40cd841e05d45ca83e1019a0f7c22645cb865a378c9bc40fd87c60f8407e8506895b2fac2cd8bc087530cdc40342e58faa1f245aa4175819a0f841ef843905ca21e40668175061e0ea20bac0f3019a0b9425682470046115c693817516e6172c39387350f262cbc37482350c2e0d1c8b8808705520e8c508461790f22a341d49245036a0cc419d8b93168e1f241b9899e8b970b9425680cd1a4e2dcc1c6887901a6228ca158a6912d609741d481ed067630622d0c1bd00e512b606682e510f20d041d4442388a200742c2807287530f941f0922508be115c12e8261046a1d548cc879286f31cd4a1d42e581a603341ef83e106f2237c172437986f2034c06683e1048e0f7c1d481970846235c46e8d9b095a06ec6a144ad85162e045b9867d1af5108e0cb824707be0f845c28423037635ec5e388ef17d619f421c8b9a87530de406683a907be0f84172cd9b05c90ea606683df07c210e425680d311ae228c066824708a20f7c00e83e1089a05d45b98b2f172601d415a838924ca304c4614379819a007401184570112083c1bc874327921e4a1bcc3df07c20b962268b9a841f03346cd4129825206d40db8b7882532a2c0dd8a92819b033410781290d7e0d041cd83cb01a611441ef801d07c601cc8cf926d02aa0724a1787ad09da4b22107c0cd02521acc35e866d07ca0f849128451003a2f5c5f48bcf041e228c46f8bef0e4a291c5068c75167e0a3e133807482530a3c3c6878900f2034c094800905ca2fba147c6bf019a0d0435986bd0cda0f941f0922501e6083c45188f511be0a3c1bc8bd717d22f3c5b78bc50e4a291c506923318ea538ca708b3f0b362b8c42f8bb686f319b435f86bd0d6603341a085cb041e23d446f828f0f1e228c1bc819707522d7c5b38b6d16ca128c3928291148e15ac9198aaf0c02567c56843a9878e0d0447a881f0fe6091c0118457075205d45c98b8d171616840438ad522f618045978a6b12ce31d22d0c029003a008c013959f0386305c546836d18610ea61e383e507c2489407983df0046115c1d48107000602642d08089010e00240be82351d1a496a2d0c3df07c23c4c20e8f1487530d04228802308ae0d9c466959f0392021c8bd919f2ade1bf45948b5516a22a1c11887c919750de6066834108be00a464b83ca851f2fbc5f58b9b16e22f445e384a3051e4a940118457073e0e74afa8ae5029a2d02147c8a3032e0a44001856b0ace0d9c5638bab29b22d6a107c0cd01a604a49018bee819b114400e80751926033c3c788a30d7a1afc1f283e1244a008c22b8617051e03340048089010e099c429837917ae2e541078bb686f3002433686ff06f20ccc4028a4713020e645b48b5f041e2d8a1ccc825070e0d8c1a8437980122f545c98bb5041f)) (q (ReplayFast.packedGroup 6 0x2c14575836705c22bb47ae844101c2147447b438f820e028420e838f04920f52159c4f901420f7c04c80e5056641f4014801d044640ec22f84510e3642c4308866f07aa041a337c2b30132028427c80e507be41f4014801d044640ec22f84510e3642c43088249071d0ace05082b28ccf028458282cb17c50ae616582b915d1193e55182cb1581185e3448b048c17204457d8bd30d222f5227cc3df003a13e49e486408ad702842accd9b03321a1227cc0a125050d2626680cf245a344a0b7c3e507be0d2204cc3e507be02643ef816f0693190c8cc863c82df02643ef87f907ca0f8c0b780a1032653543e9881305670f7c1f08d9b0d0a11341658b9082df087c3e288130566033a04cc0a100520074111845f08a21c6c836809907be0d2412480cf07aa05bc20e907f0c16204c858441d875207ec5a986f516b105be22f84510e360f7c409816e87ab2f3c5a7837316f50d2604c80a100520074111845f08a21c6c1a4903d07a70de41e0c3a900c22a7437a8a98869302841a4838f068a0ea658286f516010e3e0508378869302841a483798d562be21a4c45f08a21c6c04c83df20fe028430590b1068a1a54582434580c207ec5434099814200a400e822308be114438d802308ae064c1a294d50fa623cc039959f010e02641a48355813e0244796434987be0d241aa92dc869302841ef80911e3e092c3088af88493114400e807308be00a42c2820b0ab1026622b8023010e117c228871b0492215c22e84570b6a1ddc04c8be7177e2b7c2cf8efa8493115c011808720ba026477e423388be00740118457004e0f844fc85fb0e95064e0c98b01058e2dfa0c9c2cb059a2bba050cc93014104661338b6a820348840c940cd963e0dec5a940a1846609240808119019a114400e8c6500ea099c06988a30692041c001877701422dfc5a98b6b064e0e1c4cc839886ab1ddcacc42338492046411a80cd067613e411942ff87ca0f7c63d423388be0f9411982130fda1e9a124c0cd08be114417f871b0e42092419d93b08493046422880cd08be0bfc39081010492099c1a4906c85ff0bfc837824902020464228801d06760a3c1a4c6a319350bfe08c8235056f324c12c42499926319408c420d8ff21fec47c420b873a108a0bac17517ba064e0ba8bd30ce22f2a0bac6810cde19dc5e64101823203345f18101059a2e0c1628b2518ca099c5ab411b8136400a080c11b019a2f8c08c823508be0f7c22b83e102021d2c0ba819282030f7c0668be307c204040c9cb95094a0636842842120ed04061f083e50232453c5eb83df043e033422b845f023651dc3938be308a2064c33686b90d821c6c5e78be90f960404451820b170623845e284a7213222ac85b8233206a0cb40c6420b8666519c5238a0d28720bfc67081b5034a2a741a38ae282030eac2668d130a2204020c9c3e107ca04648a78bd7019a115c22f811b28ee2f8c0c991bf019d064e1ef821f0e4e0f941f188a311161f143e3880d17d219dc401907d212e293c2538a33178a1e0c2f686e9185505d61f283e10c9d040611a8023004e033c1058341039e071c080411b819a2f8c08c845f08a20f941ef83e1229a2f5c08d872d17de0eac8bd81750e36064c0d5c009112241fa0c9cbe307be1dac3af800921e105d608c80cd17c6064c22b802302320f941f0914d17ae03345f1811b0e5a2fbc1d5917b010e1fec1ef821f068e2a740318b950d7210e208dc11907ca0f848a68bd7019a2f8c0ba811b17d219dc0d590b30d722e54252909a835705d40668be30232064e16282cd164a2e0c1088c6482eb03345f18119046a114400e802308ae05d41668b830682552c1c78086831b08345ac4175823203345e7845f08a21c6c1ef9081216a08cc308826716ae40fa08cc0cd08be115c08c875102661f4c45181ab023605d45f18b3f17ae2f3c5f782b90e6619bc66b90b3094a1b045ca417588be033422881ab02361c6c1a4845702321d440998175037206345f38bd916820ea45e8418d819a046422b845f0ea204cc0d58349023605d40dc84510e361f4c45183df103e06340c98bd3179608c439a83790be2420485a8a6b0c0e40720c9c0cd08ae117c08c8751026606ac08d84510e360d240ba81b9031a1ccc85a86f52136129482d86c11719063659d8b39166e1cb41aa417588be114438d87d308ae1d44011808911e606340ba8b3b166a2ce459b872d094e1a320bac457004602240c98bd3177e1cd40ba418d88ae117c3a88be7178e06345a041ab82321f4c066845708be1d4409980230112114447c88f703561c6c12482b717ce2f645a08bd105720ea63988354856f228c22b802301120adc59d8b39166e17b439686f51e7642d404a902a856f207c15b8bd317920ae439983558dea42d215bc2310e6a0de45358967056e2f74a1c8bca856f0de453589670e6a0ae4a8c8f0f179a01f433b8adb06ea071c04b8ff084931f4c451845708be1d445f18b3f17ae2f3c5f782b90e5a19bc66b8f0f012e01f41248ff08357033422b845f02321d440998023011223dc15b8be3167e2f5c0d58be8856f046406688f71146115c22f87510266008c04482b706220c5c1c2824507360e7c3f6835507522f9c5ec81ab17d50ea609983a917a62b7415c873300fa3c3a1d4c81f06820de45348a6b14da25ac52589610752) (q (ReplayFast.packedGroup 6 0x28410592612069082e050809324c23bda0c8c0a108a20f7c014801d0046115c83b92dd2062027404382231fc601cc2f6926d233e4f940de89cb01fa14d2085d07d212e0024066c0931e1502661cf801d004e0ce417782ed0796567c3f7810b01b9013606680cf01420924026890110261562026c4510132033406785ed009a007403a81070bce092405083df03224f2412241918dd2082c0c8825510aa0f045e74255813a3fa2124c04d0142114400e833d00e601d412a93b124c1091683f9099001208360498f0c8417086417f41ef96ea06bc55a40d5951e06d45ba40cd8142013406a8339025e033458083c708462c9a097d2010fa50356026833905ae02841f283e107960c6418b824513de032c3f687e30cd61b142b540cd809a322c06687d3074232f2066c3c7009a0ce49d880a1009a035419c812f0132114400e80730846467c0e682ed18220bc406681ed01ca1f1c0cf84a70321067e5e08f95166906461e99098828b4b7483b40d588a2007406a8074825f117c228871b27621c8206ac04d06720e741e593b1014211448cf926105d9033622f84510e3602640508af915ee0ea4253909881330134050845f08a2008c22b81930cce0ce404c8b01058a0ae457393b10e362be413383a915da41bc1b6864f2b3e021c1aa40998142064c228801d05960ac459d839d00e6199c0508193009a0ce41e5845d08a2008c22b94d92b3e07345d280870b1618645df404d81420134333811d01320d9c06a82cb056203345b5826716750356050804d0cce047404c836706f62c045738aed04ce0ae204cc0a1009a047433380d311460acc336809901aa4e945248a0512d6064c1f283df06fe064405a81ed025e0b2c15c820b15020c04579814520de107498c8af8828b034c451845f08a20f7c1f186e90e3618a41d7885a825f028402682b30cda199c04c80d501a6228c08e819104962c0208ecaeb05962d4a06acb0305962f72026c12f03da0924159866d013202841ef801d009a2c145808aeb16060b9445c832d100a293c5288a33121a0354083837d06ce0b845518aed07361614540811d033e2b2438a93c9241904761f283df25da2bd408e87870dd2191490687eb0e2a2bcca0d8ac8823b12942538af10a222bda06ac2b30cda028404c804d16062c0458288b915d60cb4172880514a64784069821f041a23e4480861715de580c17b8ceb14760e2c0d781b515d22bb45648aa315020e942d58c8f1835013604c804d17d22d5406a8b8106e6041a06ac099009a01945c98be901a6047406a88f6823b026402683a100c2108c54d404d80c2047402682b30cda026403282e3068a0b94a8a8a5323c2291c91984cd066a02840a288e10a562e445cd924304162cba0a2c4cd07ca0f8447c852b0d962d1c5b9914f0e09047602682b30cda0264124806505c60d14172951514a647845278a33099a0cd409780a1150e2a6454681f50d3e2a0c08e88e1028a2a2c1b98ceb04ce2a1208eca971532117c1ef8457153e1d2c39690810f0a1e0c04986e900bb0024787404d856619b404c824900ca0b8c1a282e52a2a293c5198a51099a0cd409781ed07ca0f7c1eb83e1120223dc1d08423150e2a6453a8a8d152607bc0fc869f094e2a5c83b8787216e421402e86e90dda1be48bf87270e5e1cc4322920d0012268c3f588a11e0a24644d7890312f62a3c2cb804d2ad612bc08e88230ac215221a2c09900ca0b8c2668b9500c22a74295890111ee0e8421142e39146337468980d30fa60e842678273839e45ba097c249056619b404c80a1025e2c145f18b5917d201945ca869f17ae08b4ac4895712b625ac52993a51146337468983d1039e3364afc8a9c825f0924159809901420d2406988a3025e0acc3368099014209cc5808b0303224e941be83670c2e293c5248aa315da28cc4b5839b0f0e52842c284a5094e2a045788af701761474579427381320b9409782490566028403282730652034c451866d17ba2e4c34f8bd5045a094c4ab895b12d628dc171878306f60d9c3988b2116da099c59e427381a6228c33693a513fe293c0308065045208b4519827317a61a7c5c842738cda0f941f087870f06129c393866b06d62a5c2958bbc825f028404c82b304920d241a284cb114609cc48088f70742108c2d38107003a114403a80a110aa0d9c0978441050a4eb481b43498cda2bac5a98b5916aa01949be8b47149e1a7c4ac8b51045a5622139c2730cda06449d28a4f149225644b594a1016a19ccace83490c2e2a8c4988a810176018c579851d15e10d26336806100ca56241168349151a1a7c54b43498052007401180270a56305c4988b72868b026405084cd01a6033c3e98d13160a0e840308a9d039e4af2124c0a100520074111824901320acc366841b0d8a19244668137020e117c228871b0692228c81e83451f320f7c818838f206e49b481a809d1fad0e3e600885516b22fa43e785ca868b0f8481983df2062114400e93ad276640dc7a28855108a10ec4d189af2931092622f84510e36028400e8107119a04dc15980990d9a106c1ef838f20fe09240aa93ad27663fbc8518f5d08d60b84263810508510926050802908be0264466834905661b141f283e1049223e48a786868493041c22f84510e36028400e838f013223341a482b30d9a009c1248379068a) (ReplayFast.packedGroup 6 0x16a457c86bb01330fa4578405f809a133447588d511da239c02f866d01322c045838af71606129c60a8a5113fa02840cb85d701a7088c2cf8ac88143013426688ed00be026457b88e7160619b460a8a4f146623ac58084a711aa2c1c22f845701421d2c57d872d1fee1e12050c4cd11d62c044768af7094e235458383e507c202848a68ae905721ccc84d40a1899a23b457b88e7160630545278a3311d62c0425388d5097e117c00e8457004e1c9c4f787510f0a338c6738343023a2a0407081b701763d0a04cc09904720d0415b4099899a013447588d5097e117c2288029003a115c3a58c9d078e02648bd807302aa32e204cc4570046021c9f281c301fa505202fc04d099a23ac47388d500be0f241e3868507c20f941198663099a0f7c22b809902ea0284069810b17ce2f745e98bcb182a291c5068c75167645ec11a8fb700123a8a085c10b212e1bcc894410b9d52416c85840d386260982050c04d0dd202843d4886681430c7c8cc825a813301341f283df07c61f9431e864310c257ac433831f1ad5017e1f083e5009a23ac46a82330cc6239c02f81750fca05ba02fc02308ae35ecafa83cb06821a12026c04d0142017c04c810b01a61f4c58282b110f62cfa085c05f009a02841ef83e1021619b43428439089a0b1c1588b73165e23c43a08d8f171d042e050812f160a026402f83df003a0644085906d10aa437c04d809f012249b40a290028323115c01180870142013402f8099025e2c140c883df0d0a00243c6881303622bbc46f8b07044609249f2809f0235092604f90ec8447165c2cd80fd15e906c658288a3037606c40dd8b0516061f24199880514a227f404f85d68363165c07e8af50b362c1c46b933316062bb41c38363282d06464518af711de23d45818aef0f920ad41608333100a2ba45738a471302099c1cc8aec825f017c02682c70562064409781b10e822df447a8bbc83632cd447a8b2c825f013402f82b1032206c415e82c71146008c22b822301122cb446f88f1025e2d0459e87c92a2a291c9198601013e2b3412485970b3603f459942498562228c3ab83e111061b440488065228a3c92111c8a3009a1d045be8b1911be23c45ec8bd50f92545452392330c022b7411194e304ce2da2111c5970b3603f45d841b1967e1d045eb419180be027c0c8804d00be0b1c5c188df17de23d45e2824911e22fa419a812f14f60af4451875707ae202c5238a51246627f42e881b10446264a124c5970b3e166c57180fd176d06c6a7185d703620e04001422388de48cc50687f50be21f2ca4e8a410912289441485990a82221c17e8910841701945b941f987be0f8421c8d36832341b4097885500be02641ef801d0136027c048814521d649b4801414580123bac93690de825f026402f83df02175314067c00906a9026602f804d01420f941ef83e10dd2033c451878f0f161a1421c844d0cc60b1c15e8b8f172a2dcc58888df11ea23c43898b9b17162e4c6a38b8d0f92545c2f88a47149e48cc50386010c2a2b540f681fb01322d1a067c0a101a6033c5828061025e0d0c54e405f80be013405083df07c2042c0a2819101a6033c3e98b95074210e435286b10d7619b45eb8bcf17d208b465e87cb16b207ec98341918142013402f814502160f941ef83e10f1e1e2c21c8663171e06440d0d097210a193484d419183320f841f28663171e008c22b809d0126064404381a108a200742d08fec83430f841f28663171e19d46c78b8d0fbe05ba0c8cf0b1e0619347874145960a1a143c780d282170f7c1f0844d00ca1e3c0698b0480bf013405083df07c2017c0f6810b03222be4a5b8af110fe05142108f03012642120c8c3df01420134085824514ee2c1402f875707ae007401188bd11561bbc308847f25ba02742128fe324da4f9483c8c7320f5042e02f804d0eae0f7c1eb801d004606441228065021622f445586ef0c2211fc96e809d1fc649b49f280a920f241ec7d1806d18e5042e1ef82230216019412281910342228c02f81ed009a1d5c050820b296e255417f869b168e0acc5c78b9303ea4e940fc822d2286291c2fa86d12801082e1ef806508ba11445c683790a56564c2928bbb1742159c3864191809a017c0f68191179e11441ef801d0046115c12288ab0c224b74030809d010e092454e419187be06420d0c05f03da013405083df01a6033c3e98b05074232f45ac81fb179e0646a5b81a080bf0134050805f01a61f4c58281910cda150c5eb86750cfe2f3c1178be88323028402f80d3160a01343e980d30f3201943ca8b950e861ac435d8b3f179e2fa43e58f9480bf0284228801d00be064457894c70fc1064602683df00be0b94050810b0f1a091445186b10d76064457c8b0300121c9452991e1041623d446e852b15de2c1c54081b506660e341e1420b81422be420d8b0508ba114457b820b0b162bcc2b383eb05c6424a105c0a115f22c142928a81036e082c14882ef90aa41b2172c0a10cda1a1202fc05f044719b422883df003a0f84122806508720acc3038b8d00ea0a14320405f809a11441ef801d048a042c3c682230566002403a82e500ca017c17142e5850a40d2171c01d08a201d413d80930416390c78742b388a20f7c00e802308ae41dc96e8199013a021c124c5a11fc5088e1ef810b009a1ac435d81910012)))) (q (q (ReplayFast.packedGroup 6 0x28040858bab17d62b9454f850d0a4603a45dc8b9b0b3a108427d410b905e0e84a08835b0b2e2e9c2e987dd0aba21c2065c3df07c6162427640a180c22bca02fc05f009a324ca7e405f88a2007403980a100be0134088810b114623ac46a88e701962d4c5f38bdd05a20ca405d87f302622a6452983430392338c59d822b072e25fc073811682170f44085804d08a2007403a926d23ed042e050805f164e0d0c0e4874d079e0e840854111809a028402f84bf003a009c05a80e10392032c1e8410b9996042a065c3e507be228c47588e716a62f743ed85cb03da032c0fd819f1795042e1d0839d062e115c0118087021602841f283e116762b7c4f78be7177e069c335811d204e0532085c10b1199032e1238029003a08741f283df02921f94322871116a607d458f40a180be0284065852d0a520662085c04d11da48b2065c10b0cda017c165804d014223b410f8757033604440658b55065204bc0308273153504be1f283e1062e0e141ce89ef073e0e8459e866b15c208ac097807d2ac2094a065c11100be013405084bf028a0c640658296828b47ec476801d004e50b48c181cf01b90446026805f01420b2c476821f021619b40cd84cd0eae12fc19a87cd115a088c0d887e923f653f419c8d751e9e4c1c0a28229045a0e7469c942d23061ff408841b191da2d6c1d0941122ae468c2cb81b08447013405088ed099a22b402f82cb043e042c336819b0eae08bc3f2866d11da091c11183a10b0650448d187290b2e1f34a198f4f260e291c5998303238a28f2111c223099908be47684cd115a087c0cd87571aea088ea198f4f149205144b5839d1c2e09cc54f419b91da13343ab83e507be07b4a7e81c303361f943228d750e32130c0fa8cfa838707b41f283df16aa07ec0fa8bcd1642067e3f295aa8217017c165804d014223b410f84cd0eae091c2d480e5021607b4a7e819f0fca066c5aa81fb1799066e0f694fd11da13343ab8335115a066c1d0941122ae468c2cb81b103f62b6c3818bae83632b3c3818b4a8337066c261419f83da1d5c1f283df1aea190c26181fb057e2f42085c04d00be091c3ab82cb014223b410f85a901ca1334085819e81cb0f941f1860b01ca1ff40e387e52399067e3ab804d11da16a410f84cd2076282c6ba8beb0466071c69c872d2165042e1658757048e1a443e6903b141635d40e3930b1a71028602f82cb0eae013410f80a102161a443e6819f036204b452789590386071c111958900ca08b43cf4223809a017c1ef81c307ca07b4a7e950500ca366c5c681fb168d070e02f810b0f9a013416583df043e02840cf81b1025a293c519869107ca070c25387870dd2088c0f6857907be0284026875700be042c34882cb043e067c0d887cd025a293c51981c3094e1e1c3748247044607b475b841b29fa0cd485b86d10e4e21044c6827b252a2242111c2cb0d221f3419a84a7216e1c9c0968a4f12b2291c8e28757048e0f941f0958900c208a4181822d0cd60dac5ec8a971b1a14645d841c380be042c3e6804d05960f7c10f80a1033e06c40968a4f146625645239233066a1a4412383e5178e070c111822f04722ef4116872d04a61b243c142398eae0f941f183e10ffa0a4c8a687c5041e2cd440e8374845f1d5c22f84570e4e1d2c3c2869f041d088e3ab83e507c60f849f386c50f8a207441a869316ca2cd41c9950f2299070e02f810b0f9a0134165821f0142067c0d8812d149225ac5278959066a12fc3f287e917762d340fd8e1705ce1874549886f166a2ae41ce8584836322b44628bc6833f1f34348824711aa160c6ba84cd0fca1fa450588c517762d340fd903b0e52067a085c0a100be0b2c10f8247009a2f04253810b1aea1f943f48a0b03622f32085c0a11782129c02f82cb0eae087c123804d07ca0f8c5f588b302161ff40e3866d038606448be86cc838f0f941f082330cc5070e02f82cb043e02845e08beb1166013412384a702161ff41f283e30cda1a7c5e681910f8a1fa450581b196aa07ec81a419187ca0f8440e883506ea2db459e83932105042e5f5875708be115c3a58bd50e5a426a050c05f0596087c02688e70fba13346ba80a11166042c5cd852f00c22a7a085c06500bd02863ab82cb043e1f746ba88e70b5202843fc83e507c61f1441a881d178e2ef45b2872d05a6042c35a80651715042e5de85a9048e1b1c5dd85170fae283c2558bac814301e426684bf07c2476c35481ad116628245c5405f80be0284451810a828b33dc59d412f823a1b645f3411d8e661cd45e9410b86823662050c05f009a0f941f180a1160e1fec4178583021604bc079873f023a1f1457d8a0d0fca1f743f48a4715f22c0c5758671286504be57b83a111462c044628c3516050476393882f0ff60f941f180f3284e1cfc3e28ae915f61f943ee823115f250e4581410b809a028458391571592468c57a80ed0742017c45194110b2e042c342866d0a5614a45408b03066e275a085c04d01422c1c1d0805f11465044417807915e20fa42ed91f315f1028602f804d01422bdc0858b01115a2c0c2968a810a52018c578410b8d0a017c451804d01422bdc04c8b03097e0074013866d07a2065c0e781c7039a2a0406e8ac915460cdc05c80e923f63304575409980f208bc294809915f102864518079115e22cc5818b01045e) (q (ReplayFast.packedGroup 6 0xe2c1c38acf28c22d0a068c1bb009a034406987ad103a20d406b80e117fa066c11b8a4714a648cc8f083bf028a0d745ad888729c2165c2cd8acf01fa2d2a0a2cb71110e165c2cf859b028a2b42070c0e1009a0344069883501ae20740dd801d08a201d425882b9064e0aec08c82cd06ba2f9c0f183be85770c9c026801d08a201d425880d703760f941f0810707860d744cb8b6b16e248cc15d888485732d4c54382b3059a53a2070c04d01a2034c41a80d7103a06ec00e845100ea017c15c84b10372041c0708a8716520acc198923519dd038606b832706ba038491a8b6b16e21a4c59542b385662d4a15cc04d01a620d406b87ad01a206ec5fe819b01c2266c5258237900e4de440587cb0cda05bc5a740e1877e33bc594835d1655034e06884cd01ea013400e845100ea01cc68281b310ea1f1c3ee80d317fa06ec070826701ae0f0c4cd8a4b100e066a070cbfd003a009c07083df041e266c4b68a4b100e2e9c5aa8bcd153602ec70b8f510c223d72107c3c319de0e345a0419b96aa066c5b641f5974e2e8c3388ba081a70b1c15a80d1099a03d4228801d00e6013403a8d0510ea1f743e3805f11fa07d4336853b0d7e2ba40698b071606099c11b8aec83eb133407a804d003a114403980d11a0a21d43ee83df07c210e429d40d1899a03d406881f481eb013400e845100ea1ba438b8291043e5794309800281a30134228801d00e6034426681bb00ea017c1f283e1103a20d406b80f511fe0ae4193820f02322dac5b883c3132e48cc349888516560aee393872d229a2da215cc1bb16a62d245ad82cd055e29ac53889db23c20f0c17d8d8d0a362d2a107c35d000614bc10740f58376013400e845100ea01cc25880f50572066c5aa42b9906a035c3de87b503760ccc1248a4714a648cc8f08cef07860efc16382ba81eb013400e845100ea12c441a80d7103a06ec1f283e30046115c1f08b6d16862dc41999379148e08bc9199225110e165c2cd80f516c507d626681bb009a0074228807500e6017c22e802308ae21d40d988fd0fba07d45aa8beb03362db4a308267010e16d45708b3d00fa167c15a8f0883370c9c5f5835d2842265c91994e329c2165c256819b15c107d602687c70f661eac228801d00e603440dd8333100e291c529923323c233bc0fa80d707860efc16382bd05722d8215ec7b30f560aee1ae8aeb16b62ca4a708347159d0ae622e83df08ae2cac5768b6716e217741a38b5f15a216d425183e90b3e43b20fac33303760134228801d00e603444038a5323c233bc03a83e507c2518413381f5159a48948a882c715d10a5e40e8296856f0dc417b42b396b60abe1f283e10d26221459487270e5a45345a8429786ba28ec001906f132e1d74a75429387c60f84450940506322b4c283938b16ed03a602f804d033e03a40e7429180be013483888668233017c0dc82cd023109ce02687e50fba1fa45a78b5516a60b34670426196165184565425b96aa0dbc590424981a208e69bc880704671f345a440d7871a0e1c5b840cb81ae032a117c38d148e294c91991e1110e08b61e182c701a5088e57b8061152507d6011845707c611742da80f50666201c5238a532466478410e81f519de2d020fac333071a166c0fa888917461cd4598421d99de2cca0fac59b185a222456e87351599078e4c195f2839f0aec5bc8b81118a2dfa0e4c2b5058e36bc57441b78a4e06c66ea8aee833f19840f18b78833703f45da414d85820b3458f41498e4e1cb48a68b7c828b03f45b1412f8b2e03f4085411d8502317a08bc80100be013410b811d1aea23144648116823b017c5bc804d042e2f046ba88c701e62efa08bc0f316fd04463fc87fb042d042e5bb859b1709034e0698b0681d31f746ba405f88a20074039811101d2013402f83d1114623b44738b9f178253643f380cb01a22d3405a8a930f9e172c0f6806104ea2bda068c0d102150446074804d08a204bc8c993b3022253648ce87e7023a05144848149022e04c20a4c0e91939051646a892c82632a7c0308b06822f045c6858a98823b013447583d0822f013445984cd11ce22cc08b8a6b146204740988aed01a6538a098c4a711660f941f082cb0d221e14393872d0e663f9c0db86e6822f292c08b811d855e2a6a08bd3792a222baa088c0e9009a017c08883d1114623ac4738ba5174e129c08e839f022e4a945358af31496544208ec8790b76117422b811c825f16ec074805f009a117422b91fb02162d24088887907a2228c47588e7174a2e9c2539379148e48cc08b811d95ae16d40d3859f2021045ea308b6129c6165c2cd80fd17390446074804d00be2eac46a83d081d3013402f8451003a07340e481bf00ea467c936815502162e7c5478111175603a446a91f682232b5c5cf845d07be115c43c85b50b3e41ac08888eb00c62e9425390ed222e3f1c6008f7e822313348fb88b31749042e3f380ca81d3017c02680e905ae53643f48d75175503a602681bf0392065c02f810b114623544738b5b01d230e45f5410b809a017c0858b4902222d6a085c04d00be042c5d28be7022320bc1ad410b899a07340df81c9032e013402f845d08ae129c462810b125e03a441783a128220d6c2d88a8f174e145c0318b8681d32eac5728a9f0fce032c074832b23b9042e03c81bf0392065c02f804d13be) (ReplayFast.packedGroup 6 0x1ff4a3b8b7d0e5a17b472a809d1d81013e02f804d0196039c266804f11c602845c0404f809a013c07384cd10c621a4069805f01962de41f283df003a0f8c5bf9071094e1f1474e821f001249b471a80951c99028602f80cb01ce13340508b450f9e0cb4026804f10c621a45bc855d08ba0f941f1845707c203cc46887c5170a1ffc3fe926b16ee042c5be8eab01a2201c2028a4714a22dcc91989fd0a4a03842ea8ffd16ba069ca308ad281cf034c02f80cb009a228c03c80e901e6039c10b8b81105e35d4a1391e70fce1fa45968b7b16ea2d141f48b7301fa03d4577868b03f63d3a07ac0cb00be228c03c804d01d203cc07382171aea1f9c5ba83e5105e479c5bd83e916e61fa45a28b81284e2cb406983e101e903f65bd8b8107ca0f841588aef01eb489435f8b7d0f22365c2f882310e4e3314a1940e7809a1f7407340e981a6032c02f8b7f01d23ae43ba821e81cf017c06581171702228c069804d0762067c8e081b681a7032c027805f009a117c22883e508ae1ba4435886d10ca133403c811702222e048628d2905b203cc10f95e50326000c90a86c11b4a2dec5b9836506b6062a065c451003a01cc1f2845f009e017c065811108ae114402680d3076a087c862801d00ea49b41db83b5114601e47ff828502be18447eb40d38196034c1dc810681a7233406580d301d2041c065805f009a072415a91c1042e509c59a88c91679034e027804d0b12117406940cb809e013422883e5003a0f8c266886910c603d43e280cb01cd03d6027801d043e184c001926d1c8d039e0278ffd099a039c050804d08ba115c3ff832106361fe43fd926b01ea2d345cf8bc7175a2f041939379185a291c56c898128c206f45b2818f06ba116a07ac05f099a41c43fd87ff01ce0284027855d009a06ec07a83330492294452989fd23c217542ec84a301fa2ee410e8b89071a177411640fd837633bc2cd859d16822e6c57285dd28c22c1c06b82c7078503d622e845724d61fec3fc831b0ffe009c5f58bb50336166ca3093cd10ee394a073c0e701a303446f040e781a2017c094804d009e218c434845d07ca0f8c3e280d3a86a3932068c04f009a114400e80cb8b1201ca050c04d009e218c43483e507c60b5c3e2830f190602842708de081431174228955323fd013e0268451003a01cc03a804f05ae1fa4aa995311aea04c4027804d003a114403a80732aa654c4111804d003a114403a8073009e1fa406884cd01a603d416b8d7505e6035caa9805f025254c406580fd01ce028207eca8915020b1c19783c3132e48cca7094e314fe165c2cd80fd1521039e026801d08a201d4039804f0fd2034426680d301ea21d440e82d71aea554c02f81292a620cc41178d3100c20344266804d009e114400e80752a622c0c409868481a701340278451003a01ccaa9805f00ea54c40d840d1809e0b5c00e845100ea013445191f701d1013e00e93c901ce165c02f80d1009a0074228807500e6034c5c2812f170220bc0d987fb168a2de44398d0510ea228c4688b750f664de45bf8a47149e29442538a0d238a28cc4fe85d70ba204a40d385650abe2b4c2d68b77095628f427a804f03c614c45bf8b7b17021a0c3c38ad314f20f7c01184570836073c24482c3136210243249519165a0d1c6a541e380be064c1a381b8839f026c3c240e780be0344026801d08a201cc0698b85025e2e044178b4507c60f840e788731a0a228c5ba81e326f2295c2838a510a32039c486812928322a2a0f1c05f01a200742288075009a01cc0698b85105e06cc5bd812f1702073c43988d116fe1a0c5bc84a710ea1ecc6828b7511461fec5a28b7703c6291c5278a51238a28cc486829327161c9c5698785032606e41a3812901b22a2a0e7c05f01a22d14026801d08a201d40698b85025e2e04196882f03662dec5bc86e90e2e2dfc25381cf099a1a0ca338291149e0c4451988a10e4e1e02097c82f0fba431a069c05f01a200742288075009a21e40698717033e133411b88fe81a7017c06880d316ba2d145bc804d10e6228c0708a6b149604bc11bc05f102607e20f1c04d10e6228c02f88750fba04be9bc8b8081c320ac1c9887929c2221c0978ad281a7017c5bc804d003a114403a807308be11741ef802308ae20d4a3082670366021c5698b2d16f6069c03e826302aa11045c285b5253e4f242cf8f211e72184477d40d1809a0074228807500e603445a6832701a6133407084b111a22f045e387cf100e291c529898123c205145b2946104ce2b6459a81a519dd05161ae95f281c3034c26680f5064e01345df82cd01c22d941c3835d20de000c3b7960317821f744678875052e2f1a070c0d3099a03d4026801d08a201cc02f883528c223f456c81a501c1034e026801d08a201d445191f701d22efc166821e81a3013400e845100ea034445188b71192232c8fb8be72a722f72068c1bb009a00742288073099a03d4068882f119e2344682887501a60c9c0708145070e0d741df80031336129c525823917b90516026801d08a201d403984cd01ea20bc43a87c70366341446888cf037604645b68b6b16c22d9c2538d310d06338452890b7071227f43938b2b0bae165c1e240e1809a234400e845100ea01cc22f802308ae0d3c220946104ce04649d98155010e4a7c7a08fd705c23b52069c04d04e6))) (q (ReplayFast.packedGroup 6 0x3a40a6811910560e3407088a3059a2d4c1ae835102fe2612074c095071a038419980a1009a013c47488a301d203d407e8a6b14e2292c8f093a5078619dc085c10b16d503f604a838d01c20ccc027804d11d2228c07e8b6b021653bc1e1410b835e0694560946115bd03f60708095071a0ccc05088a308a200743968677110a4e94b0187a3148e294c50691e10ca20f0c11881b5034a01cc04a836f01c2228c0508677009e0134130810b01fa14ac544410ba8c2099c56640f5812a038419980a1009e013446988e911462d4c5a1867701ea0acc3cd880514a647841e181af034a2ab4a308ace81eb0ccc5358a711496478440283c30f9a06d45a48521150d03a604a838d01c20284324804f009a239447488a3105603d45a980e9055d03d619983e507be0d7451d9603133619b40ba896d0fca190c0f694fe81d30ccc5358a711496478451d83c316a606d433b8a87100a148411940e181420254027804d11a6239447488a317ba2fac166872d071a03845aa80e916da20aca768a3a81d30254027804d11ca03845aa832711a62fac1c680a111d22f7439682cd08ae117c324874b11460f941f182d9106a03a41338b3d04623a143e287e502ea2f3466b9519142e47844b283c3012e0a62074c83505b22d54193838d11460f941f1825b16420ef44cd896d22822f343f28e970f890386027804d11a623945f580a111d22f743968095059a115c22f86490e96228c1f283e305ae1fa40708b6d106a3a143e240e1871a20ac4428a7123c2042c197833116062a6ca98955316422b0c1af825e81430254027804d11a6239447488a307ca0f840508bdd17d62f54166838d038e19b407a881d106a06445b684a501d22e4c5aa86ad16060cbc070810b877a0f0c1b081b51586554c54d40f5809e013447280a117aa1ff41f283e301ea2d5416b87e90f8903d6027804d11ca02845ea87fd012a23a45ee82cd11a62fac45183e507c60b7c0748b6d05b2219c3e287e5179a03d4133825b03522c8207ac0a1009e013447287e5179a02544748bdd059a2f544698beb08be115c3a88b3d02661ccc5058b0303f640fa074c38d07ca0f8451d882b01c3265c91994f9110a427459e40a1812a013c02688d311d2228c1f283e1066602845e98be7038e0e3433680e116a64e945238a4f1492294c4c0923312b225ac8f080e901ea0b641898b6b0cd620aca8740f5809a013c4748b5311a6071c33687fd17ce025422f83e507c6115c3e287e51796450458f814516d60464133875102660442074c095009e013446988e917ce0e34451805f103a20d44428b6b0e4e28ec099819281c3013402788e911a6071c336809517ce0e343fe83331146017c1f283e307c20b5c3f487c5103a20d45b5880b148e294c91991e1110a032c393914d0371032e1de83c306c206d456095531531028604a804f009a234c47488a30142038406580e901ea042c08b8b5b15d60e340948b4f2a2e338452381af034a48cc5568acf056651844158b4282532bac34f8065168d045e3fe810b01ea025402688a307ca0f8c9d28a5323c228ec08b87e50d3e087c3e2883516be019457641178216114400e807501ea025445193a514a6478452789590f9e0ccc027804d11a60f941f08111229a099c39380d7216e02741e141118052007404a804f009a234c47488a308be11441f2845707c21d44107866b034a08a413c807328c22b2456d81fb04a5042e07480f5012a013c02688d311d2228c22f845702661ab435087270ea20444199810b0f9e4e9485b8a49094a25ac5c691411621044604a83331146099c08380fd02172d3c5a387cb0ded03f619987cf06ba42dc2528b5e81eb0b3404a40e9812a013402788e900be03a4078c1932a620532074c04f009a234c04a87fd0fd20f941f182d70f8a20d406b83331146034c5238a53246647841e187fd0fd20f941f182d70f8a20d406b881d07c206bc0da81a501d2554c54f8693110a427454240e9903a2b1c53e8aa10d260cf407891751551039e0bb852114f9035602f804d03de554c06a40d3812a034619980d08197028404a8333009e013446988a317b20b341c680cb16a2034c42883c281c3028404a8333009e013446988e91146071c5ec82cd071a032c5a880d114a647841e180d3835e06d455e9553152d0346451880a81970ccc9d2960314a60dc41ae91e1157a2da41e19461034a2b72050c04f009a234c474866d0d1e071c3cf4095809e013447288e900be2dfc5c080950cda19dc348828a812b017c451804d009e23a45bf88d3170a02544728b8101960f941f180d10f8a20d45ae80a114d6292c228801d274a2d1460a8b7502ee01ca068c05f009e01344698b8511ca2e044748b7f11461f9c3f287e916ea2dec5a2834b148e293c5069233140e02845ae80d116fa54645968267161a07f410a40d19146017c027804d11ca2e044748b7f0fd22d143f28b7b069629244b587e716ea02544698b850196219c1ef81c701a2282c5778eb703f6385c2958a8a81a3013402788e911a6017c4518b7f170a23945c087e9168a1f945bd834b148e48cc0508b5d08be114400e845702660a3c3a840cb85ae0b645a28b5d065a1f3c0508a6b149604b4402866d0cee0a2a050c82b07260f941f08693110a0524596409580be013c02688d3170a23a45bf845f08ae) (q (ReplayFast.packedGroup 6 0x2ec06581ad07d222c45c940d7812a013c02683e307c220bc90b40d5814201f40798095099a01343f28d7500c6034e5c988b11735034603e804d0fca05bc35980f31aea019458340cb81420cc425f807d01e6025403c84cd009e01341ef83e1179a2e340da88b1089a06b433691571aea2b6c6ca80ca813302e425f807d012a013c02685372382066404c40bb951a0fa454a40b98142013c29485110a5602e41988333153502e6050807d012a1334027804d017202ec3f280cb179a2a545d782d1036a22c407580d917a2345c4949157284e19b456d8b370a86331c5e440bb814201f404a84cd009a0f941ef80bb11622f3438886b10c7902ee03e80f3009a35d405d86b117a1032e3f287e9169d02ee03e80f3009a35d40b78bd081730f7c1f080b90cda10e205cc7d7014201f4027804d019602e405e80bb14fa2a6c0a88809150629244b591408173032c05a85ff00fa013c0268029003a03445aa8a9b0fd202e4561815119060bd419d822081a3028404a84cd1162034c04a84cd014222c406840d380fa03cc0268a87087e2a7a068c07d07be0f8421c86bf00c201f4079804d15d610fc58340cb8fae028403e80f3009a032c068880914a2243406a8d750fd22d2c0698a8681ab025426680a111622ee454f80d3836a4bb2068c0a100fa03cc04a804f009a2d545da8a9b0fd206d40758d7502122fac494892b121a0e348e289cf133a28f4768930d0b2e2b842ae85ef03822b0c8fb8b21058252ca065c0a100fa025402682df01962ed454d81b501d629bc0fe81c316422c0c38b86bf0f31032e3eb80a100fa0254266804f009a20245248a5112d6273c48691412a360edc1b880cb156e054458a40cb80fa0254026862d01b215748fb8a82814301f404a8079009e017c026814f1702028406587c70fce1f943f48b7516f62d141f4832d16e61444295880916ee2a2c52480eb0176273c4eb8d170c5a165c0cb855d0bdd032e02f807d012a013c0a78b81019603443588b7b0f961afc57783350d4a2df4079804d1aea2e1405084cd0a3a1444295880916ea2ddc5458a4701d628344eb887d14810346065805f00fa0254027807916e6034457786b316f60fa45ba852110b9034602f820a8197017c0fc40a180fa017c04a804f029e01341f283df0cda02843f28e68814319b45c08d9716f61a2c145407d80be032c5bf804d00fa02840658bdd01a219b404a84cd00be0074011802707c222c45f38d75060e0c4c10f85fb0326053452c817481a319b41f283e10f661f9408080e48197028403e866d012a133402f804d07ca0f843bd8ce5043e35d407287e5244205d2050c07d0cda025403c804f009a1f742948d29246235d43e88685038e2e4433d8b8e80fb025403c804f00be034c03e8b7b0142147c5ba83e91911028602f80a100fa2d1416880d316f6032c04a8079099a013c026845f08ae33945c0882f22ae1fc419680d115a62dd41f48b730a222ddc07689d70b2e50cc8fe889d148e0e141d585f3240a474459686ad04562bba03ec0d30196028404a8079099a013c02688c7059a087c06a882f22ae35d406887dd174e2d545e68ae107d20b4419381a507162e4c2888bb50fee03b406b80e117aa039c59e80f100fa07f40748b2081e32d54014801d044a03a61338b6d06ba041a073c2310e62464203ec04d009e455c04a821f1aea1f7457084570046021c77b8fd700fa2cf41d58da881c30f941f0865281af032c04a84cd118e013402780a101a603548ab82cd043e35d43ee8ae1179a2d5422b8023010e0f941f08a0b160607ec81d86c5229e2cf403e8ef681ab025426688b500f2013c02f8ce50a3e05ca069c0cb012a1334027805f009a1f94069821f1aea33942969215036222d409840d3809a1f9402f83e507be064c16682c501aa2c32065c095099a017c02683e507be2dfc0658bdd11622f9c06987e51aea087c0c9814d01ab0844ad540d380be2dfc026804f012a13340658bdd11622f9c8ab8adf0716069441780a116a60c9c03c80d1174a27445c88511176603b44eb94330b2e294c8e9889d23c22dac1d5835d03720eea068c095009e30bc02640cb812a01e4027851f03ee013c2968a99012a485468540a1812a1334027805f009a0b5c3f48d7501422dfc5f388b117ba147c29691d90a522a645c88a031a15028602687e905ae35d404a84cd009e017c672852d0a52028445a82948143013c296805f038a2a2a04ac04d009e23a447280a101d21fa407880d705ae0254070833308ae117c46986490e96228c1f283d7003a0f8c069838d01a20f0c0d781b501ce03543e68805148e293c9198a3301961cb44428889216e1e0c40e882b104e127c25087c502421ba443a93ad1c89032e1e180cb021503c632483e507be19b440881750426190a068c99b1496025406880e081af03a404a804d009e23a402f80f081a703a404a80e10666013c02688d311d2228c5f382cd01ae034c52991e1078606bc0da8ac72aa62a7a069c0e10142013c02688d311d22f9c33b80d281af013404a804f11a6114400e838b01ae2b94a30807281d303840508095009e013446988e9114603a45f38b5b0cee0b349d28a5323c228ec5b880f507162b94a308ac7035e0ada07ad3a514a6478451d8b710666580c1e18371034a2b1ca308ae481d3013402788e9012a) (ReplayFast.packedGroup 6 0xa249e1412b82560a2c10b8260855f33f4690836f1a110a6601f9398819b027c066429788f658fa14ac4bf08624b4a149c09f01263bda139c09f04e50a460c188970b650a3e08382e11d950a2e049809f013a04ac10b8ee284bf052c12f40e188ce0382139c0931e05021e62d808681d311ac97c89e901d1099e263885884c71df44c44261845a46ba12fc4c7006e107a10bc47b0dae0a242bf822918ae01dc3a28155042d096e2a2841e818f55a4063425383623c02124c5c90ef212a2121c143148508f604e80c88473026c77540d58296035211bc09f1d9508ce1518a351ece11049584231898e0b8461180c683633b5c78381b11d9508be2e48bf0845b02440478fe68457254c4f6422988f60a240d4815500ed089686f9092835311ec0d44223812240d20b7c14b076a213495c944f02dd0886a2b944f295108760ad847700ed086e71e8e3b0f89054e056815326b5085e0738116842b02b40154213923e252c0db4211a0ce045a107c00302e6180c7f3420b805612ec0594209ac7a425c127903484070c5c8ea9204837306e48584201a0fa0024785407d80fa19aa0fec4d507f507ee2698edc83f313bca2e41f7a65622543d241f58a8a44f20cfc6db033d07be31183f883c7029409f80c683a304540878b22839f170c83d41cb924a07264a88006838f14fc2be41c58a0e4c020b4c1691e19070e371812883834b6c08b41bd85ea33e20ddc49902661b8c07341b98ede1d8c85a41b7806a052c13e82e1184609f40dac2e1154906ce18482ec8363300408341af8d9e04a2086c6370e9248fc08641ad85121b742bf961a83530a2436e857f18dd069e0aa92ce81f7190407d41a5850a16da020c2e90081067e2aa8116833b17f4959419b8aae4dea0ccc1030009064e25f80048323141c299413b827631a20b9c17317e20edc083418b8a96126c08b417f90da595a0bbc147264905d60268aab020d05ce1d9961482df09f4170884d0705057e03693d8803b00746584151803a329a0a7c01d18fd053600e932681ff007407f4149803a319a077c01d01dd051600e961c826700749504131803a45ca097c01d24b104b600e883282530074a054121803a4f0208cc01d0411045e00e8462805700740154111a052408a085c4690ede4572084d45107d903f642a828301f9040629f8c5881fb4a14253910881eb54b450d40f1aace086c4318e790b19004e00984492b0a080a074c4c70ae5039e41e827681cb11d4b0940e18a7e16f42ba40d9849a4a2206ac53f0b7a311a064c093013e032477140bf80c202fa064c0d50dd2027c0048fe308ea584c04f80d50dd200247f180c9084a3fc43ae86d101b23f5ca578fed28061ba40048fe3234e04dc8c78255003a09ec37480091fc600fc23a8e491c8e041c069894109364f049c340d981aa027c374800924f63f8a06ac093013e3b8c06a809f02563fba06bc57f18ad035607080d5013e032402584251fe203647f6824f0c9a548c3b189b52812241c7f186970bfe035a070c0c9013e3fbc06c80e928a63f8a06ac093013e3b8c0708031013e032421280f11c8e39247f780d501ca4db47f140d5803a1b5c23d871d0f121274aec80d518d6195c2078cff0c4a1e72072c01d08f61c7429e825501ca250407340f181c2032404f8fef26da11ec04f81ed084a3f8c07491931e82041c17080eb01e20a2436e857f18ae01dc13b829f02b64f3422287210e461eb435882f51abd03c67f5810723263d04170847b1fe207b413d807500ee006c0ad86dd2a8657f413b87210e461eb4999878f0d620bd4076cbf110fa3612075c01d09a103a623d809f0062109412a80e512823fac29f80e7851201d403b803b026e311c7a040e5a792005c01d93bd268a5692070c09f01b33fbc8cc8fd681af1374a3c40d5803a1b5c24e8477196a4d0a069c85508d21c1c49095c281a3007423a94832542153c2a69273258a13a4a3c40cb8a76030c29c40c9813e3f92061c7eb253502ee42a8cb68173050464040a180660fd204cd07b012b0024784408d88421452002c0c9000a030a03ec01d047a090c0154079803a0eaca1e405f831e3332027d63d215209441279038809b0a0c6384029861a4bba013d3b9232e0c12011d5570f1e483200ec0a100fa03cc04a84cd009e017c0268023003a14a428e852b174e22c45d59157284e19546ba8ad716621f943f4820117422d242f181d123a647f40a88b610e7e2c4c58481f513e90076011804f0b76007428f852d0b02018c547401d8046028403e8095099a013c02f804d08a200740138ba711622eac8ab94270caa035c56b8b3101a214da013c07d01e6013c02687e70a4235d401380630142025406984cc804f028404a80cb0999008e25f80a1012a01e4266804f0172026429680bb004606b44588b9307d22f32011c0b9009a013c04c852d014201f40798029003a008c0139157284e35d43e387e901aa2e4c56a8b2f011a2d1c199838b056a072c60b837103390356027807d0caa0134a139157097e025403c80b9013214b405d80a100be114400e83e9074e2cdc068c201039601ca05dc07d01e601343f28d75017603445cd40bb80fa01343f2816f0d66028404a84cd11622e4c0328b02813302e40508095099a013c04c851301ae02ec06a80cb953622c454f40bb897e028404a8079099a))))) (q (q (q (ReplayFast.packedGroup 6 0xeb419b432d84120974795848f06590b3606381c5009e444c1a2820904ba0d2c1669101000646dc1b04363a23e000c439836190aa35521a5c25d0412121c23a8aff15fa000c1a584e309ca0bd4686835f0a7e11bc42a95c71aaa46dc8da8177025a417c24e885686bf415c1708f7c8697000c23a820904ba51e48db8d5510aa415ca57911d2c2608921a2c20904ba44142439113065b11d457f8afd18fa446429f80032b8e44acb0991b2859b44140bb905485971ec4b0b422b84ba082469f41c5818e0714115843125a6138c5168475059640647288e4d04c20b1e24b805524a657a4afb85090a1e17dc16380ca859710c49698a2d08ea00fc13084e3272e4e6421885a5092e0154a6692532bd257dc28785f726560b1c0888f85020a0d2a115c77126410716063809b05a2404c23a8261231e07141428fdc838b52bcb09901682ef1824a4240c7809e031c0bb843325a628b431784752806092410d81c5234e14fc09b8003050221542be875f01223cba10dc4332aa228b431784750bf200fc8d382f5068905de21992d3097e28b431785ff08ea17e4a0195510492086c0bb8261018700fca6680c282ef4184899827f02ed086e88f8ead018607160488f26818f574c0279403086e554451692d30bfe12fc26a91a7231e04dc13d821b02aa0244001832d018e11bc42a85770afa27ac3af82cd059626441c1822b20c2397c7318ef920be0714b16422b886e4b4c25f8a2d0bfe5544170822b01ca3b3a063d0571efa3f14125803105c2029406380068437463c13d843725a612fc516862f0c3e17fcaa8940304c2026c7ee900f043605dc80b422b88de3e0cac6800305c2052c115435d891a0d0a10dc24b08de135425f835f06c23e141ae821a86c300c40a38105264a27ac4f3895125d64a421afd5af20323934995835d911628d20bbc46f0a7e12348b58a2123020d0c7a481771fb90d0e3af824b0062004c1a142fd8bda328c3e282fd057d0d6e24e8132838b0c3408a81c4868745ac9df93a1143d0d06277850708160c3418e864904b21b2a115c5770456001a17ed25b111e23fa07fc02501fd013e17e8341009e024c04c42f7898e0bdc422404f85fa0d041a190ab24f611d4854842f0ede40e412e804f012634cc78484312c264224a5790ac86a328b496995e90bee3a521a5c5090a1e30121a1c2fd06860d041a580931e110d2e855807b015202647d584752226469c8c7906b213e04dc13d88550a8a584c85684370eba15f21a4c4352645043e21a810f0a0a4c021a3d45f06534f84003424989aa17e4219865b092a15a42c98ca30a1a578412c830706524b7c6058248868b125c02a85a5299a42f452d8e4f2bea0a6c92681bf0d420d321a1c2fd068202747f54341813e0bf2061c475092e10cc9698a2d00aa105432c92530186143c317865d14ba590c163c12d0a1223dc41b82c7022d0ca621b881313423d6c32d8495002e1ffc27f86c3267658e496242fd85fa43b4004832885fb0bf4a0182fd06820d0cae9905886874254891911720d600fc23a824b068644944f98a1f25d6457caf381b71efd0d0e84a80e506890bf684a82fd21da00241a242fd85fa425488990ca867b125419dc07f02650bf684a912322420bf4368833b21da41ac14092e08677425489191210ee20cec1a3803f08ea0d0c418883514390bf68919117212a44843b882fd21da181c19e906a85fb0cec8929095224644843b882fd068f41648db824d0c1209746a442fd9d663ac417e434581223ca21a1c875236a18ec20042fd88ea4b1c3718a1d03ca0a1417988350f620bf219dd117212a448c890877120d621541a19059049a0cea1a1d117212a448c890877120d60a0442a82851ae10d068659094867b517c50f89a7230d0cee12e8d54866f09741048d56866b22bc69285a91aa50cce9cc823c860b147c29492d28577228c709955f23fa0c1415d4331a756226441c8116865f1cdc2d1432daaca151c7e243299e52024484a43219c26557c6de4319a3fa384a131c26306320c8484b4327a0d656cc7dd42b59b860ad419388c9116e3892193c2b51b8637244578dc486431da4895431b89fe104218cc7610ef6426a131c77f04c61d9c8594305913e226418487ad10350c0e2f095ba85cb13f4172424988b248aa0dcd05b037106ee2338248826304c40dd4301891228ba05cc03701710bc623282f085d301b417442e589360b9207fc01901fd07d623781f485ff11dc62740c38ffe030a073c46101cd05fe23b817e85fb011487f42fb807245da05dc46f01750bde2378c8685e310b462141d98eba0762174c3d90add0b9e21a84f684e301ac138414d829a0652172c18127ad0b46064900c858f1fec41c87c5096e12d429b40ff897203fc283411182220b1c16884db20210af670782bd1c210b8e2a987ae85a712542c98ca3057d0446088864720310b462e385bf201d0b1e2e790290b86406a162c9410b8a563a160d58b20ed0afe02b93b506450af64528e1281f303e401542bb995a0aec70a88c71b810aee46088bf117236fa15cc98f1a8a35020e7c1cf17e10adeaaa95090b5a27e215acdc3235a383c4588dbc8567372c31f8e2306d222e46e642b185620acc6c3836f1b810ace1bd83771af90ac66b08d6d06e63592088cded02210a2e7aa813f1f4d06f686e81bc842f) (q (ReplayFast.packedGroup 6 0x7d44f1922f0da203da062c10710aa16f429f848117e2002421581df012608dc01982f112ba033425f83488073001c01c803d018a03f4936907881fb00f400480f1a4da1032062c039000e032c29f85bd01fa041c00385bd0a7e120400481df020e215401e80931d9600cc178815d0226257406684bf282a03fc06e4039820e001c065821f01e200e47379079206211e40b092dd23364d1c0548f5105da58b47d182e1035651b201cc0090526041c2f68469001f0a0c308917f126626ac4d489511246024c01c81071e0e3c3c8c9807f046e0a3ca1a911105f612fc0078061018903c6065853f0b7a03c407ed07507b64b740548fa300da076407bc1d5210103c62de853f019600240ef829310aa00e407e895d028612fc0498ecb2c623b5a065c08d1ba5001e00381072226469c8c795e7212604dc0aa827b1eaa14fc2378fa7014a01b40658431086e421484b9529213607541428f05206a082452180cf8c120b840e4893881973e9c052885508de14fc51692d30bfe12fc2bb89eb13c6288c8b1870904861b4478281d5213502ce00780c4800f41dc236821f020e033c059847902c2464c98f92b31eaa09ec81a88ab05c2001c17d8247044a0822003d0351156058423c85ed20ee0024160806501ee001c9948951097e26ac05040b3819e041c83b80091e0a11b41ec90930a7e215405980cb1eaa0e5411589e30c22310481a86cf0dd61bc411d40cf820e17b483b80091e0a0124035803308da0f640c680b3212611e40b09193263e4acc7aa827b206a22ac170917f22f20bec4d189a9001e018449180c5253212fc994828a8167041c2f681df1eaa057401d927f02264d1c0ed83c7109e02ca065c2c11026106c83b8009043e057406582130415032e160841b264612fc05a90930a7e41dc0048f0508da0f6481a93b91346310436880ca8167054c9ad80250299000e05980cf297e027c00140418bce03c2001c0b3019e046c04f804102c211e406780b328e202a49599193263e3efc8258f6d0496000c09f82e103aa20b461b956f18a9065661f94a7184105de78d8194819f027c06740f7902610d40bb82251ec2043c2f5833d22f64cf41e4825901ee0c7c906916101e1089621a88130d963adc9d186592acd033e00483550012033c13040278da2009a0f0d5a32771033e00480cf0082002498f827b02c211e4959919308da000c0488ecf1df20b84308824b05f6001c210915f1e4a287c19e93931e5d04be18a831300b604ba0bbc30706261ecc12c8eae819f0244798404181660104a5f8041019d042620d8c288083027c059804f008243ac0bb81090236000c14080a91f7e01b4237853f257e0a14879882d163a1234ae3410982ee02cc02090eb009e412c084811b01523efc036866d04fe11bc29f90f51d3a3a8474d8e9f03aa43cc41686d103c212341a190e30c0a183c24b90bd14b60154afa829b02fa3edc92d8325102a4cf42dd873b10f2220447c8841144a0f746468bda83c311bc29f83db090e563451241d5815208ca0bbc0b3008251c2084c25d0c8205da020c009044a0024130804f001202cc08480911e6200240208f2503aa0a1471a853f03c23cbc246825683ab0a140ea4041850a121c21081d5050a14fc0208f2f04af000c3af846d07b20a0458d95c680834aac37182a1053a28740018e351c6e4fb40ef80411d9d07560ea8f2a8427196c24a8621086a043c40982e70636164c36182570c620bf2105c1e5050a4acc0ce8455143a4dcc1d194d10d95078621a82e704ae084a0efc39513d22112020c6210bda057402084e709ae472417992e283ab1dc4303820b00050426027853f08da002405980911e623be4125827f0c220d740ea81090006002477c86110a7e215411580ca83ab3be4125825d0c823cac3b88d488213002477c86110066065c29f846d1e4a121c210804b22fe4f1417d89a3135a077c0f089af122e510ca4c806909de13cc081832b03aa19b4ac694150ca212fc50a8109121a483a0eac25d0c8210e469740cb8bda10d4087881303aa1b8c88a865b092a57842c986c31946319412c920d12020c1c08a92c70195075640985ed1d7e3b047c1803b02ba044c99181d509ce135c1e383c924b63abc96b917b02a603dc9ef920d0889082e14088551ade082c6b8423b850a07944278d7102aa550a115c14b04cd084e95582a105a5082e9638b9882ef43bc825877102ed075647f933d075a0752033c50f1a7e019c602419980aa125c01f84750152579c8c790bd14b609a40be82650416045a059c09f016503866148e9101c1031e218804507fa0fec31d81c48167031c93780c72262013c8c7827b24f602cc88384870426500c0cc911a842708ac889911a8333441c025905d049600fc23a8eb91d7a08ec4099387086e3e043dd8a2d25a617fc25f800302960b8410980071362253c1a0892303324c02115d12920ba092c01f847506aa579c0728f81000644bc10989b12a4102ce8c7803f1d723af41aa91a72bce02a424b805501ca296c85e94a32bea05f40df8265129a4cf486a802b102a0b2c05940c7a4f6031a0ebd2d726e507162d294cd058d031e06381c50ee21bcc07291b2838b0b34063820904ba071402784312a4e28b49698e950f6e1f042fb95e9065a0d8c0eb85ed102e14341158d3d082e16742cd8057197e) (ReplayFast.packedGroup 6 0x3ebc8688bf123864aba069d0ab018a3eaa05dc42508fe165c05d843725a612fc08087570ece001a062c8552b4e595205dc467084a16f410980d32161019e8d381070152579c09b918f04f600fc23a908f1ea63e94052854528a642343ae88551f9a15f41428a1f086e40cc975915f2116093c0da4065801e157410f92dd08ea01940958039012609cc8c791a7233e38cc7868425026e041c42a82851dee0a3c03384992cb23c2c11d825d049e182468893571a99019e786823d01c23c22032c00f08ce00e40498273231e469c78781551dae01b42a28289050a3c3477b95cd143605d2007c06500ce003c06280bb20f50316a99907d085e04ac83f80c5185227144f280fd0b7a04ac83f80a91f4603e60fa8106801f019c032800f01774f7407e400f81fa41ec29f85bd2102125c02a821f015242f452d95f51f4605f40a281ab20fe02ec3688f510e76057443e8bf1001e4d1c3c982411c9d019e96e806580ca443c03340bb89020422033c4970b4a157410f8067086657a4929952f03de0b1405d8475007e28b496993870c5e1a7434d8509058e04b4003833101f102ee219925309fe57a432c84970b4a4d9405d84e32692156c11541ef8436019a07cc64b0579019e07c823300aa4d1407c855d058a07bc0dc8793000e228c2f784312bd2494c51692d31bb2451c03341ef807e11d424b85a5043e10c40fe8211145903e624b8055007e579c054843101f102ee23986db265a07ba032c0bb007204ac0498f0d1c66125401f8475043e588476b8545048e3c2c2198569181628b496985090a1a02049e59387254618bc25f8f09047a3b2c0968839049212042de814125c61acc62c8bf100ca0ae2123c21f085e1dbc083814310aa0384123423d8eae1dcc00340bb8072080410f80931e1e08f4b108ed7010202ea126d19f1d9502ee0368f0f1e1a1d7423a8f090b7a093421985f9145a3bdc2ff80bb020d09367848f0f1e1a1d7436887931e16001c21788a3109221f42ca8be523fa2f8211ec21f2c423b5c11e824781023c2211ec107028658ac7858763085e0a540804201890a0802119c431046507de43e873c810307dc040421188e618d410842378862493ca5c805926110206040823683fb10c40fe42378862124c92785010bc652e4651801700b24c2433283fd0f72114c75d85af0306226c82293ed24c502062198493249e14042f18ca300b208dc0c18081057d034e21283db0eba1b4423385bd1852084c0698327138508469ae8210847711d40968d05236e51e211bc4930bc6493c2808ebb002e4924b1241f7893207dc2188ca283ef10c42c984950bc61404a5c82910cbe4fb40fb944c846708ac92941098b7a296c0b3931713ee24dc27789c90212494a115c49700aa14142808086844b10d46514213aa424f6cab641a3814a00dc2a2813d01d24be436a81a32371083642a846b0c224ee410689ab0896497a04bc8a30f1a025a106c46b28a24ee2080c5bd0201082e23f947a8403120c78741d58c2246120e4c2f529b60bb419c87ad195507168cb945e832723a4a5e418d85020b841268609068d05c630882fa82d71e64095879682d3181c133414d8c0e1b444be411b82ce4c4207cc413296203e2063c30325b5030e2de853f04bd013e78281711f4d001e0038003009e031c5f84097809e000c5f880072132030c04b8fee818f426406195c0812f025c0b440c38186444c12240c3a132428c2de82450186423401f8475086228b496987eb038a0832061c4250126463caf38f0d0bda0a1405fcf5d020e40f407282e1017e10dc85881b904ba093c69f40bf945a4b4c6bf87eb05e9001e05f800f000e000c5f8823d018600e205fc00f231e09ec01f800700062fc40278fe7017e4eb48c98fa71eaa041c2a3816b24ae24d44d992eb122a24e45118e73007e11d410f939909ba500ca93908528f2425c20d84872932012c017810505f217fc03490350cf64b0c313843d24e64cda05fc0070006003c5f8804f04c2424c7f3918f04f6469c09b80c3210a031c7aa802f020a02fc0839097221a574c21b89e7206a4b4c97582e1032502fe213804b090e02fc48989b1020e01a4a4c8855221a19d433d8c50818f4ebc7d3810700da3c44119909a818711d40618431018e0d4205fc9e52af5003e0038003001e02fc00480fd813a3f8a062c07b0ede06aca998200817f000c003800f007302740498ee2801f41dc0048260800f000c5f8804f001e00fc23a8007017e00e42188a2d25a6138c0e280f0807300fc23a8469018a03c488991a7231e579c0548107026e09ec7ab8fa9005e01b42a380a503aa0a1485290372b9a0b8448e8949007103168899086817f001c2de853f08d202fc08391a7231e215409b827b0aea27ac4f3918114464bac4e48fcd018a30a43b78285234e04dc08380a92bce0394859903f1ebe3ec421b803105c20294af692d2818b106c252857c817f001c2de853f007e11d42348093234e463caf38107026e055413d8ecb10aa3b5c0178575014a27ac4f3895125d60a14149828f007302fc552400f809e000c5f88007043e00e4062800f1cde41e40b092dd217a0a6c07b400f800e00242f68469020e10ac078803d001e0a4a062c04f00062fc401c80c5000d03de52d9347249903162de84690902041c06292dd0152296c7d181670286))) (q (ReplayFast.packedGroup 6 0x44ca0e1c00f212906ee0078fe68373003c7e441b5801e40620d8c00f201d06be0078fbe835b003c79f41ab801e3f2a0d4c00f1f39068e0078e40833f003c7e34193801e3f120c1c00f1f9d05fe0078fa682fb003c84b417b801e44820bcc00f202505d6007912c82e7003c881415b801e42120a7c00f20b1053600790348293003c8304145801e3f72098c00f20ad04b60078f488253003c82f4121801e397a086c00f1d9d042e0078f2e8213003c7944103801e3be207ec00f1e4903de0078f3081e3003c78240cb88f2154406540e18506131c0a5820c81ab131c0d140cd88f2070a065c15b0b21032626f95b8818f0a0c0ea40c3a0d2030a062c1e5050a04c2061c5b50b66154c2aa80be81730584959409f8f1a001a04ec431046e28b204cd56903fd016614486dd0042016413b937127ed003e04f800e812b11ec0d640938dba324203fc69b1c9d01ce11a8ccc80bb0a2410e4039809a18440f0402388f20432009c49b0aae0522007c00f013a004c01c80c900e20022009c01308f2008c049800f085611941f38161263e4acc13d80730012091404a8293047a24cc8bf910900ba269c42089c70bd228e42c8807f17e101cea2d801280470274009800f043e008c01c80c91c92002409580c48047004c23c8093001e10ac1f392d902c258cc98f923d256612fc13d8841052651144d58a2328b609147e69295035e0172009c00f0856004c04e803904aa03240048a5b08f6059c0118c4b030a4ecc1628feb1e8214fc12f8106804740b410b8f408027003c21584650026008c84f80931e0e002405495dd233204ac23d8f57020e40dc852807105c2421c62482890dba08a42bf90a12bfa1e3caa182770f5a20ec5f8872305ea21f43588d8480e3125c0a28a5a8047004c00780931e0e031c0044013801e00cc21583e70026024c0118009048a026411e8c29138a2694422917f1d963a04149402388f6467c083802301523c240618eca8047041c0118f3d01aa3eaa011c107233211ec23283e70172050c7ac82890dba06a42bf95fd0eae550c0708723109a008c5f84013801e10ac1f380930196002412285e3002609cc105807100ba12640398ecb108a268c4d7944309de517412940738bc6003c019842b02ba46ac089919f24fe076c76b845308aa060c2a2807317e232f42e4884901be12fc4ae4073830612642f1800f08560f9c10f90cd268e0adc08381930f1a21540a1843918f101c6019842b0da201c4765884505d2268c76b89af02aa05ec9389443003213bc039844f28b901c63ae86d108ca0f6401d815d235601c476b827b00da1514ad393e31436268c7e6856707dd004e2f18009012610ac2328fb30a023b5c0789535019a461c30389ab134e288c4e3801317e21b4c866816708a640b412640f1812600247d98ed70a8a01b4215821f00ba0804368875d05d2053476580790199032e049800f0856119423d9199233e041c2f180c705260a3c76581b1098e052c214810327d5031e9f28017279101e624982250e1d019e23c8161247a58cc3f385df0a961264094926b018e053a00ac7fb00f1004e3b788490376110c380400f801e005483c84790026584c0784013801e005483c8013007a49b407e401381e200548408483001e41e423c8e6f043e004c065907500ce0f6c83f809d08d21b44064816125b202a498f907b1f4609ec395806d0a8e286c0ec89b71f86073c4d885ff00825804aa04013802a40c401880f12102003c83c8e6f043e125c04e8a5b1fc605e496c931f1f4641ec13d810920fe03dc83e824f002503de2f4816114b605f402a84972bea42f423c8e4f086a197432c824101ee4fb46eb8819029e14ea084c145251503c696e8015802a03940784015807e0054936833281070f440b98bfe802b03c400790a504aa463c14295e71eae02a47d480a500da00bc08391a7026e463c13d8483007e11d410f903705c2066484383db00964f2485184690da252bc8508109213e151c04189c1143624744a480151f8607c455241099cee126c15240f1807e003c0788038820311d49cb40f9a61e0012076c031005e3d32069c031005e3d2a062c477092e152c0bf85cd018a067c08b935d031207ec44d40c58bb6521a009c6090eba1b44234810b0026020c50d406585060b841944053814a04fc17092f0801f003c032805301ca032c04e80c9259a02a47d1812b20fe41ec11e85bd185227144f280f8817f01141f992fb0a160ff205dc437258a0fe2029c065001e119c02980cb20ea42041ed847f013a03240548fa300da151403381ab20fe1b4416181d90b2a26c451485bb20f655acaae818109de0a3489c85b280cf027406480a908f64664aee810720623d44170828904524f2436e857f2276550c00b872304ee1eb441d93e52aae1ac401182f501da41ea029c065001e157410f8475007e02748c791a7019204dc0838067084a514c02990b51d0a2154142903f017642b424d955d030e06042f18121053e2c8c9c3918d03721e4c11d90b3049e355205dc597047a0382029d18f04f6469c09b80a9020e0f6c21294530176034c08080c50302178ca9f93e500a6061caae849b2bce463c01f8475043e0a14090829f270e07443c992af045e02fa080d18f04f602a48d3810707b604dc05d80d30302178ca9f93e500a655740c38425043e) (q (ReplayFast.packedGroup 6 0x54e237906d009a21540a582e10e12287c975915f226905460118340829f11d401f8091252e091a0a4c15524a2069a09ec08d00f205f2015c02b047e0aa2097c793000d038e3688759195101860a38060815f53144f981d88157579c0ec40678f2649dc3198994804704ac17e822d0046579c011822d0156033c057849900ce04ac10280e320da0af442a809105ea41b412e820903b6053419e82e104763442071c0ab004611d406240cf89ba58ca057c023007e01eca9a812f2cb2024411a40ab845a008caf3822d00ce008c05580af01c641b40268205027a05c41048091014a070c0a6817d019e090a09ec17f035a06a40c681b881c749ec01140af88ea00fc2f484dd02c24e646c092d1040e163c19d816b040502ae0118475007e019c095807b086e027ca0195d307f60ff425f85ff20da013419980ab040a0b0423782bd0afa15dc19b89e30386076c00790c88157067c0bf8193189a060a033c0232c4208b2030c13d0359016e18d8006809f05b41324023845a01ec095802305f60184836804f251e05748d5812b00b60824320825d00ce06bc1098d9d02860cac619406784ba082403d916d040a42bc619405b80c2013c1798113098a01e494785e300f6434c048906d093205340ad808d281e45fc3ab89a3134a26bc165919e804b02440be4023845a0bcc027815d007604ac03d805b0046018417d804f02260814181804f00f602448368855025605340bf800f0286083419e84bf012e03744398025015605dc60e4023822613140ae803b26c217a427093f108f2008c39c80af05d64b446f082070432054405581e70c42197c21c819080b704ac03d82fb20da013c08985b909ae12fc01d815d015a4d8c39c93d3098a04ac03d8061009a054ca6d935f061a0c3c18592870f8a07ac10a805b0cbe4dd42ff8641012e57841998757007205340a78131189a0522030ce81009d0136836804d0502053202bc0e3224e0c94aac8ca4809f04ac17982fd02e20d2c027849900ce0b44280902f00c2178c7d9829100ae05d4048817f0a8a0504816816902ce21243698bf082eb21144d49181098e11b40dc8545028240b42bb816710921b4c0ba40579f66178c280855d083610b46518a19057206e49f680570a8a050429985391932593440b833f02ea37a4424916d04cd01862808061011e066c0bc42d1809e0d2c033844d05a2178c1a3849906890b4642289a3135e023c1688179080e13bc0cdc19b03be312a0cdc607033606d43b682f720d9019e033822c8697013c11684992a6a178c0338345068f02440ad4345884221144d189af080e13bca2e809103be05fa033c091043e019c11b41df980241b2027c04f02e302440ed404f809e0c0a070c0e1029d013e048804f02e208dc0be842d03bd05c6027821f006608d411b809f098e2fc4424862b0ae2279c20d808d134e125432d939f22ca4be49dc947302e217fc0a68f7729110ca604781ba83bf077c836404f8122013a0b8c6e304f20ca43aa404f83b6013c10f823502b611e424a822d0bd20584193817f24da005c01e939f04120974320916d068630ca030c42d011e05e2027c1db084211e40e1808f03760584959814d22fe268c8b1804f068a05fa027c42122fe26a449189ab12a218442f4847900664fe425f906d009a0b84027806102e10d160528a43068704fc8364327864e4ca437086df1cf10c6e19b831a8683024411e433da0da08dc42a814d04ba08240be8c3b0c1246dc6194339850a584462243378eae1dd4003409f9146027a199c84b10aa08aa195d16d06550cb68b68d9d0657182441042cb88aa122c16593530c190ca604b91d2864f154408b4203927a080ca08432581c6449ca7d431b8eda05f2083d60929a103e62378107009a21540a582e101f21c2217ad35705ea1fbca3c41bd807e1b74144936d041209740de43038122070a17ec091048d0bee1aa8246824b18449dc828302490bce048824480071d5c9098002852f1b7414b42f188de27cc42a9222850f0a1c38f40bf8ffe02fa01bc14b006d0b9618782f0858f11b4163420d8506083204bc12b012d06363b8818c82e311b40b840c98bce0322049c47b012508c62a982e4806f00dc11842f1860e0d32176c46f2b8d0b9e8fe88991072162a138c46f04e10b1e1ec849100d61b4416342d38c9a1a620fbc76903ed0b3692e91ba8597246c4d88d34858f535c9dc42c5832e0982102c091046d02ce1258144804f1d7c013404f85060b840598204801f003c02742c3801e0d7a130c00f04c1088e00782228413003c104422d801e08b2107c00f041d0b0600795648473003c11c42bf801e22aa0d0c00f03410af600790f68573003c75a42b7801e3ac2152c00f1d4d0a860079016853b003c7614293801e38ea147c00f1d7d0a2e0078e6084e7003c71b4265801e175a12fc00f2251095e007905c84ab003c8914253801e44c2126c00f202909260078f80848f003c84c4245801e41da11ec00f213508de0079092846b003c7394233801e446a117c00f1d5908ae007911e844b003c88b421d801e404210dc00f21c5084e00790ea8423003c876420b801e43d2100c00f200507fe0078f1e83fb003c7b641fb801e3a720fac00f1d4107c60078f7e83df003c7be41e1801e3d0a0edc00f1ea9076600790f283ab003c89241cf801e) (ReplayFast.packedGroup 6 0x4ac085400f81e2003c00082fb00564664081402b80020bec14480f1049607b4006800105f64f0c086802b1db60554836814b020d00ae836800105f64f0c08680f1049600c40f6800d08f61c9c13e82e10dba06f401a806126e6078c0ee8098801b434c00082fb28b60982000c001001a464c869400d80021c9c130811302ba03c43af846f001a040c01e948f029e41b401581431db602b4b1a8a7326c6520425f84d7014217fc930828503ca075a015d06d10aa03c4140800104c205740068103007a1c9c9598285033a11546228a1d2c2202b40154001821a03c40009481013a018483683910296108417880fd0a8a14fc76d81091f66003a04ec00d0206009e01e802721a50006078809d21a6500c869800d020600f489f8001273203f204ec0f1001a040c83682810ebe043439388550296574c89f800101fa027421881c70211009e9368260801b03c4125800d0aba41b44f98a1f25d6457c0138475007e06dc065810d227e4e5ca5780fc804f003483689f3143e457c04d8149049609fca4080272b5201840ae8113256d00660308a1f0226457c95b400da0da026c0a490d30bd2058423c824b04fe1d7c368911329020f642368027055a006425f800d28920422000c4270001032e86989f32b2e10dc50f810d0196457c01140018ebe1b44326804b23ca11f44da890701aa000493d9480800319343af80010c0e0aac34b40d58ebe193402591e5136a241c06c8102814f228c3ad85c710fa0c62050c1c50141023630391870ee2071203dc17f011a096c11b407984ba08240b58bf8800b0014162400ba992040a002c07902be11ac1ec80c1028e131c08280d50a7e170451580e90ada278c4f385ff25d60b5403d80050016029c9c6800902b21f6483682e10516089a06ac15f0072002404d8013038500de13e803680af015c12a407980f2026c11e407982be04ac0048260807300e404d817e807315142ae803902be11ac0b8817501aa301c2ff891d12464bac8b189a913ce47bc2bb834f1082024c00482fb16ae01e4081417582be0304086417182be131c060806082db0914140827d298a4664410415f8402026c12241178aae126c037811704d627820abc6e9066d00460088447023d003e0078238829f003c139410d801e0432085c00f0215052600791b08213003c0844103801e040a07ec00f01f903de00780f681e3003c0784139ab9a086a092c63b07ee070206dc2630256033c12f877502f9033e3bd876d048d032e00785ff0c2228b40ff40c18012030410b81e08183002404d821703b5024600f801701b5023e176906c80f700bc0604061801e043426381fe807301840c9813903dd009639383b910fa171c190400f8122003c0e18025007209140678328807341b40128149007205340a786d100320ca201cc025007a023c93681ba803311b423c81612c66006491e4025804a08da007c091004a08dc8c9800e80470a0c9ce4019897e2104092400f845a02440ba800f0b2e05240118245047a032c01f94030da221f43ad939902fa0c040ad400f812200640b8848f0292008c03d83d908da003c11e817f0da2057a00cc039012205240aa86e9004a08dc23c85e927f2055c26f924727de006493640398b2e228c01c80910197052401186e9004a09140979403046d00e62cb816d02aa05242f6817508f24ca406584bf108200e4959822282eb0094102416d914605243748757000d057e1a1932e82a73014604859b180500d601a8cf882930bf4012820508f605249b34151a6ae561c049414982c208b2060c105018104f616693a681c31b443ac830080d7155441b811680b31da4ac1402b86ae09b40154057842203840f840258122009401d8151092201ac9e482470da2015c0ae822c80af00ec9e4824720da215423791a7109e09140a683d9057e04940b684bf143625ec2a2856302fe02b402b4025804a08b2024c1f308f60a2436e8c3f006b561c9ab8722804b0244836807b006a0bec42a81510da211bc248806b03b600940a581c30a7e01240aa91a7048a0f647fc8394809314fc0bf800f265e48bc1ec83db13c609140ad82950aed00d68368151092201ec8cc82230122076c012814b006a01240e1853f26d205540bf800f014a0a2436e8059231e0f64179410784fa065203cc61125f10166493811f051a3a4a012c02507b2008c0488049006601e4aee81db029205fc09e84930a020504052854508f601ec14486dd00b201d449384190036041a09ec08d03bd01e604880250bc604f403c817f23563ecc0aa81db02b60d1422792b280f3054404882470da21244012846b07b2178c035854502be09c44dc897b145224ec4d389e300f2076c263814125f20ba498b8577083602340b386f5131501e60488247004a01ac0a886d108d60f6424885451372269c8c3817d02be26c409e8033043e178c089807902b6023420383ef07e213bc25f85ff0a6614d43609260827b054404882470da200940198491043e11ac1f383d900d6053415f815302fe151416389b9098e269c0ed9187027a45fa0a9c14d0da246ac0ed84c702a505b61418e7a829f008c11e414985120522012c2f3029e0544012927b0122020610f814d010252bc0ad402582da574c012416d829e054411186d1007e11d4048803102fa4f2c21b81db145a0fec0b4c5ff097e)))) (q (q (ReplayFast.packedGroup 6 0x444ca4040278002009a00bc12b013d000600b80f7001e04ac000913f013e0066006826080030984007812b05f603c400c906d0002040c0c6815d02190006006802b2902006400b800f0256055423a81e5000204cc14280e6805741b400b80f7001e04ac17d82c502920034078809f011a44fa00cc261001e04ac17d906d002e03dc0068019020603c404f913f011a0634a4095e702190066006906d002e03dc007812b05f603c404f913f011a0694a404017858a05240068109001e04ac17d80f10dc6005c0818a1d069e213c237813720da0a04110401781e20b140a4800d0212003c09582fb08de005c0ae906d02de043200bc00f02560bec078827f04961dd41628149001a042442491a729021844884931b00323132007c00f021500560d981c8801b0054a47814f001a00ac00782fb021641b400b948108ea596407880c5227e579c081818d0219005e006801500560bec8368855001e042c371846f0bc603c4140808d227e54d407e8421007a46ac089803b02ba3b6c2a28143002e12fc06e80df01460b7c019917f0672040a019c9ab134626448b183830236047a00bc033002d00f600a800f021600ac17d800d20da0f9c078808d227e54d407e8421009600cc42a849908de178c08680610296300421d8edb03f24c5200bd45109e1003600a90d3001a0334085401580ba01149668181093601349cd85e327ca061caae803d003e005c010801500d620dc13b811500de074a026c045259a06042f19069009a006c3ca404da59a06042f185b326621184834953f0462017424d804d047a013c031824500ce091c040817d007e4eea033c1810bc641a400d406380360022027c55508c202fc12280670011013696681810bc616cc998855520d208c402e804d009e02fc0ec91990011013e96687c30bc60b240268181008a073c998855520d254fc02e81970b2e04a412593e50036005c004921303b24e1c12e804e809b013403182090496178c9988461030241a4a9f805d09364f9400d801700124eec410404d8302178c834804c80cf0b8c14340638f8606042f185b30a064cc42aa82c920d254fc02e80450936065c2cb8063009e3d848c6807280c71da43af801b04a5013e65f8d3f1aae018c6aa91e31a1a019c132804f13f6346452593cd26f20c244388d53101e4842033c8af2a4a354a031c8a90c02360c132405d808a4b340c0830706220c4c3de80f3043e226c147829d0ed2178c834804d04b204841258d3f1aae22dc1e68d24808b0174acd805d001207ec23a805d008a4b3407983070626096416c800903f60c4416d831500c6062c13c952f06a6589c033406380c609a4aae406380ba087c022806328aa2fea031c05d008a4b341838313043e09640799455051e048475c824b0ebe340202ec06303021794a9f849b00ba01c2039c073064501c603181810bca54fc24d807100c601d42f2853b022a140c0c0953f129a557203ac06303021794a9f849b0a365252031c1810bca54fc24d9495030217942d98893093654fc0e84045808a018a02ec50f2929011603a84dd008a01d402e92cd0a02143428580770c6601ec16e87c101e601f4361407b8302179424d807500ba143ca9f949480ef01d402e92cd0a1618e42718501096606042f2953f0936019c061888d112602fc97d87c508aa079c2bd86690616333203ac05d03021794a9f92cd0936018c9a082310a02318496c80670186223497d83ff00e31464a4a4067826a0a3c0d1822f054a3ae498282b880c74f9402a92cd25b202a48cc800920da086ca6281d9048a084c0d7816d10aa0f6c23784892b79013602693e480bb4f942f28181093616c4229804d802e531a024c2a31ece022c01080511e3651940c7403d9136062401e403987a2371a01bc007001200dc018d4c9006100de12b8067298900d63198045267d00c623780a9233e0b040038009025e013483682bd0eae2154014821103b206bc368806d048a02bc07a821a805b072c0f14029886e15f2005c13903b10006227800b089e41b48cf810d05f6000408580f10052063489f4029893a027c07b401ba33e0012009c217000b0014a29906d0056466400981970072026c0a6817f046e076c07582f903864f3c48e4013851200ac0f486dd2b360014a29906d08f60544009931f045201c403a80770afe035c04a8297005a04dc13b829f0bfe02643da87bb2aae4fb41a7931d0d5e1ac429d85bb039a00a400d824500f608dc26381da8053208409681a918ba04c200dc24b04fa0abc0318bf4802741b40a882890dba001423d81bb189607840a2813f01260124170827d02ca00d412e827505fe083c6ae4005a8a641b401580a902be0174009801b108200140dd81b1043a11ac29f8c6d03c2131c0a5857713d6279c4a892eb233200a401b8144800b514c01580a908f600c49d9800480630174018401b88f64ecc144801a8053024c0028028812702cc0dd40298262092c11b401b88f6466403b809d014224c401580a9005211ec03a801b00ee514c36e809304ee1c8466981270f1e23d452d84390981028623d8075003601dc8cc802b28a602a40af906d0dba054404982770e420264093878f14b60824abb8439055d027602e802b015241b42f7811107a205441584013802600aa04cc6b304b900f61d5808a8063026c11b402b801e) (q (ReplayFast.packedGroup 6 0x12c0974065817e152c93e80c90dc900ae18e831f06160c5c032802a80f700040974079803e026c02c406b84f200840354059803e0f44107821d054201640da4001800202a2039c46f0ae901c60df83d080d300240af4037802600da033c597014d0096451802480af00ec02b4061801202ba00ad5870029017e18482e4807b1d9401e405b80ce1d1a029c09b003d000622c8000809b00ec161404b80ce0cea00dc47b0035000e001801e809300ec15e404780e6007a022d213003d010e01d8248807f00ec0fe4035807607ba017c03b03c1008e01d8292803f025400f81bb004601f40bf4023804608f400f81bb001a070c01d81db00da151c01a82370282004c123846f005e05f43c9804d025e54a42df887d0c36056c15d89e300f62afc4a3402f848a008c11e8013048e1b4401a82370076076c01784372ba628b49698169029900d6122801f222606ea011c0a30489007e12280a3048a007c11b823d231e004c13d824708de1b44011817d0eb200d4218815b2a4226c491d82ef0e0d00d60be801f046e004c123846f047a00ec0ed8147145a4b4c2ff84bf027a1d4c0978a1b013a26bca90815a8047004c12386d108ea10dc01a92d3029a12fc00f82370076076c0828a2d0bfe03e200fc023038600ec0ed803f003e12fc16793ad02fd007e01f8023038600ec0ed8105005e065c11a821f25a651e420d829902b60f6c0258487008614ac28c9329280605fc03680a525ee24d448a89b3120a01a4a4c81dd0412068407792c30c4e019c0439273003e12f409240438532056ca3c92d30026008c021823d008a1ac43c94045848e070c00380e3086e05f2021c013004600ec0ed8105046a087c0338043000e228c02280d1009a01e2022c0071146019c0cb84d9009a020a021c0670046070c14c815b090e012c969841b28f211c401d81db020a00bc11a821f0d6205ac2f3832702fe4bdc49a8915136601a4a21820909de4b0c313853524e6238c9c1402389ba4b4c20d803b03b6008c0bf8471017e0174082918f20da09a41428071029a011c02994030411008e23880bf00be0174011826f00c100ee01d804500865774af38009043500ee01d80438166565c024403b80920214aee8049007610d404584ef01121924006804300b60d243ca80070122070c11e8247046e12342df887d0da214fc1974091801a00ec024805b06921e540038009086a022c27780890c92565c03e80910156084400c80330b7e0a340fb405b801200ec02480890c920034272808f048a08440ec821300b628a4aa4828d0031016e122923b13e641b2021c05b00860254122404380b61d5c02484330086027c0458247047a14043ad8006812b004c004405b8092016c02180950167057c05a80b2812b577402dc00900b6057c047800d02ad016e0248433013e022c2808002809b1d5c02d825f0eae033c0034049a32602d402495dd28a602cc0af4049a0da0024024804d02be084c1228d9d011e05b4006807d04a234b40198211035e01b40588e8101561e4c12e832d091a2bfcb0c404d82020126004804502b6086caf392ba808b01340258095002600240af80c302fa109c0228049275e05fa024c013048e08dc237817d00da15149db823d0012028c0af40458092228c0268095002600240af847501863c5c11a821f09d6058c020928f0bce17dc097800725a233444688044809301340248095018641b4009824702d62fc410783d101b6212c6e38873270a058c09d817e818701340614095809a026c024404d9d020132048d5e7042501364dd804c807700ec936404d8806579c0268439089a0974104809110423674aee80fb011d0136af3804d048a0246aee8008809b579c02695dd011f0024a62404d8226579c00683db0dd2002441082130422092c13f807d0a7e121c0d7806d009a025c04780aa809b1ba4004807d035e01b4109800d042214fc0ae846f03ea07ec1058849144a07648368873012a01dc03a808102860c34048933918750126024815f08ea013420d937e809b01240af9453049a11d40dd80c302f23c5c3b885ff009a026415040c38092565c0af4049842e002201ec2510079000602480008183045c00040318062000205fc18b000101fe03f8000806f00dc00040b381820002058d10f000102b69a6800081530d6c00040a381ca0002050c1990001021e0438000813f2974000409daa5e000204cd61300010256b168000812757a4000408dabea0002045d2530001002600480008113393c0004085aa660002040cf67000101f6054800080f7528c0004077854e000203ad209000101ce058800080e30224000406b810a0002028c0510001019e24e800080cb0a6c000406385460002030c08b0001017e0c2800080bb126c0004055892e0002027c05500010136128940d2a410116ad68000807b0b4ca904011a2c600441ac4033858208942a381928057017c000402794b60002011c9e10001006685e8000801f2134424906e800300640078261004603dc09582fb01e21dd4078800121a6058423c802704964acc08140278002434c0b084792566000486981030066008c07b812b05f6009ca40861120da019406340278002444c8694023802e44fc013826102560bec0818609049e0004869906d005625440118033a3260432015c00121a604ac17d89ab230e) (ReplayFast.packedGroup 5 0x6c429f8597005e052c009811d049a01a4001812f10aa00a2007c013003a0024007918f00d2023c01f8213001a01f42378849042200cc0d785bf00da050403989e322c64c5c90d8167069e009c010800a801f007c007802300260a148d3800900d2023c01f882120da0034237816f00ad008e01d8005003a003c00491a7042500860108080801f007400f88a300260a14037809920da21cc0228795076a008c006807d006600940078be117be371c0e680711c22009c2df804704aa0bb40ea4025803a004c439906d001200ec1098233009a0bd41998d888047007400f906d076a004c45188730072026c00781b080430084056401d88f2007c02580411146004c00e85e900d201143ca802328064acc12e963d07a2083c6924023803a161c01180130096010445187950bd201a4182922d0565008e02e804b0082228c9d593330e1653d4035401d80ba012c02088a300260074173833123fa137422c806902c2164200ec01d004a00ac96980228057024c009804b0082228c3ca80450012017426e84d30422023c0ec821b10fa038c7108def1b3a1014704850701fe1434028830d063a1b0c365811904b10096009804b0082228c3ca8045001200ec02e8025042201a401f81d9004621f428585230a4a384c7048153056a38942ce88bb19e2389c0df91fb195e02dc6c540258836004c025804111461e54022801d003e017421884370056009412a817302f6038432687a1007900ae025801f0136444c15040258082007c009804b11461e54022805d004a444c02c40238026012c02088a30f2a0114004805d042201a401f81d927f221f40b081af20da04fc657401d8082228c00987fd003a1eec3df854d14c2019200ec7fd00ba012c020801300f201ec00480450056008c00e8211007e076443e8caf00fa0d0c0d7401d803e010426e8cd125a2007405d83f304ba58f46ab8d3f116e0cd2011c0410026012c022800900ba0b5c1478023056e07ec43e84dd1bfe362c05e8cae805701740258041002601a426e8cd1253a4b4400e855100ce004c03484dd00961ff402e80bb00560a64334407b8096010445180130f2901e60b080410026012c451879500ba01e2033c28f056e39340338eb880cb004c2c584dd1cf200240fd405d80ba0034009940300d101762a5800d00ba004c23c92e500d213749c8947924fa4e3a025c47901310106029804109ba11c40099113280651e40da806500f501060098009008201f40af404188f2082c2f3801f002600ec0af81f5007e07ec0d7804b001a025c98f81610172001c83680411042005409f824b05c2309435384c926e9012e0af800d0026))) (q (ReplayFast.packedGroup 3 0x3c00e822b0002005c00e80090426009c02981b0800300ec002800f003a0024109812f002a11d4000401580fa01d401080b100ee018c220805b0889002e012801b001e003400380f30bda00ec013800b009e0154087808900fe006404681230cba090402f92610029002e00e8009042601f40d7806d011e11bc0068033003e002c50d806120d9009e00e807d003e00ec21b8475231e574c9698a2d20da09ec05084bf0bfe009c01a81930262034c026824b0059009e007807d003e00ec0068031006e010c0d580ed04960b84016401b801e003400d8795000d0096007800d0256008e00b80090146082a001c01d001e) (q (ReplayFast.packedGroup 2 0x3048c74001807600140078001025e028c00a80688003003c0038001002e014c00c853f0f2a002400f800300d253140ec85ed001601f4237848d0da223ac46f8049035e41b4036806110aa0bb450d8bc317da167c0084003803e009c001906c8033014c00b80090422009c10e4017801e008a000c03b000a) (ReplayFast.packedGroup 0 0x4006801300d2469c00e8001001a004c034803b02ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40801 : (runProg 6 (evenMask 217) (s40801,get4 s40801 0) p40801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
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
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h68 h70 h85 h88 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s40801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3052,(R Z7442 u94 94),(R u1 Z3 1)⟩,⟨Z905,Z3764,Z905,Z905⟩,⟨Z1763,Z5020,Z1763,Z1763⟩,⟨Z2544,Z5814,Z2544,Z2544⟩⟩,⟨⟨Z343,Z3225,(R Z7650 u88 88),Z343⟩,⟨Z1110,Z4060,Z1110,Z1110⟩,⟨(R u37 Z1960 37),Z5161,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2657,(R Z6484 u88 88),Z2657,Z2657⟩⟩,⟨⟨Z560,Z3316,(R Z7770 u104 104),Z560⟩,⟨(R u27 Z1372 27),Z4300,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2201 108),Z5323,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2774,(R Z7108 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z759,Z3589,Z759,Z759⟩,⟨Z1524,Z4544,Z1524,Z1524⟩,⟨Z2367,Z5611,Z2367,Z2367⟩,⟨Z2880,(R Z7269 u104 104),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3110 57),Z7477,(R u65 Z26 65)⟩,⟨Z932,Z3814,Z932,Z932⟩,⟨(R u4 Z1822 4),Z5073,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2571,Z5865,Z2571,Z2571⟩⟩,⟨⟨(R u8 Z373 8),Z3263,(R Z7674 u88 88),(R u8 Z373 8)⟩,⟨(R u85 Z1189 85),Z4124,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u8 Z2027 8),Z5179,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2677,(R Z6540 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z642,Z3415,(R Z7808 u104 104),Z642⟩,⟨(R u91 Z1392 91),Z4360,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2262 108),Z5363,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2803,Z7132,Z2803,Z2803⟩⟩,⟨⟨Z783,Z3620,Z783,Z783⟩,⟨(R u91 Z1586 91),Z4600,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2401,Z5679,Z2401,Z2401⟩,⟨(R u57 Z2918 57),(R (R Z7332 u88 88) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,(R Z7511 u88 88),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),Z3840,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z5092,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2590,(R Z6262 u104 104),Z2590,Z2590⟩⟩,⟨⟨Z481,Z3279,(R Z7693 u94 94),Z481⟩,⟨(R u8 Z1215 8),Z4176,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2122,Z5205,Z2122,Z2122⟩,⟨Z2693,(R Z6624 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z678,Z3458,Z678,Z678⟩,⟨(R u91 Z1425 91),Z4420,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2281 37),Z5400,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2839,(R Z7190 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z807,Z3670,Z807,Z807⟩,⟨Z1630,Z4664,Z1630,Z1630⟩,⟨Z2439,Z5736,Z2439,Z2439⟩,⟨(R u121 Z2943 121),Z7356,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3186,(R Z7545 u104 104),(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R Z1040 u68 68) u88 88),Z3878,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 Z1901 101),Z5134,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2639,(R Z6371 u104 104),Z2639,Z2639⟩⟩,⟨⟨Z509,Z3300,(R Z7721 u94 94),Z509⟩,⟨Z1324,Z4244,Z1324,Z1324⟩,⟨(R u108 Z2156 108),Z5283,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u101 Z2740 101),Z7068,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u70 Z712 70),Z3540,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1503,Z4480,Z1503,Z1503⟩,⟨Z2335,Z5436,Z2335,Z2335⟩,⟨Z2864,(R Z7237 u88 88),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z840 1),Z3739,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4715,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2467 108),Z5775,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u121 Z2975 121),(R (R Z7423 u88 88) u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3076 u44 44),Z7450,(R u1 Z10 1)⟩,⟨Z913,Z3782,Z913,Z913⟩,⟨Z1788,Z5053,Z1788,Z1788⟩,⟨Z2554,Z5834,Z2554,Z2554⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3236,(R Z7655 u88 88),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 (R u70 Z1131 70) 85),Z4076,(R u85 (R u70 Z1131 70) 85),(R u85 (R u70 Z1131 70) 85)⟩,⟨(R u37 Z1970 37),Z5165,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2661,(R Z6494 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R Z588 u44 44),Z3327,(R Z7774 u104 104),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),Z4320,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2250 108),Z5342,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2778,(R Z7113 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z770,Z3596,Z770,Z770⟩,⟨(R u27 Z1558 27),Z4560,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2374,Z5648,Z2374,Z2374⟩,⟨Z2886,Z7279,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z3117 57),Z7482,(R u65 Z33 65)⟩,⟨Z936,Z3820,Z936,Z936⟩,⟨Z1830,Z5077,Z1830,Z1830⟩,⟨Z2578,Z5872,Z2578,Z2578⟩⟩,⟨⟨(R u1 Z417 1),Z3267,(R Z7678 u88 88),(R u1 Z417 1)⟩,⟨(R Z1199 u88 88),Z4136,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2032,Z5184,Z2032,Z2032⟩,⟨Z2681,(R Z6572 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z656,Z3432,(R Z7812 u104 104),Z656⟩,⟨(R u27 Z1396 27),Z4372,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2266 108),Z5371,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2807,(R Z7147 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z787,Z3637,Z787,Z787⟩,⟨(R u91 Z1596 91),Z4616,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2414,Z5687,Z2414,Z2414⟩,⟨(R u57 Z2929 57),(R Z7337 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3172,Z7522,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z999 4),Z3859,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u37 Z1883 37),Z5108,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2594,(R Z6304 u88 88),Z2594,Z2594⟩⟩,⟨⟨Z485,Z3283,(R Z7699 u94 94),Z485⟩,⟨Z1219,Z4192,Z1219,Z1219⟩,⟨(R Z2138 u44 44),Z5248,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2697,Z7038,Z2697,Z2697⟩⟩,⟨⟨Z687,Z3488,Z687,Z687⟩,⟨(R u91 Z1429 91),Z4436,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2299,Z5404,Z2299,Z2299⟩,⟨Z2850,(R Z7207 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z815,Z3692,Z815,Z815⟩,⟨Z1651,Z4676,Z1651,Z1651⟩,⟨Z2449,Z5749,Z2449,Z2449⟩,⟨(R u57 Z2947 57),(R Z7373 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3196,(R (R Z7637 u88 88) u94 94),(R u4 Z165 4)⟩,⟨(R u85 Z1072 85),Z3882,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1908 37),Z5144,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2645,(R (R Z6451 u88 88) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u27 Z518 27),Z3304,Z7739,(R u27 Z518 27)⟩,⟨Z1347,Z4260,Z1347,Z1347⟩,⟨Z2160,Z5299,Z2160,Z2160⟩,⟨Z2753,Z7073,Z2753,Z2753⟩⟩,⟨⟨Z726,Z3563,Z726,Z726⟩,⟨Z1508,Z4496,Z1508,Z1508⟩,⟨Z2342,Z5474,Z2342,Z2342⟩,⟨Z2868,(R Z7244 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3746,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1726,Z4724,Z1726,Z1726⟩,⟨(R u108 Z2474 108),Z5780,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨(R u121 Z2979 121),(R Z7428 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u108 Z3094 108),(R Z7463 u104 104),(R u1 Z16 1)⟩,⟨Z922,Z3787,Z922,Z922⟩,⟨Z1812,Z5064,Z1812,Z1812⟩,⟨Z2560,Z5848,Z2560,Z2560⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3245,(R Z7659 u88 88),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1158,Z4092,Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z5170,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2665,(R Z6500 u94 94),Z2665,Z2665⟩⟩,⟨⟨Z603,Z3341,Z7791,Z603⟩,⟨(R u91 Z1383 91),Z4332,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2254 108),Z5350,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2790,(R Z7117 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z774,Z3603,Z774,Z774⟩,⟨(R u27 Z1565 27),Z4576,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2379,Z5670,Z2379,Z2379⟩,⟨(R Z2907 u88 88),Z7297,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z3136 121),(R Z7502 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u27 Z954 27),Z3828,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1846 108),Z5081,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2582,(R Z6122 u88 88),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z450 65),Z3271,(R Z7682 u88 88),(R u65 Z450 65)⟩,⟨(R u8 Z1207 8),Z4148,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2086,Z5190,Z2086,Z2086⟩,⟨Z2685,(R Z6610 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R Z668 u69 69),Z3441,(R Z7816 u104 104),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),Z4388,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2270 108),Z5377,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2813,(R Z7151 u104 104),Z2813,Z2813⟩⟩,⟨⟨(R u8 Z792 8),Z3644,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1615,Z4632,Z1615,Z1615⟩,⟨Z2430,Z5691,Z2430,Z2430⟩,⟨(R u121 Z2933 121),(R Z7341 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3176,Z7528,(R u65 Z125 65)⟩,⟨(R u4 Z1008 4),Z3863,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u101 Z1890 101),Z5117,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2616,(R Z6320 u104 104),Z2616,Z2616⟩⟩,⟨⟨Z498,Z3292,(R Z7704 u94 94),Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4208,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2143 u44 44),Z5254,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u37 Z2703 37),Z7047,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z697 u6 6),Z3495,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1469 u21 21),Z4452,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2311 101),Z5409,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2856,(R Z7228 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z824 u72 72),Z3712,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R Z1656 u88 88) u94 94),Z4692,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2456 u44 44),Z5760,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u57 Z2951 57),Z7384,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R Z3207 u94 94),(R (R Z7641 u88 88) u94 94),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z3886,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1936 101),Z5151,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2649,(R (R Z6462 u88 88) u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z544 91),Z3308,(R Z7745 u104 104),(R u91 Z544 91)⟩,⟨(R Z1356 u94 94),Z4276,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2181,Z5309,Z2181,Z2181⟩,⟨Z2760,Z7079,Z2760,Z2760⟩⟩,⟨⟨Z739,Z3569,Z739,Z739⟩,⟨Z1512,Z4512,Z1512,Z1512⟩,⟨Z2350,Z5504,Z2350,Z2350⟩,⟨Z2872,Z7252,Z2872,Z2872⟩⟩,⟨⟨Z887,Z3752,Z887,Z887⟩,⟨Z1735,Z4914,Z1735,Z1735⟩,⟨(R u57 Z2490 57),Z5787,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7432 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u108 Z3098 108),(R Z7467 u104 104),(R u65 Z21 65)⟩,⟨Z927,Z3799,Z927,Z927⟩,⟨Z1817,Z5069,Z1817,Z1817⟩,⟨Z2565,Z5853,Z2565,Z2565⟩⟩,⟨⟨(R u8 Z363 8),Z3258,(R (R Z7664 u88 88) u104 104),(R u8 Z363 8)⟩,⟨Z1173,Z4108,Z1173,Z1173⟩,⟨(R u101 Z1998 101),Z5175,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2672,Z6536,Z2672,Z2672⟩⟩,⟨⟨Z618,Z3382,(R Z7804 u104 104),Z618⟩,⟨(R u91 Z1388 91),Z4352,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),Z5359,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2797,(R Z7122 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z778,Z3615,Z778,Z778⟩,⟨(R u27 Z1572 27),Z4587,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2385,Z5675,Z2385,Z2385⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7308 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z3143 121),(R Z7507 u88 88),(R u1 Z45 1)⟩,⟨(R u91 Z971 91),Z3833,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5085,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2586,(R Z6186 u88 88),Z2586,Z2586⟩⟩,⟨⟨Z472,Z3275,(R Z7687 u88 88),Z472⟩,⟨(R u8 Z1211 8),Z4164,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2106 121),Z5197,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2689,(R Z6618 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z672,Z3447,Z7849,Z672⟩,⟨(R u91 Z1421 91),Z4404,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2274 108),Z5383,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2829,Z7164,Z2829,Z2829⟩⟩,⟨⟨Z796,Z3663,Z796,Z796⟩,⟨Z1626,Z4648,Z1626,Z1626⟩,⟨Z2434,Z5706,Z2434,Z2434⟩,⟨(R u121 Z2939 121),(R Z7347 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3181,(R Z7541 u104 104),(R u65 Z130 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z3873,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u101 Z1895 101),Z5128,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2623,(R Z6358 u94 94),Z2623,Z2623⟩⟩,⟨⟨Z505,Z3296,(R (R Z7709 u94 94) u104 104),Z505⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4228,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2148,Z5275,Z2148,Z2148⟩,⟨(R u101 Z2732 101),(R Z7057 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u70 Z702 70),Z3512,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u85 Z1493 85),Z4464,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2320 101),Z5415,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2860,(R Z7233 u88 88),Z2860,Z2860⟩⟩,⟨⟨(R Z828 u72 72),Z3718,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4708,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2461 u44 44),Z5770,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u57 Z2955 57),(R Z7400 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3211,(R Z7646 u88 88),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z3930,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 (R u70 Z1940 70) 101),Z5155,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2653,(R Z6474 u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u91 Z554 91),Z3312,Z7763,(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),Z4292,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2194 u44 44),Z5314,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2767,(R Z7087 u104 104),Z2767,Z2767⟩⟩,⟨⟨Z752,Z3575,Z752,Z752⟩,⟨Z1516,Z4528,Z1516,Z1516⟩,⟨Z2355,Z5550,Z2355,Z2355⟩,⟨Z2876,Z7259,Z2876,Z2876⟩⟩,⟨⟨Z897,Z3758,Z897,Z897⟩,⟨Z1759,Z4948,Z1759,Z1759⟩,⟨(R u121 Z2519 121),Z5800,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7436 u94 94) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3073 u44 44),(R Z7445 u104 104),(R u1 Z4 1)⟩,⟨Z906,Z3775,Z906,Z906⟩,⟨Z1765,Z5032,Z1765,Z1765⟩,⟨Z2547,Z5816,Z2547,Z2547⟩⟩,⟨⟨Z345,Z3232,(R Z7651 u88 88),Z345⟩,⟨Z1113,Z4064,Z1113,Z1113⟩,⟨(R u37 Z1961 37),Z5162,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2658,(R Z6486 u88 88),Z2658,Z2658⟩⟩,⟨⟨Z565,Z3317,(R Z7771 u104 104),Z565⟩,⟨(R u27 Z1374 27),Z4304,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2203 108),Z5328,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2775,(R Z7109 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z760,Z3591,Z760,Z760⟩,⟨Z1526,Z4548,Z1526,Z1526⟩,⟨Z2368,Z5613,Z2368,Z2368⟩,⟨Z2881,(R Z7270 u104 104),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3111 57),Z7478,(R u65 Z27 65)⟩,⟨Z933,Z3816,Z933,Z933⟩,⟨Z1824,Z5074,Z1824,Z1824⟩,⟨Z2573,Z5869,Z2573,Z2573⟩⟩,⟨⟨Z406,Z3264,(R Z7675 u88 88),Z406⟩,⟨(R u85 Z1190 85),Z4128,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u8 Z2029 8),Z5180,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2678,Z6556,Z2678,Z2678⟩⟩,⟨⟨Z643,Z3417,(R Z7809 u104 104),Z643⟩,⟨(R u91 Z1393 91),Z4363,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2263 108),Z5366,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2804,Z7135,Z2804,Z2804⟩⟩,⟨⟨Z784,Z3632,Z784,Z784⟩,⟨(R u91 Z1590 91),Z4604,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2403,Z5680,Z2403,Z2403⟩,⟨(R u57 Z2923 57),(R Z7333 u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3160,(R Z7512 u94 94),(R u65 Z70 65)⟩,⟨(R u91 Z982 91),Z3841,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z5093,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2591,(R Z6264 u104 104),Z2591,Z2591⟩⟩,⟨⟨Z482,Z3280,(R Z7695 u94 94),Z482⟩,⟨Z1216,Z4180,Z1216,Z1216⟩,⟨Z2124,Z5206,Z2124,Z2124⟩,⟨Z2694,(R Z6626 u104 104),Z2694,Z2694⟩⟩,⟨⟨Z681,Z3464,Z681,Z681⟩,⟨(R u91 Z1426 91),Z4424,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2284 37),Z5401,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2841,(R Z7194 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z809,Z3689,Z809,Z809⟩,⟨Z1631,Z4667,Z1631,Z1631⟩,⟨Z2443,Z5737,Z2443,Z2443⟩,⟨(R u121 Z2944 121),(R Z7362 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3187,(R (R Z7633 u88 88) u94 94),(R u8 (R u4 Z159 4) 8)⟩,⟨(R (R Z1041 u68 68) u88 88),Z3879,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5135,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2641,(R Z6372 u104 104),Z2641,Z2641⟩⟩,⟨⟨Z510,Z3301,(R Z7733 u104 104),Z510⟩,⟨Z1329,Z4248,Z1329,Z1329⟩,⟨(R u108 Z2157 108),Z5290,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7070 u88 88),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u70 Z715 70),Z3542,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1504,Z4484,Z1504,Z1504⟩,⟨Z2336,Z5447,Z2336,Z2336⟩,⟨Z2865,(R Z7238 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z859 65),Z3742,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4716,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2468 108),Z5776,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u121 Z2976 121),(R Z7424 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3077 u44 44),Z7452,(R u1 Z12 1)⟩,⟨Z914,Z3783,Z914,Z914⟩,⟨Z1791,Z5057,Z1791,Z1791⟩,⟨Z2557,Z5841,Z2557,Z2557⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3239,(R Z7656 u88 88),(R (R Z350 u69 69) u72 72)⟩,⟨(R u70 Z1140 70),Z4080,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u37 Z1971 37),Z5166,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2662,(R Z6495 u94 94),Z2662,Z2662⟩⟩,⟨⟨Z592,Z3331,(R Z7775 u104 104),Z592⟩,⟨(R u91 Z1380 91),Z4324,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2251 108),Z5345,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2779,(R Z7114 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z771,Z3598,Z771,Z771⟩,⟨(R u27 Z1559 27),Z4564,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2376,Z5649,Z2376,Z2376⟩,⟨Z2887,Z7283,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3118 57),Z7486,(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z941 27),Z3822,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u4 Z1831 4),Z5078,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2579,Z6110,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z434 65),Z3268,(R Z7679 u88 88),(R u65 Z434 65)⟩,⟨Z1202,Z4139,Z1202,Z1202⟩,⟨(R u57 Z2067 57),Z5187,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2682,Z6584,Z2682,Z2682⟩⟩,⟨⟨Z660,Z3433,(R Z7813 u104 104),Z660⟩,⟨(R u27 Z1397 27),Z4376,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2267 108),Z5372,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2808,(R Z7148 u104 104),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z788 8),Z3639,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1597 91),Z4620,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2418,Z5688,Z2418,Z2418⟩,⟨(R u121 Z2930 121),(R Z7338 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3173,(R Z7523 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z1001 4),Z3860,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1885 37),Z5109,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2598,(R Z6317 u104 104),Z2598,Z2598⟩⟩,⟨⟨Z488,Z3284,(R Z7700 u94 94),Z488⟩,⟨(R u8 Z1220 8),Z4196,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2139 u44 44),Z5249,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2698,(R Z7041 u88 88),Z2698,Z2698⟩⟩,⟨⟨Z690,Z3489,Z690,Z690⟩,⟨(R u91 Z1430 91),Z4440,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2304 101),Z5405,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2853,Z7209,Z2853,Z2853⟩⟩,⟨⟨Z816,Z3694,Z816,Z816⟩,⟨(R (R Z1653 u88 88) u94 94),Z4680,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2450,Z5750,Z2450,Z2450⟩,⟨(R u57 Z2948 57),(R Z7374 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3198,(R (R Z7638 u88 88) u94 94),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1077 85),Z3883,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1910 37),Z5146,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2646,(R (R Z6452 u88 88) u94 94),Z2646,Z2646⟩⟩,⟨⟨(R u27 Z522 27),Z3305,(R Z7742 u104 104),(R u27 Z522 27)⟩,⟨Z1353,Z4264,Z1353,Z1353⟩,⟨Z2161,Z5301,Z2161,Z2161⟩,⟨Z2754,(R Z7074 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z728,Z3564,Z728,Z728⟩,⟨Z1509,Z4500,Z1509,Z1509⟩,⟨Z2345,Z5479,Z2345,Z2345⟩,⟨Z2869,Z7248,Z2869,Z2869⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3747,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1732,Z4728,Z1732,Z1732⟩,⟨Z2477,Z5782,Z2477,Z2477⟩,⟨(R u121 Z2980 121),(R Z7429 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u108 Z3095 108),(R Z7464 u104 104),(R u1 Z17 1)⟩,⟨Z924,Z3789,Z924,Z924⟩,⟨Z1813,Z5065,Z1813,Z1813⟩,⟨Z2562,Z5849,Z2562,Z2562⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3247,(R (R Z7661 u88 88) u104 104),(R u8 (R u4 Z360 4) 8)⟩,⟨(R Z1169 u21 21),Z4096,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1995 101),Z5171,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2666,(R (R Z6501 u94 94) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u108 Z604 108),Z3352,Z7794,(R u108 Z604 108)⟩,⟨(R u91 Z1384 91),Z4336,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2255 108),Z5352,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2792,(R Z7118 u94 94),Z2792,Z2792⟩⟩,⟨⟨Z775,Z3604,Z775,Z775⟩,⟨(R u27 Z1566 27),Z4580,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2380,Z5671,Z2380,Z2380⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7299 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z3137 121),(R Z7503 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z964 91),Z3829,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1847,Z5082,Z1847,Z1847⟩,⟨Z2583,(R Z6124 u88 88),Z2583,Z2583⟩⟩,⟨⟨Z455,Z3272,(R Z7683 u88 88),Z455⟩,⟨Z1208,Z4152,Z1208,Z1208⟩,⟨(R u121 Z2093 121),Z5191,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2686,(R Z6612 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R Z669 u69 69),Z3443,(R Z7817 u104 104),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),Z4392,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2271 108),Z5378,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2815,Z7158,Z2815,Z2815⟩⟩,⟨⟨Z793,Z3645,Z793,Z793⟩,⟨Z1620,Z4636,Z1620,Z1620⟩,⟨Z2431,Z5692,Z2431,Z2431⟩,⟨(R u121 Z2934 121),(R Z7342 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3177,Z7529,(R u65 Z126 65)⟩,⟨Z1011,Z3864,Z1011,Z1011⟩,⟨(R u101 Z1891 101),Z5121,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2618,Z6332,Z2618,Z2618⟩⟩,⟨⟨Z499,Z3293,(R (R Z7706 u94 94) u104 104),Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4212,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2144 108),Z5255,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u37 Z2712 37),Z7051,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z698,Z3496,Z698,Z698⟩,⟨Z1470,Z4456,Z1470,Z1470⟩,⟨(R u101 Z2313 101),Z5412,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2857,(R Z7229 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R Z825 u72 72),Z3713,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1657 u88 88),Z4696,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2457 u44 44),Z5764,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u57 Z2952 57),Z7385,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z295 u69 69) 70) u72 72),(R Z3208 u94 94),(R (R Z7642 u88 88) u94 94),(R (R u70 (R Z295 u69 69) 70) u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z3891,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1937 101),Z5152,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2650,(R (R Z6464 u88 88) u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z546 91),Z3309,(R Z7746 u104 104),(R u91 Z546 91)⟩,⟨Z1357,Z4280,Z1357,Z1357⟩,⟨Z2188,Z5310,Z2188,Z2188⟩,⟨Z2762,Z7080,Z2762,Z2762⟩⟩,⟨⟨Z747,Z3570,Z747,Z747⟩,⟨Z1513,Z4516,Z1513,Z1513⟩,⟨Z2351,Z5508,Z2351,Z2351⟩,⟨Z2873,Z7253,Z2873,Z2873⟩⟩,⟨⟨Z888,Z3754,Z888,Z888⟩,⟨Z1736,Z4917,Z1736,Z1736⟩,⟨(R u57 Z2493 57),Z5788,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7433 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3100,Z7474,(R u65 Z22 65)⟩,⟨Z928,Z3810,Z928,Z928⟩,⟨Z1818,Z5070,Z1818,Z1818⟩,⟨Z2567,Z5854,Z2567,Z2567⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3259,(R (R Z7665 u88 88) u104 104),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u85 Z1186 85),Z4112,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1999 101),Z5176,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2674,(R Z6537 u104 104),Z2674,Z2674⟩⟩,⟨⟨Z621,Z3384,(R Z7805 u104 104),Z621⟩,⟨(R u91 Z1389 91),Z4353,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2259 108),Z5360,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2800,(R Z7123 u94 94),Z2800,Z2800⟩⟩,⟨⟨(R u8 Z779 8),Z3616,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u91 Z1580 91),Z4588,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2388,Z5676,Z2388,Z2388⟩,⟨(R u57 Z2915 57),(R Z7309 u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3144 121),(R Z7508 u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z973 91),Z3835,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1873 37),Z5086,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2587,(R Z6202 u104 104),Z2587,Z2587⟩⟩,⟨⟨Z475,Z3276,(R Z7688 u94 94),Z475⟩,⟨Z1212,Z4168,Z1212,Z1212⟩,⟨(R u121 Z2109 121),Z5199,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2690,(R Z6619 u104 104),Z2690,Z2690⟩⟩,⟨⟨Z674,Z3449,Z674,Z674⟩,⟨(R u91 Z1422 91),Z4408,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2275 108),Z5388,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2830,Z7170,Z2830,Z2830⟩⟩,⟨⟨(R u8 Z797 8),Z3665,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1627,Z4652,Z1627,Z1627⟩,⟨Z2435,Z5716,Z2435,Z2435⟩,⟨(R u121 Z2940 121),(R Z7349 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3182,(R Z7542 u104 104),(R Z139 u68 68)⟩,⟨(R Z1037 u88 88),Z3874,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1896 101),Z5129,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2626,Z6361,Z2626,Z2626⟩⟩,⟨⟨Z506,Z3297,(R (R Z7710 u94 94) u104 104),Z506⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4232,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2150,Z5276,Z2150,Z2150⟩,⟨(R u101 Z2734 101),(R Z7060 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u70 Z706 70),Z3515,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1496 u94 94),Z4468,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z2322 101),Z5417,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2861,(R Z7234 u88 88),Z2861,Z2861⟩⟩,⟨⟨(R Z829 u72 72),Z3719,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4711,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2462 108),Z5772,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u57 Z2956 57),Z7401,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z300,Z3213,(R Z7647 u88 88),Z300⟩,⟨Z1095,Z3966,Z1095,Z1095⟩,⟨(R u101 (R u70 Z1941 70) 101),Z5156,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2654,(R Z6476 u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u91 Z555 91),Z3313,Z7765,(R u91 Z555 91)⟩,⟨(R u27 Z1365 27),Z4296,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2195 u44 44),Z5315,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2768,Z7090,Z2768,Z2768⟩⟩,⟨⟨Z754,Z3577,Z754,Z754⟩,⟨Z1518,Z4532,Z1518,Z1518⟩,⟨Z2361,Z5573,Z2361,Z2361⟩,⟨Z2877,Z7261,Z2877,Z2877⟩⟩,⟨⟨Z898,Z3760,Z898,Z898⟩,⟨Z1760,Z4987,Z1760,Z1760⟩,⟨(R u121 Z2529 121),Z5805,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7438 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3074,Z7447,(R u1 Z5 1)⟩,⟨Z908,Z3776,Z908,Z908⟩,⟨Z1773,Z5038,Z1773,Z1773⟩,⟨Z2548,Z5821,Z2548,Z2548⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3233,(R (R Z7652 u88 88) u104 104),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 (R u70 Z1127 70) 85),Z4068,(R u85 (R u70 Z1127 70) 85),(R u85 (R u70 Z1127 70) 85)⟩,⟨(R u37 Z1962 37),Z5163,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2659,(R Z6488 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z576 4),Z3321,(R Z7772 u104 104),(R u4 Z576 4)⟩,⟨(R u27 Z1377 27),Z4308,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2205 108),Z5340,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2776,(R (R Z7110 u88 88) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z765,Z3593,Z765,Z765⟩,⟨Z1553,Z4552,Z1553,Z1553⟩,⟨Z2369,Z5616,Z2369,Z2369⟩,⟨Z2884,(R Z7271 u104 104),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z3112 57),Z7480,(R u65 Z31 65)⟩,⟨Z934,Z3817,Z934,Z934⟩,⟨(R u4 Z1825 4),Z5075,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2574,Z5870,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z411 1),Z3265,(R Z7676 u88 88),(R u1 Z411 1)⟩,⟨Z1193,Z4129,Z1193,Z1193⟩,⟨(R u8 Z2030 8),Z5181,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2679,Z6564,Z2679,Z2679⟩⟩,⟨⟨Z644,Z3418,(R Z7810 u104 104),Z644⟩,⟨Z1394,Z4364,Z1394,Z1394⟩,⟨(R u108 Z2264 108),Z5369,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2805,(R Z7137 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z785 8),Z3633,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1591 91),Z4608,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2404,Z5683,Z2404,Z2404⟩,⟨(R u57 Z2924 57),(R Z7334 u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3166,(R (R Z7514 u94 94) u104 104),(R u65 Z71 65)⟩,⟨Z985,Z3854,Z985,Z985⟩,⟨(R u37 Z1881 37),Z5100,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2592,Z6288,Z2592,Z2592⟩⟩,⟨⟨Z483,Z3281,(R Z7696 u94 94),Z483⟩,⟨(R u8 Z1217 8),Z4184,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2134,Z5219,Z2134,Z2134⟩,⟨Z2695,Z6692,Z2695,Z2695⟩⟩,⟨⟨Z683,Z3465,Z683,Z683⟩,⟨(R u91 Z1427 91),Z4428,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2285 37),Z5402,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2842,(R Z7203 u88 88),Z2842,Z2842⟩⟩,⟨⟨Z810,Z3690,Z810,Z810⟩,⟨Z1632,Z4668,Z1632,Z1632⟩,⟨Z2444,Z5747,Z2444,Z2444⟩,⟨(R u121 Z2945 121),(R Z7371 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3192,(R (R Z7634 u88 88) u94 94),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u85 Z1069 85),Z3880,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1906 37),Z5136,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2642,(R (R Z6449 u88 88) u94 94),Z2642,Z2642⟩⟩,⟨⟨Z511,Z3302,Z7737,Z511⟩,⟨Z1330,Z4252,Z1330,Z1330⟩,⟨(R u108 Z2158 108),Z5292,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7071 u94 94),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z720 u94 94),Z3543,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1506,Z4488,Z1506,Z1506⟩,⟨Z2340,Z5457,Z2340,Z2340⟩,⟨Z2866,(R Z7239 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3743,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4719,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2471,Z5778,Z2471,Z2471⟩,⟨(R u121 Z2977 121),(R Z7425 u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u108 Z3090 108),(R Z7453 u104 104),(R u1 Z13 1)⟩,⟨Z920,Z3784,Z920,Z920⟩,⟨Z1799,Z5061,Z1799,Z1799⟩,⟨Z2558,Z5843,Z2558,Z2558⟩⟩,⟨⟨(R Z352 u69 69),Z3240,(R Z7657 u88 88),(R Z352 u69 69)⟩,⟨Z1148,Z4084,Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z5168,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2663,(R Z6496 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u108 Z595 108),Z3337,Z7788,(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),Z4328,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2252 108),Z5348,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2780,(R Z7115 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z772,Z3599,Z772,Z772⟩,⟨(R u27 Z1560 27),Z4568,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2377,Z5666,Z2377,Z2377⟩,⟨Z2890,Z7293,Z2890,Z2890⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z3123 57),Z7488,Z35⟩,⟨(R u27 Z945 27),Z3823,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u4 Z1834 4),Z5079,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2580,Z6112,Z2580,Z2580⟩⟩,⟨⟨(R u65 Z437 65),Z3269,(R Z7680 u88 88),(R u65 Z437 65)⟩,⟨Z1203,Z4140,Z1203,Z1203⟩,⟨(R u57 Z2070 57),Z5188,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2683,(R Z6606 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R Z665 u69 69),Z3437,(R Z7814 u104 104),(R Z665 u69 69)⟩,⟨(R u27 Z1398 27),Z4380,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2268 108),Z5375,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2811,(R Z7149 u104 104),Z2811,Z2811⟩⟩,⟨⟨Z789,Z3641,Z789,Z789⟩,⟨(R u91 Z1598 91),Z4624,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2427,Z5689,Z2427,Z2427⟩,⟨(R u121 Z2931 121),(R Z7339 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3174,Z7525,(R u1 Z101 1)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,⟨(R u37 Z1888 37),Z5112,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2600,(R Z6318 u104 104),Z2600,Z2600⟩⟩,⟨⟨Z495,Z3288,(R Z7702 u94 94),Z495⟩,⟨(R u8 Z1221 8),Z4200,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2140 u44 44),Z5250,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2699,(R Z7042 u94 94),Z2699,Z2699⟩⟩,⟨⟨Z694,Z3491,Z694,Z694⟩,⟨Z1446,Z4444,Z1446,Z1446⟩,⟨(R u101 Z2307 101),Z5406,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2854,Z7212,Z2854,Z2854⟩⟩,⟨⟨Z819,Z3701,Z819,Z819⟩,⟨(R (R Z1654 u88 88) u94 94),Z4684,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2451,Z5751,Z2451,Z2451⟩,⟨(R u57 Z2949 57),(R Z7375 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3201,(R (R Z7639 u88 88) u94 94),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1079 85),Z3884,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1911 37),Z5148,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2647,(R Z6454 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u27 Z531 27),Z3306,(R Z7743 u104 104),(R u27 Z531 27)⟩,⟨(R Z1354 u94 94),Z4268,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2168,Z5307,Z2168,Z2168⟩,⟨Z2755,Z7076,Z2755,Z2755⟩⟩,⟨⟨Z731,Z3566,Z731,Z731⟩,⟨Z1510,Z4504,Z1510,Z1510⟩,⟨Z2346,Z5492,Z2346,Z2346⟩,⟨Z2870,(R Z7249 u104 104),Z2870,Z2870⟩⟩,⟨⟨Z883,Z3749,Z883,Z883⟩,⟨Z1733,Z4731,Z1733,Z1733⟩,⟨(R u108 Z2480 108),Z5783,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R u121 Z2981 121),(R Z7430 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3096,(R Z7465 u104 104),(R u1 Z18 1)⟩,⟨Z925,Z3791,Z925,Z925⟩,⟨Z1814,Z5066,Z1814,Z1814⟩,⟨Z2563,Z5850,Z2563,Z2563⟩⟩,⟨⟨(R u8 Z361 8),Z3251,(R (R Z7662 u88 88) u104 104),(R u8 Z361 8)⟩,⟨(R Z1170 u21 21),Z4100,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),Z5172,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2667,(R (R Z6503 u94 94) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u108 Z610 108),Z3353,Z7795,(R u108 Z610 108)⟩,⟨(R u91 Z1385 91),Z4340,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2256 108),Z5354,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2793,(R Z7119 u94 94),Z2793,Z2793⟩⟩,⟨⟨Z776,Z3613,Z776,Z776⟩,⟨(R u27 Z1570 27),Z4584,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2381,Z5673,Z2381,Z2381⟩,⟨(R (R Z2909 u88 88) u104 104),Z7303,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z3138 121),(R (R Z7504 u88 88) u104 104),(R u1 Z43 1)⟩,⟨(R u91 Z967 91),Z3830,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1852 108),Z5083,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2584,(R Z6138 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z459,Z3273,(R Z7685 u88 88),Z459⟩,⟨(R u8 Z1209 8),Z4156,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2096 121),Z5192,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2687,(R Z6614 u104 104),Z2687,Z2687⟩⟩,⟨⟨(R Z670 u69 69),Z3445,Z7836,(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),Z4396,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2272 108),Z5379,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2824,Z7161,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z794 8),Z3649,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1621,Z4640,Z1621,Z1621⟩,⟨Z2432,Z5702,Z2432,Z2432⟩,⟨(R u121 Z2935 121),(R Z7343 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3178,(R Z7531 u104 104),(R u65 Z127 65)⟩,⟨Z1019,Z3866,Z1019,Z1019⟩,⟨(R u101 Z1892 101),Z5123,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2619,Z6344,Z2619,Z2619⟩⟩,⟨⟨Z501,Z3294,(R (R Z7707 u94 94) u104 104),Z501⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4216,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2145 108),Z5256,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u37 Z2714 37),Z7053,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u70 Z699 70),Z3508,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R Z1473 u21 21),Z4460,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2316 101),Z5413,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2858,(R (R Z7230 u88 88) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z826,Z3715,Z826,Z826⟩,⟨(R (R Z1658 u88 88) u94 94),Z4700,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R Z2458 u44 44),Z5767,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u57 Z2953 57),Z7386,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u72 72),(R Z3209 u94 94),(R Z7643 u88 88),(R (R u70 (R Z296 u69 69) 70) u72 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z3898,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z5153,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2651,(R Z6470 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z548 91),Z3310,(R Z7747 u104 104),(R u91 Z548 91)⟩,⟨(R Z1358 u94 94),Z4284,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2191 u44 44),Z5311,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2764,Z7081,Z2764,Z2764⟩⟩,⟨⟨Z748,Z3572,Z748,Z748⟩,⟨Z1514,Z4520,Z1514,Z1514⟩,⟨Z2353,Z5525,Z2353,Z2353⟩,⟨Z2874,Z7254,Z2874,Z2874⟩⟩,⟨⟨Z894,Z3756,Z894,Z894⟩,⟨Z1737,Z4937,Z1737,Z1737⟩,⟨(R u57 Z2499 57),Z5796,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7434 u94 94),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3105,Z7475,(R u65 Z23 65)⟩,⟨Z930,Z3811,Z930,Z930⟩,⟨Z1819,Z5071,Z1819,Z1819⟩,⟨Z2568,Z5857,Z2568,Z2568⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3260,(R (R Z7666 u88 88) u104 104),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u85 Z1187 85),Z4116,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z2000 101),Z5177,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2675,(R Z6538 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z631,Z3412,(R Z7806 u104 104),Z631⟩,⟨(R u91 Z1390 91),Z4355,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),Z5361,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2801,(R Z7126 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z780,Z3618,Z780,Z780⟩,⟨(R u91 Z1584 91),Z4592,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2389,Z5677,Z2389,Z2389⟩,⟨(R u57 Z2916 57),(R Z7312 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3150 121),(R Z7509 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z977 91),Z3837,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1876 37),Z5087,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2588,(R Z6204 u104 104),Z2588,Z2588⟩⟩,⟨⟨Z478,Z3277,(R (R Z7689 u94 94) u104 104),Z478⟩,⟨(R u8 Z1213 8),Z4172,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2112,Z5201,Z2112,Z2112⟩,⟨Z2691,(R Z6620 u104 104),Z2691,Z2691⟩⟩,⟨⟨Z675,Z3452,Z675,Z675⟩,⟨(R u91 Z1423 91),Z4412,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2276,Z5393,Z2276,Z2276⟩,⟨Z2831,(R Z7176 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z804,Z3666,Z804,Z804⟩,⟨Z1628,Z4656,Z1628,Z1628⟩,⟨Z2437,Z5734,Z2437,Z2437⟩,⟨(R u121 Z2941 121),(R Z7351 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3183,(R Z7543 u104 104),(R u8 (R u4 Z147 4) 8)⟩,⟨(R (R Z1038 u68 68) u88 88),Z3875,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z1898 101),Z5131,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2630,Z6364,Z2630,Z2630⟩⟩,⟨⟨Z507,Z3298,(R (R Z7711 u94 94) u104 104),Z507⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4236,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2154 108),Z5278,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7062,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u70 Z708 70),Z3536,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1501,Z4472,Z1501,Z1501⟩,⟨Z2329,Z5432,Z2329,Z2329⟩,⟨Z2862,(R Z7235 u88 88),Z2862,Z2862⟩⟩,⟨⟨Z830,Z3722,Z830,Z830⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4712,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2464,Z5773,Z2464,Z2464⟩,⟨(R u121 Z2973 121),(R Z7403 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3219,(R Z7648 u88 88),(R u8 Z308 8)⟩,⟨Z1106,Z4052,Z1106,Z1106⟩,⟨Z1958,Z5158,Z1958,Z1958⟩,⟨Z2655,(R Z6478 u88 88),Z2655,Z2655⟩⟩,⟨⟨(R u91 Z557 91),Z3314,Z7766,(R u91 Z557 91)⟩,⟨(R u27 Z1367 27),Z4297,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2197 108),Z5317,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2770,Z7092,Z2770,Z2770⟩⟩,⟨⟨Z755,Z3578,Z755,Z755⟩,⟨Z1519,Z4536,Z1519,Z1519⟩,⟨Z2362,Z5601,Z2362,Z2362⟩,⟨Z2878,(R Z7266 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z901,Z3762,Z901,Z901⟩,⟨Z1761,Z4988,Z1761,Z1761⟩,⟨Z2537,Z5812,Z2537,Z2537⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7440 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3075 u44 44),Z7449,(R u1 Z6 1)⟩,⟨Z909,Z3780,Z909,Z909⟩,⟨Z1787,Z5052,Z1787,Z1787⟩,⟨Z2553,Z5829,Z2553,Z2553⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3234,(R Z7654 u88 88),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z4072,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z1969 37),Z5164,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2660,(R Z6493 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z579 4),Z3326,(R Z7773 u104 104),(R u4 Z579 4)⟩,⟨(R u91 Z1378 91),Z4312,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2222,Z5341,Z2222,Z2222⟩,⟨Z2777,(R Z7112 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z768,Z3595,Z768,Z768⟩,⟨(R u27 Z1554 27),Z4556,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2371,Z5636,Z2371,Z2371⟩,⟨Z2885,Z7278,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z3116 57),Z7481,(R u65 Z32 65)⟩,⟨Z935,Z3818,Z935,Z935⟩,⟨(R u4 Z1828 4),Z5076,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2577,Z5871,Z2577,Z2577⟩⟩,⟨⟨(R u1 Z415 1),Z3266,(R Z7677 u88 88),(R u1 Z415 1)⟩,⟨Z1194,Z4132,Z1194,Z1194⟩,⟨(R u8 Z2031 8),Z5182,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2680,(R Z6570 u104 104),Z2680,Z2680⟩⟩,⟨⟨Z647,Z3420,(R Z7811 u104 104),Z647⟩,⟨(R u27 Z1395 27),Z4368,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2265 108),Z5370,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2806,(R Z7146 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z786 8),Z3635,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1592 91),Z4612,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,Z5686,Z2406,Z2406⟩,⟨(R u57 Z2926 57),(R (R Z7335 u88 88) u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z88,Z3169,(R Z7516 u94 94),Z88⟩,⟨Z989,Z3858,Z989,Z989⟩,⟨(R u37 Z1882 37),Z5106,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2593,(R Z6302 u88 88),Z2593,Z2593⟩⟩,⟨⟨Z484,Z3282,(R (R Z7697 u94 94) u104 104),Z484⟩,⟨(R u8 Z1218 8),Z4188,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2135,Z5220,Z2135,Z2135⟩,⟨Z2696,Z7037,Z2696,Z2696⟩⟩,⟨⟨Z684,Z3467,Z684,Z684⟩,⟨(R u91 Z1428 91),Z4432,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2291 37),Z5403,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2847,Z7205,Z2847,Z2847⟩⟩,⟨⟨Z813,Z3691,Z813,Z813⟩,⟨Z1642,Z4672,Z1642,Z1642⟩,⟨Z2445,Z5748,Z2445,Z2445⟩,⟨Z2946,(R Z7372 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3195,(R (R (R Z7635 u88 88) u94 94) u104 104),(R u4 Z161 4)⟩,⟨(R u85 Z1070 85),Z3881,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1907 37),Z5137,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2644,(R (R Z6450 u88 88) u94 94),Z2644,Z2644⟩⟩,⟨⟨Z512,Z3303,Z7738,Z512⟩,⟨Z1331,Z4256,Z1331,Z1331⟩,⟨(R u108 Z2159 108),Z5296,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7072,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z724,Z3546,Z724,Z724⟩,⟨Z1507,Z4492,Z1507,Z1507⟩,⟨Z2341,Z5472,Z2341,Z2341⟩,⟨Z2867,(R (R Z7240 u94 94) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z866 65),Z3745,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,Z4720,Z1712,Z1712⟩,⟨(R u108 Z2473 108),Z5779,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u121 Z2978 121),(R (R Z7426 u88 88) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u108 Z3092 108),(R Z7462 u104 104),(R u1 Z15 1)⟩,⟨Z921,Z3786,Z921,Z921⟩,⟨Z1801,Z5063,Z1801,Z1801⟩,⟨Z2559,Z5847,Z2559,Z2559⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3241,(R Z7658 u88 88),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1155,Z4088,Z1155,Z1155⟩,⟨(R u37 Z1973 37),Z5169,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2664,(R Z6498 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u108 Z598 108),Z3339,Z7789,(R u108 Z598 108)⟩,⟨(R u91 Z1382 91),Z4329,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2253 108),Z5349,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2781,(R Z7116 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z773,Z3602,Z773,Z773⟩,⟨(R u27 Z1564 27),Z4572,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2378,Z5668,Z2378,Z2378⟩,⟨Z2896,(R Z7295 u88 88),Z2896,Z2896⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z3132 121),(R (R Z7501 u88 88) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u27 Z951 27),Z3824,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u4 Z1837 4),Z5080,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,(R Z6121 u88 88),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z441 65),Z3270,(R Z7681 u88 88),(R u65 Z441 65)⟩,⟨Z1206,Z4144,Z1206,Z1206⟩,⟨(R u57 Z2080 57),Z5189,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2684,(R Z6608 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R Z666 u69 69),Z3439,(R Z7815 u104 104),(R Z666 u69 69)⟩,⟨(R u27 Z1399 27),Z4384,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2269 108),Z5376,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2812,(R Z7150 u104 104),Z2812,Z2812⟩⟩,⟨⟨(R u8 Z791 8),Z3642,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1606,Z4628,Z1606,Z1606⟩,⟨Z2429,Z5690,Z2429,Z2429⟩,⟨(R u121 Z2932 121),(R Z7340 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3175,Z7526,(R u1 Z103 1)⟩,⟨(R u4 Z1005 4),Z3862,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1889 101),Z5113,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2615,(R Z6319 u104 104),Z2615,Z2615⟩⟩,⟨⟨Z497,Z3291,(R Z7703 u94 94),Z497⟩,⟨Z1223,Z4204,Z1223,Z1223⟩,⟨(R Z2141 u44 44),Z5251,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2700,(R Z7045 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R Z695 u6 6),Z3493,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1447,Z4448,Z1447,Z1447⟩,⟨(R u101 Z2310 101),Z5408,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2855,(R (R Z7227 u88 88) u94 94),Z2855,Z2855⟩⟩,⟨⟨Z822,Z3708,Z822,Z822⟩,⟨(R Z1655 u94 94),Z4688,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2455,Z5752,Z2455,Z2455⟩,⟨(R u57 Z2950 57),(R Z7376 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),(R Z3206 u94 94),(R (R Z7640 u88 88) u94 94),(R u70 Z293 70)⟩,⟨(R u85 Z1083 85),Z3885,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1913 37),Z5150,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2648,(R Z6456 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u91 Z541 91),Z3307,(R Z7744 u104 104),(R u91 Z541 91)⟩,⟨(R Z1355 u94 94),Z4272,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2170,Z5308,Z2170,Z2170⟩,⟨Z2758,Z7078,Z2758,Z2758⟩⟩,⟨⟨Z737,Z3568,Z737,Z737⟩,⟨Z1511,Z4508,Z1511,Z1511⟩,⟨Z2348,Z5495,Z2348,Z2348⟩,⟨Z2871,Z7251,Z2871,Z2871⟩⟩,⟨⟨Z885,Z3750,Z885,Z885⟩,⟨Z1734,Z4732,Z1734,Z1734⟩,⟨(R Z2485 u104 104),Z5785,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u121 Z2982 121),(R Z7431 u88 88),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u108 Z3097 108),(R Z7466 u104 104),(R u65 Z19 65)⟩,⟨Z926,Z3792,Z926,Z926⟩,⟨Z1815,Z5067,Z1815,Z1815⟩,⟨Z2564,Z5851,Z2564,Z2564⟩⟩,⟨⟨(R u8 Z362 8),Z3257,(R (R Z7663 u88 88) u104 104),(R u8 Z362 8)⟩,⟨(R Z1172 u21 21),Z4104,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1997 101),Z5174,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2670,(R Z6528 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R Z612 u68 68),Z3359,(R Z7803 u104 104),(R Z612 u68 68)⟩,⟨(R u91 Z1387 91),Z4348,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),Z5356,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z2794,(R (R Z7120 u94 94) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z777,Z3614,Z777,Z777⟩,⟨(R u27 Z1571 27),Z4585,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2382,Z5674,Z2382,Z2382⟩,⟨(R (R Z2910 u88 88) u104 104),Z7304,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z3142 121),(R Z7506 u88 88),(R u1 Z44 1)⟩,⟨(R u91 Z970 91),Z3832,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1858 108),Z5084,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2585,(R Z6140 u104 104),Z2585,Z2585⟩⟩,⟨⟨Z471,Z3274,(R Z7686 u88 88),Z471⟩,⟨Z1210,Z4160,Z1210,Z1210⟩,⟨(R u121 Z2102 121),Z5196,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2688,(R Z6617 u104 104),Z2688,Z2688⟩⟩,⟨⟨Z671,Z3446,Z7845,Z671⟩,⟨(R u27 Z1404 27),Z4400,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2273 108),Z5381,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2827,Z7162,Z2827,Z2827⟩⟩,⟨⟨(R u8 Z795 8),Z3661,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1622,Z4644,Z1622,Z1622⟩,⟨Z2433,Z5705,Z2433,Z2433⟩,⟨(R u121 Z2936 121),(R (R Z7345 u94 94) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3180,(R Z7540 u104 104),(R u65 Z129 65)⟩,⟨Z1030,Z3868,Z1030,Z1030⟩,⟨(R u101 Z1894 101),Z5125,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2621,(R Z6354 u88 88),Z2621,Z2621⟩⟩,⟨⟨Z504,Z3295,(R (R Z7708 u94 94) u104 104),Z504⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4220,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2147 108),Z5257,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u101 Z2729 101),(R Z7056 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z701,Z3509,Z701,Z701⟩,⟨(R u85 Z1487 85),Z4463,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2317 101),Z5414,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2859,(R Z7232 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z827 u72 72),Z3716,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1659,Z4704,Z1659,Z1659⟩,⟨(R Z2460 u44 44),Z5768,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7399 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u72 72),(R Z3210 u94 94),(R (R Z7644 u88 88) u104 104),(R (R u70 (R Z297 u69 69) 70) u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z3910,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z5154,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2652,(R Z6472 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u91 Z550 91),Z3311,Z7756,(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),Z4288,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2193 u44 44),Z5312,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2766,(R Z7083 u88 88),Z2766,Z2766⟩⟩,⟨⟨Z749,Z3574,Z749,Z749⟩,⟨Z1515,Z4524,Z1515,Z1515⟩,⟨Z2354,Z5529,Z2354,Z2354⟩,⟨Z2875,(R Z7257 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z896,Z3757,Z896,Z896⟩,⟨Z1750,Z4946,Z1750,Z1750⟩,⟨(R u121 Z2516 121),Z5799,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7435 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3106 57),Z7476,(R u65 Z25 65)⟩,⟨Z931,Z3813,Z931,Z931⟩,⟨Z1821,Z5072,Z1821,Z1821⟩,⟨Z2570,Z5863,Z2570,Z2570⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3262,(R Z7673 u88 88),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u85 Z1188 85),Z4120,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u8 Z2021 8),Z5178,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2676,(R Z6539 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z640,Z3413,(R Z7807 u104 104),Z640⟩,⟨(R u91 Z1391 91),Z4356,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2261 108),Z5362,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2802,(R Z7129 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u8 Z782 8),Z3619,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1585 91),Z4596,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2392,Z5678,Z2392,Z2392⟩,⟨(R u57 Z2917 57),Z7314,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3155,(R Z7510 u88 88),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z979 91),Z3839,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1878 37),Z5089,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2589,(R Z6246 u88 88),Z2589,Z2589⟩⟩,⟨⟨Z480,Z3278,(R Z7691 u94 94),Z480⟩,⟨Z1214,Z4175,Z1214,Z1214⟩,⟨Z2117,Z5204,Z2117,Z2117⟩,⟨Z2692,(R Z6622 u104 104),Z2692,Z2692⟩⟩,⟨⟨Z677,Z3456,Z677,Z677⟩,⟨(R u91 Z1424 91),Z4416,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2278 37),Z5399,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2837,(R Z7180 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z806,Z3668,Z806,Z806⟩,⟨Z1629,Z4660,Z1629,Z1629⟩,⟨Z2438,Z5735,Z2438,Z2438⟩,⟨(R u121 Z2942 121),(R Z7354 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3184,(R Z7544 u104 104),(R u8 (R u4 Z153 4) 8)⟩,⟨(R Z1039 u68 68),Z3876,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1899 101),Z5132,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2632,(R Z6370 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z508,Z3299,(R Z7719 u94 94),Z508⟩,⟨Z1307,Z4240,Z1307,Z1307⟩,⟨(R u108 Z2155 108),Z5282,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u101 Z2738 101),Z7066,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z710,Z3539,Z710,Z710⟩,⟨Z1502,Z4476,Z1502,Z1502⟩,⟨Z2330,Z5433,Z2330,Z2330⟩,⟨Z2863,(R Z7236 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z833 1),Z3724,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4713,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2465,Z5774,Z2465,Z2465⟩,⟨(R u121 Z2974 121),Z7405,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z326,Z3220,(R Z7649 u88 88),Z326⟩,⟨Z1108,Z4056,Z1108,Z1108⟩,⟨(R u37 Z1959 37),Z5159,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2656,(R Z6482 u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u91 Z558 91),Z3315,Z7767,(R u91 Z558 91)⟩,⟨(R u27 Z1371 27),Z4299,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2198 108),Z5318,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2771,(R (R Z7107 u88 88) u94 94),Z2771,Z2771⟩⟩,⟨⟨Z758,Z3579,Z758,Z758⟩,⟨Z1520,Z4540,Z1520,Z1520⟩,⟨Z2365,Z5610,Z2365,Z2365⟩,⟨Z2879,(R Z7267 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z904,Z3763,Z904,Z904⟩,⟨Z1762,Z5008,Z1762,Z1762⟩,⟨Z2541,Z5813,Z2541,Z2541⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7441 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40801 ok40801)
