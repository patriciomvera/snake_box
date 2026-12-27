import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s26419 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 11745419427) (lf 9150548923247225389096) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745161) (lf 8117233999950018412552) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873125) (lf 15972810784) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 11543879812) (lf 7895918115857467949080) (lf 11543879812) (lf 11543879812)) (node (lf 16040583343) (lf 9298167918430513791028) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 8707863076682223829000) (lf 48934106603545) (lf 48934106603545)) (node (lf 8892402629997261095088) (lf 1071946878650351652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429708439) (lf 8265096191712208519192) (lf 14429708439) (lf 14429708439)) (node (lf 4362543157) (lf 8855446079352376918102) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 8781442889593360089100) (lf 123710025162911) (lf 123710025162911)) (node (lf 9372081034554964132026) (lf 1062946276331159600) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282651873420) (lf 8265105201110486532124) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 103366105989152) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9076870068535266394278) (lf 8191147083631627206676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326229))) (node (node (node (lf 89070240841860) (lf 3285391) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824393) (lf 8264952087519248678956) (lf 97318121824393) (lf 97318121824393)) (node (lf 876635) (lf 1062924286098145288) (lf 876635) (lf 876635)) (node (lf 69826438291503) (lf 1044943972181000224) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436088329) (lf 9371702677753190219800) (lf 5436088329) (lf 5436088329)) (node (lf 106114751783081) (lf 8486466146488078221370) (lf 106114751783081) (lf 106114751783081)) (node (lf 103971162662587912732344344) (lf 84671790792716) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1859763) (lf 120958896275516) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 8486529178191163850776) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 9298240003512342544486) (lf 12416524441) (lf 12416524441)) (node (lf 53332555800609) (lf 8707800028486463782924) (lf 53332555800609) (lf 53332555800609)) (node (lf 2089087) (lf 8191291226307494019142) (lf 2089087) (lf 2089087))) (node (node (lf 4362346525) (lf 8855211861385427648542) (lf 4362346525) (lf 4362346525)) (node (lf 12819325087) (lf 135805658841120) (lf 12819325087) (lf 12819325087)) (node (lf 62129454227529) (lf 10335027226) (lf 62129454227529) (lf 62129454227529)) (lf 3457327))) (node (node (node (lf 1351813) (lf 3219847) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 127552476479496) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 1062970465587003424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980732527781374738436) (lf 7822203197156533583896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466515) (lf 9371909865326282195008) (lf 1466515) (lf 1466515)) (node (lf 14967070875) (lf 76971719786508) (lf 14967070875) (lf 14967070875)) (node (lf 16980549845) (lf 130855843250256) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143888236565) (lf 8855193845887406506012) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738222026781) (lf 1112516660436992008) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772442787) (lf 693635708623208468) (lf 15772442787) (lf 15772442787)) (node (lf 16980517089) (lf 8560289163674697580624) (lf 16980517089) (lf 16980517089))) (node (node (lf 55528894341157) (lf 8486276985408123666472) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526449) (lf 1112503468981616688) (lf 12953526449) (lf 12953526449)) (node (lf 128108608659625) (lf 122056126218266) (lf 128108608659625) (lf 128108608659625)) (lf 3211591))) (node (node (node (lf 79791760605869319544422404) (lf 6862891440528599253016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304007577741) (lf 7084387492795500675124) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832804051) (lf 8560181037701221892104) (lf 14832804051) (lf 14832804051)) (node (lf 132507192107185) (lf 130852890460196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 9297996766251510611992) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515699) (lf 9150593976835685220424) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 96766418878476) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643491687329514818043960) (lf 8707709976285125509168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 7084360458003596869660) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 990890333708189708) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638241445) (lf 1071938082556870676) (lf 15638241445) (lf 15638241445)) (lf 3383707)) (node (node (lf 99517413499013) (lf 8412580081105698816040) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 1112519963803762768) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 846766893925957664) (lf 16846266603) (lf 16846266603)) (lf 3359063)))) (node (node (node (node (lf 155655) (lf 3211625) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 8486529186987256873000) (lf 15503515783) (lf 15503515783)) (node (lf 128107132035271) (lf 6936669400828223897608) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823917) (lf 990888681219162144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11678236806) (lf 9297870665461944008728) (lf 11678236806) (lf 11678236806)) (node (lf 3288719401) (lf 8855473082258443518004) (lf 3288719401) (lf 3288719401)) (node (lf 66526426882121) (lf 666609712812425228) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056437) (lf 103365904662576) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 9371900836136794882072) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543145) (lf 8855473100950141190230) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479638) (lf 8707709956493916209164) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675216444) (lf 8707854091473201627184) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551816850933027127318) (lf 9371954881531346681884) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9298023808193998979228) (lf 114361222430752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1908841) (lf 8117414150532183326740) (lf 1908841) (lf 1908841)) (lf 3162395))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289445) (lf 7084387488397454164012) (lf 128104984289445) (lf 128104984289445)) (node (lf 6241787981) (lf 7305649318299359805448) (lf 6241787981) (lf 6241787981)) (node (lf 132507192090855) (lf 990906273405468704) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570207763) (lf 7379472332187444281368) (lf 5570207763) (lf 5570207763)) (node (lf 132503030833321) (lf 8855473085556978401338) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376104027) (lf 693631314334793740) (lf 6376104027) (lf 6376104027)) (node (lf 8389599349) (lf 130854501072956) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769747) (lf 8855473066865280729112) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 806234502379896840) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 1044912086343942156) (lf 15101321437) (lf 15101321437)) (node (lf 17114816735) (lf 8560289158177139441734) (lf 17114816735) (lf 17114816735))) (node (node (lf 53330676293657) (lf 8855301933377975222302) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 12013928496) (lf 17114325151) (lf 17114325151)) (node (lf 57731139051561) (lf 990876586591125530) (lf 57731139051561) (lf 57731139051561)) (lf 3506485))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 9150548925446248644652) (lf 33538393350157) (lf 33538393350157)) (node (lf 16107839688) (lf 7674638242969750470664) (lf 16107839688) (lf 16107839688)) (node (lf 62129856946225) (lf 1071978764487606304) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86321931657363) (lf 7084360455804573614104) (lf 86321931657363) (lf 86321931657363)) (node (lf 103916265447589) (lf 8855464081656258527296) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 1062926485121400844) (lf 1810525) (lf 1810525)) (node (lf 16443416757) (lf 15838576728) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 6641602571436743295004) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860085) (lf 98415686189068) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930430971941) (lf 8117261028144852451348) (lf 59930430971941) (lf 59930430971941)) (node (lf 16712081601) (lf 8781713142954398154832) (lf 16712081601) (lf 16712081601))) (node (node (lf 88255274414894044227608580) (lf 7084333443002902364200) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369674953) (lf 1112518862144634928) (lf 15369674953) (lf 15369674953)) (node (lf 132506789388457) (lf 7305703371390492999706) (lf 132506789388457) (lf 132506789388457)) (lf 3342663))) (node (node (node (lf 110512261243017) (lf 8264843990133075312664) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580074636) (lf 9297996781644673400884) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16443416725) (lf 8117504215927661133832) (lf 16443416725) (lf 16443416725)) (node (lf 16175194321) (lf 8117360116132747804708) (lf 16175194321) (lf 16175194321))) (node (node (lf 7822230218758660702340) (lf 8265006119719660945432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 8855473093253559795784) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520860) (lf 9395961868) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523849851) (lf 8191246178216592326704) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386186389) (lf 9371756723147742019612) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021045) (lf 1044933529236733964) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 8191093040436098662420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326217)) (node (node (lf 8412526040113757855906) (lf 9298023796645367906344) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789254) (lf 1112518865231642718) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941613) (lf 1044925280483049504) (lf 1941613) (lf 1941613)) (lf 3178845)))) (node (node (node (node (lf 548883) (lf 3195245) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 8855473075661373751336) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 9127067656) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218402152620) (lf 1071953475719790624) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11678236806) (lf 7822176175558769311768) (lf 11678236806) (lf 11678236806)) (node (lf 3288703017) (lf 9298239976024551850036) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769429) (lf 6936642381429482881036) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056439) (lf 120958090969136) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 8855401009271242670104) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 9298240000213807661152) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 8191246158425383026700) (lf 1843297) (lf 1843297)) (node (lf 16980549869) (lf 8781650074967428808752) (lf 16980549869) (lf 16980549869))) (node (node (lf 14966579351) (lf 9371972895929856196636) (lf 14966579351) (lf 14966579351)) (node (lf 4228341807) (lf 120958292295712) (lf 4228341807) (lf 4228341807)) (node (lf 57731273498665) (lf 8191291198819703324692) (lf 57731273498665) (lf 57731273498665)) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 128105521225897) (lf 8486367059599694495788) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241755149) (lf 8191093033839028895752) (lf 6241755149) (lf 6241755149)) (node (lf 140203907735727) (lf 1071971067906097184) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 8412490000317058220056) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880044) (lf 9298276008120105762874) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8255135771) (lf 8707556834106585333772) (lf 8255135771) (lf 8255135771)) (node (lf 8389566517) (lf 127556637229126) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073885339) (lf 7895918118056491204636) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 846775145363636232) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859683) (lf 8560280119092047478796) (lf 1859683) (lf 1859683)) (node (lf 17114833121) (lf 990906273405534288) (lf 17114833121) (lf 17114833121))) (node (node (lf 11208532131) (lf 9298185920734395400222) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779568160) (lf 13960110160) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500509225) (lf 7674584209669826576410) (lf 66527500509225) (lf 66527500509225)) (lf 3522875))) (node (node (node (lf 1368199) (lf 1008923970718318603) (lf 1368199) (lf 1368199)) (node (lf 59927477723173) (lf 9298167914032467279916) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916691) (lf 8560081958509419560968) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 96768029491236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 8412526029114077249560) (lf 117108525670547) (lf 117108525670547)) (node (lf 6936804533563976614036) (lf 9150666030031676768320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105181121531399715726917660) (lf 6936714439023520940044) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974935) (lf 129757136912476) (lf 974935) (lf 974935))) (node (node (lf 51131384569883) (lf 7822194192156302082076) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 1112485874379390988) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108474425509) (lf 846758097832902676) (lf 128108474425509) (lf 128108474425509)) (node (lf 1144052860462170304) (lf 8560289170271767347292) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 99517413499043) (lf 7084360464600666636328) (lf 99517413499043) (lf 99517413499043)) (node (lf 14228717700) (lf 936857586157355078) (lf 14228717700) (lf 14228717700)) (node (lf 136904835670185) (lf 8560081968405024210970) (lf 136904835670185) (lf 136904835670185)) (lf 3260747))) (node (node (node (lf 7379454317793297612932) (lf 9150287705672744402968) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 8486367063997741006900) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151126) (lf 8781587002582412951560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507057856689) (lf 8707709969688055742500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838725143) (lf 9298023787849274884120) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 8412679184486756958292) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 130851279847436) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 936845485422542896) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 7822284264148849655836) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138605) (lf 1071955127001006092) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777123) (lf 9932832788) (lf 131407277777123) (lf 131407277777123)) (lf 3260685)) (node (node (lf 8412526040113757855876) (lf 9150485872852442087464) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729796874311) (lf 6493884492663606050824) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 12616957984) (lf 68727060930637) (lf 68727060930637)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 9372026945722454507560) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 745549) (lf 74772696530952) (lf 745549) (lf 745549)) (node (lf 1957999) (lf 1044938474622779424) (lf 1957999) (lf 1957999))) (node (node (lf 3288604685) (lf 8486258962213521129496) (lf 3288604685) (lf 3288604685)) (node (lf 7583834161) (lf 7896071256936496496698) (lf 7583834161) (lf 7583834161)) (node (lf 53332287234073) (lf 8117234002149041668108) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056419) (lf 130853695766576) (lf 2056419) (lf 2056419))) (node (node (lf 101165338640532) (lf 8486511163792654336024) (lf 101165338640532) (lf 101165338640532)) (node (lf 16711622837) (lf 9298240002412830916708) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 936825694213242892) (lf 53332690018385) (lf 53332690018385)) (node (lf 16980484285) (lf 8560181066288524214332) (lf 16980484285) (lf 16980484285))) (node (node (lf 4362346527) (lf 6862945487022662680606) (lf 4362346527) (lf 4362346527)) (node (lf 12953575611) (lf 127555362160672) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755017) (lf 1062930883168370708) (lf 66527500755017) (lf 66527500755017)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 7896107278036934131756) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7449747535) (lf 114358336749576) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788374758) (lf 129749620555808) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 29139004497941) (lf 9371720692151699734552) (lf 29139004497941) (lf 29139004497941)) (node (lf 483379) (lf 8486466149786613104704) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 792710503452639244) (lf 16846135515) (lf 16846135515)) (node (lf 16712114405) (lf 120960238452816) (lf 16712114405) (lf 16712114405))) (node (node (lf 981871590655615122) (lf 7084306414808068325404) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1126004372998078618) (lf 98415418212360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772459235) (lf 8781650055176219508748) (lf 15772459235) (lf 15772459235)) (node (lf 17114603713) (lf 1071971067906162768) (lf 17114603713) (lf 17114603713))) (node (node (lf 1351717) (lf 7084324435803647606824) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 15839158380) (lf 12953575601) (lf 12953575601)) (node (lf 108807751488355205353373736) (lf 108861986488346) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408193))) (node (node (node (lf 1122313) (lf 6198808653873847435288) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8855473077860397006892) (lf 97318390243469) (lf 97318390243469)) (node (lf 981902380739747986) (lf 8117414143935113560072) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 13577312605488242360368) (lf 11006574628) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108525703317) (lf 9297969744653746339864) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 8265105225299742343240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218715) (lf 8117306059743079727116) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023639) (lf 130856782774366) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477261) (lf 8855211860285916020764) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311901) (lf 936847138179645452) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081112293) (lf 990873288056242196) (lf 134706081112293) (lf 134706081112293)) (node (lf 1135043461647171776) (lf 8707908159957497610334) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 95119098552453) (lf 8855274917277769089064) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 1044949474772582480) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8781587012478017601562) (lf 1925227) (lf 1925227)) (lf 3244369))) (node (node (node (lf 1155085) (lf 6346391613663047041048) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 8486466143189543338036) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 8191345235418162102280) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16175145169) (lf 936838888352776228) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429659287) (lf 8486403077401597247512) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 9150593983432754987092) (lf 2023591) (lf 2023591)) (node (lf 105784551419033653416149022) (lf 8117360102938608271372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 8707800048277673082928) (lf 17114816731) (lf 17114816731))) (node (node (lf 121508719730829) (lf 8855301932278463594524) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971885) (lf 1466400) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 130851816718356) (lf 128108608413863) (lf 128108608413863)) (lf 3195157)) (node (node (lf 11342766243) (lf 9150539916047970631720) (lf 11342766243) (lf 11342766243)) (node (lf 57729259986953) (lf 8707493781512778776584) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 14764703776) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 8486511172588747358248) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 8707529810309797806088) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639781) (lf 891809487940616224) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11544002701) (lf 8486213926217247342616) (lf 11544002701) (lf 11544002701)) (node (lf 1071961176731410598) (lf 8486529193584326639668) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332287348809) (lf 8707908112678497615880) (lf 53332287348809) (lf 53332287348809)) (node (lf 958547) (lf 8191345250811324891172) (lf 958547) (lf 958547))) (node (node (lf 14429642887) (lf 8486457120597125791768) (lf 14429642887) (lf 14429642887)) (node (lf 3825639465) (lf 9150593984532266614870) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862815) (lf 846753701665669132) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 1071953475720118320) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651824268) (lf 8486466129995403804700) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 9298023808194401697948) (lf 135802302988320) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9076843046387410583718) (lf 8560081965106489327636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 8486313016404165951532) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291233317385855844362) (lf 90169080578056) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 110621361578709332567834702) (lf 1062958370958917664) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5436219401) (lf 6420241640352802766872) (lf 5436219401) (lf 5436219401)) (node (lf 132503030849705) (lf 8855446063959214129210) (lf 132503030849705) (lf 132503030849705)) (node (lf 103972048137830297584074776) (lf 6493947545257412608012) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1728691) (lf 122058407919676) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 8855464059666025971736) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 806221308240166920) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 8781587004781436207116) (lf 53332555735073) (lf 53332555735073)) (node (lf 14093884496544902529086) (lf 8560226107782356140102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830173) (lf 7084360459103108497438) (lf 6509830173) (lf 6509830173)) (node (lf 17114325179) (lf 12013830180) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 891797393312579610) (lf 62129454227497) (lf 62129454227497)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 33538393350181) (lf 9150539918246993887276) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298487368) (lf 129751499767816) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1974385) (lf 1071977664975962144) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371656237074) (lf 7895990173451506008088) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538661720085) (lf 8486511185782886891584) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569883) (lf 990868890009731084) (lf 14698569883) (lf 14698569883)) (node (lf 16980549813) (lf 14764703832) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236557) (lf 9150341751067296202780) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 1071955126732570632) (lf 68723839311931) (lf 68723839311931)) (node (lf 1053968771944571042) (lf 6493947549655459119124) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 16980517057) (lf 8781650092559614853200) (lf 16980517057) (lf 16980517057))) (node (node (lf 88255274414894044227608610) (lf 8855211866882985787432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194305118384) (lf 135801497911344) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136904835915945) (lf 127553684439066) (lf 136904835915945) (lf 136904835915945)) (lf 3227975))) (node (node (node (lf 92919001325703) (lf 7084252369413516525592) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460010125) (lf 8264979113515059462196) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 8707754990291166740488) (lf 14295916693) (lf 14295916693)) (node (lf 16175194345) (lf 7305703376888051138596) (lf 16175194345) (lf 16175194345))) (node (node (lf 6641530511650192507012) (lf 9371783742546483036184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 8486529204579442917448) (lf 1564857) (lf 1564857)) (node (lf 139103053717661) (lf 103363488743436) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114361) (lf 7674737344151785357360) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569877) (lf 8486313007608072929308) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899919622172) (lf 1112510063635562508) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16443613413) (lf 7674584206371291693076) (lf 16443613413) (lf 16443613413)) (lf 3178761)) (node (node (lf 125906229502117) (lf 8486367057400671240232) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200129735) (lf 135805524607064) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040943843) (lf 936838887815544864) (lf 16040943843) (lf 16040943843)) (lf 3227993)))) (node (node (node (node (lf 286727) (lf 3228009) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 8855464068462118993960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 7674539163777948139528) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091565) (lf 999895880608120864) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1294470) (lf 9371657641756916432920) (lf 1294470) (lf 1294470)) (node (lf 4362477615) (lf 9150620987438333214772) (lf 4362477615) (lf 4362477615)) (node (lf 48934106505241) (lf 6051198665889813790732) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007267) (lf 108863462883376) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233365) (lf 8265105198911463276568) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543129) (lf 9150621006130030886998) (lf 4362543129) (lf 4362543129)) (node (lf 1008928926708973726) (lf 8781496932788888633356) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980599021) (lf 8781641067768174051376) (lf 16980599021) (lf 16980599021))) (node (node (lf 10671579287) (lf 8486529180390187106332) (lf 10671579287) (lf 10671579287)) (node (lf 4362592315) (lf 135803645329440) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243941) (lf 8560181044298291658772) (lf 62129454243941) (lf 62129454243941)) (lf 3195163))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 8264979109117012951084) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529805) (lf 7674584199774221926408) (lf 7315529805) (lf 7315529805)) (node (lf 140203907735787) (lf 999913472794427424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 9150620990736868098106) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241869851) (lf 8117261023746805940236) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 114362497499206) (lf 8121131109) (lf 8121131109))) (node (node (lf 102815008792731) (lf 9150620972045170425880) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751533025091634) (lf 12013600776) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101321425) (lf 1062926485121859596) (lf 15101321425) (lf 15101321425)) (node (lf 17114718431) (lf 8707863110767084290118) (lf 17114718431) (lf 17114718431))) (node (node (lf 6510092321) (lf 9298023791147809767454) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 16577331248) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 1071941381091754010) (lf 66528037642313) (lf 66528037642313)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 8412724198492798189612) (lf 59927477755949) (lf 59927477755949)) (node (lf 16107962577) (lf 792708307113869320) (lf 16107962577) (lf 16107962577)) (node (lf 62129856913489) (lf 1062977062656868384) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190675) (lf 7379508360984463310872) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447573) (lf 9298185939426093072448) (lf 103916265447573) (lf 103916265447573)) (node (lf 105181121531399715726983244) (lf 1071933684510359564) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 991351) (lf 15972810840) (lf 991351) (lf 991351))) (node (node (lf 51129237069845) (lf 6862963500321660567580) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064438813) (lf 135799081533452) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745918501) (lf 738671705165398036) (lf 64328745918501) (lf 64328745918501)) (node (lf 16711950529) (lf 999920069864292440) (lf 16711950529) (lf 16711950529))) (node (node (lf 95119098552483) (lf 8264925063722461151272) (lf 95119098552483) (lf 95119098552483)) (node (lf 14295834757) (lf 1112519961656279088) (lf 14295834757) (lf 14295834757)) (node (lf 136904835899561) (lf 7674638252865355120666) (lf 136904835899561) (lf 136904835899561)) (lf 3162443))) (node (node (node (lf 756688309476966532) (lf 8412417942723020161048) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877965025444) (lf 9371783757939645825076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1098999269653364884) (lf 8191291192222633558024) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194289) (lf 8191147092427720228900) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230220957683957892) (lf 8486367048604578218008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 9150620998433449492552) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703452) (lf 122055186694156) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615707) (lf 8560181059691454447664) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572230805) (lf 7084387479601361141788) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916399599773) (lf 1112516660705427468) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 96766955749396) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 8412490009117514285188) (lf 8412616109902717845544) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 126458200121478) (lf 1112518865902731368) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129722712165) (lf 1062939679260966944) (lf 62129722712165) (lf 62129722712165)) (lf 3195229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 9150620980841263448104) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 792708304429383688) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135039063399415980) (lf 891816085010481184) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 2214699017) (lf 7895963151853741735960) (lf 2214699017) (lf 2214699017)) (node (lf 4362477609) (lf 9372026952319524274228) (lf 4362477609) (lf 4362477609)) (node (lf 53332287332377) (lf 7305577262904345001996) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023651) (lf 122057602613296) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 9150548914451132366872) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 8855473108646722584676) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051161) (lf 8560181039900245147660) (lf 53332690051161) (lf 53332690051161)) (node (lf 16980549853) (lf 8707908134668730171440) (lf 16980549853) (lf 16980549853))) (node (node (lf 14966841503) (lf 8855473069064303984668) (lf 14966841503) (lf 14966841503)) (node (lf 8523341883) (lf 135804450734112) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642343) (lf 8560226080294565445652) (lf 66528037642343) (lf 66528037642343)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 128104984289417) (lf 8855301941074556616748) (lf 128104984289417) (lf 128104984289417)) (node (lf 7315496973) (lf 96766150443016) (lf 7315496973) (lf 7315496973)) (node (lf 131407411994799) (lf 120952453791776) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14161240211) (lf 8855211858086892765208) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880040) (lf 9372062984415078187066) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 104576584825608357357961242) (lf 8781343810401557757964) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852564533) (lf 129755660517446) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194820755) (lf 8264852999531353325596) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004373065261234) (lf 891811141637423112) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 8781641047976964751372) (lf 6913040483) (lf 6913040483)) (node (lf 17114800369) (lf 999913472794493008) (lf 17114800369) (lf 17114800369))) (node (node (lf 15235063971) (lf 8855473070163815612446) (lf 15235063971) (lf 15235063971)) (node (lf 11806208975238779502624) (lf 13959618640) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 108807751488355205487820872) (lf 8781388854094412939290) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277117))) (node (node (node (lf 1630343) (lf 1080987063388209163) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 8486529189186280128556) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 8781442887394336833544) (lf 14698602707) (lf 14698602707)) (node (lf 62129722695729) (lf 103365099356196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136283283) (lf 8486313005409049673752) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759972) (lf 9298239982621621616704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105181121517887267174711324) (lf 7305649320498383061004) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2040055) (lf 130856648556636) (lf 2040055) (lf 2040055))) (node (node (lf 18143888187405) (lf 7895981168451274506268) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311925) (lf 1112492471449255948) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676963) (lf 891794094777696276) (lf 15906676963) (lf 15906676963)) (node (lf 1144052860462039232) (lf 8707908158857985982556) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 125905692565667) (lf 8855247895680004816936) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302459524) (lf 1112503470458011718) (lf 15302459524) (lf 15302459524)) (node (lf 9150666052579048063176) (lf 8781442897289941483546) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293515))) (node (node (node (lf 900812294652502150) (lf 9297861658262689251352) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8707709976289488437388) (lf 8855301945472603127860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609976631495) (lf 1044909887320686600) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175177937) (lf 7674737337554715590692) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893331) (lf 9371810764144247308312) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 8855401042256591503444) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 7305703363693911605260) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 8117504237917893689392) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386137229) (lf 7896071240443822080028) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557138589) (lf 1112519959240359948) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108608643271) (lf 120956211920916) (lf 128108608643271) (lf 128108608643271)) (lf 3293453)) (node (node (lf 3154452519) (lf 7896161319033439420456) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 7674476113383164837896) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792429645) (lf 13288128544) (lf 68726792429645) (lf 68726792429645)) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 8264925065921484406828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 876621) (lf 990866690986475528) (lf 876621) (lf 876621)) (node (lf 69826572574827) (lf 1071960072789655584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5436088333) (lf 8855193843688383250456) (lf 5436088333) (lf 5436088333)) (node (lf 97318524526761) (lf 8265006138411358617658) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526963769369) (lf 8559955859918876213260) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056403) (lf 108864268189756) (lf 2056403) (lf 2056403))) (node (node (lf 828746454143238280) (lf 8855446045267516456984) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526441) (lf 9298276031209849946212) (lf 12953526441) (lf 12953526441)) (node (lf 53332690018337) (lf 8117504218126684389388) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980353213) (lf 1044938474623008828) (lf 16980353213) (lf 16980353213))) (node (node (lf 6509830175) (lf 7084306415907579953182) (lf 6509830175) (lf 6509830175)) (node (lf 12953575599) (lf 135805256138784) (lf 12953575599) (lf 12953575599)) (node (lf 66527500754985) (lf 1071938082557329428) (lf 66527500754985) (lf 66527500754985)) (lf 3227941))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 9150485875051465343020) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989319) (lf 9127526408) (lf 6375989319) (lf 6375989319)) (node (lf 1080995317913796782) (lf 130849266401312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801155093) (lf 6641611576436974796824) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 8855401031261475225664) (lf 1482931) (lf 1482931)) (node (lf 14832853147) (lf 846753699786391564) (lf 14832853147) (lf 14832853147)) (node (lf 16712114389) (lf 122059750096976) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983818403986) (lf 7379454319987958022172) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1548349) (lf 990890333439754248) (lf 1548349) (lf 1548349)) (node (lf 15369789603) (lf 8707908114877520871436) (lf 15369789603) (lf 15369789603)) (node (lf 16980582641) (lf 8191345275000580702288) (lf 16980582641) (lf 16980582641))) (node (node (lf 55528088969251) (lf 7895981175048344272936) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557171377) (lf 15973376110) (lf 106115557171377) (lf 106115557171377)) (node (lf 132506789404901) (lf 114359544709146) (lf 132506789404901) (lf 132506789404901)) (lf 3440961))) (node (node (node (lf 2751537159) (lf 6346382606463792283672) (lf 2751537159) (lf 2751537159)) (node (lf 130304007577765) (lf 9150666019036560490540) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 8560136001704948105224) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 120957285662756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 7896044216647034552344) (lf 99516071190661) (lf 99516071190661)) (node (lf 516153) (lf 8486466154184659615816) (lf 516153) (lf 516153)) (node (lf 123709890977949) (lf 8191093036038052151308) (lf 123709890977949) (lf 123709890977949)) (node (lf 2039929) (lf 129757942218856) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521677) (lf 9150359765465805717532) (lf 51129505521677) (lf 51129505521677)) (node (lf 33538661785629) (lf 1112503466565697548) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906709733) (lf 999880487445200916) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 8781695136252470034526) (lf 3260675) (lf 3260675))) (node (node (lf 125905692598437) (lf 9297996775047603634216) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 1112516665268830288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 8781713113267584204826) (lf 7449976939) (lf 7449976939)) (lf 3260753))) (node (node (node (lf 81000834017453136196747268) (lf 6862900447727854010392) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 8855401024664405458996) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 8560280116893024223240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16175145137) (lf 8191291207615796346916) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671546515) (lf 8855337958876459368472) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 9150611997831264501844) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424664121374) (lf 8191147079233580695564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 8781587024572645507120) (lf 17114816699) (lf 17114816699))) (node (node (lf 846763051944411276) (lf 9150449837458353291292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 139100905971869) (lf 2023456) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526599) (lf 7305703368091958116372) (lf 131407143526599) (lf 131407143526599)) (lf 3227925)) (node (node (lf 11745435815) (lf 8265105207707556298792) (lf 11745435815) (lf 11745435815)) (node (lf 57730333810761) (lf 81372987424776) (lf 57730333810761) (lf 57730333810761)) (node (lf 110016824881924623630434348) (lf 14898937888) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 11745419399) (lf 8855446054063609479208) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 84671522357256) (lf 15638012103) (lf 15638012103)) (node (lf 130307900350637) (lf 936845484885409824) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 94568470126724) (lf 8855148807692109463576) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 8855464075059188760628) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 8781695088973470040072) (lf 66526963769431) (lf 66526963769431)) (node (lf 111830139851395718072385586) (lf 8707863092075386617892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7895918115861830975622) (lf 9150539907251877609496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 8855464093750886432854) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 8117414146134136815628) (lf 122610245099679) (lf 122610245099679)) (node (lf 68727329366077) (lf 8191345257408394657840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302559) (lf 9371909845535072895004) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 108863664209952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076870068535266164902) (lf 8707655917696434176020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222821) (lf 8855247897879028072492) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925339) (lf 6493992579054663139336) (lf 1925339) (lf 1925339)) (node (lf 110620845065368920025317422) (lf 1071965570347876384) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219425) (lf 6641602569237720039448) (lf 5436219425) (lf 5436219425)) (node (lf 132504104607919) (lf 9298167921729048674362) (lf 132504104607919) (lf 132504104607919)) (node (lf 103972048137830297449857048) (lf 7305604284502109274124) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9224480056518695862450) (lf 127555966140476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 9150611964845915668504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 693629112828510216) (lf 16711622809) (lf 16711622809)) (node (lf 53332287299617) (lf 990868890010189836) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884494345342271550) (lf 8781587036667273412678) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4362346521) (lf 7084387480700872769566) (lf 4362346521) (lf 4362346521)) (node (lf 12819226783) (lf 1112485875990003748) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738633) (lf 936833390257373210) (lf 66527500738633) (lf 66527500738633)) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 8265105209906579554348) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 130851011411976) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1044957166320730144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371454885892) (lf 9150368770466037219352) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 8855446067257749012544) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 999876089398689804) (lf 16846119067) (lf 16846119067)) (node (lf 16443547861) (lf 14898937944) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477275) (lf 9371702679952213475356) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 1112519958971924488) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 7305604288900155785236) (lf 1876069) (lf 1876069)) (node (lf 16980385985) (lf 8707908152260916215888) (lf 16980385985) (lf 16980385985))) (node (node (lf 88255274378863047984037892) (lf 9150359772062875484200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1112510066051481648) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 129752707727386) (lf 128108608430249) (lf 128108608430249)) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 7822122132363240767512) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 8486340042399976734772) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482325) (lf 8781541966586139164680) (lf 16443482325) (lf 16443482325)) (node (lf 132507192074449) (lf 7674638258362913259556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822122132367603810436) (lf 7822284261949826400280) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 8855464086054305038408) (lf 1515687) (lf 1515687)) (node (lf 1135030266232520916) (lf 108861046964236) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712016057) (lf 891809489148756016) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384569869) (lf 8855247889082935050268) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187757) (lf 999897532962947084) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676901) (lf 738671708655091732) (lf 15906676901) (lf 15906676901)) (lf 3211529)) (node (node (lf 125906229436549) (lf 8855301938875533361192) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661167575174) (lf 1112516666074136668) (lf 117661167575174) (lf 117661167575174)) (node (lf 16846282987) (lf 90165859352608) (lf 16846282987) (lf 16846282987)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 9150611973642008690728) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 693629115311538184) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590573) (lf 1044931877552914464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1425542) (lf 6346436649659320827928) (lf 1425542) (lf 1425542)) (node (lf 62126769446959) (lf 9298194940028278063156) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882073) (lf 81373255860236) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007251) (lf 114361021104176) (lf 2007251) (lf 2007251))) (node (node (lf 48929945329673) (lf 8412679151501408124952) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120705081) (lf 9150666042126304673878) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479582) (lf 7674737324360576057356) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16980599005) (lf 8560289146082511536176) (lf 16980599005) (lf 16980599005))) (node (node (lf 12819095707) (lf 8855464061865049227292) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 12013207584) (lf 4362592287) (lf 4362592287)) (node (lf 66527500755045) (lf 936830092259754004) (lf 66527500755045) (lf 66527500755045)) (lf 3244315))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 9297996777246626889772) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436448781) (lf 738665111585325064) (lf 5436448781) (lf 5436448781)) (node (lf 132507192090799) (lf 1044949469739221024) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403094675) (lf 7895981166252251250712) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544936) (lf 9298194943326812946490) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 8191048000041778364428) (lf 6376087579) (lf 6376087579)) (node (lf 8121131093) (lf 13288276038) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194837147) (lf 9150666008041444212760) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 16577003528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305041) (lf 1071933684510818316) (lf 15101305041) (lf 15101305041)) (node (lf 17114718399) (lf 8781650087062056714310) (lf 17114718399) (lf 17114718399))) (node (node (lf 87046201075363972919820312) (lf 8855446048566051340318) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221944865) (lf 16577511494) (lf 35738221944865) (lf 35738221944865)) (node (lf 66528037642281) (lf 90170288537626) (lf 66528037642281) (lf 66528037642281)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 1080947480969371672) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 8855446056262632734764) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 8117360100739585015816) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 1071984262045827104) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108257235091) (lf 7896017195049270280216) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 8855473088855513284672) (lf 101716973625493) (lf 101716973625493)) (node (lf 105180088500219139439820828) (lf 90169349013516) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1040503) (lf 122060555403356) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 7084324429206577840156) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860077) (lf 12013633548) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132963) (lf 9932374036) (lf 130307766132963) (lf 130307766132963)) (node (lf 16175079617) (lf 1071977664975962200) (lf 16175079617) (lf 16175079617))) (node (node (lf 99517145063587) (lf 8855220874082240544808) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369576581) (lf 1112510066856788028) (lf 15369576581) (lf 15369576581)) (node (lf 128108474212521) (lf 792718202718519322) (lf 128108474212521) (lf 128108474212521)) (lf 3195211))) (node (node (node (lf 900803497552822404) (lf 8486204919017992585240) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062946280693858444) (lf 7896071253637961613364) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 8560226073697495678984) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8707655926492527198244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309060) (lf 8855301930079440338968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466535) (lf 9150666034429723279432) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 127552744914956) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 8707755012281399296048) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 8264979100320919928860) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021037) (lf 1062947927746248716) (lf 139100906021037) (lf 139100906021037)) (node (lf 61029942616135) (lf 108861583835156) (lf 61029942616135) (lf 61029942616135)) (lf 3195149)) (node (node (lf 8412526037914533249156) (lf 8486403086197690269736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 630578716770140168) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 1071946878649925664) (lf 68727060930661) (lf 68727060930661)) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 9150666016837537234984) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 846751500763136008) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598572) (lf 103359999082528) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288440841) (lf 8264898033328603856920) (lf 3288440841) (lf 3288440841)) (node (lf 62126769446953) (lf 9298276004821570879540) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865689) (lf 7674512144379207122956) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023635) (lf 127555160834096) (lf 2023635) (lf 2023635))) (node (node (lf 101715094446217) (lf 9298122867041077215256) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622761) (lf 9150621013826612281444) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051153) (lf 8707754992490189996044) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980549821) (lf 8781695110963702595632) (lf 16980549821) (lf 16980549821))) (node (node (lf 999903581552459926) (lf 9150620974244193681436) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 122057803939872) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243913) (lf 8707800032884510294036) (lf 62129454243913) (lf 62129454243913)) (lf 3211553))) (node (node (node (lf 1122437) (lf 3408249) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 9150449846254446313516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465223) (lf 103363220307976) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 122052099637280) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564863656) (lf 7896161332227578953792) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967087323) (lf 738667307118886924) (lf 14967087323) (lf 14967087323)) (node (lf 7852433461) (lf 130855172161606) (lf 7852433461) (lf 7852433461))) (node (node (lf 120409073901723) (lf 9371657643955939688476) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1112497968739041288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106993846205060452603936802) (lf 8560289126291302236172) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 17114800353) (lf 1044949469739286608) (lf 17114800353) (lf 17114800353))) (node (node (lf 15235080355) (lf 9150620975343705309214) (lf 15235080355) (lf 15235080355)) (node (lf 11806208975238511067168) (lf 16577593424) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 108807456308923179341512744) (lf 96767358402586) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 1080987063388209219) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 8855464070661142249516) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134419) (lf 7305757404690416893960) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 108862657576996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321931657349) (lf 8855247886883911794712) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759956) (lf 9298276011418640646208) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 105181121531399715324264476) (lf 7674584201973245181964) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2089207) (lf 127558247841886) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477269) (lf 8264916049926136627228) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 891811141905858572) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497681061) (lf 936830091722489876) (lf 130307497681061) (lf 130307497681061)) (node (lf 1144052859925168320) (lf 8781695135152958406748) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 125906229436579) (lf 9297969753449839362088) (lf 125906229436579) (lf 125906229436579)) (node (lf 125358554284164) (lf 1112516664597741638) (lf 125358554284164) (lf 125358554284164)) (node (lf 9150666052579048063144) (lf 8117504225823265783834) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178833))) (node (node (node (lf 106507) (lf 9371648634557661675544) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 9298023803242437673012) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 1062924286098604040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16175177905) (lf 8117459195324550135844) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671562903) (lf 7896107267041817853976) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 9150548947436481200212) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 7674638245168773726220) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980598971) (lf 8191291214212866113584) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572181645) (lf 8265006121918684200988) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557073053) (lf 98416223059988) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777095) (lf 122055723565076) (lf 131407277777095) (lf 131407277777095)) (lf 3326221)) (node (node (lf 6912548903) (lf 8265096200508301541416) (lf 6912548903) (lf 6912548903)) (node (lf 57730333745223) (lf 8117197971152999383048) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824881924623630630988) (lf 13959299104) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162463)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 6862999537914772619308) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 999873890375434248) (lf 745551) (lf 745551)) (node (lf 69826572574823) (lf 936857579513495584) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219405) (lf 9150341748868272947224) (lf 5436219405) (lf 5436219405)) (node (lf 106114751783085) (lf 9298023806540972556346) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426767385) (lf 8707529812508821061644) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056371) (lf 114361826410556) (lf 2056371) (lf 2056371))) (node (node (lf 101165338640520) (lf 9150593950447406153752) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 9372063007504822370404) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 8191291194421656813580) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104127525053) (lf 8560280145480326545468) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830105) (lf 8855193846986918133790) (lf 2214830105) (lf 2214830105)) (node (lf 12953575583) (lf 135805524607008) (lf 12953575583) (lf 12953575583)) (node (lf 57731273269289) (lf 8560280123490093989908) (lf 57731273269289) (lf 57731273269289)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123400) (lf 7896161321232462676012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449731143) (lf 120955406614536) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374702) (lf 999920069864292384) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 46732801187861) (lf 6862972505321892069400) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 9150548936441364922432) (lf 1532083) (lf 1532083)) (node (lf 14967070931) (lf 891789696731185164) (lf 14967070931) (lf 14967070931)) (node (lf 16712114357) (lf 127557308317776) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952621714) (lf 8412471988117571960860) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026805) (lf 999897532694511624) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772475619) (lf 8781695091172493295628) (lf 15772475619) (lf 15772475619)) (node (lf 16980582625) (lf 8560280156475442823248) (lf 16980582625) (lf 16980582625))) (node (node (lf 29140078370853) (lf 8264916056523206393896) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559225) (lf 16577839214) (lf 12953559225) (lf 12953559225)) (node (lf 136904835916005) (lf 10335485978) (lf 136904835916005) (lf 136904835916005)) (lf 3547567))) (node (node (node (lf 2751668233) (lf 6420169582758764707864) (lf 2751668233) (lf 2751668233)) (node (lf 103915728511117) (lf 9297996778346138517550) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327672078421) (lf 7674737322161552801800) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194349) (lf 127554355527716) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108257235077) (lf 8264979098121896673304) (lf 117108257235077) (lf 117108257235077)) (node (lf 466967) (lf 8855401035659521736776) (lf 466967) (lf 466967)) (node (lf 121510733455517) (lf 8560027917512914272268) (lf 121510733455517) (lf 121510733455517)) (node (lf 13872496543863466164280) (lf 130857453863016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51131384602653) (lf 9297933718055750565916) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 98415686647820) (lf 68723570810925) (lf 68723570810925)) (node (lf 130307766132901) (lf 1044916484389994516) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 8781713150650979549278) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 7822284270745919422504) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 1062963873282097232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 11006148640) (lf 16040960235) (lf 16040960235)) (lf 3293521))) (node (node (node (lf 94568470126724) (lf 7084261376612771282968) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040468655) (lf 8486511179185817124916) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 8781641045777941495816) (lf 53332287348821) (lf 53332287348821)) (node (lf 132506789224625) (lf 8781587017975575740452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429642899) (lf 9150485864056349065240) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 8412724221582542372950) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862875) (lf 8560081960708442816524) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846250171) (lf 990888681219489840) (lf 16846250171) (lf 16846250171))) (node (node (lf 990878240020267148) (lf 8412616103305648078876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100905906333) (lf 98418102239264) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143297191) (lf 7674638249566820237332) (lf 131407143297191) (lf 131407143297191)) (lf 3277077)) (node (node (lf 11342766215) (lf 8486466136592473571368) (lf 11342766215) (lf 11342766215)) (node (lf 48933703852041) (lf 6493920521460625080328) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824868412175078228012) (lf 15570108448) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3178857) (lf 90119) (lf 90119)) (node (lf 15503581351) (lf 9150593959243499175976) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 6493947543058389352456) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 96762929217568) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745353863) (lf 9150296712871999160344) (lf 11745353863) (lf 11745353863)) (node (lf 3288719405) (lf 9371972909123995729972) (lf 3288719405) (lf 3288719405)) (node (lf 53332287348761) (lf 5682263784414951669772) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023669) (lf 8781695104366632828964) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 9298113859841822457880) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 9150611998930776129622) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 8560136003903971360780) (lf 140202699612319) (lf 140202699612319)) (node (lf 68726792364093) (lf 8560280138883256778800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52229017165851) (lf 8486511165991677591580) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298010295745849426076) (lf 135802974158880) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9076870067985174806694) (lf 8781442893991406600212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 9297969755648862617644) (lf 97318121808009) (lf 97318121808009)) (node (lf 1917146) (lf 6936714436824497684488) (lf 1917146) (lf 1917146)) (node (lf 110621361578709332567638062) (lf 114355115524128) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1812111379) (lf 7084324427007554584600) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766697) (lf 9298185936127558189114) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794139) (lf 7674539165976971395084) (lf 1794139) (lf 1794139)) (node (lf 2007157) (lf 129754989428796) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957988797898440714) (lf 9298185917435860516888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9150449853405299277976) (lf 98415417753608) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212113) (lf 999876089399148556) (lf 123710025212113) (lf 123710025212113)) (node (lf 17114816751) (lf 8560280150977884684358) (lf 17114816751) (lf 17114816751))) (node (node (lf 6509830169) (lf 9297996769550045495326) (lf 6509830169) (lf 6509830169)) (node (lf 17114325167) (lf 936847139790258212) (lf 17114325167) (lf 17114325167)) (node (lf 66527500738601) (lf 84668301180954) (lf 66527500738601) (lf 66527500738601)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 8855401020266358947884) (lf 59926672416805) (lf 59926672416805)) (node (lf 15034097864) (lf 7305703361494888349704) (lf 15034097864) (lf 15034097864)) (node (lf 62129856946257) (lf 1062971565098647584) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83418980840616371656237060) (lf 6862999526919656341528) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337364) (lf 9298167925027583557696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 1044912086343483404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443547829) (lf 15570108504) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521691) (lf 6420241642551826022428) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 1112473779751305228) (lf 33539064504349) (lf 33539064504349)) (node (lf 59930162520101) (lf 7674539170375017906196) (lf 59930162520101) (lf 59930162520101)) (node (lf 16712081633) (lf 8781695128555888640080) (lf 16712081633) (lf 16712081633))) (node (node (lf 88255274414894044026257412) (lf 9297933724652820332584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 811075) (lf 1112516663121346608) (lf 811075) (lf 811075)) (node (lf 132506789388489) (lf 130852219371546) (lf 132506789388489) (lf 132506789388489)) (lf 3293511))) (node (node (node (lf 110512261111941) (lf 7895909108658213191704) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884109) (lf 8855274923874838855732) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832803989) (lf 936823495189987336) (lf 14832803989) (lf 14832803989)) (node (lf 132507192074417) (lf 792723700276658212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957885309074) (lf 7896071238244798824472) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 9150611991234194735176) (lf 1515671) (lf 1515671)) (node (lf 1008927827197329564) (lf 114358605185036) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1121531563521933496) (lf 8117459201921619902512) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86322065875085) (lf 9297969746852769595420) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399665325) (lf 1112511163147206668) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547813) (lf 8117306064141126238228) (lf 16443547813) (lf 16443547813)) (lf 3227913)) (node (node (lf 6641602578041397330052) (lf 9150449844055423057960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126457260597382) (lf 1112516666208354398) (lf 126457260597382) (lf 126457260597382)) (node (lf 1126030764565946594) (lf 999889283538255904) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3178861) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 9298185926231953539112) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 8117261021547782684680) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399416036) (lf 1062946276330831904) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1425566) (lf 7084306412609045069848) (lf 1425566) (lf 1425566)) (node (lf 7583703087) (lf 9150666023434607001652) (lf 7583703087) (lf 7583703087)) (node (lf 53332287332425) (lf 6493920523659648335884) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007219) (lf 11811881008) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233353) (lf 8486466127796380549144) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120639529) (lf 9150666047623862812768) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915530088606) (lf 891789697939456012) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 16980598973) (lf 8707863098672456384560) (lf 16980598973) (lf 16980598973))) (node (node (lf 14966579355) (lf 9150611967044938924060) (lf 14966579355) (lf 14966579355)) (node (lf 8523358271) (lf 16576610336) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498697) (lf 8117504222524730900500) (lf 57731273498697) (lf 57731273498697)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222793) (lf 7896071249239915102252) (lf 101716705222793) (lf 101716705222793)) (node (lf 7315628109) (lf 8117306057544056471560) (lf 7315628109) (lf 7315628109)) (node (lf 132507192058031) (lf 1062963868517138464) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 8264916047727113371672) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328744) (lf 9298239979323086733370) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107586587) (lf 8559982881516640485388) (lf 6107586587) (lf 6107586587)) (node (lf 8121131061) (lf 120959567364166) (lf 8121131061) (lf 8121131061))) (node (node (lf 102814874558611) (lf 9298275989428408090648) (lf 102814874558611) (lf 102814874558611)) (node (lf 138001394393243) (lf 806241099449761800) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709958095056) (lf 8191345237617185357836) (lf 123709958095056) (lf 123709958095056)) (node (lf 9408965512754617893054) (lf 8707908146763358076998) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 9298167906335885885470) (lf 1335331) (lf 1335331)) (node (lf 11806208975238779568176) (lf 13959299123) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 62129453998121) (lf 6493992588950267789338) (lf 62129453998121) (lf 62129453998121)) (lf 3440955))) (node (node (node (lf 1237127) (lf 1008892084880957468) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 9150593961442522431532) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698586323) (lf 8191147077034557440008) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 1071986461069115424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516339626131) (lf 8264952076524132401176) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 9150620994035402981440) (lf 103915996881045) (lf 103915996881045)) (node (lf 105181121531399715726983196) (lf 6493992581253686394892) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 974951) (lf 127558113624156) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 7379472334386467536924) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 16577036300) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241507) (lf 792714901499150356) (lf 15638241507) (lf 15638241507)) (node (lf 1144052860462170336) (lf 1071986461069115480) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 125905424130211) (lf 6862999535715749363752) (lf 125905424130211) (lf 125905424130211)) (node (lf 15302557896) (lf 1112516663926652988) (lf 15302557896) (lf 15302557896)) (node (lf 132506789159081) (lf 8117360110635189665818) (lf 132506789159081) (lf 132506789159081)) (lf 3244363))) (node (node (node (lf 900812293645844612) (lf 8855139800492854706200) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877965025420) (lf 8265006135112823734324) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232775721031) (lf 8707800026287440527368) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507057856721) (lf 8781442902787499622436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838675991) (lf 9150449835259330035736) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 8265105231896812109908) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 129751768203276) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833403) (lf 8781541988576371720240) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230797) (lf 9297996768450533867548) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100906021021) (lf 1112518859728715788) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214782563847118798886) (lf 114359142055956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244301)) (node (node (lf 8412526040113556504708) (lf 8855337967672552390696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 76974940848136) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722662957) (lf 11811553312) (lf 62129722662957) (lf 62129722662957)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3309933) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 9298239969427482083368) (lf 57727649128457) (lf 57727649128457)) (node (lf 647245) (lf 936823494652723208) (lf 647245) (lf 647245)) (node (lf 1135039063399366828) (lf 990895278289027104) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5435924489) (lf 8412471985918548705304) (lf 5435924489) (lf 5435924489)) (node (lf 7583703081) (lf 9372062981116543303732) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769417) (lf 666609716570521612) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 129754184122416) (lf 2023603) (lf 2023603))) (node (node (lf 84122707067016) (lf 9371909843336049639448) (lf 84122707067016) (lf 84122707067016)) (node (lf 12416622745) (lf 9150666049822886068324) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 8781541968785162420236) (lf 53332690051105) (lf 53332690051105)) (node (lf 16980484317) (lf 8781713125362212110384) (lf 16980484317) (lf 16980484317))) (node (node (lf 2214846489) (lf 9150666010240467468316) (lf 2214846489) (lf 2214846489)) (node (lf 8523341855) (lf 135804584968224) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243881) (lf 990873288056700948) (lf 62129454243881) (lf 62129454243881)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 8560118009301034123428) (lf 9298023798844391161900) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6376005711) (lf 108860778528776) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 127550328864800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 9297933715856727310360) (lf 1220629) (lf 1220629)) (node (lf 434227) (lf 8855392024062220468288) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 9395503116) (lf 14832853203) (lf 14832853203)) (node (lf 16980582645) (lf 13959364688) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759250) (lf 6346436651858344083484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126003273486450842) (lf 936847137911209992) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 8707863078881247084556) (lf 15504023779) (lf 15504023779)) (node (lf 17114734785) (lf 1062963868517204048) (lf 17114734785) (lf 17114734785))) (node (node (lf 1017911383462019235) (lf 6862963506918730334248) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806208974138999439392) (lf 16577790056) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 108807751488355205487591464) (lf 103364428267546) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 5829873772398985314328) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511141) (lf 9150611975841031946284) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 846751502642413576) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 114360215797796) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339658901) (lf 9150395792063801491480) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 9372062987713613070400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890978005) (lf 738667310608580620) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 129757271130206) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521685) (lf 8412490002516081475612) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311917) (lf 1112497969007476748) (lf 68723839311917) (lf 68723839311917)) (node (lf 15369789605) (lf 81369766297620) (lf 15369789605) (lf 15369789605)) (node (lf 1144050660901912768) (lf 8781713149551467921500) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 99517413531813) (lf 7084387486198430908456) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302557828) (lf 1112518863621029958) (lf 15302557828) (lf 15302557828)) (node (lf 9150666052578913616040) (lf 8560226083593100328986) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211601))) (node (node (node (lf 221195) (lf 6198817661073102192664) (lf 221195) (lf 221195)) (node (lf 11142328850567662002214) (lf 9371810779537410097204) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1108007568553951382) (lf 1071931485487562760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 132507057660081) (lf 8191246171619522560036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893319) (lf 8265042148516679974936) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 8855446078252865290324) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 792710506137124876) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816747) (lf 8560226095687728234544) (lf 17114816747) (lf 17114816747))) (node (node (lf 121508719730837) (lf 8486367050803601473564) (lf 121508719730837) (lf 121508719730837)) (node (lf 103915996946589) (lf 1112516661644951578) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777063) (lf 127553281785876) (lf 131407277777063) (lf 131407277777063)) (lf 3178773)) (node (node (lf 6912598055) (lf 8855392010868080934952) (lf 6912598055) (lf 6912598055)) (node (lf 48933166964745) (lf 8190984947447971807240) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016824881924623630630956) (lf 720928) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211615)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 7084360466799689891884) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 1044909887320227848) (lf 876623) (lf 876623)) (node (lf 62129856897071) (lf 990900775847247904) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288604681) (lf 9297915701458217795608) (lf 3288604681) (lf 3288604681)) (node (lf 132503030849709) (lf 9298113878533520130106) (lf 132503030849709) (lf 132503030849709)) (node (lf 103972048137830297584173128) (lf 693631310576697356) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1859795) (lf 12617187388) (lf 1859795) (lf 1859795))) (node (node (lf 101165338624136) (lf 9298167903037351002136) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711688377) (lf 9150666050922397696102) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800657) (lf 8560226075896518934540) (lf 53332555800657) (lf 53332555800657)) (node (lf 9335178535360133824700) (lf 8117504250012521594950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 35736342732825) (lf 8486276979910565527582) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 130853897093152) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 8560289130689348747284) (lf 66528037642341) (lf 66528037642341)) (lf 3457321))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 8265096202707324796972) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449862223) (lf 122054918258696) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788341934) (lf 1044956066809085984) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 83417800140907063963435012) (lf 7084333434206809341976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 9298122889031309770816) (lf 1466531) (lf 1466531)) (node (lf 16846151899) (lf 936825693675978764) (lf 16846151899) (lf 16846151899)) (node (lf 16980549861) (lf 129756331606096) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286173) (lf 8486258964412544385052) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 1044933528968298504) (lf 35738222026797) (lf 35738222026797)) (node (lf 15504007331) (lf 8781713105571002810380) (lf 15504007331) (lf 15504007331)) (node (lf 16980582593) (lf 8781641085360360095824) (lf 16980582593) (lf 16980582593))) (node (node (lf 55528894308389) (lf 8412490009113151242280) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559217) (lf 1112497971423395888) (lf 12953559217) (lf 12953559217)) (node (lf 128108608659657) (lf 120956614574106) (lf 128108608659657) (lf 128108608659657)) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 6641530511643681980440) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812916909) (lf 8855301942174068244526) (lf 130304812916909) (lf 130304812916909)) (node (lf 51133264076821) (lf 8117459179931387346952) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107217) (lf 129753378816036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136316053) (lf 8855274908481676066840) (lf 117110136316053) (lf 117110136316053)) (node (lf 516119) (lf 9150548940839411433544) (lf 516119) (lf 516119)) (node (lf 139103322218709) (lf 8707601870102859120652) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872496543863466033208) (lf 130857722298476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537050976269) (lf 6862999529118679597084) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 135799081992204) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 1062930883167911956) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 8781713156148537688168) (lf 3514795) (lf 3514795))) (node (node (lf 125905424130181) (lf 7896071247040891846696) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217785703672605851654) (lf 1112518864292118608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726115) (lf 792723697592205344) (lf 15906726115) (lf 15906726115)) (lf 3342673))) (node (node (node (lf 10470137988) (lf 7822131139562495524888) (lf 10470137988) (lf 10470137988)) (node (lf 16040452263) (lf 8855446060660679245876) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 8560289124092278980616) (lf 66526426882133) (lf 66526426882133)) (node (lf 16174948529) (lf 1062939679261392932) (lf 16174948529) (lf 16174948529))) (node (node (lf 10671546503) (lf 7896161310237346398232) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 8486511197877514797142) (lf 1515577) (lf 1515577)) (node (lf 123710025195679) (lf 8707655913298387664908) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846119099) (lf 1044931877553242160) (lf 16846119099) (lf 16846119099))) (node (node (lf 990895282651873428) (lf 9150485866255372320796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7084401006900703232156) (lf 135801497583648) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870068535266394310) (lf 792714904183635988) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293461)) (node (node (lf 15503532199) (lf 8855401018067335692328) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623227781164) (lf 15838576672) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342687))))))
set_option maxRecDepth 524288 in
private def p26419 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaec16a45838dae160a7b5c6d71ed5161e36b85868aff1b5c2bf4f658dae3d922c0c6d70b01161636b8584836f0afc0db44758db211d223bc6d908ed11ee36c847a8d2f1a5c7fc45cb8b963ec23fdc8210ff53f1e03a8149014e3f1c03d5087880e01ba842c04108ca420e2b383d6a0db12e48365081880e01b283fc46f08460f743e688410f81208e13c82fc8ffb1ff4411455f8a9e157c352507d882a0f4a025c2750c490126024804b05f9189e2ed8626a0f700bc03f47698f6a1da283cc4e3205141de296844a83e31c1c26841e983e200640f4507580a209fc0464947929a0a344a350738d7e1c7a838c44f098d41be0c582fca0db12dc3524f219e4210ec21e8f42a0d73fac2fe5069a09e37d2833c095182d405e16180c49bab1d5480b87568f1721043c54da59baa05440ae8da49bab38a40a28dd4a0cb0c6c1e150498982063c8244ce3849a338a831c7650edb21043b64073808e01ca830c1db0471417e04f8c58a0bb036408b505b80820f4a19ac2bd066941268248138a0b31c1c2fd5007808e00c4035441f8e5a0a0431e4417883e107420b8707200d0cce15e8332a0af103c1e844798db211e282ac44d0d49414e115811500d51b9633186e4a00f401c2fd46e58dca1d42828c03702ce02b4075504f813e30e2826c01d03d5412e09e90498036022a4b9c48d12e523c64d5819711e1411e31a8426a08b10447f350438a8a17e2820c0991c6140fe81a8060a07b03d47f2503b899a40e63f587d69ffb063c7fe4811902221043eb50378a563f5281ac7650ef321043bc503385e60f0a814d02909c940c62328461203940be07a83c0a05b07ec141502b807e0f5a814c465203f118480f474f8eaa1d3c18f83c2a04f142436c810108f11dee419877aa04b01ac08c82e50505408e43783c112f14086023802f00dd407e80e842690731b6441c501d8bca178c3524f2583da0b3417e4f219e5a3c9421f8f209e5b10e421b8f2ca037029c05f50198d161a6438f50178d6e1c7a80ac6f50665404e4ed833d13a9404618e83c2a01f011c046500d822a0bf2805c52b08951ece41087b28eeb1ed43ba50098cc61c9c31e47eb90821faa803c8150fde1342802c4b50a521432801c15d09a1400601d856107a53ffe023808a9ffb02b426081389ff71b6436a85089ff30bb435085809fef09f4046478f90421e3a7fac66b0c793fce01a80709fe31c3c38a86a49fdf013420383e69fdb17ec7f5c8170fe13d2e16082bf004138f63cd85fa9c6b38d428f85251c7938d67a585231c693fa62ba840507cd18c63ac86310ea53f9e01f846707a13f96037806d064204627f1c03507a5205e3fe88169fc301041ea4fdf86420472315c62b084d3f7607e84769fb702b40104fd9864608f27ebc2bb01ae0c5c16a4331857a0cc27eac66908953f4e23186a49fa332e40a78e0886630e84198476790661d9a7e7c31b00d53f3642088109f973f04163432d82b6373a15cc2b906593f263df880e9f8f04943c4876a9073113423c47a590721e923d5c8470f5520ee0ff8582905b20d4163c2b7058d086e18786cb04351e7e416879e906f1eec370c839106d0b6615d82d88437086c370879f105a20ea7e2c2bb06260b5241ac7a3106920be0a58c9e8ec31d8441786849f8714dc2c14fc18f721e8e42287a2900b211c4024fbf840e18bc2c2482b905a20aa6a0c15b1a811a7634e82fc8f0b053c0a18d588ebf1d7c3c242d385760b4a16bc2bb05ad3ef674b825319c13eee12a8e8886570ae419547e1908e1f827dcc8b5092222aa105c1b104151df6410877c9f6f12ec09c42d185760b427dac6d901f2113423b4fb391da23541a8886e9f631b4c35c89049f5f1afc38f8fad8d3215a27d5c2bd06613e963698fa49f531b0438f4a078da6281a7d3c6d7040614fc2c049dd93ce277c23f89dc823f1a2434d846a822f047c17381169f4b0c8c35d86e69f470c8408e82f704753e8617182f104753e7e05681389f3b00ec03f4f9b864208f2471c0d9101b00dc03f43c1863a04721dcc3c107720bf23aec75d1019099613287a1807202020bac03702ea01fa392c03b07a50e5601d808087230e441ca88e284b3096404042778d9a0e543928277109220b43d0423f83fe161211cc23905ca08fa482c3230dcd24064808905122611f448e4a07864a1b9a4fccf9b1402281c23e89f89f373e6c4fd847f13e93e6e242849113e524067cc890b08fe24027ccc485092223fa7cbc2070a6e16027cac08b011a01bc0368101074a0c847b74f938ee21fbe41087ee9f1f17747c78019036e160c2b2863907ae183c37c86c11f23113c3524f8f8406080431d4f8d8d7e1a927c5c5dd084d3e2633b844a8f3b1ff43ce4f878cbe17743084f858982109a332c66508913e0e119806e9f0301bc0368f7f864208da3dfc83f0f7d3df600e801900dd3dee113806e9ef308b40374f7784ea02327bac65f08913dce33b84489ee315943084789907e1e223cdc8170ffa1dca16fc8330f350b7616e82df0761035606480d500413dbe36b81ff05f90cd61d186fb0669077e0e781df00413db618e81189ed7081c2c34f699ed22c7c2d18a129ed3162c2c88a149ecf162c2c78aec9ecb07fc2c04f638462088c17e4f6180aa0faa46bc301067a0eba299c5330add07660e581d900410c2e180830b11ad) (q (ReplayFast.packedGroup 6 0x1dd441251a3864208ea71ec4331c7a01ea895c0352255426e255909a9eeb103c7ba51a188be423a2f5c80d02e609aa211c5ed0bd6108a8cfc76b00f5467621d846f2235466e172811aa33304548cbc2cb01c5465602283dca327011c7fb45d18ba224128c8c62f040e1602379c0211e96080417e46f18de21bca419c015003a07ba205c40b009a20ca35bc7570eaa1adc482518f8dde0ae28c6c05301190ec61c783b0a317462c4f889ed0b1a27aa8c5d18b0b4e166c571518b95d616445735189871a0c3436588370761461e25a8426a30b198431d516b878a45aa8c1c515088546062b6913ea2ff1cac31f513f8b6a1d743e347a787521cba3cfc5dd0c1d08660df82b704321e7c3d34f9fa27e3e7a8bec4250c2145de8bb8c34a2f7013c1dc509d8a5242728bcc4691fa545d6338803b04c2156c8ba51779d3a02846f85175810a0f5c2718616a2e7053c25584cc8847108c3f784caa2e31b4c2ea50d98c2e184437890d8a263423c2549130a2df09d4047516d8bc2177c23284610d4945ae79085db0f9d45a638b84e4a1ef159487b516789561f328b2c53707cd458e29484e8a2c3177431e515f8456087c0ec915d81560bf27b3d123053603d480347cb9ece1f2a8adc82322b306440455157897e12f48995155840206da8a9c4bf084d1f3e3e187cea1d71044875515182ce3e728a7cfff074a403a8a6c1931ffd452e0bf807e901701344055149805e451e0b7807ea28b0c1c36e51438fa21fa288bc6fd222d450605390fea27f0e8409d513d831e3ffa89dc261010144e63f287c4a26f109c0108541036d44d626284c3226544260c784c10116023c213801b04f6442409e51338aa6158c35251318fde108a895c04d225540f681e806c891f123c23e83dca25f05bc7ce425980760962896c6b90ad144ae203880aa247011c4118821224544a60188467108a039407586c7022a0b4a522c46f1489449e0c5818d1042449617e9123822a401a890c10108f5421e25590ff0a2e1e24843511f887e1d6a888c0472222211a405c3e510160f9a88ec0ad004206c417e818d04f6022288dc143095a061c27c87f70ff21e2c3e1812500120f72411c08b1046023288cc4590d490b5618b82d48fe71e043f95117873e0cca88ac27f05020bf2423c047108d444e0c8819305f94446045808d022a044c411c3a510453dee01980471ef5115622a8478a21f061404550a98a2e42a2886c16b015a04ea885c4270276442637e8332a20f12d42725105815e11cc22c510383aa0082880c2e3032943fe0c384ad024943f6027805105f943ee02084c5098643e67e383d69e4310f4790506f831a41ba3dec0ad1f3e13ac09d818d0f7943de12d81e88df7436c21343a387461bec19950f5803a07b2878c45f21e143ce05380c0a1e3042c06050ef8bba3e12876c77b0f1943ae2ad8fe2a1d311bc86e50e78ada2b6a872c31b046d438e237908f21a64372870c31505a5437e2b68a58a1bb10f42b683daa1b7178486cc5df0d49435e36482d2a1ab1b1c16c50d38f861fb2868c46f07b9433e83686a50bc2109a866c5a51285432e3e687f6a1931a7c23b50c7815e1162076c56520b5039e076801701cd180e3018426a18b130c35250c3873e1ef2804c0352011430624d8a48a17f1c4435250bd8e2e183a85dc4070aca3f8a85cc261072942de020856507ad42d61d186fb0e5d42ce29b8580a163113423b50af8bba198430850ad805e0202855c78f08451bce3798426a15312a4266508f8952423a853c4f9214b1fec3e250a381c20b52850c7bf0ec5427e22880b4a13b1cac284509b814e052c092509985fa425e07d80ff004142560538124a12700dc03e50918df21a92847c513099942361e8908b8d8a15a2062c02d039203142a2845b07ad42263f187eca10f1fa42664049809201aa840c2410729405639787508aa306cc2a847ad8f5a1ee2804c04d2101212e0d880208f631ec44254ff982c200a403d4fdd884213427e3c5570ace1a922dec6b90b7a14dc2b44f99801e07127cac41107a93d9e3fe86249e5b00d4026908680231e24255812500221d6a093c4ab014e049a790c56d07bd338e31288d78ffa1f1a423c033044e01aa422c03f08ce0f5a2a8c5510ae2150a420c27d011d20fe0298090906715d41f3483180a63fa2410c221045e0bf240dc0530115202e0238f94900700a47e348018496338a3c2c5e520111b7e0a487848da3126c7cc45338d9e14ca2b7c6cf0add11c636884708d971b2c36f46dd8d961b72391c6cd0e45049e03b812687b70f141ed43df878a0f7a162c58d1ecd049603b8124856f0adc16243dd878a0f723fac38b11ad01ee03a807a8f7b0af480a47b59e4210d479647b18f7a1ec23c3c7bd0f0d1e463da87908f031ed43c04535908214d23e6c8410f991e6642087988967200425947ad908a1eb23c9c8470f251f9641087e48fcf20cc40547e390661f8a3e1c8330f851d6e41f875a8fa720fc40d47d1907e1fd2342c8310d0914d6401853489671f9c25944238fa2108a3e7c7cf08451f363e684228f971f4c211475b8f96108a009c75b002520ee36b883a9f8711547ee4fbf8dae3efa7d8c6d71f85241636989049f2f1b5c7cb423f8dae08fa185c30d06150ce615e8338866f0af419b472f8daa1cba373c6d30dcd02d616080b485ab) (ReplayFast.packedGroup 6 0x3d2c08a912324e61b5c1f54067a31a09ec40d9193008e08cc117848900ce0f9c1f2869702023dba244c22f0466463413d82791036464c0238f4b101649cc1f586d71f4e1222944c15b21514a1e21c864b08854a1621e9194a50736ec8a08ebaa4f3089493c515b808e456a940c08b0316208a93fc18f011549f6115806aa4f702b40b4803d059e03aa862c4c5218947e62b691f8a4f30b240f45277815a04f293ac6c705a549ce36c810105f949a61c0812b071145c636b91708913011c410806709110eee1dd82b4a44f044c80351eb81ea046271ec2551c79446e21d911a802301dc0084e71887647aa1a3ce71068d46be21591aea3131aa48c45087828e421a15bc307056d3eee1bd922692030fc448044978676125a4f8c24d1f7516be2d789f0a33300c48cc45358cfe41da1e3c3c70a6947be2a0926883ef162c0fb518f806247ba1c9c393231d3fe62188ff8824f052c0934fc586e63f12938c03b07a1126618b84988aa3178c2a84fc38db23f0a937c4bb084d49b6204866ea4d71c749304073845a01ca934c6fd0bcd3f8611c83269ecb14dc2e08f648fbf15847f040138efa004a3c0c7810fbd499e01d807ca4cb101c7f15263881e3f8a930c4bb02e213aa92fc2670101497628d846f087613e292dc527089549662e48448a4af3ffc8079255874a0a0a7bcc0331ef1494e0238f83806a10447c15251a01e03fc7ff484388be13323d7c17f1f391b8637087ae86570cac27d40cb8196008226cc4d9084d1d8625484d08e131d8442187089f6f05bc25d807f002e3edc0c6910aa28305048a04ffd82ce3ff2879c14121e5493e21085f8a49b1034925c56120b549263368448a48f0f14254843b0eb519962068664a48b116c8e8524387f245aa920c03f20f948fe3908638a47b10342ad83d2a47700d420383d0a473113423a511f8952447a8d2c3f11e41430e1fc8f20906b176c32285f88f6319b48d2436d86da430a195c3930dde0cac3d88722856f0adc41a9144a46f02b409b484b80ae212a868c43b21a148d635982c68a671b2406f82d483ef07dc30f8532861f1aac2d3830f0db948ce0778110a4631aec2e842b78d5e0ada361c6c305a548be1298e56a45b1bb415c522b873e0ce2914c3150d8e077416b52258d7a4892913c0e109c6047c7d4522586321b9a911c3190d7a0b4a7e2c6c901c23f12309c6750e32184a910c39f1f55487e219807a81ff0e94036806f01fe40f408a81fb05f9487635d8a06a4370bdc141521986420bf290bc033059208ac0f3521582f24822906c4b52419484e25e8508a423014c010520f810e0082906c5270a19482601c9208a41700e41318080a413098c0425207862e0b42902c18523d1480e0db8020a403117c25051ffa07213428fec27d231947ee127807aa09b005482643df887a0f7a8fcc43d19c60f7a8fbc31703d147d629b857ea06b018481a80bea143428403051f3802a02028f8c1691ff947be055811301d147b601a83d49c7b1c1c2ed8e3c82370c5c06f811a8cdf19bc22451eb87ee011423790a707b947a62558147024907c60ae8517095210bc0f851e7808e40f47ff51e588223f8a8f1c403079d0f7e02283dea3c3100c22451df8aa6158c83684e4a3bb0e6c14151db872a3e7412e910902fd3e5e08084768b7716ec7cb51d988060f428ebc0b308b146b68d6807aa3ab1b0423551d38776089415a5169896a14a48b451d180760f5a8e7c01f003203a2684c15302aa34228e6c05307c9472e17982e3023943d600a90f4a393007c0f651c78bce109a2e7c5cf0471471601a83d6a36f05dc07340dd82f20212066c0dd019a00828d8cfc71dc301041eb4e7186aa0d6c1a58a60943b28741a38949067a25321a3ca1d06820d1c50f49f1a36e27c42c989ec99a33b6c12a8ea4945311dc1f54a1d929628741a88a2892272ea45d880a31655125e1248fbb1d2d122e24b89130915125e24b8b039f76338224bc49719fd2b868d88cf2945b2b8451b8a27067a28b2570cae114520d2450f4ae186860d4c50e449981be126256cc01900fd17fe07b80f3004117de2fb841b0bfd271e31783e6923b08445054913849a125a47ec9bf0bda271a3c7c78f0fb515362a6906c91ef03f4010449d8af60faa24cc6c905ad125e24b8ee1049e39b224bc249048a39c2245ccd11a12090c66f448981f60082241c4830912122c47b848511f9122e246848715c112262418ad911ea126c56f44838906122448584971225122624e84991605120e2418489091624728e1c2e10dcd47062bd8f60a36710dc28c844293d746cc4f5495792b2255c2f6895c99a30934123824b19a146fe45b88b30bda22c28dec4252377197430751458d5e4512414c6e1105146e62cd8992a36f16b42cb8aea8b5f16542d585af14252be62128af58dae1b5431c405580aa0f9a577c03d01c524061f783f318e51b4648086d115de121c2408af895df2bd42498b028da31254368848d15dd46d62df8fb0a2bb00f407380e5057645728d9d1b3236a16bc2d08a0ca36b46cc50a85a9162d46ce2d585b10b4a282a4f5c9eb23662b942d38aeca367168c2d68ae693d727bc4f8859f13d546c667d846f19ed46be2ed84390eb53fd63958ff4a35b3e4c26640ff81fe03d403651ab805e44ea8d4c7e909a1469e0bc825d010546962078448904b))) (q (ReplayFast.packedGroup 6 0xa7c152899f033228c252cca5913660a740cc8acc834711bc92e90a521b9019e8ac927f1042458a005d253008e176c89587750016068c57684390856191c40c8cd3196a33741f8856d19264a1c3ee87fd00cd324e2928cd695db48bc66a41a3a256011c1298ced1926068c04641bd80d62bb415641a3885610e42a4864504a609d46728c8d196e0fc42b6802d0966207440f87fd0ef21f0c3f387dd1e4235142218009037a069c0d180be9927339c3bac035081e4942005d12b24a6011c0058e5d0eea206466649a18f864bba40cc09b1bb91dd666a8de31ac639cc219802902a601ec3b987fd0c8a176c21e856d00cf3ddc312400b8bb6494c023919326be0834117822100ce08fc8ad89a10c8a15249a8842b0bf2203c40988190f121efc16f87e70eea437c044906f001635146528d111926450465e4d4587e24bca005c02b00f607146a2800b2349437e14d82a321be33949b0c09b1be54d469b089a1a326494c9af8067045e456c3da82210bb6011c9b1842b0c8e4d7464d8cc71a260f149a8906f01120a6c15082a3134206645195363a4a63af29afc035008e01bc1f6840726be4d8c0464d278a4a4aa469353638a92191413a936108564c7440788170fa61f7425992870ada3ab42928df2a6c3152432285db19ce00ac21985f910321dd46b7807b02a637d29afcebd19da4d7604d8dfc904b01ec4128624a6b71524529498d931a25040df8964a6b300b40aa9358949728844de81bf14954d6616180bea6af11bc58040f981f211ea0e3c2c3038d0eee12f83baa6ab146c527407d84ba01f27b3d00f1ffe42b413d8f66949f11bc0c3929d095a05143fb87f90f161f0c5278124a6a7111457f53519a6a331c8558caea69f380476e8ed90ca24aa29a6cb4f169a0bf29a5c9fd161216b4585532f80664cba9a4c67504820ad45a78b4d0771458e99f871702f6458a86fc64b21bd295e1ce82b294a7294c4df859b14ad4d1e28d919c94531a8c34b8a28a68b11bc1ed5125a44e449299fc25f267d4d0e3fe8622a64f097c33a9326a68303d40ca533f8cea4cc2274c71b09d1368e9178ebe9a8b368c0a981431a89368e6d181491aa51a76348869ca67b1a2c2f3533b86a62572576c0f51ed927be2958f888b5f16bc5768ae90b3627ba99cc37701d10876112821d05f942be1a684d29ed737c41278ddc949f002486842058de6081417e473f892a124c52746718ce2185c30890af056a0abc2ef873f1ed617521b4c36901d51c7638e8614a66f0c9408c533596f6456c6fd533382a601ea998c3bf05694cbe15d82bf03cd4cb60ad815318014cae13e8e009e4b00f4960801d009e3c92204c40908914c1615d9304a6531efc3b55327877e0ac2968c6870d221b549684709898e109a354c6a90e1149e612b927885ab1b1c16a4b418fde134a59fcb41167e0bf2992c5db0c8a17d2991c6d50c7d4c863eb8fcd263d1d5e36986d50ead4c7e2ed86470bf54c762ed86470bf138f6862813c8d9f059471e46cd8d9a1b3c31144e9897605c4274529b859e4a6a928c04724a11ef60b584bb0f79441e2939106a63711bc77653198a364aca3b0c5170ec14c5e0498c48a5b702ac96d50678132419a98ac6490ca63d1a989c1b300414c462d3898ca61f081c2c2530d897604f2985c27509654c266e491411af54be61648326896710e497c40a98152029c2595307812e026c609530586260bf2981c2451cbd4c0602983e725ff46341039254a5fb0b2c07352fb821a052c06052f98bb6189297bcfeb0bed0b3616680e6a5eb204422152f38ada16d2978c70702a213428c1c43723054bbe3ec91b2a5db3f0c1f5501b828a0424161901aa5d7011486852e98f1643fa973c10f02123632972c5db087a1d6a3e6c5db087a1f32342d147181512ce2598684a5c71bf419b52e18142383a96fc57d07d54b761258df0a5b702b40ca52d98366150a96bc19f12814b1e03b92c6a5ab0adc52d5163896a458a969c52909c94b4638f8750a59f12a492e52cd841a16d2965c37703d94b262109094a58f12ac8d7521b85e6486a962c72b0a521d5a961c16d04d54b0615d82bf03d94afe2ed8e98a57b148c78252bb82f209aa03ec17300f94ae60188113015603928dbc115059646da95bc22b043e0bf295ac16902754ace237929c820b044c0558104a56347d457452af8ca2191c78a52ad834a2b12955c64f0cae3d7a71ac51d1c694aa621b851d08854a9e1cf8282a0a700cc023819120a60bf2952c3a707361d4a82cc24b20b1412e0c7904aa5473f0c0105297a52e38b284ac1412129133625584cca21b443460f44cd828e1332950c2810326024294fc0a5188d4a760c384ad09f142ae03b84ad215645027f6c1f10e0e3fb27ccc80f10261e2416f8f9923d14a6e056816915dd49de2609276a4ab206c92a918ca53302946655297813e31b2886c0a518a136a625d910c9a93011c0198f4a9a8309ec047839d05611b7e36f8d4102a605846d44d418dbe35046a4510383ca440a94ac2bb057e07ba949c50507d54a467b584090b014a3e7c9807aa2b3013c8ac528d966e024c5c4528b80a2208a7b7c27b011d385e36b86d900a60faa0afc15f02ca05846a8415f9c2e057c6ac4e259cc2093c754480b887210d471244899c7e05846ae423380ce463413d82791036011c0189227200e) (q (ReplayFast.packedGroup 6 0x10d40238f832326371c0538a7b23560e5476f8e011dba09741f886511d523b2c3c0c5250216110c3c0935894f7464c6784811808e464c93f8ed89007200c0058811232629ea646ccb32356376a554cd3d23563d7a53dcecb087614642378dc71c021e463c891409023200c1dd80471f06002c8c984ed19e23b7476591ab1f3a45241f88edf027e3b4c9a790392341200e005823e8777002c1dd8802900f05847fc8f93234108be023933f045e4a02401c00b232638021ddc09b047f464c760400b808e002c025c0351e95002e0058f67009508ce7ce803100da0364938404b801608cc11f804b19c908fe005804b04664d8411f414d829a208211fc00b00961dd41198eaa820b403c7ff8279224d012e02581050016209467541058016012c08288251bf5041604d87750096002c073c8251d75012e3ba8811087a002c0238105194215b4646864b01ce327c66084ad1342267c11f841b0095039e4088775020a002c21e8ca1191a039c67488031342061c2148caa81cf002c21e8811020a32843ba8c8d07e2192c2b684671fce211453d8545041a08bc03485b5155249d440380e70f7e04fc4cf83bb1951323668c8ca7197e0fd40c38c8c99431dd40238f83198e347c6948caf0a3a0fbc2378187149e4a7468387f70ff21e2c3e190d1001247a46988aed88ce46dc5544825a2b2456c1719122904300ac8fd4105820a2bb43ba82219bea10b452c410595da15b43ba800b044210b428e864b07e24a1c08287dd108a29ec3ae8545259908865768775008e002c650810508ce211453d822f155249d48c78822820b13b400580310466011c6a28221104202ac01081b70d3e11d4412810490433514023882104f620940444d458016011c6a28825830a209253dc04714f535160448ce384f209ec8924ca187ea3ada576c0471f0637f43ba80471f06026c75e4aa9808e119c0bb92b910452046023800b102229ee8039227022a208a52cc9a11bed209604d8eb71d7212a40d143bb8f121efc1dd90fe902308bc023928080971f1c0c287fd00960222152c7fd009508fe21e8a5880171dd4408800b2356397c408912b1caa002c1ca825d225620943228811005e494c02391930ada0a948ac927f229a3ffc8078fab104208fc14f829d155201ac566920715120cf472942a58ada19141528de31bca29ec6f348259022494c72e48118eea002c41291ab102244ac7594811a4a6002c4128ca1005e0e54895824123ce0fb46f985490c8a176c5768ead085614942fc8811250d33767d381b721920faa650d12b1d612096005802f2356494c023919307b20e5412e88250ada3284671915924fe45347ff900f10423eac11f829f053a01ac9038cdd15522b34544833d1d4d338e650856d07b246ac66e82a51bfd33763258ebe994315b41ca825d1f3a0f6401791ab008e464c3228549194249fc7ff900f02fe08fc14f84b5084e2c4c66bc5390bce1a242b44ca18c8a15b41ec82a5192737d46fb8dfb14f710ac4d042a5872a00bc0239193054a022411f8ca100d60a9c1548acd034a24a2152c395048200bc023919304f20a6c2c2806b19420a92412c00b2356494c76d92531bfa002c1ca825d1f3a00bc9298047104a456493f914d201e05fc410829f00d6481c53d8ebd1d4a35dc76382c30a4a14a453f482580160e5412e843d07b200bc92980471926022481e83ed194201ac117822105520b448379121104a191c7a08e9d1e6a4d546eb4ca19f3a00bc8f580f505ca0b8c0ca9149025200840db869f0d1614ec23583d6992709741ec802f008e0a6c14f806b01f2481c4128a7b8c8e3af2518c42b2551209676a8ea51aee3b1c40cc46f058629ea005c77522562064672800b201d200e1f8880280cf0fc469588031a6d002e929800b00ce206413c827b04ea339c6768cef0ffe456441093488fff192c2b6843d19d233ac4d0899f0836338a3c8d29d0f221ffa40cc8251032395c412ca31104a2bb68958eaa946328c4033800b15da10b404d8f6b1bee37fc4d09335045e4cfa576ca3100ce2bb48074c8d895a068a576c24f1d3a09ec6d18df51ade3adc5768ebb22b2208499f4aed82160fd46d1899f0a3611bc3e2911b0fca36ec250845b08be49ac75c4a31a4a64d7475e4803934210640d140679006019c92980471462023252cc99f08de14648534a31a256464c13c858519da339432582750872011c1f8856d19d2323465b82a5030a28c420c841b03461894675881d24fe1e2c84a8ca09463149421c864b0ada0fc44d0844319d61f5c3ee927f0f161ff465092c90c49200e033881900ce200c412d12b26c1200e9298067201e00ac2168439008e09d49ae864b0ada026c6fb89a11bf649fc0458da1030a35344018149084220924d0c3f10c9626844cf406799ce395c0059363008e494c033808c87770024790423f847e161407fc06b05ca47aa033d12b232609e42c280ff083210c47558df504f6011c75f8eb71d720eec0338eba87770fd4023910f034503fe6fa912b1d5609ec07f864300563afc6b78eb702a6042c1fa807b0ed61dbc3df877b133e3c8475d800922b2456c9ac882107763a724cfc3f521d103fe2b68275005600d402382a5030a03fc1f6856d087a35bc75b815300f61dcc3b587fd0f7e189486e84210bb211bc40184271d7613046dd42a594b2) (ReplayFast.packedGroup 6 0x19141fc82150a9244fc1ef408384ba05b4041419d87f2011410a90a11e41044e7908fc90bf1039e0b180c18e0e1352033c5390bcd002e2548e70800f464c0038bbd000e464c005825919e2019c003919301363802033c007008e464c02587751d81001e0038e1700163dec207825900ce2d5c5c3809b17a5019e0058847044e001c17482fb1ef604641178259081e019c5ef8b9d01362dba033c43d000e002c7bd8259081e011c7c183ed176a10ac323806716962d7c5b58525011315b422187dd201e1ff4985406780163dec003840f033a2ed2003c0c10016096465b800b04b23dec20380c1044e211c003806704aa3452033c00700160964023804b01ce10e40608227108e068c0898519104a08fc0d78089030a0654033839d04b60ab20d1c007001609647bd8407008e3e0c07380c1044e00cc0d181e7037a068c13a80e7000e002c12c80470096030411388470ffe456c18b90f719dd079e023808d0016096c64e82571a12192c2b68047232609e414f829d0b0a264c566817b033249fc0334007801609647bd840701823394073800b04b2011c02584390182001c41281af054a33aa0d7c0470096209428c800b04b23e0c6508d34800f002c7bd8407008e3e0c07382270066068c11081af0182039c0238f8300163dec2038259034608842b683c50856191c2ed85e9009610e41f682270066211c8c984b3103e1ff43e187dd1e424374221800708da144469387cb22b6129c2848317084e1ca40f381b30bcd08862b6804704420232152c42b134233a2110c42b0c8e002c7bd83ed232609d413c829f053a12cc2c28acd0ffa06ac3ee92868347002c12c80471f06030467640e7808e030402587750016096467340c18182002c7bd8407034637ca060c0e70016211c11380471f06012c06081a304420a948ad831721ee37fa152c2551c8d088622082211c96095685b90f7267e14ca0d7c27503790306023804b1f06039c22081a3018220940d740c18346039c32385db008e3e0c12a842d0872002c42381071ef60fb40238dfb1bfa37dc6a6927f0ada00a48078da104ea029c0a48625103a207c3fe87790f861f7406083db08fa4a1a12ac44109da06be6498dfc8347026c073c00b1ef6101c073804700961dd475540e78346039c21981ae81cf011c02587751bea068c07381ae845f42dc12d856501be07a20d7c04700961dd40058227108e3aec75f915b04b615948fb40e783460eec2b6804700961dd421e83c5035e039c117423f8016089c67141af8c8a176c03a800b1ef60fb4023824104aa3aec5d98baf1d3a49fc8ad9279242e403c6dd8545035e09d431287cb103a207c25584af09623f341e387e70bea1aa42d9422f8c8a176c2b6804700961dd421e8d6f047e403c152877283470f640058847020e3dec1f68227008e464c27684f90832106c21984311f06012c3ba80f9045e08840d18f371e62421485b825b0aca11840f490db0e3a14ca0d1c99f0f8a1f943e387fd08de15b421e83d9008e146c0d184a10946061422d86db0112471413a91f50c4a190c9a5422f80163dec023804b0eea3e0c21983ed044e211c7168f351e8a11bc28d90b704b6159488d81e91bae08bc29944f9808e012c3ba83bb0442011c025877509f23ada28cc00b108e04540898047009600cc88e44f9877615b40058f7b008e012c3ba843d108e041c1f6899f08de146c3e387c522361ff43f284a108b642dc28c84f88b6f1c6c93045198482002c1138033008e36ec75f85db0c8a09543128e9d04ea49ec0dec1bd011113e61dd899f0f821db411f800b008e012c3ba91111add0eee023804b0eea3e0c75e423f80524cca082c75d0b6d002e11f800b020a2d3a11fc035008e3e0c00586950d261a1c17c82fb23563e742b481b723a20084068846b229202d2082c1050016067604d8b7a820b04140238f8300161a4c343840f24c63dcc2b44105976a002e023804b020a002c8c9912b1d69041600591930eea08fc4128ed92326002c0238f83006a1dd411f8825077613e40828419085610a455483f1033a32343de8519199605d472147bd9a5a05d47a64519830e464c0238f83006a1dd441284f90a3a0f643da8a4f24ba1fdc3fc878b0f86434400490ff027e3e746998aed1a1506768c991511a6634fc233822f0f7904168c9800b008e3e0c01a8775047e20941dd84f907b21ed40828e0123263b2c0238f832326146423783ef0a3a4a743fb87f90ff61e2c3e187e30fb643441ed91b3001243fc09f819d1f3a128c2c98d3c8a33464c6e344f987b21ed46918f471c623d0c79c807d1f3a0fd428d8e9d02ce293c6ec43bb808e1dd411f88251f06002c8c983bb085a10cc2188f471c623d0c79c8f491e7e0fd4237851b22363764056822f02d644a21ddc775047e20940059193077613e404d8e4889f30eec0238f830016464c08284f91d0e37b47408db307e214748ce44f98776464c0058803020a0eec8c9877507b208fc41287b5008e3e0c00583ef08de026c7268dab265612b428c8047232602240c284f90fee1fec3b687db029a46cc70d8651264e393a401c09b1c750eee0238775047e20947c1800b23263d1c7188f43020a3ce46ec83f5268d04163ba8105047f002c8c98d790776002c8c9823f1d8210ac53d91ab1dbd08fe1dd800b2326200c7308811047e)))) (q (q (ReplayFast.packedGroup 6 0x19c402892a7011d27362ed842f0c9241624e5c6bb0dcd27260c7850c938f40c48c3496b805e497a147c28f0c7925864e3844892034994845923a9197206c22385012399211e0238090904b080c29f858286d33f742fe417782ee02b41b48da8868f28741a3882512be0cfc4b04825869e0d144b5481f849e3a22148c0f501ee022a143c291137a0a1c4e5429185120a4450d48118bbe150a401c2f723351ffe07d812901a2427a3fcc08d074a022a244c7f90912331a3fcc7f91a62054c6ce47f982ae056c64d428f89fa109a145c28b05320a3c4e4428b939a0a2c4f247cb8476295c17e47bd80a60f9a3d5c04b0f56025c59547ab80962ee43d5844112251eae85c82eb05c20bbc176934c8f1b0afc16092108f0317748c3477f846e01aa3b9c2ed05c207bc3b9825b04791ac615e82bb04be1ac23b9c2bf057615940f6455b8ab610141e940658e3209a2031c06500c600823aec55b0c1d1ca609681808e0b1c6430745d58e0a1754052809d16911c162ea80a50e091c761a9834314cd1c162ea8705008e1bb2382c0a3164d17562ea800716f2028459546ed80763d2a0e3c02d038d1bae12e817e8d9b047407146b18e320e020f7c2bf057615940f74227844e4cba354c27d0bba4612338c4c1209517e618085f3867a3f2c3fa45f185c20bbc08e42b98d621bb43dd87b70f4a1eac16382b9016e04840be45d596fa0284597804b808e012a2acc0e5062e03aa1edc053239a0f9c7e1857924050cbe056832f256903060ae80c0854b101492540bf87b602fc15242d181362fba05fc0a107b501f629e85808027001c05f8c1105a2004c01b913b017e37fc16883950482004c8a8803700fa02fc21e83c5000e176c6fa83f30c8e10ac2ac85d50bf61c1c8bb45d58856191c4078817258e1f746d385c78a3e110a2acc1751bf10b4600380bf05a230422a6c51f18310b461688097017e37d2168ccb7017f004c00382d10a9a05d401b807d072a45441208c390ab230f405f83ef187502fe291842b0c8e10f41e280bf0886302496387d48ab300dc89d800718851536168854d054b026c152454d800e0b4461c43c78ab21532168c3c7002600dc89d807d014205d42e382d11d7d171e75f8e9d1f3a04fc8a883c50b8e1c1c75b8dbb0a4201dc25592e52351171e0ba8eb8878f02841e3455da6861f1a2a3cfe7108a158420a4229806e01f2054c2290aba19c2009c2550152004c1ca84af84c237fa009c0a9000e304400980a90a8e095425785c7034637f22e3c2550026151c05484af08560f640038de9085a1f041ca8fcd04824c742a285b3882a1c92257cd4d072a3774003825d0c8e0f6430c8df10586045c6fb810d095d02a600982550152171a1ddc5b3072902a6009800701422fec00382550026151c05480a10baa17c41ec839504ba10541dd45f19202469c2158c41186a3e742a4825102de4c746028813102e029c3bd87dd26b2069c94345d58142001c61140a98026095405485c781420e5400385b384c2310a1ddc42b000e3e741ca92710e4a04fc0bf824108b61514884931d102a1fbc61e90a9187d02a612a801301523e741dd825d07290eee32380a10856176c003817f072a44241208c3d186a3fb461f40bf8856191c29187072642110a054c013000e02a41f783f3187502a612a8013000e02a421580a1077502a600380bf17f602fc12a80a9000e0eee8ba8c42815309547ce82550026151c05f86470bb6469c21e8007027e05bc1dd87d70fba3f343bc87fd0d9a308c01680a9014e0e5412085f90a8a47448bb845b202d02a62648c09164a02a460643bb8c8e469c21e83d90c32001c2218525034e30b408b8c57058612ba05fc0a10027095400385471bea004c05f8bff1b26358c0d190b91b2902fe0038c391bea004c2a380250212395c0ce8ebc802735bc009800718720fdc75b40138a8e095400380131f3a0e5409f826104ba05fc8848c391d7e02fc168c42f1d7102fe74e83c51cae0b0c08480251d723aec38384a90ec21fa43f692e50ef6003405f40138a8e095400391a71f3a0e548ba8241187205bc74e83d90c32042475f8013077612d42138e5705860b442718465022e0b6446588d9079217cc46842d1a4e247442e3854f022e0b442f388d50de217c446c43bb804a0eec6dd901b0eee1e2494143bb9b6239ec8a0878d0f864bac73c4013821200940228e9d02aa0f141ec86190bb616cc25a84271cae0b0c6dd801320361dfc3bb88170f7e17f42fc92850e06190c236852905a2142439485e7022e153c1dd45b38bb610f41e28ebb215636ea2c3c3b90569151e12c82548a330e8c287450b831e024227cc4c1031e142a20dc6470c96320a12ac255083612ce05084b1812e32da257c67b05a22352216c0452185106e1ed8df487bf12d496943db84aa0f1e0498ce6877723642f688d085a30b6436382d084ab095415242d1a4460b6416883150baa1a2c172858684ab095404d82ad800e3042152c00717dd02a6128842b0c8e10f41e283ef0a4a1e042218009001a1f5c3ea8fcd0f9a1efc98f931d0dd643443828547015109560038c3883771f143fd84f6802701dc08482c3014e40d40dd8012827313040c781388027004c9ac423f831e49da117c0ad2569088602281e7887a490a0dec3c509521f3c97541af856601441dc41a38ada) (q (ReplayFast.packedGroup 6 0x8a4753808104822c6a280d06b09a103de01b8229194201fc12c810711c603248e891d907a2103c7d18f5f1502008407b811d063a19fc159827d1d4a394c61a8ea9033a3a6a147c9b119421fd401b807f027e44ec12c8b41141e01dc2558acb23a247641e8840f051e035c0648fa31ebe14042908a81004203dc08e831d123e17f476d8eb1088a10bc15984d104fa1fa46bb8edc950314ec0db491f863a0c942fe8445123e0cf44f48ad50b5a2b4a48fca9513aa16b454845fd95020cf45634501820e39647638ead187608540ce89d51d960cf4420902f13d10a3e01b84ab15960f4420791d923a201dc4d88ca10fea01fc09f8081048244ec12c828f0a023b2472c8ead187610bc10a802703463b2c336884120ea09f40c28fb11f3218ec2ec85fc8a0300dc89d8081048201fc09f87f5194226c403b84ab159647641e8840f051e474412c852116de397c6218215021e227c48f829b0b96023c444850122412dbe4d88521095600dc03f813f0102090421784d10fe2205c58dc5f70bfa190c2ec803723a232848a8817522760964213900b16de15a458cc69f0d32131a147cec71db63ac46208521085e043c268891f0fe21fa422288170f7e35dc2fe8da71dba176476a827d051d2b2e4d88ca10fea00dc03f813f0102090489d845b11c611a418f8ec71db6148421784cf0fe2205c2fe85db1dba49243d883c91da23102507cb411362328401b807f027e02041209151227636b422d8db8863f0c7c1e4867f08910c7e49381a515960aac1538b19141e16b458d831f0dcd36e66e18dbd1b8a148421784d50fe21fa440b87bf0bee4c943218dc723c249243d88db920160fb4602804521a237026d6c07f027e0204120913b04b247641e883ed081e370c6de8c051b5a37146dc8521042a009c087842f008a01843b283698fd63f341b44b41a2a205d46df89b119421fd40ba8ecf1d86396c5a0926323a230f44718ed1821e249a72dcec319c63b34757851b08760fd45274b41806e44ec0ba8ed119421fd40408259168249c4224844711c611a415585690d5a14e47bd4b4184b2396c7678403081e3abc61e81a3206e3b4a4d8c1751bf200dc89d8dff010209047cf8b41095226c27cfc42f0fe21fa440b87bf0bee17f432185db23c238046fb8df30f6230446d389b0968344ec6ff842f00fe04fc2688df70a2626c66fd892f8cfe402a483cb41102923c65658199136106f621d81bc8e1303dc06a46ad8d5a23c22a0c1b70d3e1a642a08708911324bc483847f12291ab60cc81a51111086e356805d092a086a4f0c5970b162782104c20901193e4e2cb8a0c909321247c98a0b0b1a28427c9c5a70b362c4a361c6c30db921262d685930b3e2822415c67f08951fd60ba8229006e44ec3fa86bf0d8247423fac6f10e3d0c0618087f5067a3f0491a46af8c3a14fa2f9c30d0d5e17ca1f0cfc300420f84391c10308f514fe391865910562122101c2030a7e06da7c1c1bf1cb93dee27f842686bf05cc1af4f7785e20b8c11a46fba2ae1bea7b5c46308d24362534d1570c0a109a51bc63d0c72081c2c1435b880600fc1e8844706b64732513d1cb2681186e30d8b0892df369c86991a09087029c25580251085259e28d895f830e12b47384455889e471a1b0c28101210d7e133909286b7115440d43599f6a3f0c0ef8f3e86ab0d541ac836106b629d21acc355146e0d7c50f435586aa0d641a88a26905309fc83746c3905219621dbc3150d850ece15d831505f90d762df90b285b70edc16d83b2869b0c047e583b086970d2c1a2835d06b625ba1a5c34b12be0d84534434b869a0d2c4b34a6186ba0d34530482d8d5e20b48a24f679f7a39421a7c33f06ae0d3c5344f5f85ca0bdc08e4f4d8ce6402a082c1050f8d3cfe01a8407009a01c2613cc271e73083c6c4c2171cb9309e62d8211184d27c60ad81531b11125e24b89f08ee701043b9481f848a207a403c431100d3cde215931c9dbf195498a4ed988564c7a75ac09d20cd3a1e04e93069d0319549554e7b8caa4aba730c4292305392612b91d29c37081c9484de988624a226edc5d5251934ce2aa8d329bb302b47cf41ef808207ba358c3bf0d611dd602587749b6712f48824c8d809644aa22ac101191903f607e8454971317545c44bdd8f562f726d8c02f23cd36ae21e916a9b531bdc2134da787ee4baa0cec0270339368e1fa90e69087117c29987f325f514ce214851f10850f5601a8561045a0f540f485331fe5365628992009af314ac75141bd87ee06f26bbc3c525c927c64f88ea69ac710448004d4584d60e522adc03b0ab534ce0d9857b1021349e7fb907522f5342e7f480150ab5342634f856899c719fc8f04ca18cfa327e2068448993b1a7c345846a8b7718bc2dd4c9387c601548584c8d8a0242c260cc24d260520860b28820981b11bc3298b0091af235c312c6450ada176c21e862497bf0fd48714bbda59607aa5dcc7f905052ece17786a308ed2ebe8e6805307ce112440d808d020243248c84b7d8c66081c03e432f898a0cba5b7c68d0d121b1c82884c692034994203804d22ca24025afd0d1214a49720bbc035015a05ac233912902ee49825a7c54523a12cbe29c8568964b099c06e4aeda2da109a554c04d07ce3d940374a7b802a015c85983d294af05b48244a1d82e6203250dd27f031e) (ReplayFast.packedGroup 6 0x4d2c5b6823b053607ba52ec5d50cea2d64113900a8547103c20682ed05c201041e6823b054526be2ea8675044e11245ac46758d1e1a8c01d8bb1217203dc12c807f0cea26bc270846a935f089c22546758d421a3c1eb83d1081a15a2154c56d08de4d2a151c589044e1a8434782ed05c2100c373858309e5089e54a867f14ba0a8c840822717460a8c5ee82531699089e15482a30482089c59542a997620bb417582e105de096404b934c854726bc1518a950cea2f72151ca950cf62a5433f8a9505460a7c8c68007153e175459b8bd917a2068c1548ba7086609645ac4913817e2e22151c5d5152a0e544d789130d2e1a3c1708bd916b210cc1548bd10f1a46343de804105460f345d386e726b50aa654a8007166e2a7c2ed8643085a068c3e08ba71f9a410c15449af8cfe2a52154c041135e0aa494a4a9f92262eea54ac913152a2de4595809f175127464e889e8952b0bb41758283201d275e2ea8bb093a30af415d89d10692275a4e7c2bd0576404c15e82bb06860d4c4e74a5d8bd21eac5d84a4f88061c924d7c0412581244e025866b0cd2244a4c5cf3905da0bac17082ef167e0844594472388061c8a37dc5630df526064d7898b19f125864c089608a2b382c28a8e088c0318045974a1385e208da507ca0f1ae6054c6fc4a0f82b605846a6482f8dbe20bc6558c990282330a506cd3719020254787498193022dfc04e8b8a8d2b1a54235421f8066087a417ca0d105e3222506c157028e321a504cf67048e33324d8c39d0736211a0fcc1f9046d26be03c898b1c12024c62649ab80f23a1c2d48eb5262d269e36b917109e62f924c5c98b013e02645fa498b9986025460d49899c1a3bdc04d8cfc930b001c67c49818132026c5e0497f98323d9a10fc21f03d525f618b80df023125865a58b51014a2d6a49fc283011d24ee17c928a926b02647164931813224c2499c6f3011924c604d8ef283fb07ec0fe808c8b6316c449e858d127d16c62cd85a7131516a62d48eb51d0e38122d4ccb917da028c65f45958b2a16c42d490cc8b63263c2d8893c8a2b145c28a8e048b3312ec27245958b3225f2162c2c50b2921261ce81948b57015c96f45a5a2e22f9a0f5c1b103d516862d085a5127e164c4a045a58b5a46e22d0c943132e165c4ca42c5858a1684575859f15d116760c1930d02f5166649d85a712fd163e8c585990b1e16a42d28a128b3316ac2cc859d141916ae50485b1162916564248595162616ac58a45958b32165458b484995ce2b8c2c98ae48b4316842d28b1e89e721247b48b171f262c52278c4f116962d8c0ae8b5289e313c45e68159172513c60ad816517050e661cc833289df13bc278898109ea2622278c4f309e22612277c933126213bc49a491f80a2022a06dd10324e9032e06d80ca83f307f40fc48e1804a117c97d482b807201fa413c04700d52016963880f1e6d1fde20191d909c2111a391c72326011fd62f284268f9714ac22347b18822011c119472380a625848c641c3a242070a18fc51b063d1c262ee907504fa1aa48da863d0e62183a36ec04720ea01b403787f905224862356c4851a0515be246923283f307e4010453b8a760082298c6ab0b3e1b720e4c28505ce0bdc1e182350515070e40d8723011500160e4800503850cde19b8e691b1230ba19bc3371e0e083c63d43378422085462640f78e120cdc07b856f0e0e00dc89d81750a621ab433f844908960fb4288900b1d9a14dc76146ad866e03dc2b78707006e05d404086ad1d5d1c2619b80f70ade1c1c0ba91511b7d15be01b913b02ea454407b83370ade14c2356d1e1053e46322b7cdc50cfe402c224844b1dae0fb42888ec923c23acc29bc43b149d14c66ff87071bf10cde1148df1045205d419b853119423c72298c2291d3e19fc8f08229006e44ec7539151066e36dc03b84ab0cfe402c75181870a62327c78c45318a2e10bc1e2925d1ce21fdc3e68c350f623aa219bc22922a236dc01b822902ea338c74f83371d410c7e256831e866f01fc09f84ab0a4219fc8058ea31d360c7e0c383f508764acc5af87f700124ba2155ce190a92378207bc0f7194200dc89d8259055637fc6ee85491bf90aae01b80810fea03dc2a2831f011e0a7415586ac863f20ac2958ca1000e19fc07b8545006e01fc8a8817504b24744068831f00a2013c043819505ea0bac17187ca863f023401082790a810aae47191d0851f0a3c5638199135d0a3e0d5819b1355086e19b86ff25c6109a0f9c46923a103de65087f5006e01fc8a88081045244ec12c8285088226c407b828f11e20cdc18f82ab053a0a9c5578a5d13b607cc29885690d0e1a3c23486b907a22a7c558840f0b5a086c47091cb063a3d7c17e8a810e1114c60f985310a6e2ab430f85970ade196640288270cb10c7e8a880370452096489d8ca10fea26c407b828f11e20cdc18f8a9c91e31a247d6431f994200dc12c822922a21fd44d880f7051e01fc0cc81a503560c7c19888e1154a238c06483d1081e11147d18f5f05662a04907431f806e08a48a887f5136203dc4d386ad1f56238c82b91ca851f2a9c7d58331073223c207bc17504520a3c75080f7006e08a44d88ca10fea0204752891f08d20c7a48fc229006e454403f813f22763a9c2178db70956283c3f88817123d283e21784d10a2220aa48fc0372276))) (q (q (ReplayFast.packedGroup 6 0x36825f3c441002637ca5f2c0ad007e008216bc6c9062a0b5a591c1ff0b823ec21b4d08d1fc50c0e3629054818f10bc1b440c38e0e2c8a001c0c70006030a10cc3030b4608625eec3c5095241fa5e6c19516710cb65e6814306592f367e88da0906b10cc41a4a7b88060f9453d83e297773ce47868217042a39aa5dcc7270ea12ece5d98f531e1219347ab4bb397663c1c3228f0a976719243298f5497630b9c8194baf9c7204246cc4ba79b4a3a72509c31b0c3e076c5094ba39f8a1d4a5cfc09f1c412e3617c828297170ba417a83c2971338946784b79907a3bdc76f8f44907b3a0473d8f128fc3320c62d870718f51e1e77b8ee30ada3bea3c1ce0901423132341ce091dce373c78285371df911c62f68f1286231b4c36a875081df03bc3c187870fc220f4238868306212dc617382f704791b2e23c81010a190c4618886ca8d6b2ee4046429586120e2c1a18294817b1ad405e461384be184a4d3c6d3134d2dbe02683e496d3001c61a456f862215ba530c35714c1210e0a5884296cb10ec98c4b6181064422593c40f164d2b962298ae495f32be47c742b986920ae25aec19320a52d560288f2496a710bc7f643d588220f525a7c15721e1030621780c0969b1b4c96847cd878a1f325a1c36b07451346218928f09a12d0636482d88feb12fc3fa41e183a207840104b3f9c6a3cc428b8f32930b346c66180a513092cf689c84a0966f397412982511a0d25264a4933b12992b5625d8f8a8a6f146c29b49f187460d421cec09f198d057e0af839d02b205740aa8c98840f081c7d88638939348947d280e88f7310bc938872508b6151497b84d28f5303647b6415f82be0e74644816319851bd637a871e8f473ee4249849b14851d7e7048e070a3e38121cec39d13e22cdc682439d82be32ea1a8c4c113910b76780800718e90b1e2df91f4822302e41a882c70f521e8c3af87b905ba04421cdc39d0736023a1d7c2a115a90a5614a83ae89f7432c27d41f78b1607da59dc60d20e520de2718fa88cb30dac33e461f86360a9c1e141c18b3e070415b4531861a0ed441b853083ef187c32c81f6967343f404842078c72081c31e4b3782ae05746484b33904a0082597c045021a01824bfca0912fe33ba594c349129128264bf8a08964f00d41e84b238956054412892f709a12c7e96a8a2496370a4c55d48d791ae267a104c5851f7e08222aec6730895054e2b6855d085905260a981491b412c4e2bd92d8961741b480f40bd817a0b1a57dc2e305ce04ac0ca4af1870228b474440e5a6720392574d1571f1505ce0b9920895cf0c4c18d81ec905b19cc83b4307860e20b22fac4210be90bc617882e304792b962828f9695c710ac2178f3c81af035c9034adf8ada3972470c0a711c102a693680a891ef100c47b4adb843a0aca554c03515512b5618d81fb04692b4e2d489ab19ea02845f84913922632da565c6c92145087e126821f1bfd091625e8426843f087c12285651bb9087e1228241043e02746fa421f9bba3e1c14280951822087c92b4ab1880603b2556c66920ed2a9e3fc81948afb369c869908e80af015c2be83e6953f10a481d8442952b1b04227846a8f6310443d88db0823317fc08c4a5d8822492a514c3bf0ea1137627084dd20f1275e336900a8dd70e543758f9c8227176c32283f5022526be0ca83a90c7e18f429e85828e1319dc7b984030e123e224bcc40d07a51bee01f83d71b661bea49cc2151bd5244e6ff82531bb902a612d80a8855f023402782af1a82087247bc8cb175d1f663ec8297052625e23ecc941053224e23e1c93700ba216a35ed2d711351a8e1d290988cfb04ac19846758d7a0c6416b4103820623da30dc45b169d102633e84088b5f0e5495d8f9c85472bc42468afa83df2ea400389d705462ea40f7822705da0bac17082ef0892103459f809317310a8e5d485af0546186c13e81ef231a1f6230dc27d044e1a842c482ed07b2160c31f81ef0c3619d413e82270d42162417683d90b0618fc30d82ef05c2047435184790d1e1b9c0f7808f0f86112c20a84828f87089c31d85d90c7e01d4281809317222e5434bc4310379186e2ea822716762cdc5938b39089602341fa808f008606142818b3d0be312a45af42a38b5e16245d481ef044e1a3c17086a305de1a5c3e191e1089611242f886e708f20fb41518f4b00861f6430d8b3b164e2d0c59c856d1e421f043f58913161611bc2958b3c922714ac59e846f1bd21254487461b8cea186c0498b908c3710c428885890d2e01d41138093173e15b479087c50ff6186c2958b948c3710f4254846f037a186c27b47d99666024c5c247c383de01e448945af975216bc59c81ef0ceb024c5c645af83de16bc113925b1bb516be2c489af0cea2ccc59e83f50b5e3d2c02190d10f861f6429a8b370f5610ac32891b28ceb16244d781ef0cea14d404b8bd08b5f1a842c482ed0b061a3c17086e7044e010411d85af054610524d7c2ef00a63fdc5144675976607bc33a8093172919d6350858905da0f642c184010d1e0b84373822708de14d420a8adb15ba164c56f41ef8baa19d45ac85350baa19d45ac8227089614444d7840316aa103c591804505de1a8c23c8b5d0d1e0b8420686e716d21a84176858307da2d8452e8b65095243442378e710f8e06143fe808f04ea09f45b8856d0c4a) (ReplayFast.packedGroup 6 0xb64364856323891d763ae8a94818b031413e808f0cb645841d4828503de2fd47fb804f07e73d8c1f94eada652369a4d5c03b24bd031687585a907b226ac0628ea9814a028461949ab9d1a26ac5f9c09f1be926ae8758c388b5326ac2d48ad3013e02945f9414f886212ac0a791ac9d4b028c04e8bee9d43419c6734e879aaa201c7134e818f020652366c0a505bd0b0616082bb05de0b8436645b9805e011c7a585b89cdb3adc6d38c389cc3040c23d4e5f9cbe40aa3aec75d216e397e37891789cb7146c59f4a95884e1d7454a90b69c6b177432e86109c4b182457c4ddba2f20f5a6eac43b26892be60258047006a3e2c2a98e2515f2376a076c5dd15ea3e2c0768565216e1054307844f00961b046ea846a9c4b17747c5804b15ea081c37c9157226a131a6f4c0b50de5378626385411bb7115c0104c6d815e02b42634c2b9632109a613d135084d193e856900f229e287413f864f04d5250e10a8e6c91d343b484d42cd984e3a22067cddb185631b2065c521021e23a201ec1b3007a2d5498981ed0196033c06982cc928307b441284f2927b250449e859f128530ae6ed8c49042230aa286c72b0a5614326edcf391dee08547324dd9993a4742683cd071e2503ae1028b3881b7440c07540ab8156036a197c32f22f249ea6ead0b7008e17742b280330de245e432e841f03664c4c7b8915f01a607b26e7c4b5189a14a438d86d92051371e2ee865d0c7137169028ca295db19745764dc387e20fbc6944dc189564bc26dfc461216d36f600b91c89b7317848a945df8bbe4b626d8c45308e936b66d690ef194536b63f58657099a176422d842722ae471263bc00718ed30c60038c309b4b001c6174223844608c4643470b8e161d426cbc6c908d536261e883d308ca153c58545718ae2178c2a149c7896a3fec4e34d7382f241ea683c6510c963c5a682c52305bd1b1e36391d0993f00bc92f914a993326c483242cd859a45722b5c56b247d325e335917e87ab43ac13783d48a3347c411f84c1031e14622fac5f50c37186c06045f58e0e17d43cb4c918212325a5f3c0070b5d2bb62ee90bc878f177432d8af5078d29a629b8dd094b300bc8a68175008e403c141902d05ca080408c806a902f0b9410248139362187a405c00720f64b0c8564809800e3a520e3c00f038d2016383803b24e20f4c22d854520d603023f3c16d1f391f7613e8bf48f2f1c1c801478f815a3764885455f8abe07ce8e881f31fa51e160848d9684c30984648477fa5720bf408a92fc8d4705740a38c088caf01dc8b3450f84ae4cc2257c72b0a1d0b7e16f8007095d195637884c685bf0b7c04e8dee8bef10447bc42df818a32da156c46f198903be2ed85fa818b03bc15680c5095e0b7c1ca85d50b7216bc8428f9d02f245248a78047201e3ffc83a803b16f613748e8855703a6076c83690970d4601ac2138195064a404431692c485bf03142578fff030a3e7401d85f7143a497c0b68da10baa37cc6f78b7b1bf237fc6a684350dba195484d83ed1bee1e3c16f45f7818a12bc8a78047201e3ffc1ca8f9d007617dc2da812d025209ac2139047004207646b185e50c5a074c03583d72022487441b87508bef0314257914f072a3e7483a85d502fe17dc1358b7b0c9f011c8af91248bef37bc7ce817f018a3e2c2538265095e011c119841107da453c7ff8f9d027e41d42ea8df316f637e46fb8dfd086a449428f8657046e2a7c173845b032a2ba48e845cd9f160f1c25b84b9226616ca2e3c61b0bed16e68a4914f008e00bc7ff907504ca1e040ca82e705f60a441e3877e8b6b3ffc7c5812d20f50aae38382aa818b031440584af1be600ec21585e90b6a05d42d78d631c02011c2ea8b7b1bfa37dc4d08dfb22b2453480792b7204916d66f78f9d072a17a470085b5227a05b41358d631bf237f42dc8dfa8b6b19541e28241007636846fc92c7100a1f542a283d307da0b7c6fb40c59bfe37bc01d925f04ca12bc8758f9d027e0e5412085c702ea451c6d08e010c9e17546f98b7b1bba37c46fe8d4d1bee08442b683f1014e0b0c06287c11012267c2da8dfb0a8a12d457683d68b8f12bc7008df30076497c87580471f3a0e542ea8b7b1bfa37e42dc8dfb227a45340bf900f14d240b41eb88e300d516e62148a58895f03bc60842df8852171a062c7790f320312077c0ef0961049684283d307a2155c58540038fda1dec00140ef993e12bc5f38e011fee005407791471b4201641ca825d1f3a32640ba813f048234144208185085617545bd8d4d09ba0b0c05391d124e215142b78dfd0ca20854002879705be1e24409924f024915be13e86670b9a0fce69382b281df327c1ca825d048234146f984af17ce3804013842b008a10d41f98df91be21c1c3c28dfd0ca2152410a85f7101e204c40b87bf0ece0b7c3f387dd232a018400285b90886398424382c301de15ba3c2cb7b0bd21e12682cc9f04b23772681c41524e112be04b8cb70146340c6f784af19210f1e2ee8f8b0cb60f1c85e4d03993e2f9c666d0b91c9d327e0518dee993311048bb4bf58dae4c8a3c2c27d0f0a1754648825d1fee013c83a88410cce11045fa4c91a3e63fda06ec25d01b9321e8898b38989b12d484e4c198aca185a5facd27056608c47b191130e5a14bc6ea45fb8e0e10ac2fd841725e92fc60c2818f2136)) (q (ReplayFast.packedGroup 6 0xf6c5308c5d145a05d43424a2d872a3e7409f8c690bd610bc6338bff234228b43f4468598ce305c28d8c5d08de10ec01d8bff0f221a12530c0731d4128b63df8e6c90a3042c9738c6680e71ec403948199ce611bc73c45f79bc6389c40c8d54884714bc51f8f30845b2bf4428842280e708b403986491a462d6c5ac803508221b72116c073006a10442fb804b045917de3249040845b258436e4073806a10445168561045a47b42eb85f700e63df487a832501be0462528c24d19cd28fe7148f1f12ea4d5a516c411006a28b4822804b008e258436e903d1fca486c4234a2d945a38a44988d1a945b091c1ed852f144228ae1368a4c848f091c1268cd4944325d42898e2687b70f6c7494a13a03a2c4a0ebc1d70c3e3eca3c6c03b080a1e343929271239a153c504c11f0605071e0e3935887b73aec50480a501463072152c40500a60f9c2b982a500760f6a504cc8d0d9915ee8f2840b0af5134e6b185ae891f25cc24784d2932f1fcc269498fa44a3e940f647a39ffe42b48a79149009206523b9c0410de21d7638f8fa92105196e14281ef04b642142b28dbf21b1185e932857b8cba48ea2a8cb7d09e51476134861689f7158c30744df895a061c27d41e58f4607921e3c4df216d03b612d8c18812f15ec213406581da196c04b85510bba14742f480650ee62bd41e3875c92f739ec6834797885e1e5a1eacd6307a916e62dc8be684331acc10c4153887a054a196c07906590a9e1538a128223067c088497589da396a2dcd1ab0b7125ce2178dc086071b64181493b87ee24ea0e5c2ed0395177e1ec82de8aab15542ef41c985e60722182cd4916b90446182811092db17a450440c3885e030a49dc025165d19761e48aa883970bdc49d40ed8a3a025c0e5865d0e2e03b249ec1fb0c7d1e7e17482f904791dce3d58bd08e7f36f40698d968e230b7c70e4661a62644620e5c65d0e221e7a024c04701161fe401982e705f60a4484b81cb00911476685866083cb22bc39f8a3e83ab0b240ea81e52131145628a851d25791d3e01983c3202249f238ec3471d391c462b280968cc3025c2b28660845700cc115831700d51c2e5d88f6c8cc3025c85d86ed0cba1982376c5dd2375198637885dd084e025c6998af50e221dcc7c890b68c5f218c4b9897a8bfb2944510834914550d860c683608b9b02b4862813a8a831c2c85f8750893b0d4c2fe8aa486a712741a9834915351276531834314dd0d3e38e8a91067a2aba1a5cad10b1a2b321a2c3a9074a18f219fc34b12ba2ca44a54261927a09842d6931084c3265c2d1898e849f25b44aa833f12e9027604e8a2d14c229d41a28a9c82cf473c8c7900c813b0eac1a78a2c812f027403280971d5503163a28739040e46f204bc097007603147c584b70972385c3c6913315d903162a081670cc2014c04b86ed018a025c01d80531f16093c29786f90de21d3a0b3c09700a61bb432e8166813b098404e862f00ca2cd424e85e90f56173404b4261812e09840518097093a027431785e90f5601945df85cc8c5f025c24e85e90f563e2c25b84b91c2e00ec8998f9d09ba0f5a2bdc6ff0665031670b80971f1612f43fa85dd0cba1cac31c803b226615ec0f980c48a8326ac04b449d80ca127404b8261013a30dc0518e8a8a0b028494f449d812e3e2c2a085e90f5617740298e1710362b64282849d00762ba457c80c48a83025c7c585e90f56014c8c6881b15ca0fac317803b02ce15023a7c5dd0cba107c3a74ad980a6463440d862f252515060299075103616ac2a09096954f3ce470641678bba2bd47c584c30076309c1eb860f0d8211ac0b38af5218a15ec56c85428cc342e404bc0970cc22a9c04b8ce695f3397c3074aa7954e025c04e8c38954f47f404b80951d19261639c828a812f027404b80531fee16a204bc985013a025c5534ad581360b7a553c065186d26160328ce48f03028416f46a9808e001c83a8af90b550276646809d0cc30194755409d80ca02742da80a5000e198464690eb1dd519862c48c8d000e26122dacc8d05bd16ae553808a813b32340328ce5013a001c74540578816015a229c10b094110d610183ea81f7395407d8ce4849f378426384530b5503ee1278e9a80af101c8048f2d00ae3dfa062c5dd15ea109c5748eae80cb17740328265018a16a4142866104b609f40f78af5055d031602387f901160194132800712c2352401990b7018a2b543c090851616065407d9312818b019406283d90cba03b2032c0650d5210d48348e8c886b36b47c590ad008e022c83d86a90b7216d464f80c5005e41d41ec84349b5b00d4023808b0ff21aa44b0804b018a41d457c8dad0e0b17746e3865d0e09371e1348e349b5b17746138ae903291aa6062907507b21aa47fb80151f62001c83e40659d6a01941ec8ea905bd019675a83d9018a01944c2c5b5005e16e483d90ad193e3e2c023808b20ea10d6712902b0ffe008459985410a0e371a032ceb512c2011c3fc808b0bd21eac83a80c5006a2be40328ad51d0101961ec82df1d6a026c05280470bd21eac4b08cf70a4a03144c483f10116061421a83c5130a0194214864308861f5c3ea87d1259e36b467d4af9808e1fe41738291046e0122032c3d91d6a17740628af90c2201943074eb587b20b7c050809b000e09845f74eaf897a0f5c8ea860e952b) (ReplayFast.packedGroup 6 0x74c8e840f99f3a05e4744803b228e0b7c05083fb0a0a312c07c8c0687f70b7c7ce81791d1205d401d91470856134c12383ed0656194451887d70faa1e2c3e883fb07fa4c245b289a11ba50ff63d185b887f735fc8a08dcc86573bac5348efe81f30fbc29b40578d2a0f6c21b85b5072a09047ce807303de145429780f900ae1e0c25482a5103619640c283fd0142312c886865107f60cac51843fd895210ac21b8e07182638341fe865108860cae42a885315461f5c3ea91af07fe1f4419540f985be028461982df085610dc1ca8f9d00761ec412383ed0b8e1a0c744816d04c60dd41be8e8f0eae1d5435487211cf64afc07c885510a6137c2378dc88d071a0c3288a3101f21f5c3f581f11dce11bc77e46839e0e3bac77f8d8303e211bc08586cc8b8f1ec412383ed05be28748a88e890d0607c43f787db1462194473d8bc70c9d0ffe7e687eb0e0e171c11641bd87fa0ffc77f4197885e06f207ccb0101f2448448d819713591b3e08783e88d9b42246ca469580e63a322dac0730b690fa67038c4b021235fa0b5c6d707d1036e01a884502ee119c0b580ad01b516d67468ce10b52026c2da46858c8a1b3a2b5c43b0f9e369a27bc56b09ed108e32984228cbb300c63a810b184117de0868d5e86d3014c92a92ff25da212a039c36900e5169e343869486d3169c02b836880e71b3403945a780e6028e05280a318210da603986cd191a0da2230cdc307f6344a1b4cea500e50d662268b6e80e701cc75f42d593a6276419e89e4854f23a447041d7806a49c464e836881cb03248e840cf88de2444586849515e503263468d08817710cc2178d1a80e701cc05d82a707b601cc06480bb05aa38b460b8e27042e100406780e508c2119423381171aaa043444d88fb04720bc45b885d1242a11dc4968e9d1222121496e891b116613840eb40e59c5a305c10b8e27072a05d407281171aaa05ce086889a819f38b460b82171c4e14bc7148a21019e28145b88fdf123604346aa81731d3a092c3838a4d162203943788fa885ab02ec82740cf8472033c50242a78ca64a5a0d6c56d142102ee064807307b602ec0d6804d080e499491d83e506b224020d6c6531c5a3b7c79a851b17b62f64791843b08de3e7409f82991ffe193c0c28d9302161e440d68dd70f2a45243f5868515c6468205dc0c90176015e91d9265072a3cb402b865c8177032403983db017637d412383c907da48e402383951f3a00ec2d38465228e13840bc8e9d075a0a9c16a806b084648747eb85b71282206455d42d580d20b540d38c9911d9169e023852f12ea0b540358a0505262b143d4837517610b56034891b255a0c6c1ba89b10785091e023839500761c94119902100da3f940ed82f71efd02ee023804b072a09047ce803b23a249c41f680bb1c5a1c44713824702ea05e474e85a700d603e416a87a30bed169e2a2820d03b624d42dc8e30848f1c44713846f0a5e38a45108b01048e2bda05dc3ed008e169c8a3817502f23a741d680bb00d603e415385b713ca2aec10887a310310a9e7918f350a6e375a05dc5cb00d248a41538ab715a223b45398495017636322d3c0470a5e25d42d3806b140a0a4c56283750b6f26c480845a780d2246c9568375054d108e2a4891c819316a464680c880af076c02b40c9819216a2072c23920c23b82064c07307b60394064923908ce1c7468f8cbf1a1a346464a865307ea11bc0858add12220f2490e8069160a2c342d389fe848f11d4346869f084615a2064c0e5006a01cc1ed804b008e1c7468f8b5b1a1a3464329846f0b6e25bc5289085006a0f5c2ab906d048e108c52390c703a6076c8d8802100d61c3406484ea92df2d6c68f803507a20fb41eb854519aa05dc10886a9126a348a2dbccbf1a32146c686846f0876347c3298c950f22329c4b7824b0b6e3a724b7ccbf1a1a34642378c9502160f5c4b79085048e108c523891103a6076c08c89ff063a2c6a4b7cd191a1a11bc045826d2242291a49ad181133d1c7604c8df4884703e423d82e702061b9c0e98a5b092a22ca123ca4115e6074c95140e580e60f6c072852f2472091c51084231a3e34346068d18884748e41238a210a5e24d43298b0101321c442378e26848f3cf4329842281cb14bc01a807307b61c740728a21048e25bc68f8d0d1a32194c2378af7160203e423a847b12361a3417384950dce2c3a4b7c047049a026471687111c4e194c2378a4d160203e47e1885183b2401a3e4c7cd0f82267a123c3db01ca2884297824710a21f2468f4851848e0f6c0728a210a5e026471687c98ca628aa072c0470a5e3cf47988d1b1c52194c51f824d12ea293407c847b1f8603948c781e104e51c76297868514421c7412680991d0d1c7668f8c951a32194c22f8af68d0b14bc79e8f311c52363c3298a3f12ea042c07c891a8afb2584928456186fe1c72039ca61054a01ca0b7c4e11f3901ce530807307b605bc342422d895210bc289822c82df158480083ed17e605ba2a3c42f0af908b638384ca82df3b8491c845b18ba319c60b83c5087611bc11692150a8e3a7408b8bff02aa14dc4288c0b02de219a116cc67182e146c2978c69160212a4217822c8ed310bc4b7468594c20f6c342809f0e22378c7138da7041e1f043e487eb0ed224ec6aa8175143a45447148e9d1b4228844b9468580e6))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c0528d05072a02140038e89087210a4023826b07aa091c1f684430fae1fac7e685f51d2d11561a282df013602941dd4435810a0d14003841b85be0294745414b868a021400382df006a029404d814b24be33820ebc4110af9052e1a282df013602940a581d724160eee042800719c1075e04280071ca1052e1a28085000e0b7c04d80a50372106c6708a1d1016075c1f683bb0872052a20dc0850f62021401a84110882001c025857c87e7185c04243bb8c9620f21a2cc8d01090c0e3bd8b4e83f7175404284410af9028e203804d07ca11cc7f7872524e21b147b2846b1fe60364066926703a6080a042c0a3010905ce08f845508d5054690d85aa828b0a144bf826d1e7208e44e141098212043c0868d608213366c0848e3a81bb07ec59c40bf817e316460d8145181d02fe0a886a318290286029881b0b56040421a9096810b02146198085014237ba042c173010a11040f780dd187a02fc1dd8065060616cc12c8f9d068a340a1ddc441186e004c62242ab895a2d7a06ed1fd017e02140b98c3d07e6096420283bb182200ec06e82ab022e0e547ce8b69231a206c14f829d0cb22fec62285e9083610dc0858c3a886f2354476833d11bd101620287ce87e702fc042817302ea30f205fc0bf02e705cc3c0434589ba1a4c84543038cce00ec13e8bf51f3a362426e856f23a105ce8fe817285a304240878d6482e705cc3c042ab85b211943634173896202148c68079072a096485c87cf053e0a6c20282ab02ea045c0b985f701421ea472587910c96226a0b9c0a11c02191c6a68dfd1bba08540b98df6855702846fc42a585862292111cda708de2cf20b5c6d902d507460c7867114ae023c1cf8096836b014c40d918d24aa1fe40c58129102d02161118c330f02088c04288310882019402984c9068a06d40e8881b0322063c29180e5807601fc83a920b037a008405a87ff01c907461a28085036a1fd422080651c2e07bc40981d1040b17ac1ca41d1a3623f1c2348a1322f106f60db8a811bb106d622084c90a5e0d1401d83f3010a20c40de806503de01fc09f81b50142381c7058d4f08be10dc25482ab153d06d601d807f10360e5432c80530ff2385c8a892db143a16ac0108e8904d604048e08bb103a6074424e86f103e503be35f902a810b03bc20287bd0af215cc8e68053099211040f781b5068a00ec800872524e21e3418186f1054a12fc21382030dfa008406880d3010a09ac1c1820523ba20fa102c1ef03260ef493941b58ab616a2077c429088208140de83f3036a25ec34080ef022e0b441f58439109a110c3ea92e1258e1d52077c1b5068a08140778a1d1d11105e707810f1e0103be0a8897b07e606f41ca8241014238440778e0e836b0d1401d8205082e06d492f852389921eba0dac1ef1f3a36e470b86fb22f200ec02980d1004206d492a415182ba05446d044178992212c102c05324fe08121f9c4c90882148c3af43eb8d9e0fa40868d4e840b07bc1a2803b00a646343fc921b00a6385c1024345888216a218ec0230d090b467818d871086374a102d25525fe0b941f58fc304090aae220864300ad088e264844103de0aac20b82d1007630dc00982df188a09f44208ff720ea006c00e83f30dd60d1461f81930fea15343338bf5190e088c159831d062603a42af854f0ae1153622092411f62325a1a2c4c909da19ac1a243f396c230fc2208013188a210401d807f025a109c2ec818d1fee013c13e839504ba2da412090b903de15343338bf507e515366218b530ca23102168c2d105bd12ce1f89286882f0aac029854d072a00ec3e790b91fee090412e807f07da10145b4813f0966310c38384170836194464242798f9e101401d807f1036014c7fb825904f1153615580bf888202fc60844b38a461532155c7950c321e0402984b3072a00ec12c87cf2172090412e881b00fe10140c2813f055609e65b0812904f20082155c4390852214c2ed80a11b4200444078f3705563b62429c0a11bfd212e40d805310951c7637e871c8963110405f84b09097212c2d545f7975e043c2fb47db8ac61f6a425c2f702020fac2c0807d1855025e19986fd012d09e6029918d103609e40c58cdc8fe71fcc2664819823e179a2afc4630abd204e2318db28fb7436c61347958f2a028470047cf8f7a014c01d825924e201fc10185fb10351ea66668cca868b09f45fa88411fee1bac027819510920ea41a282b30c7e17942f18b2303e51e5613e918d0f011e4649c8e4a8f071bc441b8faf23a11d6e85b85651ed51d5e26687f321e5000e0ab800301811d560508da08e3b1bfc21345b7808e204c2db806a8d9b09241258d208d2b011c89e914d201e41ec64f8283205a401c10080d4829736d46b5814b1d1d00162a480048d0747d42c28b3307ae0bdc84f4657858611bc53c45fb8ffe008228fc7070a3e105a2e3c033256e01aa2dac0210a2b1a7c0db446188c2370c6874417885617ec20b842123fe110a282d2b11fc5052e28f845f0956052c54f448f8e0e0f1425586570eb61f043f4848e89bf19345bc43ff9d1e3a4c4d08e9486b3101c91d92650ac60d6423543fba3ea15fc64e83d687b715b42378b0880af015c0398e9681f311bc3c8405780e607bc1ed85b500763e741ca869500ae451c07c80531c2e206c2d58101212e3d8497f820309ba) (q (ReplayFast.packedGroup 6 0x435416c86c923a11e5617d82e90239030e2a48645018501ce32180728f2310bc4e68707120d123e217848e8b6f0dd42db4695a3561a523aec0410eb915ae1e2856a811314840444085885e02123c3c355129119762fb865c87d701641f543e788060f9a039c28500e51a1e34786868e7f3dd403241cb85ca072a384c4c323ad198638480648cbf197c03242bb9e9619820eac2bb03a90afe21d8bdc82cf0afc0b3403d8d2600f2177c4510e7d012617780488d0f1a1c346868908d246c2082c56d02091e062b1846920551d7e2b683f51b462bac24688f88eab35dc3f4466f8cde10041fb8f268cdf31ec1fa8c5e8b032fdc68881a31a6d135623787c50fca3652267c4311041106626a8419099d0a9608582a488ef26941a489a2889b103433743e787ce324c00a91d880ab100c82d804114f647642ab844d08ee0bdc2c080548d9b17fc08e44e98a5a13a20b7c16f24e1002600486cc8177002405d45618012158237ec0090f0d1bee0048ba683ef00240fb453f801214fa361c0090d851abe00486ae8d9f00247a446c780123d1a35fc0091d391a8e0048d228d0b0024690468380123462333c0091c6119660048cbe8ca30024653464b8012339a323c00917c1185e0048c6e8c2b002475f45f5801238ba2f5c0091df1177e0048efa8bab002477845b380123bca2bdc009178115e60048d1a8ae7002479d4571801234722b7c0091c55157e0048f328ab70024635454f801235ba2a6c0091b2114ce0048bfe8a4b002464a45238012355228fc0091af914160048d8c89bb00247a144b3801231c2258c0091de912be0048dd688e70024713446580122ed2230c0091a8d11560048dba88a7002460544438012372a220c0091ded10e60048f34886b00247a0442b80123ada214c0091871106e0048e8c8817002475c43fd80123aaa1f9c0091d750fc60048ebc87df00246fa43e580123b021f0c0091ce50f560048f2287770024686435780123b8a1a2c00917a50cae0048c1685bf002462442dd80123992123c0091cad07ee0048cd483af002473e41c7801233d20bbc0091a3d055664e8a08829700ec3fb8f9c824b002470240e79c2e2d5a052d19903f1026e08581c6810b117c073400982ee04940a5809b088202141ea85d50012019402c834505be02945e48eed19fe3c3c327907b1ffe12a46c2813f030a0b7496791430a6504960a5809b088202141ea85d50012019409280a519fe0ff4784414b82ee0554264809b088202141ea85d5001201941a282df014a2f2467f864f227a41ec7ff8047029645640b5c0e502fd05560bb81250136110404283d50baa00240328035014a2f2467f8f09229a461c1ca900f029645642dc82630b6e18b40aa41258136110404285d50012019416f81251c81026e1a2809a809b3fbc01a804d080e0f9410183e0824b0134203816b081600d40928900813705dc16f80a501360f54747409b85be029404d41bd831e12ba04dc09b0ca206f432880850f6220220dec08507aa00d467e841103f5026e1dd808507aa0e547ce8241027e026c6b1920b1d1206f412383ed0a3e3a420dec3d50136482c1ca80851ac617540048035201e01242db87a3229e461c3168bab02ab011c84285c7140e4b1204dc39507aa1104042800900ca00d404d80470f623ffc83a820504d6202c0de909701c9026e04285b90011022622f84528007117c161810b000500260bb809b07e602141ea8089001200d40aa8b25010a0b7c0528eef1e063a2468083ef229229646e985371e21055694c8d0081370fcc16f809b08820f54004808502aa29743408089068a0b7c052841b1a0105560aa8177868a2b520aac08502ee075c3d88589010a02240aa41d7810a0f5404480090bbe02942698d0082ef02141ea800912020b7c04480a50b5e34020aacd170af634f2044c085001200d41f883d901120f5416f80a5013605545928ce081ff011c0458193011a40b407f828282ab0fc41ec83d505be026c052808902aa0994670415587e20f6404283d505be0294744809b011243ac004815502ea119c0bb8cf708c2328c29b916919f505561f883d9010a0f5416f80a51d1202248758009152a05547ce9149072a091c52c83ed1d1e075c1958f0c83af0fc42b6864b0112021401a83d900120f5416f804721d60294341852506ae075c1618d810a6e350a0ebc13f21d610a453e860903ad0d5e6d785371cd50556042800907e202241ea83d908820b7c0528e89152a026c2f487ab21d625844c48cf708c2333c647864b0ada1494161815508521c5c134842b23ea288c5468a7d06ae1d34538442ba38a45b430a44298a0a2a2453f8965058e075e27091c481130fc4042800908820f5404481d714ba1a0420dca590882015a0ebc3f107aa00242d7808987b2110404282df013602942ea803519fe33dc04481d7131102261ec808505be14941f78647087210ac04443ffa1aa0b6423291c487e30fcc20d83d5800e0212004c3450012021400382df014a3a420a5c7b1010900260048085000e0d1416f80a51d3100261a28085000e10a416f8435014a052c87580090d2a0ffa004c08521d6110400382df013602946828429008e26241f884b30fae1f543c587bf234a43740048ae1227a3714045414b868a021400382df014a11540a587b112f5052e0a58455068a) (ReplayFast.packedGroup 6 0x35c53643df896210d426e864d0ada2b320a4cabd11ce125455a41439ffe1c6c93083df032905060a086590292148a0a0c1430ca2050429241438292050c2304125800e071c221812502860f82205c71108de15ba1f0c007088612c40928441063e0d5a016c521021600b41ecc45f0ead0f561a1834911910f161cf808e86c7006c00a80e286bf0194000435982da025c3384231a0ea09f43358c9723fa349c0478ff50a7a0acc88982310b0503960238fff08224564072800086070c0c61e83590b662f143ba4359800e30f219ac46f002a0074021804f07722ae40d283dd121e1b6c366832126950cae2018f72844b072c837818b044a161a0ddc46f03764342181cc3d0c32000402387f9201e18643ba828517190b7e1ec84ed0a3611bc8908aff088a2c2213cc413006a498c92c806e84ab200458142538bb619140a9424b81ee1baa124c69b097e09243658508849312fc6d442458d3e179c12242339c1e03dc6af422d97da32f42168cc68453092420d41778e4e28da0b1c4250f1d055e10b82151ccd030e324864518a10306255816108621ddc3be877b0f121dc43f68127215e3fe205dc2530a921e6c03d40a7939a3fac3cb406381823fac4e640018002102a014c4ad0ad5000621580010052018c051c3fd00260f92031c2790dd608a435f827907de148485c8259080a18541f8845507ca030c123402984aa0002006c09307dd002608683f709aa369a000c40b085600240b18001024a17ac290800d0a3e117c0ab810b0052018c221816d20f6045c195886880c710bc2ef80770956029c2668757210e1fa401284b11aee0b7c051835680530494085815708be10bc29085df0bb6071c56980750052011c3ab8443191a49fc1ab87b509620f14898400d82c617ac2ef8009001a110c8f8852f22a247c42588169085e049429085db0af62ea40e38ad300ea056c031884f05ba447c129802b233d003650e84ab00ee00fc2178ba90bbe2b4c0238c8d06ae1f3440e857d011a104413a862508810006215800904960cd4000816d20f500061f782330856058c116824b07de0cd40bb80bb008e176c04c8c8d24fe14941dd85710f6a117c0ab83c5234244c43f68001001a0c0a19ac163045a092c01a83350f6203fe07f83538d02015a19ac3ef0466058c116824b07de05dc05d85210132323429286510776117c03b84ab0eaa1332125c0090b521f9c125432b90ca14bc2518f848497058c11683ef049610bc29084290a9e115422f87f311c108ce04c86a2845b00241f78a1d03af026432541b5813207ea0bbc0990d09058e20d800902c605dc4b5864a82ef00244d585a882c702640048163135619620b1c1630a46087c7fc8807012a1dac2b7832b0f122fc47ff416380120d7c039c8210c95002620d8177106a1afc00481630a420eb40da81d7005e41ec3d8839502fe1a042db913d00e614bc56241d78d7e08cc1258521139a20543f78085013e14ca0dac6850d4614944e68feb0109058e33385f5107a148c324880f102a117c0b187890f7e1f4c3f78791045a021420e84ab0ade14446d08bf106a244f427c8721065611b43138275107e1c441fb9194801305dc41a86bf007e0fbc29083ad0012075c102868720f61ec41ca86810b6e0cd40da8ac4866b1ec402580470a5e2d348a6915901161dcc2e38503140e1d42125c09f0c2d075e35f883502ee0fbc29080090d7e075c119c09f0965075e290809f1086185c40a824b0bb619245a987ef0ab625cc7fe8452836b137c76f86ce8013057434286a3001227342ed8649102a2d4c3d987ef0ae20d8c4b98329047e19420bbc41b106a1afc1f78521075a08cc19a804702ee42b4017869520f6327c13285b71e9614bc0da87b105b20fec5378ac30a9e0b0c0eb8adf07c106d670b81b482ef1afc1d6815d0a421a8c0c1852508be042c1a98c9d21d60d642bf8177077619342b6884c86a721943858970866b212c1f7423387de212c42986950a5e0f9435f83ad0a42203401890ad0b6e09948a880a1008e1e0411987b107da0f543268ac50c12182c8e28ac711c603841a99007066a24143a943d5886a12bc29b83d490a720d4325484d932625dc3a689869097027c21448438c2e2734259483d8cce27342fa48358836208604c83ee903310c48b9448f80ee123a3efc4110fbd205e7338c4b042a3bfa002c2c304a2085400248138bba2bd461342119e7231cc1088c2c814b02b40188169253602921b1c3ad0e0e0d8a0aac15523c115d622f899711c10f9e2ba83e687c71fd48e8432f889e42420aac227149e100c93886c5007611ac0aa844f065e0f8a404ca391152123451d47f78cbe177471a837d0c1d1fd622784fa8cab195421344fba3aa13ec2354629993a05ca30dca2f091a28d2197c629084d06ce3348448818f1fac383861b018d018e056803f065e0b3c94d85570366018c0f647e580620454191806a87330ef4193436586ca0e623ebc66923c115ce28d85210ae51f5629384b5204e48323e7c88710fe11fc44043dd88de0f723d7c5e50bc6376a3d5c25901ee00ec03f808104ba05fc7c284a323a249c42068cd68f531ea464183f518c5128e64e881887bb0f743e287e50945044e217811289bf186426f40bb899210c405d86848f530fdc2008f2e8f371e6c41a4155880647640aa83d285b3))) (q (q (ReplayFast.packedGroup 6 0x1c670b8344806700cc003804d02ea0994269807120f613846a489c70f4501c600380fe809300bc0248071000e0b740da800706be0812038c049008e0134038907b072a034406c885080e3192c04c80ae809300bc03880d30676012406b8183000e0cec1af826f008e001c19d87f90e9e1dcc04b894d12ba0d0c4a54049806635240238007009a0cec83d826502fe44f41ca85b70002047c2d3852f201e0d847d4833300924454115849d0ae62cfa069c00704820e54114864a80e3001c16e833b0002019404c8d4503f500be19d81b9005e10a4000804d000e011c0328071023e2d047d4826b0ff20e5419980d703060cfa038c07103720004032804b000e0cec0698273006a011c83a808b0ff24b6c01081b70d261a6480c9251224a0ccc20881f921ca0c5404e40d3800e0812038c00100ca001c0dc833b00e2081406d4071800203d43958065006a011c003804d03720cec06b8273022a01c436087411f521bd408f85e5047e18e40c08203068e034c010407180ca06e4003833b04e6035406b872b008e4a8401a804d01e611a40a081810f0e253406f922321ae438406983ad12b61b940388f3f166611041e485b08283011c7ed823f0a160ccc34c9154822b011c950800706762ec41e190110e8a0c4c18d8f3f1072025c19f81830a32060207ac001008e4a8401a800706760f8400080650096001c02681b9067604543608fa90e4e1bd4348811f06a2193c37d80d504e60604127894d01ea0d1a08ac065000e01340dc833b01e60504102833b0df606e406a8273030204520a0c9f1047d04563c3894d12aa03d606f81a910b503ce003804d03720cec5a080db03060354139878681b744f406d402f83720cec214804d000e03cc0ba914920f600bc27084e3010216dc07a8a5900ca09aa07ac33b037201345a08115093a06ac0d3814102860b0c46491eb01ea44020a1c5050a3615320a0c49d033606ac23b828e822b0cc4910884681e701342338007009a106c19d81b9168209a404c80d5067614940e3868305860a941d6870b143d036e0bf907a81af05640ae857881ab0cec40f8243038d02c689e85a8815719ac13e8ff7011e349c027818d15b501ce260818f02da109c3389117011d01ae4ac89370cc608e2026c047006a02ac026807320f647441ca8fff2416074c0ed802100d604a406a817e80e701cc057c0070835015e0238007074a40b4037404d806a0f4405580011ffe0134023840700ae0d840c780ae80af001c0558411009a3ffc0008065016210ac4bf826d080e012c01a804720ea1fe402b80d701b603cc17e81150207040c4568a49092a28f2081c103115612345214103890211fc45a40f3800e258206dc6d30fca0bf206bc14102fa254c4a8848108fe216c99b895a8163011c003907b040a202c0b540af80020194003852f08f60654405826d12fe10ac1fe83ef07e615cc522405781fa16d423c404da2b2015c055829105ee0b9c01a8007009a14bc06b80af0da202c42e58f95046d02c601a8291104d02be00385d508e602c43d880ae81af0bdc081851508e902c60238057000e0b9c17b8237006a0a440354057815600048ac8056815f026434140578fbe42dc17d82f705e60b9c055804b006a001c91d83d71f62159c29786e7015e109487d8db100ae02c45d887430e6e190406b80f306ea074c131877f212e17fc0a084ef01b503ce0038bb105ce1f7c01a83d70ace1b9c055852f009642b4079817d06e6463a079c2fb05ee0bcc02383870efe0754881814109de03cc06dc6d10abd035e37f922a81631f7c01a83d7009642dc2b380ab0a5e0b9c37380af016218c480740b180960bec87d8425006a0f5c85b82f3008e1bc43b986550672115c010910303a6463c1bf90ad02f902be17d8007008e109c80e80b108b20404048862d00ad02ae06b8065015e0bec01a83d1082247140258007008e02ac38d92611b9e015c35482fb05ee0bcc17390850aae41b4213862d0bca407404880b124e60aea055c0af05ce471402380db0156463a06dc0af05e6035c04b8065000e403c06d862d0c6a015c0c8900481b7001c05782e705e60f0c03282fb0096109c93784b9096e46c42dc827307fe05ec2b040d7815e0bdc01a83d10822471400380d70a520d4c85b855301b606dc84b884681b7001c90d40d7815e0bec17b82f305ce00d41e88411238a012c00380d706a6486c64340d78e2e477a057d14f02861afc01a83d1082248ec8e2804b000e011c7ff80af08f606548a484bb01b61c240b3841300ca10ac85b87170aa6158c16383ff09d604ac20e84350c0a16dc18886a50e021cd422980d705320d5c25886fd0a3e195c16e40d78d7e001c06b814908160eec1ab4453869e035c55b847f15a110d604e8b8b219d1076304874d0139104e02380db0976452400380af0d7e471402b874d0e82025c13784eb013a04a488183fe82cf011c25d8035238a012c2cc84e70e1a1c4c094853b08ca1a92057c03507a2104491d91c50096001c0c784b50a5245a4124842709ca139c7fd85390e2615a43528167015e03f40bd8c4d14b1059e0238021220606c40e98167215a05ea1ddc09907750f868088fcf07850f7e2c985971401052635f831120da13ac1ef846f15762ae406b87350b962b044ef861d0b2e1b1a06bcabf0ea242d454c81490692) (ReplayFast.packedGroup 6 0x224a031c2850e4500e60168203035220ac0bf81d117f630fc101802d1876117c608810b006206a441587a1022e0a1401c8ea7075a1c8c7538c3b0386318c23788ff11ce047c41b8fc506ca2454466834911b500e6101802d1876117c608810b0a4200c40d4882b027e00e408b8285085e46843f687e302aa0da40e1806308de02241fa924d0ee61f8448a406398aa018c6324155840630ec6088031035220ac09f842f23421fb43f181b307da02242378155186d06a60d4802d805a482c6114203982200c45568c11006205d4142803b03f610342019147180a3104101804301ea02343fc86b522b2149c12482f905ca09146f44203988a0fb46088031080630dc3268031087a15b479087c10f8e1e2c3fe8c4317f6176c8a08623187e1c842938249048a1f52016c285037200bc2d7802c83f705bc6088447006100b661e802d03f300bc621402d982207e47ce816d180a28742178bfb005a30ea0fcc02f037206a61428d4482bb1c1c0ae842f035107de10a82171bbd075e255857481bb037417e41d59a2a2fe466f819d1a7d072638381c793b6275419e89e883773ce44a141b59e263bfc78a8f071dd6374474485db087a123a0d8c31b07660272077cfa901de1c7a0d4c80508421ee207cc64507b501ce6278073180e311c07c8bfc834f30247518c5518ae0c7c62d419b989e301c62385371d110646390814882f70bdc02786b482d7064c7b7414f81323042092c29f01ee097492d817e81bf13040c7850c806f287401b80f704d6020206bc4310ec1034e33682b280e710ec21f8eee80af32047428f591e5606747ae402f80ae0fbc85c8057018a00bc04f841a80af00ec85c80c50676099491e807f00ae0e5411c88f701a6474439283ed01ae45447db807305b2037c08f86730896183c28885dd024a0fec079808d011e010c0c2867d029e1d2c279816b032205ec71b809f18e50646710809f18c105ee0bd8e45183e002c71f417b82f6027c2f88c7e82f7027c63d416b9c1a3c347838eff0be23baa0a7c2390ea21b6c0a7816b1896399c1f48ee51e06067477f416b82a2045c0bd816702d6360a0bdcc251cc639bc73582d1087a0f720b5c11702ce361c5fe8d7b07d606720b3c10b058622ec21b88d103ee234a0a8cd4f1c2238346098ddf1c06067408683e8829f0a2c1448293052e297a06bc673007601fc06991d101ae031419d844b09c205fa06fc6070c16138c3fa842681af034c8e8817508c6035c2ee865f0c1e402c32a40d78076034c8e884630f0248f447b90b91e9a03d400e80510b0a036c40882f505d61a9486d86f10ce6183a069c3950c12402c06b80d322a20e543048449079200ec2b1805704ca42e4062833b01ea049400d8051011e036c51382e301bd035e062833b0076034c8a8821b072a182422483ed0c0a109c22583c900fe136c28884a70c1a48f447b90b900ae099411c9075040e3ec4540872109fa1ce437c8e6118da1cd4010804301ae3a3c7458e93029310ec0dd41418b2e16b456740e595a22b3455d8ab70b3611fc77f40d781ae0844149829715a22aec23f8ab681af035c07283430532285a072c29913b1035e4ee89e313ca279c2c98ec681a70e543028427007601fc304844b09b6183491e88f72172015c1328239018a0cec0698af5040e1ce40bf8c2703de262c4e789d081a7031419d83950c0a109c304844b007601fc26d817f072a1814213803b00fe031419d812d024a023a062c03b24be00ec85c86bf1d12099491e807f0e46015c11c82cd0ce620b4225900b1af2070c06b85dd1f1641d40a080c502921c9c39a87310c6e46f454080d302fe31b4010808701ca053c70c8e131c2a11bc9a583df13fd053e0c38db681a7035c7c586bf00ae19cc225803b247a42e4391882d201617740a48731237a2bd474480d3184d052651b82070d3e1a2c58c91d10287454423540c58bba03120a0c9850c79035e35f80570ce6112c6bc8511201620b4132803b247a42e416682390e460e5403f8e89024a02340e4808f051601440c2874b1092161409680d7084e37c4302905f09e612a462d8e711e350496339900b105a015c01d839500fe48f413290b9022a247c04592a70506477400d82f505d60b8c8e583a7024a05fc3c082d30dce03a43a884630c0e1952092d151027a109489a83e2822b486c04385ab0d6a04a4100802080af00ec7ff900f0e7e103c02b40ff8b9208e207ac151011903ce3d3872f074e023a072c0e513360a5c4d440e585320a4c4ce40df85a603a206dc6b5009e065449f40d79c26027c62a40d5860631f2069cb31013e2e02068c2f120c902be45088990c3a226a052c6f10ea61be46d4406988760f72026c09f006100ce0d886b4806300c404c8032809315b44364033815e10a2018c429005e1afc01880011ae6192a018c031085200bc35f80330c96019401a804b008e001c026907b0f6216e483a8f8102da169c07286a8806700bc35f920b0c9500c6018802f0d7e287432540318852001c026803108ce0004032841b049a1852018c0310852001c02680990baa148423385b2806301e4214804700623d2c026845b000e00bc35f89610132175401986dd20ea1fe40458411080e44942338069126202942218125029e0c1401582dc806710a40268467000100be214802f0092091c057803303ad)) (q (ReplayFast.packedGroup 6 0x32c008809f1ad5053e06580b10092004402a808f01160054040807f02fe04940628267004a064c0858db51d2210bc0a7419382163a5a065c0b10092004402a881b011e022c00a808100fe05fc09280c52416010c6d08d4d1bba00946f98df91bde0fdc470820f207d01560088055018b043c0868d4c80ab01247ce8193022e00440249159016213b40bf833b241603143758055072a0dac1be837706ea14ac2258447081a173c0d591d1019211e436886b90b7a40dc39986e705ca0a0c0de80cb1e7222540ebc47d1125032e08b801102a2032c7858f091dce3c1c0d18e688197148422f845d019623742fc88ce837b2424448890311823ce40fa862104ed06ae2259159107206ac283862b0946109a0d5c509097a11ac35d87528353072c34e85e70d261a844114127824e23b4149889a824f0a6414b888e80b300c41c040498a5601240d4812700f201620d4c1a7022d049e8ac80b102fa20bc0248869034e0154223844b0022103409388651072219c24288710d7611ac3999212824f11f4248886710e211e43a4868d10c617440d5867f10b2030665c8217198d01e6087810d19110126058804900b3069c0084049835201240868095125e353a024c059022e06a403c817d0dbe03044c081cb194223dc71f8e1f13ae390c2c28048818306a436f807902fa368404a892f0862008c6a78b7f08be0a9c47081d7030a1ddc3be80c10e061e243b88e89024e01ec1948241070a456448f838707364c120d4c0eb034f103c01a91e68337001c075418f8a5613e2058c12f0162286a0bcc49704aa33ba06fc8b310f222dc45c888d072e1ba479c853e8163037c0584177a2b211e20b8c09507d504e60878c9081fb32dc10f8dee816313040c781bd016200ec0bb883101fa04e409e816d012e0e8c1798281107249c4331817082ef02c489e84c1037a063c0bb8091107e013c20a883924e105de058828106b23e72058c0b1025f063c097892f108200020b8c63f0b7e0f5a097c671209204bc09c8171031e1304016813c82cf1a6c122415989b2183a0aac43b08de1efc3e884f71ba9053e29083d8822b0454491814b9242164c4924115854612542408b068217027c00840eb8126004206bc08b011a41bc13f811481ab1fe449940bf815a022c0479237002a013c15e839f0ab203aa05dc585261e014404640a7963205dc8384073874204d40ca402b8d124cf2008c01117de053c0158c3280ab100c465403986c605a413840318e3a0ce2015c429005614d461e402b885200c40158c1104fa023c0c28ff7008647f461b866d0892112c1f68c3b0be214ac61f403180222fbc0ad8c10805700445f78039184600ac0188c43188a10cc21480bb1942310201cc429249a10a433f8031188631146208645099210a40e5803904ae30d4383877323c230dc2c2856d164100e60e58b2d16563504157827500aa45641dc803880ab310461d8031188631142148c3f11ae015461b4039843a0ad2018c03900e62cb459580a7188a00445f780bf187e096c60880310cee493432d90b715621d6c62080d508b630ec61b932d08622f7a01cc039184502fe6088f4d0061018e1e380ec807310a422684291e9a018c01c8429017e06e433980a7186a030e0e5871904be184c1df933f1a82178411d8323202902fe21480731f1214ac03180a700e614d406a84cf0ee21fbc33b91e11ee60fb414281ef1822056461f80d7017e1c0c30780c3168a31dc6328c270a6e3012061c76b0f7e30ec620899f186d02fe2ec84cf0ed610c403a9247186d029e330807281131bc47c640739866304404c806380222fba01cc14f186500b604b818d078900460fc802d0bd2018c21483950482022406a80111942097401c8c110f56311462085db0c8a2d4c61f4011982200b40538c4f0112314c2ed806301aa10bc2148395048200ec03f85170022301c0b68039100a2d4c20680c28023018c04480d5005a029c627851718a610fc2ed842f085200ec03f813f0242061c00887e903e242a401c845b143a47640398c4a814f02240168c5300c60354217842903a2301403b84ab014e1fa46bb8c4706b61e3447b40a79822018c04480d5005a312c29081d1180a10bc4b984cd0072117c50e8bfc811310a401680890cda30ca044c0630852199483a8395007601fc01681ef089247841f680890792029c12c80f704ba09f44208ff705b2476c64e85a7007230ec0c2867d0086013c2c18c11022e0ee45fd8167185230c42f88c2e814f00b46194089805a30cc031842923c2112483a803b07ae46d42258665072a01fc01685e904b203dc12e827d10820b643c191db007230ec31f867d22421ce439a8c11022e2fec08588890e0e0f546d282c3118d018e60880310a6a304401881fb081a0fb40ba8117007601fc0bc9147029600b46258c4717fa31440cd810b096a149c92d9159155a0824629856d123206ac47587370e86142441c910680732da4744402d805e310c608802d143a080c8a88c3b187a14846028039186a12ac0538c44807330440188203005a28748a88037050a30440188c05017e30ec334903708920fb401c87d7249a069a01cc031187e14dc3918c36805b080c6088031022e00b461d81a910561e840bf81d1007231e406a8c0118b219a408583ad00c6070c62f846f11ce244414b839b0c3e) (ReplayFast.packedGroup 6 0x6ac09080070022023413a8073005a02f412c8773019e0a745a682fd00f60a6c08b820302be060c430886f10e62164431838b052a0d0c3d6922c80f7090402080ad17ca1a1c98981d903c2074c81585cd08b604fc06c83270db604a409d810f0352008c0db807b243e10c472041b78ede1f8c24f8df308de37ea0d4ccc9198633142a38cbc825303ec0748cec81f71dbc3f184a5021e37f2074c0230126487c72540cf84b202340458ca111ee072c2c2867f050a07bc29a814f003206ac0038011044a0ba43698b4d09e204740d482a1084e04b42d087c319a22daa05ec073011a09d465088f70396161433f8449050a07bc29a812f029e006400380cf04e202f45f281b70d261a2c34c9019077203cc15a85d10ea102f608b82030179033e0458f9d007604b40949136817b09c40af818310b621b45c480e90ada03ea039c08d04ea022c65088f70396161433f844b0a2211241f6812f038614d40a780190356001c008833b010601cc0b4812d022e080c213802b0352128c7248cd7017a0a6c0e685d10206244c04981a1037e33942378069019e24340e088cc837f34e42c08d348343322c6698cd90012336a05ece49077e14440038011056a09041bb83270db602f472e813b840a083c44c85a3124102f605e82151136083c44c40bd822a01a405e8e44822b362c6898f29100e3c9a05ec09300d234d2039c3bf0106023413a8ca111ee072c2c2867f08960a140f7812f029e00640d580070022045415a80730e7a0de405e811704060c9c07681f705f902f633f83bf022a0ad40398379011a0db4225873d0e62143c041833b194223dc0e585850242001c0088285016e2f9454084f31cba058c05e813b03422a144e98a9314ce2a3c1c986e1061d06861838b17037e285209dc13b0c3a06841838ab3163a0c0456b41a194ee2a5c54381a114d504ee09d8a7114ca2a2c54181a187160684298413b860e2b3c5558301162902f6279898d017a18744ca830712c502f64a28991037e25a2039c3bf011619fc14281ef025e053c00c81ab03960c4417e82ff00e6109c05e822f23de2f92039c14f098a01cc079838306321d4205ec007003204bc65088f70cfe023413a8203022e045428783bf056a020c19d81cb0b0a14d4142842719ae128c1eb801702760d9c05e885910de217c435886d03ea0862101c011021e0434084865d1ab6354c46b8d5c817b001c08b8011050a122410180bd021a042432e8d5b11ae354a05ec0bd040b24a444d8591124502f610282db0f761e9410788d3017a240a107c58b0b2e225a102c9e111d5080e08781a111d627844764115877e020c046808b194223dc0e585850cfe112c09781c30a6a053c00c81ab000e3f7c14d81cd06fe01cc21381a923de39245f2926900221c3c39e87150bce1a7c29c846b0206244c08782030912283c0ea81150bde0684476420390ce219423f8870839b022c650814f003206ac0e58007062a06a411d842700820734099802083f7176c15f41f99986331465e80091911074628d800a82cb0fe48fc41639a7a024c7264069808a01a20a7c04f0316022a076c0ed125a226c2cd892881db03b444c8593113903b62cb85ad125503a66688b3719dd00660d58677089a04bc0e8818b037a0062059c10f0f09007e2c5859f1255006629a81d1035611347c485111ee619dc33081cb000e004414281ef11ee00bc2c2801908b60f2400f80b30f02118c074813f0e52109c86d81f70da60ba43308585005e001c00884f3047603b43818bad029e2d8c0498b92829f1064869842d1742024c5b940e9835619dc0e8853500320a140f7844d0cc2072c47b85851ee60f2400f80b3079600bc0c2812f1f121444003878f02c6129c8be860f0482096c381873d01d213cc8d183b701c503a6003801101d207e40a78e711a26059479341f99a6a05947a840e9800e00447518e9f1ce23c62059c02f0306442c21287f4803f14d40e8818b025e19dc33081ab0396007c05680b31022169c235811f07720bf437180f30a8100660e8812f089a23dc890866103961614017828503de14d40168677000e42dc3848019002e006c056812902660f5c046815f21aa109c30187db0c0a0c4419f86d3075e16845e7401983a204bc0d5844d11ee4484384866103961614017828503de14d47b98f890cee001c00880e920560f5c0c180150032442c0468811084a13148be860f01e60a6c14e873d09e607dc2a040e98e1242dc0178011079a2a043ed856305d21b4c278823b05a61b3407481830b4207de5cd809316d50746097844d1ee63e2433b86610396001c142881b0116023c2c2801b002a007489d81d1005a04dc09e81ef0b3a1e040fc8565079207da0fcc13d0976129c2128137027e144400380110c22183c2a1824105361c0c39e8e3d09e6269c0d38b6a83ef1e041eb913505d20b4c36680e883a3022c02781ab089a19dc0dec661000e030c358933f0e320efc188821c835709ec0c6808e82cb05940d3c02309a1064e6508ec6829f10ac2068ec681a709b44bf8936819707dc55340b184fa034a02ac0550162069c7ce8011125e0492058c0b103a2092c06540b1816205f2092c125013e025466041259c0e024c67b40cb80aa37dc0d3801100aa020604f8e8e80ab069c024c04900aa023c058808b002a020403f8125029e)))) (q (q (ReplayFast.packedGroup 6 0x112c015827d011e0614039805700e600ac0a7867f0892112c13e8129050a07bc5fa80ab03960ee415881ab01620ecc01c820d011e06147fb80430a220fb429a812f000e0044087802712761d943b187eb0f7e434403d809300063a0c66d80850106394a001c67f08920fb40158ff70086001c008812f0a6a3284225851104fa023c0c2828503de2fd4055814f03960ee4058820d02520ac40d583b3007201cc087802700f6024c49d87630f7e43443b287990ef209047668007002200940018b4f1d46003c04181c50a9234d203dc02b1fee010c33f844907da01cc0038011029e072c14281ef04fa2fd41dc80b1041a00640978535089614440478185015604a415881ab076600e4087802712761d8c3df90d11dad009e0138d67001635a2013c02700c21d8c3df90d11ae901ce015814f0cfe09f4094828503de2fd405581cb07720ac40d580b1076600e465088f71ada006465088f71d66001c008812f0a6a328447b867f08920fb4225851100563fdc021827d050a07bc5fa80ab029e04a40e583b9056206ac05883b3007237cc087820d004a01843b287990ef21fac120809300e6068473a8e77010607c47294073800e004404980731a263c9c04180031e3101ce0038011012633942a4808301363a6a01ccff7003203dc01c40579bf214440058dfa805719fc22483ed194223dc14281ef0a6a04bc0a780190396001c0088073002a0074021802b027e3e7402b80b700f6037405e80e71c46393c725819d1bd5039e6f980f1196a039c66340f180ea10cc6fc80f101ce379c6f684a90f9103c60b181fb1c89039e0d18e00817b001c0088093194200ac09f8f9d19da006429a8ca111ee19fc22483ed00e60074015813f1f3a072c0a7828503de112c02b80b700f6005406e8007025e02f407385850a22070c678867f0396001c00881a30ada10f419a8cda81cf001c008809319c903760a781cb050a07bc0d582fd0a6a19fc09f8f9d00ae328409780191c921dcc0af878f0986131407990fb1f8e263c3a840bd8022024c0ea8d3a816f072c0a785350cfe112c015813f1f3a01cc0218ca111ee1614288844907da04bc0e18019000e004417486910d2604742f38427094e02dc08780bd17ae2fac0e08be8817b024c5b58b7301ce03e45b340b797262e745a58b9b17422e1c21780751b55015e1df84f1077100ae65088f7050a07bc29a814f0032072c00380110056043c08680bd016e0efc02b83b8816f00ac0038011021e2dec03dc019194223dc0038011021e043405e8073050a07bc0a781ab03960bf405b807a817b001c008828501ee096411980bd021102de083867f194223dc00c80070022392405b81090cba02f66a58d5d0346354a05bc015003605a48cb407b80e6006c003867f194223dc14281ef025e053c00c81ab005a01ec13a8087016e080c09e82b5098613141388fc716a901ee15982b1043a09c202bcb9317062e745a58b9b063a2e82015c1cb029e19fc650828503de112c47b858500ae0e5405e8073035600ac1df82b1010e01ec369832301b901ee0978073003619fc02b802b077e0ac404381210896001c0a781cb19420a140f788f70b0a0e5405e8fdf01e201ea090c0f3216a1be409e40f182d20efc039801b194223dc0e585850cfe04bc0e18535024228a41bd836f027a130c8ea87cf01e2239c477847f11c903c60cc830b01e101ee039867f00ae00ac1df82b1010e112c003814f0396328414281ef11ee16141ca80bd1fbe006c09781c3024204dc42b886310e242d40cc830d01e100ae33f844b000e053c0e5801919420a140f788f70b0a015c1ca80bd1fbe01cc01680b7011e0ac401583ab07721d2c3a2873907221a4434985e7084e04b4811886d10e221cc43a859300f502de33f8007029e3f7c00a801b194214d40978019010e0a8409e8137098a060c07980ef016d02f60038011056a0ee43a583c101da07da05bc9c90ea1015e12080730086328447b81cb0b0a19fc225851108920fb409781c3050a07bc29a814f003206ac00380bd011e061409480b7056608340c482fd043a0c8c02b80831f3a1e0c0968751084e1bdc0794057802206dc0e681c100ae07840df8cda83c3008c90f906300c107360088ce5004601843b2876d243e024c71141c188de01a44888593121d06de0088e5d004e01843b2876d01d206fc6898d310be2331a0c4c00705d22d3412b823a816f16141df83b90e96187c0768bb68057053c33f84490252023c0978ca111ee070c14281ef0a6a00640e588c310ba04ac09688bd084e00ac1dc86910d26179a015c02b050a0acc45f85d1118a11fc46084a301c202dc2f988ba8253001c1e08fdf056502f6039801b194223dc0e585850cfe04bc0e1828503de053c00c81ab0242001c043829b053a02f4067813d098613140798129022e047406c80f702d20ba48d88270825304a40c48309036d062647988eb11da21f40c488e6836f0a140db888b110a220c43d86ef071e165c35741b7833203c20c4c59709ea18747ad40f1871a0a141da87b70f2606240788e011222243c30e8916825321dc057888f03323802067c36b005902f609b90b506da1d4418882fd064a215c431886f10da216443a8873071a165c03dc6e90d5d01ce65088f70396161433f844b0a2211241f6828503de14d4097814f0032) (q (ReplayFast.packedGroup 6 0xbf41f6845b0a22004403b807b07823e6c4be803d01021c0c39886391666010c011c001002204944c0842f09961fb43b387e30942020c5708023012600a40304083812a027c0074081800217a4136835507123a2403ec095013e32ea03dc0010bd2038c16580ef04de05e48df4077800217a408380e3062a0b2c077826f02f2017447e89c280e30004053814f247241d42278af50022045c64e84fb23aa11ac51b85830d1e1a9c36486bb0e7218ec88a8327041a08e403880431066021c120826f067601dc244801f07d617dc329807b15922a145828b17091a044203dc34b033e01ec5478b0d02220254007407b8b1a26cc5848b21091a462200fc01f125224b42c68922803f007c0a54077822e004403b865d005621ac437859f10e101de039807500f204e4660407590d621bc2f6887280e700040b881e080e300040458133026a07641c2809d02be05e44ab8ea680db178c61540658d32179451b40638002018a02bc00100221e7c4d384f31d8e16945f58b7700ae2f52031c2e1047a4b02025c0010022012c706805f812633f2025c00100960cb44c08cb9028e328a025c595088a0982015c0011c9634ec04c8f12805300040654027926e253c02f885a803300040258035008e49449318b2705d20be40368f81039e033408c400f855a32f2006c00103fe170c7ec40078ca619347a74005800200440408df680073a3c000c02b0032003c0068f890a2200040018007002200146d0802711c2117c3bd87ed1031009e0028df68033006400689ef001d00660028027005637ec007800d000e000400c84311bee19dc33080291942030a015c005001e14d46fc4029800636840008007002237746f98df11d5a053200cc00f0396003433b8f731f12198400184090031009e00781cb001a19dc7b98f890cc2000c0548019001a003c12d8285000a07bc33b8f89000201d4003801100c63dc42ec80270eb6355c6ac8d5b0d2e354a013c0031b42000403a800700222e3c5cb8b93170e10c4014400d801a003e00283ee801b003400180051b42338c6508001004e10cc03a8007002214d46f98dfd001e37e2006c0051c02338c4eb800c804f00146ff400d99420032007c4ab04410036336802a800b066c000c00f004e0004002827d011e06147fb80430cc247f43368bf5001a072c0018007002234ac6588b6d1a2a332488983f7055634da013c001000a09f4047866d17ea000c1708231002500160328001000a0034677800113de000429a80268033014c40d918d0b5600640808f60804f000465080011f1214440398071004e34e2039c32b000101c603881cb0b0a33940008f890a22000c003801100e634bc65584ad1ce2061c6614073850a001c00081ef03863e24288801100e601dc69a800b030e331a03bcceb000e00442b6800103860a140f780731f121444001846f00160614047808b04f6013c0188aa10246260c0008677000606f40c04073887a00047b983ed1f12144433b81cb0006001c0088b47195a32bc005856d030a022c19a8da080e333a4017800d1d9100661ae807d02b2006202bc077032d0036006892f000100360328057001a003c0008003000e00446978cad085e01dc2558ca123c234d4688802b044234e2032c5350001015e006800123c200046508001001a13b4015800f000e004429a807b0bb601c40c28057011e09d403240718002000c0078535000e00440388ca5195636840e88ca880e3003c000800d09da00ac03d85db0a6a001c0088077095a01cc038407b999634b428d802680e701ec0398d2c80f701141fb856b16be10bc6614073808a3494694842f03cd01c60078ce480cb000c0038011194a00e4657405780ee061c6618cbd032e330201cc64502c900ae0e5800304fa3fdc047804f135d009e0018007002232cc6658d1712be34b2012c027056e0092013c925116a17bc4964025914a23442f788d48033386c29e8c2a801f000429a8004801b19fc00040058006092a000c00f0c2a0014123864b000200341ca829f231a0ff2006c001001a19ac1f2400d800e00440d1867b07e1001612c864a8003003c32580030002003412c80a30002001414281ef0006001c13e88411fee41d4009804f05fa21241d482b30c7e3e842e085c50e49003612c803b0141000600c8001001a1afa000c2590032185412380a307ca009c1d58025231a000c0b5833b1f56001c00886450a9208541ca829b0002282c16a817521a9009e01386450049009e8c68251000e00440e59159000a0a140f783b914660a6c4f28215004b10141f84019800a0a140f7823080270b9c880400f805e192a006d1a70001000e0068285000607bc00c80010cd609f45fa801300ca04bc29780071fee47f442090751a4e0ac40d79121031a003c12e8f630d6e3f7c19184150e4e1d642418b3b203210e42c182c4803344bc006401385ce0bcc0c58b38801b000c0038011001a000c325400fa0de2ce2002c07100261f743234003829e00640e58007050a14d400181ef000a2f8c1dc80250b12009c69580f70106096408b8d990cba3a7c0168e7f05860b647ce88c9118e1e0c1a188d8800b000c29a8ec3004a003c001812f000e00440138ce901ee020c12c8e9f1d8a07c43f8879d1ae2001472c40278336003a012c0030325003e6fb80038cfe14d409780070022) (ReplayFast.packedGroup 6 0x138428881271f8a43d40458185005600f404f8e3e807b3b540048eb0805736746cf800b1b15009e00083eb042e016a011c00124c61c9408b8f9d23a2138422283ed149e0e5401785110022008c1788fa50c3e1d443908027021e04346a98d5b1ab201142548148804f498c0088a4f0e4a11147ce91d109c2045c01383ed003e00ac04f8d5c80572e7c7ce813f072a09040178511008a24ec3b287630f7e43447ac8e451ea2031c6bc402780020fac00f80259b063c1c77580091e19008e000802307d6009444f4023804604ec44b889b113e027c2f68e4a804717dc02d810f021a13cc3298d510e96489416a4017800213842228011143a482c1ba837d06ee045c64e82390b06005c0118025024e17dc0628ec708460b446fb402580020fac09d889708e2226a011c001047200445dd8f39066e205c1f5813b1b06002477540178002005c79c83eb0276249c7c188d8802f000450b889f13d20a641f5400d800240dc00b8845007e0f4c222840307da40ac22d800d027e14449318011004638d47c585dd0dda09042538703004a009c67b809f1981009e0008011004e00ac3f68419130100ae000810f0fc6027c57084a0804f330c6628cbd083205543f44025800200440d389808047000481b8017108a00fc1e99075088a100c8158979001a038406c813f0a2218649318011004a1d1439c874b00ca009c0b483bd06ea01b411e81e90b0628dc2798ec703ee008c3d7810f1731009e000839b20ea40ac81b803f07a6100c91c845b12f22114931801101a20f0c5c5826f02f20b843d79179084e01ec25391bf024a260402e810f0352069c4df85ed138500960009037002e211401f83d320ea40ac2019239088a25e400680e124c6009c01586d324621cf439a89cb0f5e0b8c2138a37014e04c403d803d12da09b40128af08057498c00b803f12f20f4c2229075004e100c815846908c62114006903700561bc438f816900da19542c191790bb2015a015c00124c6005c01f897907a6111483a8027206e2114006902b01c2036418887510e4e1cb48bc87af00da109c0b4814f025a09bc17e808b10663f82013c1ef00c60096000801104da25fc11c8f39028a0a644dc40178a5a1994000800d03061fdc19d90370cd2498c08b813f0022005c106823916e20bc43cf81b920b63b841f684032462327483a883b0766009c7638025048200ac08a804500e634d464d80091a61009e0008086804b3b1c02d80250055005e000800d030605f43fb90370cd2498c08b86190022005c912873d0e6a009c095836b03d225fc0258ec700b6037a025c00112fe045c008804b237e06ec446404b800200441f585f70ca60512013c00103061d2c912873d0e6a1b6c19d9263022e04fc288801107020904136804120b63b845de83ed0806116c4e5882505fe009c09d83eb0bee085c32989d313ca285c50c89d90716069415c83b0804f000476380fb00b60454074812700d233ea00bc00124c6045c006817d206e19a40c187f7002e169c64e86190022009c1e9840320ea160c2798ec700b6008c0318bbd003a035c164839880470004136897f00463972013c00100820f2c136897f13d63b1c72e805b0047223445a88b111663ce41098074802f000400690371dc2478c1eb81c3002a0234045826d12fe04b408184270aa23b1a006c001206e498c00886690a5a003477083cf23c640ac1eb840d0386045c00a823920ea0234045808504da25fc03887c30dae18cc2c1882f02be109c3508829077a04d41c2873d02060492006c0010cd2498c0088023001a00fc16089790f5e1b5c369879f09e607da006c001004617742968669206e498c008811700961034926897907ce09b44bf8017002a00342eb80270e9619d439e838902bd0036000923905ae018400683230e6a24f411a406180023ddc10685dd12fe09b42c48117084a186400885d30c6615dc048823500260bfc18d910b067601841f588b5116201d44594061822e018445388b3051a228a030c117002217dc030810f021a20241fb8d5280c30044030894700d602cc0ad813880d733046ab81611c650186000806b163e289452a8a330a960442025c00124c6045c01185dd0bc617942968669206e1864008806108060f2c91c90750b06012c918823d06360bfc03b8489010f007c040c08707d501de00080770102007c043c12500f3025403c40819d8e016c317829910dd01de00083eb10e221ac437801f00eb1aac361404ba0ea14b42d381170cd20044038806300ee01d436087310e3e1cf43a2863f0fb24be4025814f222901d604084f31d8e016c03a802a810300043a587d907d601d409d802a80ef00040af8489067613cc09d874b244a1cd41f585f70ca6085c4e989e514161af450c86b301720d32038c00104da25fc3e1848909e604ec3a586750e7a02042fb40618002498c08b852d0022416c136897f0472009c0af848913d61d2c33a873d0711016e087810d1ab9008e0008427089e129c334841f15ea116c2968511206e498c00884490cca41d48f083ed079648e4053814f098a01c423482c1015a1a9417e8083007a0214136897f00f601dc030895701a61c0c02d8022810b00043824083800208e47cd83b315dd01ee0008011007a09b44bf802b037626ec0928a0d01064c6a030c001083e41d457a83cb0582))) (q (q (ReplayFast.packedGroup 6 0x45440178e89032a023c953805d05aa071c5d98707082d004e00080170a5600549318239001a23dc05d84f3244a001c012803f205648744e582e3007a0b9439e874b127e000457d801302d21474134801b15e100f61b180e325b6022a012c0010022045c1f5813a802b001c931800d11ee005c222872507a600fc0008445047202ec008874702a2163c02f40078002498c11c800d11ee02ec00b804b000e11143a3858e800f000400380590096498c0088f390472003447b80bb002e009427980150ff2023414182e5139640ac295852d012a07e200ac001001a23dc05d84f3002e005402883d713961d2c17182830515009601791d10062009432686531c9d009679c89ff1bba10042118e231c9e00f4246819c800f000402c804b24c6004479c8239001a005c0318445004a00bc0038a0b1bca152471c4063a4c6004404a872519d10166931810a8097498c00888f7173e498c008800d0096010c008802f013e39343248e4a8097000400b9263002208e479c8ec70096111447b809f012a331c8e8803113fe11bc2958e4480971c940214017800200349318011088e112c1f6840d0806190c10480170f3e012c2ae80591e7201ac04f8b9a80b300045df8bc717962e940d18bc8809700047708447081a498c00b879f0da60bec36c800d0896100c104864307da00440258bbf178e2f0c5e586730ada2f242ed803904ea023487a811b00b201744878919090a24aa02cc6d30db20164087806280970004223840d24c6005c3cf800d0896100c104864307da0044025821700d7027c5c38ba100b31b6401e856d140627f42428b8e809700047708041088e103493180170f3e1b543698691089600340088673012a2dac7ce920b106e2e8c0194017889619cc00b4043812a0e7201ec105085900c641c91592471007600e88948043124c24389f2803b075c448401b8002122a00bc001088e1034931801b0472003422584030412004400b8015007600fc1e587f901161ad44bf826d100600743a4873b0042489402c4021812e010a00ec00103ca3b1c0ab8a53138a16344e04017800200340358447081a498c00d82390896100c00883d710720074135839502f200c4028802105c6025c1418043007a04940258743260a0f042fe8017090e4302025c001002204940258b410932038400b87c300ba186c1a089b680970c9c82e8346808700040bc826b002248943a4873b15e2027403e403d800205e4135823900223a241668095050e271435689ba80630004135839502f20034035844708060f5c41c840d24c608e435a82e50043272c039401d80020034035844708060f5c41c840d24c6006c11c801d0116023435a820105ca00844e587ff00fe01d200ec001001a01ac22384031072006c20692630022014402582e3077a0a0c0478031003a010c03b897f04da016424c803c80ef00047ce85af02da015406d40438002489435d805904da16bc3144031800201440069263088e103400d806b080620e402582e30506023c22583bd0086089c1f6884508c62874165826d00621cec02cd26900b100c6000826d12fe0b2c1de82e30472004419380d9024a26041bf838900623fc48f8807b01ce024c04f85211496333a025c00100d608e4225822713960bf4025801d143a01d64bf826d00e70004008811d002e049402e89c5093626f2025c39b00e9007638d86c10c51006e0068447081a112c11380411dc2006c00e806b0096272c01982cf00e60354028904d05fa0dc41bc8075a54a1d4c1d4808e80e70bbc22884e9016900ce00081ed21ea00ca025c00105ca0b2487a86b4803b000400d8ee10082111c206800d0896100c1048227003a01ac025807f04de07ac82686b48097012c3fc8acb21e901ae000817a80970bf4028891f04161ffc379401d8002006c7708041001a111c206844b08060824113864324c6004417382e505c620e435a801d21ea41345aa898f00961b2418b826f1f3a3eec3a9872100c21764002807500c601cc04f806a80e700040398e111c1a054c7014073842e37f2031c89d112a12144494061884e4b64197401b80023b840068447081a100c9318b7105e23e940fe83b3047a0c6c00d80611066018c047826f014a3e74770800d088e103422586430806498c00888370ea61c840798507084e1764039407580b6043c03a810880e701cc04f8dfd1c0201d60a98df280e70004035c06b00e2054c74a407180023a2a035c0011d31018e0009263088e103417881fd001a0a0a030c00103fa003435a401b8002482c5b88fa505e20044172831b062a0c8435a801b106601840b380630e360df404191d480c71d4c390800100c601ac0498e111c1a380c1298e0e80d700046808cf319fe094c67e4063812a027c65b40618002036c274929b193a047c0b9872f0d821d4a02bc2ed00c5012e0208ae6807b00040408016805701e4012c0010249005e00088af116a22b42428124801b3f54000800d1f3a47442708725088a41d43328a4f072a00ec017903724c6005c13580630ee60094070915100da00f400e90f5131e0bc43cf861f005500f6000915123a2022c2d5801305f62ec44e5802b977207ca012c00124c640dc006802f0e4a0e5452791d11f3a199483a801709c209ac3b98005088a004408b8c9d02fe160c0678023041a009c09d80250276) (ReplayFast.packedGroup 6 0x9e0008eea80470004667401f800233ea00ec0011a01006e0008cf2802f000467b4015800233f2004c0011e123c3c77680091b09004e00a84450051003e00680190022006c003854500460fb42018005001e112c3218013198e005c65e801d19964604116401d800a003c7ea401380020014007844b000e004c2b380230792100c1f6801900220e549059061003a070c00a8669003e1b4436d86e705ca0b8c06d8fb722a2009c01682171c4239140158e3e805b00047058e031c1200ae2898068803f000400c8f5f022e472c8a880da803b00040038019072a41840098005001e112c11385650aae159c01183c908060044124801d0cd2059a00ec00100561a9400a8b9b042e2dfa002c0190009003e2958023088a003c0008013003200440118403000e15940e182c70ace0f2400e801f1bfa00b40198e0f0c9a393a019c001005a194c3228e10805b000401482171c16380c1ed8e10805327dc4ff848108fe226c5038a14803b0004120839501f9003e00080230806070c2228007002615941e480190022006c00e8cb9198e005c664800f0ca627fc07e801e803b008c201800720ea3ec40e184450a22004c2b2856707920fb400c8011241600740ba91510ee6368401087211be601146fd84ad0291008631f8207050210948638020803b00040038013072a078c00c906124163e74011840320ea3ec40e184450aca159c1e48117003a019431f8207050241dc012c75d02fe1c24010c02106221d448e1901c804300045c583c305c2407200ed0750032004436a87390e6a2ab4396832702fe053c17e8b91172a2e140048b748027000400380230792100c00c8011005208e4012802f072a3e7406488f1005637dc00a8445003a004c2d7803704d6045c0b6837506ee0df4263806d062215a434786b90ea20c9c3969047179a013c04640138002007401180070792006400880290472100c012802f019200ac6fb8015088a144447883ed058e03cc01081170026393402d80ae8027045c00880130cba388c0e08e46804300bc01b4013800208e40088029022e0544009865313fe120444d401d8002008c00383c90032004401482390806009401780c9005637dc00a8527006e012200ac9f90d72281c00e8021002a27d2015c1770385009601286730002009400c80110046100c00d8cbd008a33046638cb9047200a41f680070896144401582c7199619340d6402b8aa632f45a48b4b0bba2ba47c58a37198a129c0c840258002008c00c80110036331c65c8cb51992194c0a280190022006c2018cbd03460092011c0190022006c011803b196d008e00084490032004400d8007004603fc0ed8395196d008e000802300a6001c0288fb1088e112400c8011005615943a0802d072a05bc90581e300660bd45cd8b7f173a2e4c5c58b83012e085c0e44033806a109c0d984490046014c00380511f6200ac22383d10d8a1594016816f0aae013c41c80190bce1d1c34d846b000a238c6f980331c0100d6224802300a6001c0288fb10056111c1e886c5005a3e74905816f0aae013c41c8227003243140bf8df311c606cc0028e010e8e00ce3af8dfc8057008c029800700a23ec41e884490032004400d8029006232f40158cc68063111c00386c50892180421384d7089e00bc4788031098e00dc02a4031800e1b143008427089e050a011c00707a21b142238449011a022c2dd81850046180421384a709fe135c018802f1f3a422c0968b188063006400887bd088e144400d8cbd198a39c4660402388920f440118007011a16ec045802d072a3e740e985fa805b1ef400c8011003632f4663801700570fe44f6856d004b19a466540238002022c3fc80070d8a089c00c801100361e7c0fe80ff03b607745b8823d03be155c1ca831b08a21ffc352808907121c740d88cba8033011c207803500de09e400c401b812a006a00fc00103fa41842e58f9b0205006e0008dee802f00040604015890227ea009c001112227dc02d83eb0c9a0422003c007001b103433c8448800f000400b800d24c6004447b80bb000e010482d8ee1088a004c01184f303fa3e6c00f801b07d60054012401b802e14ac000801b24c6005c003905b088a004c00688f701760104770802309e62dc40088fdf003e00ac012c00124c6005c003905b088a004c00688f701760104770802309e62dc47ef81fd047a0c6c3cf82f100ae211423480250ea21bc48bc855501b64a6c3ae40258e5e1bdc0304023a44a3e94019401ba4c6001400b92630022004c10b852b000e3b8400b8f9d09c200bc9058773001a23dc05d801b02fe00b4011401b8002001c7708f9d00820034931915101c203d4019805105e2036a009c00711ee3b8422d801724c600447638013002a006c0178f9d027e138404f8e211c8a392c2a38e3e8037004c931804300210056295801680270004003905b001a23dc7708031002e111493180111dd601140098f0d24b6063c7068f071ba2024c0a38cfd005e482c0da4013800223dc7758ec7000e3b8422d905b07da005c28892630022088c0878e0c800f000447b80170a22498c0088007002a11241f6852b00263b1c7758e0d1e1a024c0878cfd248a088a009c001002e14b42958015000e498c11c800d11ee02ec00884f3244a1d2c39e8025205648744e5813b05ce0b941718013143a)) (q (ReplayFast.packedGroup 5 0x2483a8fb100320e5402e8f9d005e0154039800f0022043c0008061006e00f408b816d002a01b400b912d01d9000600780190022043c03a800d000e002c002800920ea3ec402a81c3072a01747ce803b005e01cc0f7920b03c6017c00981b30ee600041e480170896006c36a87270e721cd45a190f90e1200540768a27003a066400f81c70686266200fc5ad0b2e26d200ec14113b9004e0028aad00110006039800b2416017c003839503c6159c03a800d000a002483a8fb100aa070c00c805d1f3a00bc0d987730792004c00b844b00361ce439a8b43069e000200dc0550016001c002800903660f24905802f0ee6155c2b38075001a41d47d881c31f3a28dc032863f00420a040124017800a19a4004400580160e54120802f00ea01cc006800f00320fb40188449088e001490586430a2205bc33787a902ba017a004c05500ea070c039800d001e00640088009002a0014038805500e600d400780190022043c006800700ea47d40058f9d027e0e5402e80730a3601a42378223063e1b6c22d8047055249c42b69352802b3b1c013805312ce0162004c055001601d40e18f9d027e0e54120803b005e01cc006800f003200440038545228e45440b6811700c6017c0028009002e005401f80590ed2012200bc02d005200ac28b84a90e0e176c037401580320044022800d000e01d48fa800b072a0904017805500e6003c2a28009002e146c237801511e9005e02b8113009500560e0846f088a242a005c05500ea01cc035800d001e00640088007002a006c00f83f9002e043c28d822308b6002c8fa801d0ada067401180410aca0f4402d85db0c8a00e416f916e801701ac039801700aa007c03a801b001e00640088045001a00541fc90d10f8a1fec5b280430f821fac28d810f0446116c02881ef000e19a4409805b20ea070c5568fb1009e070400581f1022e061402f8169017d015600c801100d601cc03a80550036003400a9037003a01440f7800f000e005c087819d004614ac2b2824902ce3f1a02ad03700ea01cc0f78019000e00bc1ca91590f960f240338055143a059c01e8479000a14ac12491b10da61e543684067800e40dc01780750a4e461c124806680eb003447b40318076003401883d080e7003c00c810a80df10bc280406b801e0064075400180020392031c00107d5018600085ae80bf0004744405d8002418202dc00119fd01660008f0c80af0004782405380023742028c00116a1013e0008cf88097000478840498002360a023c0011ba5010e0008ca2807f0004783403d800209aa01ac0011d2500ce000841a805b0004773402b80023bba014c0011dd1) (ReplayFast.packedGroup 0 0x4019804d07dd0006039800300ea0034003800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26419 : (runProg 6 (evenMask 217) (s26419,get4 s26419 0) p26419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h71 h80 h85 h98 h102 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s26419 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z973 91),Z5394,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1838,Z6758,Z1838,Z1838⟩,⟨Z2780,(R (R (R Z7421 u21 21) u80 80) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4929,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1194 71),Z5636,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2227,Z6875,Z2227,Z2227⟩,⟨Z2908,(R Z7550 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u91 Z557 91),Z5022,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),Z5819,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z6980,Z2415,Z2415⟩,⟨Z3155,(R Z7670 u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z721 u80 80),Z5165,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1548,(R Z6306 u80 80),Z1548,Z1548⟩,⟨Z2642,Z7233,Z2642,Z2642⟩,Z3420⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3823,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1021,Z5436,Z1021,Z1021⟩,⟨(R u37 Z1885 37),(R Z6790 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2824,(R Z7457 u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u8 Z371 8),Z4951,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1232,Z5682,Z1232,Z1232⟩,⟨Z2245,(R (R Z6919 u21 21) u85 85),Z2245,Z2245⟩,⟨(R u121 Z2943 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨(R u91 Z1428 91),Z5864,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2448,Z7013,Z2448,Z2448⟩,⟨Z3211,Z7771,Z3211,Z3211⟩⟩,⟨⟨(R u8 Z791 8),Z5218,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1591 91),(R Z6344 u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2659,(R (R (R Z7294 u21 21) u80 80) u85 85),Z2659,Z2659⟩,Z3540⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3868,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1095,Z5477,Z1095,Z1095⟩,⟨Z2011,(R (R Z6814 u21 21) u85 85),Z2011,Z2011⟩,⟨(R Z2858 u103 103),(R Z7476 u80 80),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z481,Z4970,Z481,Z481⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5731,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2317 101),(R (R Z6939 u80 80) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2978 121),(R (R Z7610 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z672,Z5084,Z672,Z672⟩,⟨Z1503,Z6016,Z1503,Z1503⟩,⟨(R u121 Z2532 121),(R Z7173 u80 80),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u128 Z3304 128),Z7808,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z901,Z5322,Z901,Z901⟩,⟨(R u128 Z1650 128),Z6464,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2677,(R (R Z7327 u21 21) u85 85),Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨Z165,Z4909,Z165,Z165⟩,⟨Z1137,Z5587,Z1137,Z1137⟩,⟨(R u98 Z2148 98),Z6852,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2889,(R (R Z7499 u21 21) u85 85),Z2889,Z2889⟩⟩,⟨⟨Z504,Z5000,Z504,Z504⟩,⟨(R u91 Z1378 91),Z5771,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,(R (R Z6959 u21 21) u85 85),Z2368,Z2368⟩,⟨Z3076,Z7640,Z3076,Z3076⟩⟩,⟨⟨Z689,Z5116,Z689,Z689⟩,⟨Z1520,Z6078,Z1520,Z1520⟩,⟨(R u98 Z2583 98),(R Z7200 u80 80),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3341⟩,⟨⟨Z926,Z5367,Z926,Z926⟩,⟨Z1811,Z6624,Z1811,Z1811⟩,⟨(R u101 Z2734 101),(R Z7400 u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z5403,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1850,Z6768,Z1850,Z1850⟩,⟨Z2792,(R Z7428 u80 80),Z2792,Z2792⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4935,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u8 Z1207 8),Z5643,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2231,(R Z6902 u80 80),Z2231,Z2231⟩,⟨(R u121 Z2931 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z576,Z5028,Z576,Z576⟩,⟨(R u27 Z1399 27),Z5828,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2429 u103 103),Z6989,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3181 u64 64),Z7675,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z745 u7 7),Z5177,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1552,(R Z6318 u80 80),Z1552,Z1552⟩,⟨Z2647,Z7242,Z2647,Z2647⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1028,Z5443,Z1028,Z1028⟩,⟨(R u37 Z1907 37),Z6797,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2833,(R Z7462 u80 80),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z415 1),Z4956,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1240,Z5698,Z1240,Z1240⟩,⟨(R u37 Z2278 37),(R Z6925 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2947 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,Z5047,Z645,Z645⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R u128 Z2464 128),(R Z7018 u108 108),(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3240 128),Z7787,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z796,Z5264,Z796,Z796⟩,⟨(R u91 Z1598 91),(R (R Z6402 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2663,(R Z7301 u80 80),Z2663,Z2663⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z5485,Z1109,Z1109⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6821,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨Z2863,(R Z7481 u80 80),Z2863,Z2863⟩⟩,⟨⟨Z486,Z4980,Z486,Z486⟩,⟨Z1344,Z5739,Z1344,Z1344⟩,⟨Z2329,(R Z6943 u80 80),Z2329,Z2329⟩,⟨(R u121 Z2982 121),(R (R (R Z7615 u21 21) u85 85) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z676,Z5089,Z676,Z676⟩,⟨Z1507,(R Z6042 u80 80),Z1507,Z1507⟩,⟨Z2554,Z7182,Z2554,Z2554⟩,⟨(R u128 Z3308 128),Z7815,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z909,Z5329,Z909,Z909⟩,⟨(R u98 Z1752 98),Z6484,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2686,Z7334,Z2686,Z2686⟩,Z3651⟩⟩,⟨⟨⟨Z187,Z4914,Z187,Z187⟩,⟨(R Z1142 u85 85),Z5596,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2163 98),Z6857,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u128 Z2893 128),Z7506,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z509,Z5005,Z509,Z509⟩,⟨(R u91 Z1382 91),Z5779,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u102 102),(R (R (R Z6964 u21 21) u85 85) u108 108),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3106 57),Z7655,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z703,Z5126,Z703,Z703⟩,⟨Z1533,Z6086,Z1533,Z1533⟩,⟨Z2589,Z7210,Z2589,Z2589⟩,Z3359⟩,⟨⟨Z931,Z5371,Z931,Z931⟩,⟨(R Z1815 u97 97),Z6680,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2753,(R Z7407 u80 80),Z2753,Z2753⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z5408,Z1002,Z1002⟩,⟨(R u98 Z1860 98),(R (R (R Z6780 u21 21) u80 80) u85 85),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R Z2802 u102 102),(R Z7432 u80 80),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4943,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u8 Z1213 8),Z5648,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2235,Z6906,Z2235,Z2235⟩,⟨(R u121 Z2935 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z588,Z5032,Z588,Z588⟩,⟨(R u27 Z1404 27),Z5848,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,Z7004,Z2435,Z2435⟩,⟨(R u128 Z3195 128),Z7680,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u71 Z768 71),Z5182,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1564 27),(R Z6326 u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2651,Z7267,Z2651,Z2651⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1033,Z5459,Z1033,Z1033⟩,⟨(R u37 Z1914 37),Z6801,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2841,(R Z7466 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z447 65),Z4960,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u72 72),Z5705,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2296 37),Z6929,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2953 57),(R (R Z7601 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z654,Z5065,Z654,Z654⟩,⟨(R Z1494 u85 85),Z5986,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2488,Z7023,Z2488,Z2488⟩,⟨(R u128 Z3293 128),(R Z7797 u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u65 Z859 65),Z5301,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1629 u64 64),(R (R Z6418 u21 21) u85 85),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2667,Z7312,Z2667,Z2667⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4621,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1113,Z5492,Z1113,Z1113⟩,⟨(R u121 Z2100 121),Z6825,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2871,(R (R Z7489 u21 21) u85 85),Z2871,Z2871⟩⟩,⟨⟨Z492,Z4985,Z492,Z492⟩,⟨Z1354,Z5747,Z1354,Z1354⟩,⟨Z2353,Z6948,Z2353,Z2353⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7620 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z681,Z5093,Z681,Z681⟩,⟨Z1512,Z6056,Z1512,Z1512⟩,⟨Z2571,(R Z7191 u80 80),Z2571,Z2571⟩,⟨(R u128 Z3312 128),Z7833,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z914,Z5341,Z914,Z914⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6570,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2693,Z7339,Z2693,Z2693⟩,Z3666⟩⟩,⟨⟨⟨Z191,Z4918,Z191,Z191⟩,⟨(R Z1146 u85 85),Z5603,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2193,Z6861,Z2193,Z2193⟩,⟨Z2898,Z7519,Z2898,Z2898⟩⟩,⟨⟨(R u27 Z531 27),Z5010,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5790,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R (R Z6969 u21 21) u85 85),Z2389,Z2389⟩,⟨(R u121 Z3136 121),(R Z7660 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z707,Z5139,Z707,Z707⟩,⟨Z1537,Z6094,Z1537,Z1537⟩,⟨Z2621,(R (R (R Z7220 u21 21) u85 85) u108 108),Z2621,Z2621⟩,Z3376⟩,⟨⟨Z935,Z5379,Z935,Z935⟩,⟨Z1824,Z6719,Z1824,Z1824⟩,⟨Z2767,(R (R (R Z7412 u21 21) u80 80) u85 85),Z2767,Z2767⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1011,Z5414,Z1011,Z1011⟩,⟨(R u37 Z1875 37),(R (R Z6786 u80 80) u108 108),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2806,(R Z7440 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u8 Z367 8),Z4947,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1221 8),Z5655,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2241,Z6911,Z2241,Z2241⟩,⟨(R u121 Z2939 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5037,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1424 91),Z5858,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2440,(R Z7009 u108 108),Z2440,Z2440⟩,⟨(R u128 Z3199 128),Z7701,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u8 Z785 8),Z5196,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1580 91),(R Z6334 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2655,(R Z7275 u108 108),Z2655,Z2655⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5465,Z1038,Z1038⟩,⟨(R u37 Z1961 37),(R (R Z6810 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2853 u103 103),(R (R Z7471 u80 80) u108 108),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z471,Z4965,Z471,Z471⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5727,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),(R Z6934 u80 80),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2974 121),(R (R Z7606 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z666 u69 69),Z5077,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1499 u85 85),(R Z6002 u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2519 121),Z7029,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u128 Z3300 128),(R Z7801 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z883,Z5316,Z883,Z883⟩,⟨(R u128 Z1641 128),(R (R Z6438 u21 21) u85 85),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2673,(R (R Z7323 u21 21) u85 85),Z2673,Z2673⟩,Z3615⟩⟩,⟨⟨⟨Z141,Z4905,Z141,Z141⟩,⟨Z1133,Z5499,Z1133,Z1133⟩,⟨(R Z2112 u97 97),Z6833,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2884 u64 64),(R (R (R Z7494 u21 21) u85 85) u108 108),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z498,Z4989,Z498,Z498⟩,⟨Z1358,Z5761,Z1358,Z1358⟩,⟨Z2358,Z6953,Z2358,Z2358⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7625 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z685,Z5098,Z685,Z685⟩,⟨Z1516,Z6070,Z1516,Z1516⟩,⟨Z2578,(R Z7196 u80 80),Z2578,Z2578⟩,⟨(R u128 Z3316 128),Z7843,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z921,Z5359,Z921,Z921⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨Z2700,Z7375,Z2700,Z2700⟩,Z3691⟩⟩,⟨⟨⟨Z247,Z4922,Z247,Z247⟩,⟨(R u71 Z1180 71),Z5627,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2220 u108 108),Z6869,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u128 Z2902 128),(R Z7539 u108 108),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u91 Z548 91),Z5016,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5799,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2404,Z6976,Z2404,Z2404⟩,⟨(R u121 Z3143 121),Z7664,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z717,Z5144,Z717,Z717⟩,⟨Z1544,(R (R (R Z6298 u21 21) u80 80) u85 85),Z1544,Z1544⟩,⟨Z2630,(R (R Z7225 u21 21) u85 85),Z2630,Z2630⟩,Z3413⟩,⟨⟨(R u91 Z964 91),Z5387,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1828,Z6728,Z1828,Z1828⟩,⟨Z2776,(R (R (R Z7417 u21 21) u80 80) u85 85),Z2776,Z2776⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z5398,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 Z1845 98),Z6761,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2784,(R Z7425 u80 80),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4932,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1196 u85 85),Z5638,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2228,Z6878,Z2228,Z2228⟩,⟨(R u57 Z2917 57),Z7552,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z558 91),Z5024,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),Z5820,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2418,(R Z6985 u108 108),Z2418,Z2418⟩,⟨Z3158,(R Z7671 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R Z723 u80 80),Z5167,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1549,(R Z6308 u80 80),Z1549,Z1549⟩,⟨Z2644,Z7234,Z2644,Z2644⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1022,Z5438,Z1022,Z1022⟩,⟨(R u37 Z1888 37),(R (R Z6793 u21 21) u85 85),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2827,(R Z7458 u80 80),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z372 8),Z4952,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1234,Z5689,Z1234,Z1234⟩,⟨Z2248,Z6920,Z2248,Z2248⟩,⟨(R u121 Z2944 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z5043,Z621,Z621⟩,⟨(R u91 Z1429 91),Z5954,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2450,Z7014,Z2450,Z2450⟩,⟨(R Z3233 u64 64),Z7772,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u8 Z792 8),Z5236,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1592 91),(R (R Z6350 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,(R Z7298 u80 80),Z2660,Z2660⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1106,Z5478,Z1106,Z1106⟩,⟨Z2032,(R (R Z6815 u21 21) u85 85),Z2032,Z2032⟩,⟨Z2859,(R Z7477 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z482,Z4971,Z482,Z482⟩,⟨Z1324,Z5733,Z1324,Z1324⟩,⟨(R u101 Z2320 101),(R Z6940 u80 80),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2979 121),(R (R (R Z7612 u21 21) u85 85) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z673,Z5085,Z673,Z673⟩,⟨Z1504,Z6022,Z1504,Z1504⟩,⟨(R Z2537 u97 97),Z7176,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨(R u128 Z3305 128),Z7810,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z905,Z5323,Z905,Z905⟩,⟨(R Z1653 u80 80),(R Z6468 u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2682,(R (R Z7328 u21 21) u85 85),Z2682,Z2682⟩,Z3645⟩⟩,⟨⟨⟨Z175,Z4910,Z175,Z175⟩,⟨Z1138,Z5591,Z1138,Z1138⟩,⟨(R u98 Z2152 98),Z6853,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u128 Z2890 128),Z7503,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z506,Z5001,Z506,Z506⟩,⟨(R u91 Z1379 91),Z5774,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2374,(R (R Z6960 u21 21) u85 85),Z2374,Z2374⟩,⟨(R u128 Z3091 128),Z7652,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z690,Z5122,Z690,Z690⟩,⟨Z1524,Z6080,Z1524,Z1524⟩,⟨(R u98 Z2584 98),Z7207,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3351⟩,⟨⟨Z927,Z5368,Z927,Z927⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6644 u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u101 Z2738 101),(R Z7403 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3795,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,Z5404,Z985,Z985⟩,⟨Z1854,Z6771,Z1854,Z1854⟩,⟨Z2794,(R Z7429 u80 80),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4936,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u8 Z1209 8),Z5644,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2232,Z6903,Z2232,Z2232⟩,⟨(R u121 Z2932 121),(R (R Z7569 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z578,Z5029,Z578,Z578⟩,⟨(R u27 Z1400 27),Z5829,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2430 u103 103),Z6990,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u128 Z3186 128),Z7676,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u71 Z761 71),Z5178,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1554 27),(R Z6320 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2648,Z7261,Z2648,Z2648⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5447,Z1029,Z1029⟩,⟨(R u37 Z1908 37),Z6798,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2834,(R Z7463 u80 80),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),Z4957,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1242,Z5699,Z1242,Z1242⟩,⟨(R u37 Z2285 37),Z6926,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),(R (R Z7597 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z647,Z5048,Z647,Z647⟩,⟨(R Z1469 u21 21),(R (R Z5978 u21 21) u85 85),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u128 Z2469 128),(R Z7019 u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3245 128),Z7788,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u8 Z797 8),Z5266,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1606,(R (R Z6404 u21 21) u85 85),Z1606,Z1606⟩,⟨Z2664,(R Z7305 u80 80),Z2664,Z2664⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z5488,Z1110,Z1110⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6822 u108 108),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2865,(R Z7483 u80 80),Z2865,Z2865⟩⟩,⟨⟨Z488,Z4981,Z488,Z488⟩,⟨Z1345,Z5741,Z1345,Z1345⟩,⟨Z2350,(R Z6944 u80 80),Z2350,Z2350⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7616 u21 21) u85 85) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z678,Z5090,Z678,Z678⟩,⟨Z1508,(R Z6044 u80 80),Z1508,Z1508⟩,⟨Z2559,(R Z7188 u80 80),Z2559,Z2559⟩,⟨(R u128 Z3309 128),(R Z7818 u108 108),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z910,Z5333,Z910,Z910⟩,⟨(R u98 Z1753 98),Z6488,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2688,Z7335,Z2688,Z2688⟩,Z3661⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4915,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1143 u85 85),Z5597,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2166 u108 108),Z6858,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u128 Z2894 128),Z7507,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z510,Z5007,Z510,Z510⟩,⟨(R u91 Z1383 91),Z5780,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u102 102),(R (R Z6966 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3111 57),Z7656,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z704,Z5127,Z704,Z704⟩,⟨Z1534,Z6088,Z1534,Z1534⟩,⟨Z2594,(R (R Z7215 u21 21) u85 85),Z2594,Z2594⟩,Z3372⟩,⟨⟨Z932,Z5376,Z932,Z932⟩,⟨(R (R Z1817 u97 97) u103 103),Z6692,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2754,(R Z7408 u80 80),Z2754,Z2754⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,Z5409,Z1003,Z1003⟩,⟨Z1863,(R Z6781 u80 80),Z1863,Z1863⟩,⟨(R Z2803 u102 102),(R Z7435 u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u8 Z364 8),Z4944,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u8 Z1218 8),Z5649,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2236,Z6908,Z2236,Z2236⟩,⟨(R u121 Z2936 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z593,Z5033,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5853,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2436,Z7005,Z2436,Z2436⟩,⟨(R u128 Z3196 128),Z7682,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u71 Z770 71),Z5183,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1566 27),(R Z6328 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2652,Z7268,Z2652,Z2652⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1034,Z5460,Z1034,Z1034⟩,⟨(R u37 Z1915 37),(R (R Z6806 u21 21) u85 85),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2845,(R (R Z7468 u80 80) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u65 Z450 65),Z4962,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1252 u72 72),Z5706,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2299,Z6930,Z2299,Z2299⟩,⟨(R u57 Z2955 57),(R (R Z7602 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z657,Z5066,Z657,Z657⟩,⟨(R Z1495 u85 85),Z5994,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2490 57),Z7025,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3295 128),(R Z7798 u108 108),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u65 Z866 65),Z5303,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1630 u64 64),(R (R Z6419 u21 21) u85 85),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2668,Z7318,Z2668,Z2668⟩,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4657,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,Z5494,Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z6827,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2872,(R (R Z7490 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨Z495,Z4986,Z495,Z495⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨Z2354,Z6950,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7621 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z682,Z5094,Z682,Z682⟩,⟨Z1513,Z6060,Z1513,Z1513⟩,⟨(R u98 Z2573 98),(R Z7193 u80 80),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨(R u128 Z3313 128),Z7837,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z916,Z5348,Z916,Z916⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6572,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2694,Z7341,Z2694,Z2694⟩,Z3668⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4919,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1147,Z5604,Z1147,Z1147⟩,⟨Z2207,(R Z6865 u108 108),Z2207,Z2207⟩,⟨(R u128 Z2899 128),Z7531,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u91 Z541 91),Z5011,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5792,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z6973,Z2392,Z2392⟩,⟨(R u121 Z3137 121),Z7661,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z714,Z5140,Z714,Z714⟩,⟨Z1538,Z6096,Z1538,Z1538⟩,⟨Z2623,(R (R Z7221 u21 21) u85 85),Z2623,Z2623⟩,Z3378⟩,⟨⟨(R u27 Z941 27),Z5382,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,Z6723,Z1825,Z1825⟩,⟨Z2770,(R (R (R Z7414 u21 21) u80 80) u85 85),Z2770,Z2770⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1014,Z5424,Z1014,Z1014⟩,⟨(R u37 Z1876 37),(R Z6787 u80 80),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2808,(R Z7442 u80 80),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z368 8),Z4948,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1228,Z5656,Z1228,Z1228⟩,⟨Z2242,Z6913,Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z615 u108 108),Z5038,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1425 91),Z5860,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2442,Z7010,Z2442,Z2442⟩,⟨(R u128 Z3200 128),(R Z7714 u108 108),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u8 Z786 8),Z5197,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u91 Z1584 91),(R Z6336 u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2656,(R Z7276 u108 108),Z2656,Z2656⟩,Z3491⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3862,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1039,Z5470,Z1039,Z1039⟩,⟨(R u37 Z1969 37),(R (R (R Z6811 u21 21) u85 85) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2855 u103 103),(R (R Z7472 u80 80) u108 108),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z475,Z4966,Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5728,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6935 u80 80),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2975 121),(R (R Z7607 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z669 u69 69),Z5078,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1500,Z6006,Z1500,Z1500⟩,⟨(R u121 Z2523 121),Z7031,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u128 Z3301 128),Z7803,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z887,Z5319,Z887,Z887⟩,⟨Z1643,(R (R Z6442 u21 21) u85 85),Z1643,Z1643⟩,⟨Z2674,(R (R Z7324 u21 21) u85 85),Z2674,Z2674⟩,Z3616⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4906,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1134,Z5503,Z1134,Z1134⟩,⟨Z2117,Z6835,Z2117,Z2117⟩,⟨Z2886,(R (R Z7495 u21 21) u85 85),Z2886,Z2886⟩⟩,⟨⟨Z499,Z4994,Z499,Z499⟩,⟨(R u27 Z1363 27),Z5763,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2359,Z6954,Z2359,Z2359⟩,⟨Z3052,(R (R Z7627 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z686,Z5099,Z686,Z686⟩,⟨Z1517,Z6072,Z1517,Z1517⟩,⟨(R u98 Z2579 98),(R Z7197 u80 80),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3323,Z7844,Z3323,Z3323⟩⟩,⟨⟨Z922,Z5361,Z922,Z922⟩,⟨Z1786,Z6616,Z1786,Z1786⟩,⟨(R u37 Z2703 37),Z7395,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3692⟩⟩,⟨⟨⟨Z272,Z4925,Z272,Z272⟩,⟨(R u71 Z1182 71),Z5628,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2221 u108 108),Z6870,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u128 Z2903 128),Z7541,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u91 Z550 91),Z5017,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5804,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2406,Z6977,Z2406,Z2406⟩,⟨(R u121 Z3144 121),Z7665,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z718 u80 80),Z5145,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1545,(R (R (R Z6300 u21 21) u80 80) u85 85),Z1545,Z1545⟩,⟨Z2632,Z7229,Z2632,Z2632⟩,Z3415⟩,⟨⟨(R u91 Z967 91),Z5390,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1835,(R (R Z6751 u21 21) u85 85),Z1835,Z1835⟩,⟨Z2777,(R (R (R Z7418 u21 21) u80 80) u85 85),Z2777,Z2777⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z979 91),Z5399,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1847 98),(R (R Z6766 u21 21) u85 85),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2786,(R Z7426 u80 80),Z2786,Z2786⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4933,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1201,Z5639,Z1201,Z1201⟩,⟨Z2229,Z6879,Z2229,Z2229⟩,⟨(R u57 Z2929 57),Z7558,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z560,Z5026,Z560,Z560⟩,⟨(R u27 Z1397 27),Z5824,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2421,Z6986,Z2421,Z2421⟩,⟨Z3176,Z7673,Z3176,Z3176⟩⟩,⟨⟨Z724,Z5171,Z724,Z724⟩,⟨Z1550,(R Z6314 u80 80),Z1550,Z1550⟩,⟨Z2645,Z7235,Z2645,Z2645⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1026,Z5439,Z1026,Z1026⟩,⟨(R u101 Z1901 101),Z6794,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2829,(R Z7459 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u8 Z373 8),Z4953,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1236,Z5691,Z1236,Z1236⟩,⟨Z2249,Z6923,Z2249,Z2249⟩,⟨(R u121 Z2945 121),(R (R Z7584 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z640,Z5044,Z640,Z640⟩,⟨(R u91 Z1430 91),Z5965,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2453,(R Z7016 u108 108),Z2453,Z2453⟩,⟨(R Z3236 u64 64),Z7774,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u8 Z794 8),Z5247,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1596 91),Z6356,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2661,(R Z7299 u80 80),Z2661,Z2661⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,Z5481,Z1107,Z1107⟩,⟨Z2054,(R (R Z6816 u21 21) u85 85),Z2054,Z2054⟩,⟨Z2860,(R Z7479 u80 80),Z2860,Z2860⟩⟩,⟨⟨Z484,Z4976,Z484,Z484⟩,⟨Z1329,Z5734,Z1329,Z1329⟩,⟨(R u101 Z2322 101),(R Z6941 u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2980 121),(R (R (R Z7613 u21 21) u85 85) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z674,Z5087,Z674,Z674⟩,⟨Z1505,Z6024,Z1505,Z1505⟩,⟨Z2541,Z7179,Z2541,Z2541⟩,⟨(R u128 Z3306 128),Z7812,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z906,Z5324,Z906,Z906⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6472,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2683,(R (R Z7329 u21 21) u85 85),Z2683,Z2683⟩,Z3647⟩⟩,⟨⟨⟨Z181,Z4912,Z181,Z181⟩,⟨Z1140,Z5593,Z1140,Z1140⟩,⟨(R u98 Z2160 98),Z6854,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2891,Z7504,Z2891,Z2891⟩⟩,⟨⟨Z507,Z5003,Z507,Z507⟩,⟨(R u91 Z1380 91),Z5775,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2376 u102 102),(R (R Z6962 u21 21) u85 85),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u128 Z3096 128),(R Z7653 u108 108),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z691,Z5123,Z691,Z691⟩,⟨Z1528,Z6082,Z1528,Z1528⟩,⟨(R u98 Z2586 98),(R Z7208 u108 108),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3352⟩,⟨⟨Z929,Z5369,Z929,Z929⟩,⟨(R (R Z1813 u97 97) u103 103),Z6660,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u101 Z2740 101),(R (R Z7404 u80 80) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z5405,Z989,Z989⟩,⟨(R u98 Z1856 98),(R Z6772 u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2797,(R Z7430 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4937,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1210,Z5645,Z1210,Z1210⟩,⟨Z2233,(R (R Z6904 u21 21) u85 85),Z2233,Z2233⟩,⟨(R u121 Z2933 121),(R (R Z7570 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z580,Z5030,Z580,Z580⟩,⟨(R u27 Z1401 27),Z5832,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2432 u103 103),Z7001,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u128 Z3187 128),Z7678,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R u71 Z764 71),Z5179,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1559 27),(R (R Z6322 u80 80) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2649,(R Z7265 u108 108),Z2649,Z2649⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z5452,Z1031,Z1031⟩,⟨(R u37 Z1909 37),(R Z6799 u108 108),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2836,(R Z7464 u80 80),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z437 65),Z4958,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1248 u72 72),Z5700,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),Z6927,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2949 57),(R (R (R Z7598 u21 21) u85 85) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z648,Z5051,Z648,Z648⟩,⟨Z1470,(R (R Z5980 u21 21) u85 85),Z1470,Z1470⟩,⟨(R u128 Z2475 128),(R Z7020 u108 108),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨(R u128 Z3246 128),Z7789,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z800,Z5294,Z800,Z800⟩,⟨Z1620,(R (R Z6416 u21 21) u85 85),Z1620,Z1620⟩,⟨Z2665,(R (R Z7307 u21 21) u85 85),Z2665,Z2665⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z5490,Z1111,Z1111⟩,⟨(R u121 Z2093 121),Z6823,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2866,(R Z7484 u80 80),Z2866,Z2866⟩⟩,⟨⟨Z489,Z4983,Z489,Z489⟩,⟨Z1347,Z5743,Z1347,Z1347⟩,⟨Z2351,(R (R Z6946 u21 21) u85 85),Z2351,Z2351⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7618 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,Z5091,Z679,Z679⟩,⟨Z1509,(R (R Z6050 u21 21) u85 85),Z1509,Z1509⟩,⟨Z2568,(R (R (R Z7189 u21 21) u80 80) u85 85),Z2568,Z2568⟩,⟨(R u128 Z3310 128),(R Z7821 u108 108),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z911,Z5336,Z911,Z911⟩,⟨(R u98 Z1754 98),Z6512,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2689,(R Z7336 u108 108),Z2689,Z2689⟩,Z3663⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4916,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1144 u85 85),Z5600,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2170,Z6859,Z2170,Z2170⟩,⟨Z2895,Z7509,Z2895,Z2895⟩⟩,⟨⟨Z511,Z5008,Z511,Z511⟩,⟨(R u91 Z1384 91),Z5783,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R (R Z6967 u21 21) u85 85),Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7657,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,Z5131,Z705,Z705⟩,⟨Z1535,Z6090,Z1535,Z1535⟩,⟨Z2600,(R (R Z7218 u21 21) u85 85),Z2600,Z2600⟩,Z3373⟩,⟨⟨Z933,Z5377,Z933,Z933⟩,⟨Z1818,(R Z6716 u80 80),Z1818,Z1818⟩,⟨Z2764,(R Z7409 u80 80),Z2764,Z2764⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,Z5412,Z1005,Z1005⟩,⟨(R Z1869 u108 108),(R Z6782 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2804 u102 102),(R (R Z7437 u80 80) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u8 Z365 8),Z4945,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1219,Z5650,Z1219,Z1219⟩,⟨Z2239,Z6909,Z2239,Z2239⟩,⟨(R u121 Z2937 121),(R (R Z7574 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z605,Z5034,Z605,Z605⟩,⟨(R u91 Z1422 91),Z5854,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2437,Z7006,Z2437,Z2437⟩,⟨(R u128 Z3197 128),Z7683,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z773 u80 80),Z5184,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1571 27),(R Z6330 u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2653,Z7269,Z2653,Z2653⟩,Z3470⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3859,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1036,Z5461,Z1036,Z1036⟩,⟨(R u37 Z1959 37),(R (R Z6807 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2847,(R (R Z7469 u80 80) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z455,Z4963,Z455,Z455⟩,⟨(R Z1253 u72 72),Z5717,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2304 101),(R Z6932 u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2956 57),(R (R Z7603 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z660,Z5072,Z660,Z660⟩,⟨Z1496,Z5996,Z1496,Z1496⟩,⟨Z2511,Z7027,Z2511,Z2511⟩,⟨(R u128 Z3296 128),(R Z7799 u108 108),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u65 Z872 65),Z5304,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1631 u64 64),(R (R Z6420 u21 21) u85 85),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2670,(R (R Z7320 u21 21) u85 85),Z2670,Z2670⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4659,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1115,Z5495,Z1115,Z1115⟩,⟨(R u121 Z2106 121),Z6830,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2875,(R (R Z7492 u21 21) u85 85),Z2875,Z2875⟩⟩,⟨⟨Z496,Z4987,Z496,Z496⟩,⟨Z1356,Z5750,Z1356,Z1356⟩,⟨Z2355,Z6951,Z2355,Z2355⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7623 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z683,Z5095,Z683,Z683⟩,⟨Z1514,Z6066,Z1514,Z1514⟩,⟨Z2574,(R Z7194 u80 80),Z2574,Z2574⟩,⟨(R u128 Z3314 128),Z7838,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z918,Z5350,Z918,Z918⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6588,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2695,Z7371,Z2695,Z2695⟩,Z3689⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4920,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1148,Z5606,Z1148,Z1148⟩,⟨(R Z2217 u108 108),(R Z6866 u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u128 Z2900 128),Z7533,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u91 Z544 91),Z5013,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5793,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z6974,Z2401,Z2401⟩,⟨(R u121 Z3138 121),Z7662,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z715,Z5141,Z715,Z715⟩,⟨Z1540,(R Z6174 u80 80),Z1540,Z1540⟩,⟨Z2626,(R (R Z7222 u21 21) u85 85),Z2626,Z2626⟩,Z3380⟩,⟨⟨(R u27 Z945 27),Z5383,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1826,Z6725,Z1826,Z1826⟩,⟨Z2774,(R (R (R Z7415 u21 21) u80 80) u85 85),Z2774,Z2774⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,Z5431,Z1016,Z1016⟩,⟨(R u37 Z1879 37),(R Z6788 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2811,(R Z7453 u80 80),Z2811,Z2811⟩⟩,⟨⟨(R u8 Z369 8),Z4949,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1229,Z5661,Z1229,Z1229⟩,⟨Z2243,Z6914,Z2243,Z2243⟩,⟨(R u121 Z2941 121),(R (R Z7580 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5039,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z5861,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,Z7011,Z2444,Z2444⟩,⟨Z3204,Z7719,Z3204,Z3204⟩⟩,⟨⟨(R u8 Z788 8),Z5204,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u91 Z1585 91),(R Z6340 u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2657,Z7279,Z2657,Z2657⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1040,Z5473,Z1040,Z1040⟩,⟨(R u37 Z1970 37),(R (R Z6812 u21 21) u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2856 u103 103),(R Z7474 u80 80),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z478,Z4967,Z478,Z478⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5729,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6937 u80 80),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2976 121),(R (R Z7608 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z670 u69 69),Z5082,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1501,Z6010,Z1501,Z1501⟩,⟨(R u121 Z2525 121),Z7032,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u128 Z3302 128),Z7804,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z894,Z5320,Z894,Z894⟩,⟨(R u128 Z1645 128),(R (R Z6444 u21 21) u85 85),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2675,(R (R (R Z7325 u21 21) u85 85) u108 108),Z2675,Z2675⟩,Z3620⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4907,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1135,Z5530,Z1135,Z1135⟩,⟨Z2129,Z6848,Z2129,Z2129⟩,⟨(R u128 Z2887 128),(R (R Z7497 u21 21) u85 85),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z500,Z4995,Z500,Z500⟩,⟨(R u27 Z1365 27),Z5764,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2362,Z6955,Z2362,Z2362⟩,⟨(R Z3074 u64 64),(R (R Z7628 u21 21) u85 85),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z687,Z5100,Z687,Z687⟩,⟨Z1518,(R Z6074 u108 108),Z1518,Z1518⟩,⟨Z2580,(R Z7198 u80 80),Z2580,Z2580⟩,⟨Z3326,Z7846,Z3326,Z3326⟩⟩,⟨⟨Z924,Z5364,Z924,Z924⟩,⟨Z1787,Z6618,Z1787,Z1787⟩,⟨(R u101 Z2729 101),(R (R (R Z7398 u21 21) u80 80) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3694⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4926,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u71 Z1184 71),Z5633,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2224,Z6872,Z2224,Z2224⟩,⟨Z2904,Z7544,Z2904,Z2904⟩⟩,⟨⟨(R u91 Z554 91),Z5018,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5817,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2411,Z6978,Z2411,Z2411⟩,⟨(R u121 Z3149 121),(R Z7667 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z719 u80 80),Z5151,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1546,(R Z6302 u80 80),Z1546,Z1546⟩,⟨Z2639,Z7230,Z2639,Z2639⟩,Z3417⟩,⟨⟨(R u91 Z970 91),Z5392,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1836,Z6752,Z1836,Z1836⟩,⟨Z2778,(R (R (R Z7419 u21 21) u80 80) u85 85),Z2778,Z2778⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z980 91),Z5400,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1848 98),Z6767,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2788,(R (R Z7427 u80 80) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u71 Z343 71),Z4934,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u8 Z1204 8),Z5642,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2230,Z6901,Z2230,Z2230⟩,⟨(R u121 Z2930 121),Z7562,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z565,Z5027,Z565,Z565⟩,⟨(R u27 Z1398 27),Z5825,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,Z6988,Z2424,Z2424⟩,⟨Z3178,Z7674,Z3178,Z3178⟩⟩,⟨⟨Z728,Z5173,Z728,Z728⟩,⟨Z1551,(R Z6316 u80 80),Z1551,Z1551⟩,⟨Z2646,Z7236,Z2646,Z2646⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z5441,Z1027,Z1027⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6795,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2830,(R (R Z7461 u80 80) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z411 1),Z4955,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1238,Z5696,Z1238,Z1238⟩,⟨Z2276,Z6924,Z2276,Z2276⟩,⟨Z2946,(R (R Z7585 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z643,Z5045,Z643,Z643⟩,⟨Z1446,(R Z5970 u80 80),Z1446,Z1446⟩,⟨Z2463,(R Z7017 u108 108),Z2463,Z2463⟩,⟨(R u128 Z3239 128),Z7783,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u8 Z795 8),Z5256,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1597 91),Z6370,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2662,(R (R Z7300 u80 80) u108 108),Z2662,Z2662⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5484,Z1108,Z1108⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6820,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2862,(R Z7480 u80 80),Z2862,Z2862⟩⟩,⟨⟨Z485,Z4979,Z485,Z485⟩,⟨Z1330,Z5736,Z1330,Z1330⟩,⟨Z2325,(R Z6942 u80 80),Z2325,Z2325⟩,⟨(R u121 Z2981 121),(R (R (R Z7614 u21 21) u85 85) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,Z5088,Z675,Z675⟩,⟨Z1506,Z6040,Z1506,Z1506⟩,⟨Z2548,Z7180,Z2548,Z2548⟩,⟨(R u128 Z3307 128),Z7813,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z908,Z5325,Z908,Z908⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6480,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2685,(R (R Z7330 u21 21) u85 85),Z2685,Z2685⟩,Z3649⟩⟩,⟨⟨⟨Z183,Z4913,Z183,Z183⟩,⟨Z1141,Z5594,Z1141,Z1141⟩,⟨(R u98 Z2161 98),(R Z6856 u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2892,(R Z7505 u108 108),Z2892,Z2892⟩⟩,⟨⟨Z508,Z5004,Z508,Z508⟩,⟨(R u91 Z1381 91),Z5776,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2377 u102 102),(R (R Z6963 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3102 u108 108),Z7654,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z702,Z5125,Z702,Z702⟩,⟨Z1531,Z6084,Z1531,Z1531⟩,⟨(R u98 Z2587 98),Z7209,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3353⟩,⟨⟨Z930,Z5370,Z930,Z930⟩,⟨(R (R Z1814 u97 97) u103 103),Z6676,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2748 u85 85),(R Z7406 u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z5406,Z1001,Z1001⟩,⟨(R u98 Z1857 98),Z6773,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2800 u102 102),(R Z7431 u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4941,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u8 Z1211 8),Z5647,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2234,Z6905,Z2234,Z2234⟩,⟨(R u121 Z2934 121),(R (R (R Z7571 u21 21) u85 85) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z583,Z5031,Z583,Z583⟩,⟨(R u27 Z1403 27),Z5847,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2434 u103 103),(R Z7002 u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u128 Z3188 128),Z7679,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R u71 Z765 71),Z5180,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1560 27),(R (R Z6324 u80 80) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2650,Z7266,Z2650,Z2650⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z5456,Z1032,Z1032⟩,⟨(R u37 Z1913 37),Z6800,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2839,(R Z7465 u80 80),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z441 65),Z4959,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1250 u72 72),Z5703,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2294 37),Z6928,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2950 57),(R (R Z7599 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z650,Z5054,Z650,Z650⟩,⟨Z1483,Z5982,Z1483,Z1483⟩,⟨(R (R Z2483 u80 80) u108 108),Z7022,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3263,Z7791,Z3263,Z3263⟩⟩,⟨⟨Z830,Z5296,Z830,Z830⟩,⟨(R Z1628 u64 64),(R (R Z6417 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2666,Z7308,Z2666,Z2666⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4163,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,Z5491,Z1112,Z1112⟩,⟨(R u121 Z2096 121),Z6824,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2869,(R Z7486 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z491,Z4984,Z491,Z491⟩,⟨Z1350,Z5744,Z1350,Z1350⟩,⟨Z2352,Z6947,Z2352,Z2352⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7619 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,Z5092,Z680,Z680⟩,⟨Z1511,(R (R Z6052 u21 21) u85 85),Z1511,Z1511⟩,⟨(R u98 Z2570 98),(R Z7190 u80 80),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨(R u128 Z3311 128),(R Z7830 u108 108),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z913,Z5340,Z913,Z913⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6520,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2692,Z7337,Z2692,Z2692⟩,Z3665⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4917,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1145 u85 85),Z5601,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2175,Z6860,Z2175,Z2175⟩,⟨Z2897,Z7510,Z2897,Z2897⟩⟩,⟨⟨(R u27 Z522 27),Z5009,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z5789,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R (R Z6968 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u57 Z3118 57),Z7658,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z706,Z5136,Z706,Z706⟩,⟨Z1536,Z6092,Z1536,Z1536⟩,⟨Z2616,(R (R Z7219 u21 21) u85 85),Z2616,Z2616⟩,Z3375⟩,⟨⟨Z934,Z5378,Z934,Z934⟩,⟨Z1823,(R (R Z6718 u21 21) u85 85),Z1823,Z1823⟩,⟨Z2766,(R (R (R Z7411 u21 21) u80 80) u85 85),Z2766,Z2766⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z5413,Z1008,Z1008⟩,⟨(R u37 Z1873 37),(R Z6785 u80 80),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R Z2805 u102 102),(R Z7438 u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u8 Z366 8),Z4946,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1220 8),Z5651,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2240,(R Z6910 u108 108),Z2240,Z2240⟩,⟨(R u121 Z2938 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5035,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1423 91),Z5857,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,Z7007,Z2439,Z2439⟩,⟨(R u128 Z3198 128),Z7685,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u8 Z782 8),Z5187,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u27 Z1572 27),(R Z6332 u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2654,(R Z7272 u108 108),Z2654,Z2654⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1037,Z5462,Z1037,Z1037⟩,⟨(R u37 Z1960 37),(R (R Z6809 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,(R (R Z7470 u80 80) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z459,Z4964,Z459,Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5721,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R (R (R Z6933 u21 21) u80 80) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2973 121),(R (R (R Z7605 u21 21) u85 85) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z665 u69 69),Z5073,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1498 u85 85),Z5998,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),Z7028,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3299 128),(R Z7800 u108 108),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z878 u85 85),Z5315,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1632 u64 64),(R (R Z6436 u21 21) u85 85),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2672,(R (R Z7321 u21 21) u85 85),Z2672,Z2672⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4904,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1132,Z5496,Z1132,Z1132⟩,⟨(R u121 Z2109 121),(R Z6832 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2878,(R (R Z7493 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z497,Z4988,Z497,Z497⟩,⟨Z1357,Z5751,Z1357,Z1357⟩,⟨Z2356,(R Z6952 u108 108),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7624 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z684,Z5096,Z684,Z684⟩,⟨Z1515,Z6068,Z1515,Z1515⟩,⟨(R u98 Z2577 98),(R (R Z7195 u80 80) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨(R u128 Z3315 128),Z7840,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z920,Z5352,Z920,Z920⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6592,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2699,Z7373,Z2699,Z2699⟩,Z3690⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4921,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1173 u7 7),Z5607,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z2219 u108 108),(R Z6867 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2901,Z7534,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z546 91),Z5014,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5798,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,(R Z6975 u108 108),Z2403,Z2403⟩,⟨(R u121 Z3142 121),Z7663,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z716,Z5143,Z716,Z716⟩,⟨Z1543,Z6280,Z1543,Z1543⟩,⟨Z2627,(R (R Z7223 u21 21) u85 85),Z2627,Z2627⟩,Z3412⟩,⟨⟨(R u27 Z954 27),Z5386,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1827,Z6726,Z1827,Z1827⟩,⟨Z2775,(R (R (R (R Z7416 u21 21) u80 80) u85 85) u108 108),Z2775,Z2775⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5432,Z1018,Z1018⟩,⟨(R u37 Z1880 37),(R Z6789 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2813,(R Z7455 u80 80),Z2813,Z2813⟩⟩,⟨⟨(R u8 Z370 8),Z4950,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1231,Z5678,Z1231,Z1231⟩,⟨Z2244,(R Z6917 u80 80),Z2244,Z2244⟩,⟨(R u121 Z2942 121),(R (R (R Z7581 u21 21) u85 85) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5040,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z5863,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2446,Z7012,Z2446,Z2446⟩,⟨Z3209,Z7770,Z3209,Z3209⟩⟩,⟨⟨Z789,Z5217,Z789,Z789⟩,⟨(R u91 Z1590 91),(R Z6342 u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2658,Z7283,Z2658,Z2658⟩,Z3512⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3866,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1041,Z5474,Z1041,Z1041⟩,⟨(R u37 Z1972 37),(R (R Z6813 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2857 u103 103),(R Z7475 u80 80),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z480,Z4968,Z480,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5730,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6938 u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2977 121),(R (R Z7609 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z671,Z5083,Z671,Z671⟩,⟨Z1502,Z6014,Z1502,Z1502⟩,⟨(R u121 Z2529 121),Z7034,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u128 Z3303 128),Z7806,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z898,Z5321,Z898,Z898⟩,⟨(R u128 Z1647 128),Z6460,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2676,(R (R Z7326 u21 21) u85 85),Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨Z161,Z4908,Z161,Z161⟩,⟨Z1136,Z5538,Z1136,Z1136⟩,⟨Z2130,Z6850,Z2130,Z2130⟩,⟨Z2888,(R (R Z7498 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z501,Z4998,Z501,Z501⟩,⟨(R u27 Z1372 27),Z5765,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2367,Z6956,Z2367,Z2367⟩,⟨(R Z3075 u64 64),(R (R Z7630 u21 21) u85 85),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z688,Z5115,Z688,Z688⟩,⟨Z1519,(R Z6076 u108 108),Z1519,Z1519⟩,⟨(R u98 Z2581 98),(R Z7199 u80 80),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3337,Z7849,Z3337,Z3337⟩⟩,⟨⟨Z925,Z5365,Z925,Z925⟩,⟨Z1788,Z6620,Z1788,Z1788⟩,⟨(R u101 Z2732 101),(R Z7399 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3696⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4928,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u71 Z1193 71),Z5634,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2226,Z6874,Z2226,Z2226⟩,⟨(R u128 Z2905 128),(R Z7549 u108 108),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u91 Z555 91),Z5021,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1394,Z5818,Z1394,Z1394⟩,⟨Z2412,Z6979,Z2412,Z2412⟩,⟨(R u121 Z3150 121),(R Z7669 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z720 u80 80),Z5154,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1547,(R Z6304 u80 80),Z1547,Z1547⟩,⟨Z2641,(R Z7231 u108 108),Z2641,Z2641⟩,Z3418⟩,⟨⟨(R u91 Z971 91),Z5393,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1837,Z6756,Z1837,Z1837⟩,⟨Z2779,(R (R (R Z7420 u21 21) u80 80) u85 85),Z2779,Z2779⟩,Z3757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26419 ok26419)
