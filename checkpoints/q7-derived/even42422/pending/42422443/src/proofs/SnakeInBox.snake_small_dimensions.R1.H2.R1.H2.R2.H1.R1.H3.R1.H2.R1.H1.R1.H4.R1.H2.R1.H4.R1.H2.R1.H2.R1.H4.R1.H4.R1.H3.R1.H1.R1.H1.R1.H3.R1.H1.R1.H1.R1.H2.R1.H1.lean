import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 8707655917696434176020) (lf 57349)) (node (lf 15503532199) (lf 878300895061114926) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 1116988373152940060) (lf 1859779) (lf 1859779)) (node (lf 1621361843598295080) (lf 9150621013826612281444) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 110512261111941) (lf 3506487) (lf 8781541976481743814682) (lf 110512261111941)) (node (lf 11142328850567662002214) (lf 1135030264486920288) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449862223) (lf 9150368773764572102686) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324271) (lf 120955406614536) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29138736029701) (lf 3309929) (lf 7305757426680649449520) (lf 29138736029701)) (node (lf 1396149973103722518) (lf 1008908580776837178) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14967087323) (lf 1135017068535447592) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 119859250946194) (lf 16107724944) (lf 127556637229126) (lf 119859250946194)) (node (lf 139101174472891) (lf 9150341748868272947224) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321437) (lf 1080969475765305396) (lf 15101321437) (lf 15101321437)) (node (lf 9445872510601273245884) (lf 8560081961807954444302) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597603) (lf 3244303) (lf 120956211920916) (lf 1597603)) (node (lf 10920940896786848227336) (lf 1135014320561684532) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 12027736546106338197510) (lf 1008908577555300380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803273) (lf 78074452492296) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1206988890263601156) (lf 3227973) (lf 1441840) (lf 1206988890263601156)) (node (lf 16040452239) (lf 86871082516508) (lf 16040452239) (lf 16040452239)) (node (lf 6107603027) (lf 1008916278297755678) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 6493893502061884063756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087250813060) (lf 3391859) (lf 8191345257408394657840) (lf 954862087250813060)) (node (lf 3825541145) (lf 16107765904) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 7084360466799689891884) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754200363192) (lf 127552744914956) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1302559) (lf 1135014318682636312) (lf 140752387571806) (lf 1302559)) (node (lf 4362592303) (lf 8486340027006813945880) (lf 4362592303) (lf 4362592303)) (node (lf 64328745951333) (lf 8412670162993851039802) (lf 64328745951333) (lf 64328745951333)) (node (lf 1153061709118554302) (lf 8781532962685419290638) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1105927) (lf 3359007) (lf 96767358402586) (lf 1105927)) (node (lf 15772016813) (lf 131954280783936) (lf 15772016813) (lf 15772016813)) (node (lf 127556839325832) (lf 1026943867054456860) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 8191047997842755108872) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206245908614) (lf 3391829) (lf 120959433146436) (lf 783713206245908614)) (node (lf 97318524493969) (lf 963857191340261406) (lf 97318524493969) (lf 97318524493969)) (node (lf 121510330671253) (lf 1117024659587399710) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837104) (lf 8117234002149041668108) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 8191246184813662093372) (lf 7895918115861830975622)) (node (lf 11585104751533025091610) (lf 136355549151352) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 53332690001951) (lf 6862999539014284247086) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 6493920524759159963662) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 126456924258332) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 810734797835190300) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260036) (lf 1135017070146060352) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 14167680482238421467200) (lf 8781641049076476379150) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 8191147086930162090010) (lf 13356032135)) (node (lf 11879686285) (lf 1026937276360065108) (lf 11879686285) (lf 11879686285)) (node (lf 1053962173398220994) (lf 6641584558137745408030) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639378441399468076) (lf 8117360100739585015816) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1204243) (lf 3440993) (lf 1949806) (lf 1204243)) (node (lf 8855301943827363070096) (lf 1144006673993547816) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 122609976533143) (lf 8264979106917989695528) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 103363488743436) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393353) (lf 107212988088350) (lf 9445624786226239815748) (lf 12416393353)) (node (lf 33539064504349) (lf 1116976278524887064) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612319) (lf 1144024268192858158) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067049149) (lf 96766553096206) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1008911880251703440) (lf 878297596123529256) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953559225) (lf 1134999473395925020) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526599) (lf 1144040762612105318) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224686273) (lf 96766955749396) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 8560136008302017871892) (lf 155655)) (node (lf 15503581351) (lf 1026927929101942830) (lf 15503581351) (lf 15503581351)) (node (lf 1459221259480481796) (lf 109963242799132) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108608659625) (lf 9298276032309361573990) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 110512261243017) (lf 3440955) (lf 129752707727386) (lf 110512261243017)) (node (lf 11879702695) (lf 1117018065000661092) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 8486313008707584557086) (lf 16040714439) (lf 16040714439)) (node (lf 13503584176538449985582) (lf 140746616209416) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516071190675) (lf 3178861) (lf 8117450194722365145136) (lf 99516071190675)) (node (lf 1564839) (lf 1144016569598197818) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 9150593959243499175976) (lf 14967070931) (lf 14967070931)) (node (lf 2039929) (lf 8117450174931155845132) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 107212584484888) (lf 8707854103567829532742) (lf 51129237069845)) (node (lf 106115557138605) (lf 6862999526919656341528) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 8265096207105371308084) (lf 6913040483) (lf 6913040483)) (node (lf 14093889002893577404510) (lf 103363622961166) (lf 14093889002893577404510) (lf 14093889002893577404510)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 130851816718356) (lf 1409359877)) (node (lf 101716705222793) (lf 954870335869190202) (lf 101716705222793) (lf 101716705222793)) (node (lf 7896134315035445444742) (lf 1116994970222805020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063144) (lf 81372987424776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552868493) (lf 3162439) (lf 129754184122416) (lf 112711552868493)) (node (lf 1450033) (lf 13422952476) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 8265105202209998159902) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107241) (lf 8117206980551277395980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563219) (lf 3539315) (lf 8707863098672456384560) (lf 2080563219)) (node (lf 12416622761) (lf 131955623592020) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 1026930677746794540) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8523833435) (lf 8191345237617185357836) (lf 8523833435) (lf 8523833435))) (node (node (lf 10551816850382935736334) (lf 95660598853643) (lf 130857722298476) (lf 10551816850382935736334)) (node (lf 4228341791) (lf 7896161310237346398232) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170628) (lf 9150593969139103825978) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 2105473) (lf 8191246159524894654478) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764803079) (lf 3359011) (lf 1261594) (lf 4764803079)) (node (lf 102266259734690) (lf 1144019866924638272) (lf 102266259734690) (lf 102266259734690)) (node (lf 876635) (lf 1135030259721961500) (lf 876635) (lf 876635)) (node (lf 16040943843) (lf 107761266884616) (lf 16040943843) (lf 16040943843))) (node (node (lf 927837191354310790) (lf 3424599) (lf 140750642741316) (lf 927837191354310790)) (node (lf 97318390276241) (lf 1134993977180651550) (lf 97318390276241) (lf 97318390276241)) (node (lf 990909030104334484) (lf 6641611585233067819048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007715) (lf 9445399575458545303564) (lf 1007715) (lf 1007715))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 127555966140476) (lf 10330428896601853558792)) (node (lf 12685107355) (lf 1144050654458658936) (lf 12685107355) (lf 12685107355)) (node (lf 69825364418591) (lf 7822257252446690033710) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 81373390077966) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100797081) (lf 139651063988252) (lf 15100797081) (lf 15100797081)) (node (lf 70922862567473) (lf 1026907583170199580) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273482311) (lf 9371954901322555981888) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002337) (lf 8781713106670514438158) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 22541666164741) (lf 3309873) (lf 103364428267546) (lf 22541666164741)) (node (lf 15906218125) (lf 1135023667417153620) (lf 15906218125) (lf 15906218125)) (node (lf 15906611405) (lf 8264898036627138740254) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 8781442887394336833544) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403094675) (lf 3375461) (lf 129757136912476) (lf 10403094675)) (node (lf 1387172460931489812) (lf 109962706681900) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 122060220711062) (lf 9150422822457658785832) (lf 122060220711062) (lf 122060220711062)) (node (lf 8389566565) (lf 120955675049996) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 107214464483380) (lf 129755526299716) (lf 32437673631771)) (node (lf 68723570860061) (lf 6641539518842936737816) (lf 68723570860061) (lf 68723570860061)) (node (lf 8265145767599913156766) (lf 9298194936729743179822) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653533) (lf 1163278) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 1026927928699289640) (lf 1368227) (lf 1368227)) (node (lf 12953526449) (lf 864785690750451740) (lf 12953526449) (lf 12953526449)) (node (lf 1071984270166999238) (lf 1144050658216755320) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 141303419248833) (lf 1212436) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 8191237155624174780436) (lf 1204357)) (node (lf 26940786663433) (lf 1135014320159031342) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182341) (lf 1026919677798285340) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915977) (lf 5460866824533992112136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793297612932) (lf 3375425) (lf 8781641055673546145818) (lf 7379454317793297612932)) (node (lf 97318524477583) (lf 1135033563021803622) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 900822190659158046) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735783) (lf 8781641045777941495816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 3342701) (lf 8781532981377116962864) (lf 117108257235077)) (node (lf 1515577) (lf 1116998270368809024) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 9298185926231953539112) (lf 16846119067) (lf 16846119067)) (node (lf 1693423836756607032) (lf 9445615748240659480588) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 33537050976269) (lf 878304192119652376) (lf 122060555403356) (lf 33537050976269)) (node (lf 864795044787683500) (lf 8486313005409049673752) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15504023779) (lf 1080989266974900276) (lf 15504023779) (lf 15504023779)) (node (lf 141304358985951) (lf 8707709957593427836942) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 8781641052375011262484) (lf 4630683653)) (node (lf 828759099802173576) (lf 1135014320964337722) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 128106595147973) (lf 1135012667535654940) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 8559955857719852957704) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 112161729937549) (lf 3195211) (lf 1540156) (lf 112161729937549)) (node (lf 35737416605737) (lf 16107307036) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 9298167906335885885470) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 9445372553860781031436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10671562903) (lf 3424633) (lf 107764756545596) (lf 10671562903)) (node (lf 12953526425) (lf 1144031962760986710) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344076) (lf 9371909854331165917228) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 9445723834631716569100) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671579279) (lf 102258473926667) (lf 9445732885811436437596) (lf 10671579279)) (node (lf 8523341855) (lf 9150593950447406153752) (lf 8523341855) (lf 8523341855)) (node (lf 134706081112293) (lf 1135039059975962682) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808609) (lf 120955809267726) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9597689991) (lf 3375401) (lf 129752707727386) (lf 9597689991)) (node (lf 128655344124066) (lf 123158725681248) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794253) (lf 1117018059967332380) (lf 1794253) (lf 1794253)) (node (lf 2056427) (lf 122054918258696) (lf 2056427) (lf 2056427))) (node (node (lf 9731956873) (lf 3391835) (lf 127556637229126) (lf 9731956873)) (node (lf 132503030833297) (lf 864783497096069160) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098999269653250196) (lf 9150368779262130241576) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056437) (lf 7231817308207136849932) (lf 2056437) (lf 2056437))) (node (node (lf 1261038683667218440) (lf 3506559) (lf 8191345264005464424508) (lf 1261038683667218440)) (node (lf 16845856923) (lf 774702701744455704) (lf 16845856923) (lf 16845856923)) (node (lf 123710025195735) (lf 9150422825756193669166) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419772) (lf 84671925010446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12953264273) (lf 954870333990141982) (lf 12953264273) (lf 12953264273)) (node (lf 11806492703664705601584) (lf 783718697226534940) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13208364209916567371846) (lf 1026938376207237206) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 141304358969537) (lf 6936669407425293664276) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1188972293469052934) (lf 3424565) (lf 7305793443383040573466) (lf 1188972293469052934)) (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 9150341752166807830558) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 107761266884616) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 945840594210685075) (lf 3539301) (lf 130856782774366) (lf 945840594210685075)) (node (lf 134153036562613) (lf 1116987275252531244) (lf 134153036562613) (lf 134153036562613)) (node (lf 6241869907) (lf 1080969474959999016) (lf 6241869907) (lf 6241869907)) (node (lf 7852564533) (lf 130851279847436) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673615379) (lf 13423370384) (lf 8707854102468317904964) (lf 32437673615379)) (node (lf 35738221912093) (lf 8486213926217247342616) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371950412022486253726) (lf 7822257255745224917044) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664527037) (lf 129751902421006) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154452519) (lf 1116999921246863400) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 1144008871808172060) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 9150621011627589025888) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 9482770506746634698944) (lf 129752305074196) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 108861583835156) (lf 1335431)) (node (lf 57728185999369) (lf 954870335466537012) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 1135006070465789980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388457) (lf 78074452492296) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 122891) (lf 3522881) (lf 9445804907121590779930) (lf 122891)) (node (lf 11745419407) (lf 1135043458626453624) (lf 11745419407) (lf 11745419407)) (node (lf 2752590) (lf 1080966175753977886) (lf 2752590) (lf 2752590)) (node (lf 132507191861423) (lf 9445795890026731372552) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954846693886673028) (lf 3309935) (lf 127555160834096) (lf 954846693886673028)) (node (lf 8120639541) (lf 117661167124566) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605909) (lf 1135039058768003112) (lf 68725718605909) (lf 68725718605909)) (node (lf 140754200461544) (lf 8781541968785162420236) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10478164980977407000588) (lf 1008913529116033048) (lf 140752253354076) (lf 10478164980977407000588)) (node (lf 1135011022429913260) (lf 7822257240352062128152) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8634112179769926238370) (lf 1080969476167958586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140204578824415) (lf 8117450176030667472910) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 10000375941) (lf 3244315) (lf 8707908119275567382548) (lf 10000375941)) (node (lf 8560118009301034123400) (lf 963877535526600768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127556839325892) (lf 1008922871206674460) (lf 127556839325892) (lf 127556839325892)) (node (lf 8255283307) (lf 6936669400828223897608) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863866925062) (lf 3244369) (lf 129754989428796) (lf 9961593105863866925062)) (node (lf 1369129474381414440) (lf 756691608480841758) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 121510330785989) (lf 9298185920734395400222) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303419347121) (lf 6936642381429482881036) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642899) (lf 3539321) (lf 8707746011679214305340) (lf 14429642899)) (node (lf 16711622809) (lf 1144037460319125600) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703500) (lf 1080990365949673516) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816731) (lf 8781695091172493295628) (lf 17114816731) (lf 17114816731))) (node (node (lf 14966579351) (lf 13423370268) (lf 8707908159957497610334) (lf 14966579351)) (node (lf 17114341567) (lf 9298194924635115274264) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229124) (lf 1026930679088971840) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889590849) (lf 130851414065166) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 7231916395095520575514) (lf 10134610055)) (node (lf 59926672416781) (lf 136352865214584) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925327) (lf 138554572242972) (lf 1925327) (lf 1925327)) (node (lf 68726792429613) (lf 140746616209416) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316510998665) (lf 3162463) (lf 1802332) (lf 97316510998665)) (node (lf 8855301943827497320616) (lf 1008898685172187176) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1540282755446358038) (lf 1080962877890134056) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 2056403) (lf 8191048000041778364428) (lf 2056403) (lf 2056403))) (node (node (lf 10268893321) (lf 3342721) (lf 108864805060676) (lf 10268893321)) (node (lf 35738222026797) (lf 954846689523630104) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862863) (lf 1008916279371497518) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768221) (lf 8117261024846317568014) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105563720712336) (lf 131954482855966) (lf 105563720712336) (lf 105563720712336)) (node (lf 12953575613) (lf 1026913080728420380) (lf 12953575613) (lf 12953575613)) (node (lf 128108608643271) (lf 131956697792612) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751857) (lf 8117261028144852451348) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 92918464454789) (lf 3359031) (lf 8707745992987516633114) (lf 92918464454789)) (node (lf 34637904994319) (lf 131956429316192) (lf 34637904994319) (lf 34637904994319)) (node (lf 647183) (lf 1080958479172468766) (lf 647183) (lf 647183)) (node (lf 9298226494919463764140) (lf 8707745983091911983112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46730922074131) (lf 3457383) (lf 140753058660456) (lf 46730922074131)) (node (lf 516153) (lf 1008901983707070510) (lf 516153) (lf 516153)) (node (lf 6376087579) (lf 1026930677478359080) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 8191147079233580695564) (lf 16712114389) (lf 16712114389))) (node (node (lf 120409073868947) (lf 125357412974692) (lf 9445777908613570691140) (lf 120409073868947)) (node (lf 68723570810909) (lf 6862945483724127797272) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657838175) (lf 1080966177230372916) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131196) (lf 7231916388498450808846) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912532487) (lf 131952938606636) (lf 6912532487) (lf 6912532487)) (node (lf 811075) (lf 963865983540641820) (lf 811075) (lf 811075)) (node (lf 66527500754985) (lf 9298276029010826690656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195139) (lf 7305703368091958116372) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 7231970434992514236436) (lf 155653)) (node (lf 11745419427) (lf 878307492130979886) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 1135002771930857500) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 1117024664285020260) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 92919001391241) (lf 3522871) (lf 120956614574106) (lf 92919001391241)) (node (lf 11142328842871013425166) (lf 1144037463741677664) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6375989263) (lf 6862999530218191224862) (lf 6375989263) (lf 6375989263)) (node (lf 69826438291503) (lf 127552476479496) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 3342697) (lf 103365904662576) (lf 46732801155093)) (node (lf 1564857) (lf 131953878761530) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 1144024267790204968) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 8560136003903971360780) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952621714) (lf 136352529252472) (lf 129755660517446) (lf 981886983952621714)) (node (lf 103916399665325) (lf 1080958478769815576) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821471) (lf 1026930678283665460) (lf 17248821471) (lf 17248821471)) (node (lf 2089087) (lf 8707655914397899292686) (lf 2089087) (lf 2089087)))) (node (node (node (lf 873787397950718084) (lf 3293455) (lf 122055723565076) (lf 873787397950718084)) (node (lf 97318121824393) (lf 1144021519816441908) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 1026922976333217820) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803241) (lf 8117206978352254140424) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206988891270258698) (lf 3260741) (lf 120958090969136) (lf 1206988891270258698)) (node (lf 131403384938639) (lf 92368640737308) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 131954818400286) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 6936615359831718608908) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 3424627) (lf 8560280138883256778800) (lf 1237015)) (node (lf 8120639529) (lf 136352864796792) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 1080962878158569516) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056315) (lf 129751768203276) (lf 2056315) (lf 2056315))) (node (node (lf 17044242358287) (lf 1144021517937393688) (lf 129757942218856) (lf 17044242358287)) (node (lf 4362592287) (lf 9150422813661565763608) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 8486457139288823463994) (lf 59930430971973) (lf 59930430971973)) (node (lf 1153061709118423230) (lf 9445615749340171108366) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 103364428267546) (lf 1006706695)) (node (lf 12550774947) (lf 131954483134528) (lf 12550774947) (lf 12550774947)) (node (lf 127556839309448) (lf 1035951066443415580) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726115) (lf 8781343808202534502408) (lf 15906726115) (lf 15906726115))) (node (node (lf 927828394321764486) (lf 3490133) (lf 122058944790596) (lf 927828394321764486)) (node (lf 132503030849705) (lf 1008893187614048286) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206549) (lf 1135039058096914462) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731804336) (lf 8191020978444014092300) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1253401) (lf 3416479) (lf 8781541995173441486908) (lf 1253401)) (node (lf 1414197357230645274) (lf 138554572406908) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 69825498701855) (lf 900818893197967406) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727731888189) (lf 6936642382528994508814) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8191210140077751713934) (lf 16107724828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 837756396002066460) (lf 17114325167) (lf 17114325167)) (node (lf 1099008067021611204) (lf 1080987068756918336) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 14167680482238421270592) (lf 8707863079980758712334) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 7305658333200028598407) (lf 3211569) (lf 8560081968405024210970) (lf 7305658333200028598407)) (node (lf 15906250925) (lf 1035944475614822484) (lf 15906250925) (lf 15906250925)) (node (lf 14832738501) (lf 6862945487022662680606) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091627) (lf 8191147077034557440008) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1812111379) (lf 3490145) (lf 2097280) (lf 1812111379)) (node (lf 1387172460931514421) (lf 810742500590780460) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122060220809414) (lf 8412553059507934543912) (lf 122060220809414) (lf 122060220809414)) (node (lf 8121131109) (lf 107761535320076) (lf 8121131109) (lf 8121131109))) (node (node (lf 828746454143238280) (lf 107213659177000) (lf 120959433146436) (lf 828746454143238280)) (node (lf 68723570860085) (lf 1134990677302804504) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699579599) (lf 8486511175887282241582) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719085) (lf 103363622961166) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123158188458128) (lf 878304193193394216) (lf 123158188458128) (lf 123158188458128)) (node (lf 12953559217) (lf 783720896249823260) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526567) (lf 136355549610104) (lf 131407143526567) (lf 131407143526567)) (node (lf 141303956250849) (lf 103364025614356) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 548871) (lf 3211529) (lf 7305793440084505690132) (lf 548871)) (node (lf 15503515783) (lf 1035935128356700206) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565910645915652) (lf 954862082686615580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 1135043461646352504) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 6198790635083801870468) (lf 3506491) (lf 140747824168986) (lf 6198790635083801870468)) (node (lf 12819243183) (lf 1135032463510175844) (lf 12819243183) (lf 12819243183)) (node (lf 13893165199) (lf 1080962877219045406) (lf 13893165199) (lf 13893165199)) (node (lf 13503584176538181550126) (lf 8191345235418162102280) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108257235091) (lf 3195245) (lf 8191237171017337569328) (lf 117108257235091)) (node (lf 1564823) (lf 109964048859200) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 9298167911833444024360) (lf 16846151899) (lf 16846151899)) (node (lf 70926621024313) (lf 8191237151226128269324) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 33537051025421) (lf 878288798956634136) (lf 8781641079862801956934) (lf 33537051025421)) (node (lf 139101174472885) (lf 7896017195049270280216) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806307) (lf 8486511179185817124916) (lf 6778806307) (lf 6778806307)) (node (lf 14093889002893577404478) (lf 8117414147233648443406) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 140747421515796) (lf 4630585349)) (node (lf 128105521225897) (lf 1008913531397734458) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486430125394151096454) (lf 1135009369000722460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 81372987424776) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 94567664820356) (lf 3211591) (lf 130853695766576) (lf 94567664820356)) (node (lf 26941189365801) (lf 116557896908828) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134419) (lf 8412724190796216795166) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 8190993956846249820172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080563207) (lf 3252619) (lf 8781650074967428808752) (lf 2080563207)) (node (lf 12416622745) (lf 1135023663994601556) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 131954818514988) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523833403) (lf 8560280119092047478796) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777399830) (lf 95662008287260) (lf 140753327095916) (lf 10551960982613777399830)) (node (lf 8523341883) (lf 8265105198911463276568) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 1080989267377553466) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 8707754993589701623822) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1543626759) (lf 3391779) (lf 120956614574106) (lf 1543626759)) (node (lf 128654538801314) (lf 1144021520621748288) (lf 128654538801314) (lf 128654538801314)) (node (lf 12175328519692063621130) (lf 1144037459110920220) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16846282987) (lf 108860778528776) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 3473751) (lf 1622086) (lf 79724190736521)) (node (lf 132503030833321) (lf 1144001176435408926) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269653364884) (lf 6862972514117985091624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007699) (lf 84671790792716) (lf 1007699) (lf 1007699))) (node (node (lf 1261021641035644936) (lf 3383707) (lf 129754989428796) (lf 1261021641035644936)) (node (lf 16845873339) (lf 1144052853481914492) (lf 16845873339) (lf 16845873339)) (node (lf 105785658228184424664186958) (lf 8264979110216524578862) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889361469) (lf 8117234003248553295886) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12953313425) (lf 878300893987373086) (lf 12953313425) (lf 12953313425)) (node (lf 11806208975238779568176) (lf 1035914782559158300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 61029942616135) (lf 1117024661869101120) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 9445795893325266255886) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9740061028098481635332) (lf 3326257) (lf 8117414153830718210074) (lf 9740061028098481635332)) (node (lf 103915728511117) (lf 1144030866671910996) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738445) (lf 8412471989217083588638) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091597) (lf 7231970428395444469768) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161191059) (lf 3391845) (lf 130856648556636) (lf 14161191059)) (node (lf 103916265447573) (lf 1008900884195442732) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917328870719638) (lf 9297996775047603634216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389566549) (lf 122055186694156) (lf 8389566549) (lf 8389566549))) (node (node (lf 50029859676187) (lf 107214867136570) (lf 130855037943876) (lf 50029859676187)) (node (lf 35738221977645) (lf 6862900447727854010392) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194654) (lf 1144046258425413678) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224653501) (lf 120955809267726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1859747) (lf 1035935127954047016) (lf 1859747) (lf 1859747)) (node (lf 17248559289) (lf 109962705862684) (lf 17248559289) (lf 17248559289)) (node (lf 1071984270166999206) (lf 9298167936022699835476) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 9482770506747171700960) (lf 120956211920916) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 8560172037099036901396) (lf 1335429)) (node (lf 57727112241161) (lf 878304193998700596) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 1035926877187244060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 76974940848136) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793767399558) (lf 3408193) (lf 8781650062872800903194) (lf 7379454317793767399558)) (node (lf 105015240155279) (lf 136355549569144) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998018190) (lf 8264979101420431556638) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192058031) (lf 8707863076682223829000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 3162479) (lf 108863462883376) (lf 117110136316053)) (node (lf 4362543157) (lf 1135012668878323776) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 1080990365681238056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693419988130267192) (lf 108861046964236) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 51129237020685) (lf 878307490654584856) (lf 127558113624156) (lf 51129237020685)) (node (lf 9298023808194401697964) (lf 9150395792063801491480) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 9150620987438333214772) (lf 15772459235) (lf 15772459235)) (node (lf 141304358887647) (lf 8781496933888400261134) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 9445723839029763080212) (lf 9463472261)) (node (lf 1044936280432255142) (lf 1144021520219095098) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 110514274869385) (lf 116561655005212) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 8707529810309797806088) (lf 1925227) (lf 1925227))) (node (node (lf 112161729912964) (lf 3260747) (lf 120958896275516) (lf 112161729912964)) (node (lf 1369121227842879528) (lf 136349106503708) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51132995625029) (lf 8486529181489698734110) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419363505) (lf 5682263784414951669772) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893319) (lf 3449251) (lf 8117450201319434911804) (lf 10268893319)) (node (lf 16711688377) (lf 131956428898400) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329612) (lf 1080987067414741036) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16980599003) (lf 8560289126291302236172) (lf 16980599003) (lf 16980599003))) (node (node (lf 12819095707) (lf 102259078152220) (lf 8707908158857985982556) (lf 12819095707)) (node (lf 12953575611) (lf 9298167903037351002136) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132933) (lf 9298276008120105762874) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808577) (lf 122055320911886) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134560903) (lf 3408169) (lf 130852219371546) (lf 10134560903)) (node (lf 1417261) (lf 125357748936804) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 1144039658134208540) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015049) (lf 3195229) (lf 129755660517446) (lf 97316511015049)) (node (lf 132504104607913) (lf 109962438246440) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 6862999535715749363752) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 7305604284502109274124) (lf 2007267) (lf 2007267))) (node (node (lf 1261038683667202056) (lf 3539327) (lf 8560280145480326545468) (lf 1261038683667202056)) (node (lf 1126004373065261210) (lf 783709901133414424) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202833862875) (lf 900825490267832366) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792889672658288700) (lf 6493947546356924235790) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15100747921) (lf 1008913529518686238) (lf 15100747921) (lf 15100747921)) (node (lf 11806492703664705568816) (lf 810740295393411100) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13208364209916567371814) (lf 1117010368754810966) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 141304358904033) (lf 7231817312605183361044) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1188972293469052932) (lf 3473717) (lf 107762474844186) (lf 1188972293469052932)) (node (lf 1062952877965025420) (lf 1144031966183538774) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 647239) (lf 9297915704756752678942) (lf 647239) (lf 647239)) (node (lf 9298240007368016167084) (lf 8117450172732132589576) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1220629) (lf 3359079) (lf 140752387571806) (lf 1220629)) (node (lf 1098981675520925844) (lf 1135001673762045996) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6241869851) (lf 954873083440300072) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 140746884644876) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590831888008332066826) (lf 116561319952468) (lf 9445723865418042146884) (lf 85232590831888008332066826)) (node (lf 68723839311917) (lf 9150296712871999160344) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 8264979113515059462196) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 130851414065166) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6912548903) (lf 1135014319756378152) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 810743593928343580) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1117024664016584800) (lf 1908841) (lf 1908841)) (node (lf 9482770504547611443392) (lf 130851816718356) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 8117459186528457113620) (lf 1597575)) (node (lf 10920940896786848227366) (lf 1035935128759353396) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8412670172895966150788) (lf 864793387331960860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 6493893499862860808200) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 221195) (lf 3547567) (lf 103365904662576) (lf 221195)) (node (lf 16040452263) (lf 1144050657881211000) (lf 16040452263) (lf 16040452263)) (node (lf 22549364814) (lf 9150422816960100646942) (lf 22549364814) (lf 22549364814)) (node (lf 140203773452463) (lf 9445804897225986129928) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087250813074) (lf 3342703) (lf 129754184122416) (lf 954862087250813074)) (node (lf 4362543145) (lf 123158725263456) (lf 4362543145) (lf 4362543145)) (node (lf 51133398294557) (lf 1144046258022760488) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410180968632) (lf 9445624755439914237964) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10478164998020038606868) (lf 1035935126880305176) (lf 127558247841886) (lf 10478164998020038606868)) (node (lf 1135012671898681516) (lf 7896044216647034552344) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 131954818629690) (lf 1876069) (lf 1876069)) (node (lf 140204578693311) (lf 8191237152325639897102) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 9445777882225291624468) (lf 13221601413)) (node (lf 1044936280432255112) (lf 1008913531800387648) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 110514207752328) (lf 1026937269984591900) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960547) (lf 7231817306008113594376) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873598986) (lf 3260753) (lf 130854501072956) (lf 9961593105864873598986)) (node (lf 97318524526761) (lf 774706006990356510) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510330785941) (lf 1080990365010149406) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419314353) (lf 7231790286609372577804) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671546503) (lf 3187075) (lf 9445615774628938547260) (lf 10671546503)) (node (lf 9150449853405299277976) (lf 131956697333860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232471756) (lf 1117024660526923820) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816699) (lf 9445777877827245113356) (lf 17114816699) (lf 17114816699))) (node (node (lf 12819095695) (lf 116561319460892) (lf 8781713150650979549278) (lf 12819095695)) (node (lf 12819325103) (lf 1144046256949018648) (lf 12819325103) (lf 12819325103)) (node (lf 1099008067021611234) (lf 1035937878343729216) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889394241) (lf 140747018862606) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3440943) (lf 7305703371390492999706) (lf 11208351879)) (node (lf 59927477723149) (lf 138551888470140) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794243) (lf 1135043453861691420) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517284) (lf 7231916385199915925512) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11879456909) (lf 3318163) (lf 1818718) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 131952670801960) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1540282755446259734) (lf 9150395800859894513704) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 1859795) (lf 8707556834106585333772) (lf 1859795) (lf 1859795))) (node (node (lf 10268876937) (lf 107212987154443) (lf 8117459212916736180292) (lf 10268876937)) (node (lf 35738222026781) (lf 963853888912588824) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862815) (lf 1026930677881012270) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768189) (lf 8559982882616152113166) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123155906756752) (lf 1116999920575774750) (lf 123155906756752) (lf 123155906756752)) (node (lf 12953575601) (lf 1035920280117379100) (lf 12953575601) (lf 12953575601)) (node (lf 131407277777095) (lf 1117018065336205412) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751841) (lf 8559982885914686996500) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 110510650499205) (lf 3408183) (lf 108861986488346) (lf 110510650499205)) (node (lf 61026184060943) (lf 1117015865977405536) (lf 61026184060943) (lf 61026184060943)) (node (lf 6375989319) (lf 9371720695450234617886) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 8781532959386884407304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46731190509587) (lf 3506535) (lf 130857722298476) (lf 46731190509587)) (node (lf 466967) (lf 131953073455150) (lf 466967) (lf 466967)) (node (lf 6107586587) (lf 1035937876733116456) (lf 6107586587) (lf 6107586587)) (node (lf 16712114357) (lf 8560081960708442816524) (lf 16712114357) (lf 16712114357))) (node (node (lf 102265185853586) (lf 126456924602470) (lf 8781713136357328388164) (lf 102265185853586)) (node (lf 68723570745373) (lf 8264898033328603856920) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838173) (lf 9150422829054728552500) (lf 8657838173) (lf 8657838173)) (node (lf 9445872513900345000124) (lf 96766553096206) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11342766243) (lf 131954482970668) (lf 11342766243) (lf 11342766243)) (node (lf 1614019) (lf 1008901980485435420) (lf 1614019) (lf 1614019)) (node (lf 66527500738601) (lf 9372063005305799114848) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227907) (lf 96766955749396) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 103364025614356) (lf 548869)) (node (lf 15503515811) (lf 109964250431534) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 837768490630152220) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835916005) (lf 1135039062794535012) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 110511187435657) (lf 3359035) (lf 122056126218266) (lf 110511187435657)) (node (lf 91277957943850287122137102) (lf 1035953271707844708) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731087) (lf 8264952079822667284510) (lf 7449731087) (lf 7449731087)) (node (lf 13503584176538450182222) (lf 129751499767816) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801187861) (lf 3441003) (lf 8707709976285125509168) (lf 46732801187861)) (node (lf 1515687) (lf 1116994971833925690) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 8486511172588747358248) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 7305793435686459179020) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 138551552508028) (lf 130855172161606) (lf 15944730714125)) (node (lf 139100906021045) (lf 6862972505321892069400) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 131954818580532) (lf 17248821469) (lf 17248821469)) (node (lf 70927023726687) (lf 7231970431693979353102) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1089541) (lf 3326223) (lf 127553281785876) (lf 1089541)) (node (lf 128104984289447) (lf 878307492936286266) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007083520135) (lf 1035930175722176540) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789159081) (lf 8707502788712033533960) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652997285959254020) (lf 3293509) (lf 122057602613296) (lf 9887652997285959254020)) (node (lf 131404458745999) (lf 94567664025628) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698586323) (lf 1135017067864358942) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 7305550241306580729868) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080579607) (lf 3473779) (lf 8707854091473201627184) (lf 2080579607)) (node (lf 8120639513) (lf 139651399680126) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 7084387488397454164012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 130851279847436) (lf 8523849851) (lf 8523849851))) (node (node (lf 52228882915343) (lf 107212987154460) (lf 130857453863016) (lf 52228882915343)) (node (lf 8523358271) (lf 9297996766251510611992) (lf 8523358271) (lf 8523358271)) (node (lf 64328477483077) (lf 9150539925943575281722) (lf 64328477483077) (lf 64328477483077)) (node (lf 1153061708313116862) (lf 108861181181966) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 107762474844186) (lf 1543577607)) (node (lf 15772115117) (lf 1116999922857476160) (lf 15772115117) (lf 15772115117)) (node (lf 745551) (lf 131956428505116) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 96766150443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837190414786694) (lf 3359063) (lf 129755526299716) (lf 927837190414786694)) (node (lf 132504104607919) (lf 131951999713310) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704470204565) (lf 9298275992726942973982) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011597586608) (lf 8559955859918876213260) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13745439023113) (lf 3441021) (lf 120958896275516) (lf 13745439023113)) (node (lf 12819341499) (lf 139654084034686) (lf 12819341499) (lf 12819341499)) (node (lf 52232909938719) (lf 8264952088618760306734) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889558109) (lf 7231790287708884205582) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10671562897) (lf 136352529055772) (lf 10671562897) (lf 10671562897)) (node (lf 17114325151) (lf 963857187447488540) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 9150593972437638709312) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 8781650056275731136526) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1122313) (lf 3244337) (lf 8707655920994969059354) (lf 1122313)) (node (lf 12684992653) (lf 131955624009812) (lf 12684992653) (lf 12684992653)) (node (lf 15906480325) (lf 900812295054360606) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639781) (lf 8560081958509419560968) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10109185061857406386195) (lf 3514795) (lf 122060555403356) (lf 10109185061857406386195)) (node (lf 11363716799950966136852) (lf 837764098355052588) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122060220809366) (lf 8486340035802906968104) (lf 122060220809366) (lf 122060220809366)) (node (lf 8121131093) (lf 108861046964236) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 107213927612460) (lf 122058944790596) (lf 1269787)) (node (lf 33539064438813) (lf 6198817661073102192664) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579551) (lf 8486529190285791756334) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719069) (lf 107761669537806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 878307491728326696) (lf 1335331) (lf 1335331)) (node (lf 141300197728433) (lf 810742494416699420) (lf 141300197728433) (lf 141300197728433)) (node (lf 127008828350631) (lf 138554572865660) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303956250817) (lf 107762072190996) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 107762072190996) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 131954482987054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 963869282075574300) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404873) (lf 1144050660901109880) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 8191345245313766752282) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 131956831969382) (lf 11879702671) (lf 11879702671)) (node (lf 16040845519) (lf 9150395795362336374814) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 8560280116893024223240) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 3244397) (lf 8560172052492199690288) (lf 117110136283283)) (node (lf 1368215) (lf 1008911879311720512) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 8486529186987256873000) (lf 14967070875) (lf 14967070875)) (node (lf 1693423836756607080) (lf 8707745985290935238668) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 51129237069837) (lf 878297595049787416) (lf 8781650087062056714310) (lf 51129237069837)) (node (lf 139101174472877) (lf 8264952076524132401176) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 9150593965840568942644) (lf 7181492323) (lf 7181492323)) (node (lf 14093889002893577273406) (lf 8191201123528620867598) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 8560280123490093989908) (lf 1409392645)) (node (lf 128104984289417) (lf 131954483085370) (lf 128104984289417) (lf 128104984289417)) (node (lf 8486466154191170060422) (lf 1144016568389681180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 8117233999950018412552) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112159850864772) (lf 3227975) (lf 107764756545596) (lf 112159850864772)) (node (lf 35737416622125) (lf 123154966773788) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 8486511167091189219358) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 8559928838321111941132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 3375481) (lf 8781713125362212110384) (lf 5838725143)) (node (lf 16711622837) (lf 1008923973939626070) (lf 16711622837) (lf 16711622837)) (node (lf 139103053766869) (lf 8265105209906579554348) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255266875) (lf 8707854071681992327180) (lf 8255266875) (lf 8255266875))) (node (node (lf 10551960982613777367054) (lf 107214061027356) (lf 140753461313646) (lf 10551960982613777367054)) (node (lf 4228243487) (lf 8412679151501408124952) (lf 4228243487) (lf 4228243487)) (node (lf 128108474425541) (lf 9150611983537613340730) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023841377) (lf 8781541969884674048014) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617368583) (lf 3457315) (lf 122056126218266) (lf 2617368583)) (node (lf 128655344124076) (lf 116561655914580) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695949) (lf 1035953265466703900) (lf 1695949) (lf 1695949)) (node (lf 1958123) (lf 1114120) (lf 1958123) (lf 1958123))) (node (node (lf 9731956877) (lf 3490135) (lf 120959567364166) (lf 9731956877)) (node (lf 106114751766673) (lf 783718703803252776) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 900815594260381736) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 811091) (lf 6493947545257412608012) (lf 811091) (lf 811091))) (node (node (lf 1261038683667218452) (lf 3408255) (lf 130854501072956) (lf 1261038683667218452)) (node (lf 138001394393243) (lf 711652306021744664) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 8412553062806469427246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366109) (lf 8559955861018387841038) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100797073) (lf 878307491057238046) (lf 15100797073) (lf 15100797073)) (node (lf 96718788228421268288241712) (lf 1116979577059786780) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 57731273252903) (lf 1135039060378615872) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358969585) (lf 84672327663636) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1188963496369373188) (lf 3375413) (lf 8560136011600552755226) (lf 1188963496369373188)) (node (lf 130304812916909) (lf 131955758227542) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 8486258965512056012830) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091565) (lf 103363220307976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403111059) (lf 3424613) (lf 140752253354076) (lf 10403111059)) (node (lf 134702859460757) (lf 1026915282704957484) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 900825489865179176) (lf 1794139) (lf 1794139)) (node (lf 8389566517) (lf 127552744914956) (lf 8389566517) (lf 8389566517))) (node (node (lf 50029725442067) (lf 107215269789760) (lf 140750642741316) (lf 50029725442067)) (node (lf 35738221977629) (lf 8264852997332330070040) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161129118) (lf 7084387492795500675124) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304224522429) (lf 122055320911886) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1368103) (lf 131952670171176) (lf 1368103) (lf 1368103)) (node (lf 17248559281) (lf 131952938418204) (lf 17248559281) (lf 17248559281)) (node (lf 1044962122311188646) (lf 9150621006130030886998) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 9482770506747171700928) (lf 122055723565076) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 8707745989688981749780) (lf 1597573)) (node (lf 31339370061833) (lf 878307492533633076) (lf 31339370061833) (lf 31339370061833)) (node (lf 7822338331541218279556) (lf 131953475354652) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803301) (lf 76974940848136) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7379454317793767399556) (lf 3440961) (lf 8707908122574102265882) (lf 7379454317793767399556)) (node (lf 131404458762415) (lf 138554572824700) (lf 131404458762415) (lf 131404458762415)) (node (lf 22549364814) (lf 8412553054010376405022) (lf 22549364814) (lf 22549364814)) (node (lf 140203907735759) (lf 8781695088973470040072) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283269) (lf 3211631) (lf 120958090969136) (lf 117110136283269)) (node (lf 3825639465) (lf 1144019868133081152) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 9150620980841263448104) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 8117459182130410602508) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569877) (lf 109964250251288) (lf 129757136912476) (lf 51131384569877)) (node (lf 1135012671898730676) (lf 9297969744653746339864) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15369789603) (lf 1135039059573309492) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887615) (lf 7305793436785970806798) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3162395) (lf 8707863083279293595668) (lf 10000343173)) (node (lf 1044931881915957384) (lf 109964250579008) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 16107765788) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 84671522357256) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3178833) (lf 122058407919676) (lf 1171471)) (node (lf 1369129474381430828) (lf 138548129792028) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 51132995510293) (lf 1080989265498505246) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 81373255860236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429659287) (lf 3473785) (lf 8191237177614407335996) (lf 14429659287)) (node (lf 12416524441) (lf 1117015862554853472) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 9371954890327439704108) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 8781650055176219508748) (lf 16980598971) (lf 16980598971))) (node (node (lf 14966579355) (lf 107214866432028) (lf 8781695135152958406748) (lf 14966579355)) (node (lf 12953575599) (lf 8486529178191163850776) (lf 12953575599) (lf 12953575599)) (node (lf 134705812644037) (lf 963880284305670208) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023611969) (lf 127552879132686) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 140747824168986) (lf 11208302727)) (node (lf 33538393350157) (lf 126457260564582) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695939) (lf 1117019159478976540) (lf 1695939) (lf 1695939)) (node (lf 68726792478821) (lf 129751499767816) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11879456911) (lf 3277149) (lf 130855172161606) (lf 11879456911)) (node (lf 132504104607889) (lf 954855489643642920) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 7084360464600666636328) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 84671790792716) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 3277185) (lf 8781641074365243818044) (lf 10268893333)) (node (lf 1548349) (lf 810731499300290584) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 954873083842953262) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852565098911132447113276) (lf 6936669404126758780942) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15101075609) (lf 1035935127282958366) (lf 15101075609) (lf 15101075609)) (node (lf 11806492703664571351088) (lf 837761893560287260) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 13208337187768711561254) (lf 1135024767264325718) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 141304358904001) (lf 7305604288900155785236) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92919001325703) (lf 3506485) (lf 8117450182627737239578) (lf 92919001325703)) (node (lf 1433647) (lf 1035951072684589152) (lf 1433647) (lf 1433647)) (node (lf 778319) (lf 7895981169550786134046) (lf 778319) (lf 778319)) (node (lf 8855504637150434525356) (lf 8191237149027105013768) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944596496403) (lf 3408231) (lf 129757942218856) (lf 15944596496403)) (node (lf 134152768102548) (lf 1144008873016803372) (lf 134152768102548) (lf 134152768102548)) (node (lf 6376087635) (lf 963880282695057448) (lf 6376087635) (lf 6376087635)) (node (lf 16980582645) (lf 6936768482219049484300) (lf 16980582645) (lf 16980582645))) (node (node (lf 85232590957988797898440714) (lf 117660831580246) (lf 8707863109667572662340) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 9297870665461944008728) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338141) (lf 8412553066105004310580) (lf 6510338141) (lf 6510338141)) (node (lf 139104127525053) (lf 140747018862606) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6912532515) (lf 109964250415148) (lf 6912532515) (lf 6912532515)) (node (lf 581699) (lf 837765192095219740) (lf 581699) (lf 581699)) (node (lf 66527500755045) (lf 1135039062526099552) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482761497348356702400) (lf 140747421515796) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 8781541973183208931348) (lf 1335443)) (node (lf 10920940896786378440712) (lf 131954483036212) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630279) (lf 109963645501468) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 6936615357632695353352) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1155085) (lf 3178821) (lf 107763951239216) (lf 1155085)) (node (lf 12819226767) (lf 1144052856904466556) (lf 12819226767) (lf 12819226767)) (node (lf 2752608) (lf 9297996769550045495326) (lf 2752608) (lf 2752608)) (node (lf 9372026984762366017742) (lf 5460875833932270125068) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 130853695766576) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 125357748519012) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 1080959579623637036) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754200461496) (lf 120955675049996) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10478164998020038606860) (lf 131954482806808) (lf 129757271130206) (lf 10478164998020038606860)) (node (lf 1564735) (lf 8264979098121896673304) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 1117002671233892410) (lf 57731139264581) (lf 57731139264581)) (node (lf 140203773386943) (lf 8560172033800502018062) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 8781713109969049321492) (lf 13221666949)) (node (lf 11745468579) (lf 1026927930309902400) (lf 11745468579) (lf 11745468579)) (node (lf 1044945627757707400) (lf 131955623100444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255299691) (lf 84671522357256) (lf 8255299691) (lf 8255299691))) (node (node (lf 87420906365063) (lf 3293521) (lf 108864805060676) (lf 87420906365063)) (node (lf 106114751783085) (lf 837756401773658142) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 9150620975343705309214) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837160) (lf 7305577262904345001996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429708439) (lf 3219847) (lf 108864268189756) (lf 14429708439)) (node (lf 1531963) (lf 131956831551590) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1135039059036438572) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 5682263785514463297550) (lf 16846119099) (lf 16846119099))) (node (node (lf 14966579343) (lf 117660831105052) (lf 9445795937305731367006) (lf 14966579343)) (node (lf 12819325087) (lf 756691601501437980) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040516) (lf 131954818678848) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 70926620958785) (lf 8560280120191559106574) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 96767358402586) (lf 13355835527)) (node (lf 1351139265865973805) (lf 139651400097918) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1925315) (lf 1144050653250650140) (lf 1925315) (lf 1925315)) (node (lf 1639370194860933164) (lf 7305703361494888349704) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11879456905) (lf 3342687) (lf 1900648) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 1116985076229275688) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122609976631495) (lf 900822191330246696) (lf 122609976631495) (lf 122609976631495)) (node (lf 137455329886418) (lf 9445426597056309575692) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 12416393365) (lf 107212585435160) (lf 8191246189211708604484) (lf 12416393365)) (node (lf 68723839311931) (lf 1008889885857382424) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612375) (lf 1117002670428586030) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067180253) (lf 8707556835206096961550) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123158188507288) (lf 1135014319085289502) (lf 123158188507288) (lf 123158188507288)) (node (lf 141300197744817) (lf 131952669949980) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 131956832010342) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751809) (lf 8707556838504631844884) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001325701) (lf 3424567) (lf 8560181047596826542106) (lf 92919001325701)) (node (lf 61026049777679) (lf 1135030259721961483) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 900815593589293086) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 8191246156226359771144) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3539303) (lf 140753461313646) (lf 29139004497941)) (node (lf 516119) (lf 131953476108340) (lf 516119) (lf 516119)) (node (lf 8255135771) (lf 131954818482216) (lf 8255135771) (lf 8255135771)) (node (lf 16980549861) (lf 7231970430594467725324) (lf 16980549861) (lf 16980549861))) (node (node (lf 119857371898002) (lf 16107307019) (lf 120959567364166) (lf 119857371898002)) (node (lf 106115557187765) (lf 8486258962213521129496) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585337444088922204) (lf 9297996781644673400884) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513899808129212) (lf 8117360104038119899150) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745435815) (lf 1135014320024813612) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 1035923578652311580) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 9372081019704308629600) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3252619) (lf 8117360107336654782484) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 8117414150532183326740) (lf 90119)) (node (lf 11745419399) (lf 1008913530592428078) (lf 11745419399) (lf 11745419399)) (node (lf 1459212463387459588) (lf 864790088797028380) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608659657) (lf 1117024664419237990) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 110512261177481) (lf 3391803) (lf 127553684439066) (lf 110512261177481)) (node (lf 11142328850567594819598) (lf 131956697751652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 8412526032412612132894) (lf 14966972615) (lf 14966972615)) (node (lf 13503516619794991923246) (lf 130851011411976) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83418980840616371454885892) (lf 3539307) (lf 107763951239216) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 1135009370343440442) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 1080987067146305576) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 107761535320076) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025429) (lf 139651064135806) (lf 140750776959046) (lf 33537051025429)) (node (lf 139100906021037) (lf 9297942723055982067736) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752589668572) (lf 1135017069340753972) (lf 140752589668572) (lf 140752589668572)) (node (lf 69827243663455) (lf 7305757407988951777294) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 872488965) (lf 3424531) (lf 129752305074196) (lf 872488965)) (node (lf 128104447402121) (lf 109964250529850) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486466157489772093634) (lf 131953878056988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 9445372551661757775880) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95117487743109) (lf 3342661) (lf 127555160834096) (lf 95117487743109)) (node (lf 8781505959783715618958) (lf 102264245534748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 9150539910550412492830) (lf 14295916691) (lf 14295916691)) (node (lf 9372022478413690945710) (lf 78074720927756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838675991) (lf 3506547) (lf 8560289146082511536176) (lf 5838675991)) (node (lf 12953526453) (lf 1008922874427998292) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 1080969475228434476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 140746884644876) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882882575) (lf 107213658325020) (lf 140753058660456) (lf 52228882882575)) (node (lf 4228341807) (lf 131954818351128) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418583777378) (lf 8486511182484352008250) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1148555359906676926) (lf 8117459183229922230286) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 108861986488346) (lf 2617319431)) (node (lf 12550791331) (lf 1135014321366990912) (lf 12550791331) (lf 12550791331)) (node (lf 876623) (lf 1117015860944044060) (lf 876623) (lf 876623)) (node (lf 1941739) (lf 103363220307976) (lf 1941739) (lf 1941739))) (node (node (lf 927837191354318991) (lf 3408215) (lf 130855037943876) (lf 927837191354318991)) (node (lf 132503030849681) (lf 1116979578671136798) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098999269653364932) (lf 1080958479843557416) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 958547) (lf 8781316788803793485836) (lf 958547) (lf 958547))) (node (node (lf 31337759285257) (lf 3539325) (lf 122058407919676) (lf 31337759285257)) (node (lf 105016045559963) (lf 1135043455203901560) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 8486313017503677579310) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492573) (lf 7305577264003856629774) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12953313433) (lf 138551552344092) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 1008893184392282140) (lf 1581121) (lf 1581121)) (node (lf 61029942616163) (lf 9298167925027583557696) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304359002353) (lf 8707908115977032499214) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 22541666164743) (lf 3260721) (lf 7231970438291049119770) (lf 22541666164743)) (node (lf 15906349229) (lf 1117009268907638868) (lf 15906349229) (lf 15906349229)) (node (lf 13758931085) (lf 7822176178857304195102) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091621) (lf 8707655911099364409352) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10134659219) (lf 3539297) (lf 127558113624156) (lf 10134659219)) (node (lf 1387172460663054356) (lf 864785696119324716) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 118211594469526) (lf 1080966176425066536) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121131061) (lf 1146892) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044376608787) (lf 107214061830190) (lf 127556503011396) (lf 17044376608787)) (node (lf 68723570860077) (lf 6420178589958019465240) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194702) (lf 9150620984139798331438) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224719037) (lf 108861181181966) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 159435763007523) (lf 109964250382376) (lf 159435763007523) (lf 159435763007523)) (node (lf 17248559293) (lf 837764092583575580) (lf 17248559293) (lf 17248559293)) (node (lf 131407143297191) (lf 139654084493438) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956119745) (lf 108861583835156) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 8117450179329202356244) (lf 1106053)) (node (lf 1384489) (lf 1116999921649516590) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 1008905279020367900) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404841) (lf 1144052859924365436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 8707854079378573721626) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 1117019164512288870) (lf 16040468655) (lf 16040468655)) (node (lf 14966972559) (lf 9297969747952281223198) (lf 14966972559) (lf 14966972559)) (node (lf 132507192090799) (lf 8707854069482969071624) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 3309933) (lf 8707746005082144538672) (lf 99516071190661)) (node (lf 104465954029718) (lf 131954281414720) (lf 104465954029718) (lf 104465954029718)) (node (lf 14698569883) (lf 1080989266169593896) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710125199416) (lf 8781532961585907662860) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51131384569883) (lf 878300893584719896) (lf 9445732873716808532038) (lf 51131384569883)) (node (lf 139100905971885) (lf 8412526029114077249560) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913024035) (lf 9298167918430513791028) (lf 6913024035) (lf 6913024035)) (node (lf 14093889002892771967038) (lf 8560136005003482988558) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 8707854076080038838292) (lf 4630618117)) (node (lf 128105521160329) (lf 1116999922454822970) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466157489704943750) (lf 131954280759324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579047833768) (lf 8191020976244990836744) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891648401540) (lf 3162443) (lf 108864268189756) (lf 918828891648401540)) (node (lf 35737416622121) (lf 125353990062108) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 9150593953745941037086) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363561) (lf 8781289767206029213708) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268893331) (lf 3408249) (lf 7305793462074738245692) (lf 10268893331)) (node (lf 12953526441) (lf 131955757809750) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 1080981569856520236) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114833147) (lf 8781641047976964751372) (lf 17114833147) (lf 17114833147))) (node (node (lf 10671579287) (lf 107214463729692) (lf 8781650099156684619868) (lf 10671579287)) (node (lf 8523341871) (lf 8486511163792654336024) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681093) (lf 9150620990736868098106) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841345) (lf 9445624756539425865742) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764852231) (lf 3522851) (lf 127553684439066) (lf 4764852231)) (node (lf 128655344107682) (lf 117661167542358) (lf 128655344107682) (lf 128655344107682)) (node (lf 1679555) (lf 131956696973340) (lf 1679555) (lf 1679555)) (node (lf 1925347) (lf 120955406614536) (lf 1925347) (lf 1925347))) (node (node (lf 97316511015053) (lf 3539287) (lf 122059079008326) (lf 97316511015053)) (node (lf 132504104607917) (lf 837761899331797032) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 8264925063722461151272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1666398940121808978) (lf 6936669403027247153164) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10330428896601853558792) (lf 3441023) (lf 140750105870396) (lf 10330428896601853558792)) (node (lf 12819325083) (lf 756688302966538264) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424395685918) (lf 8486340039101441851438) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68726792364093) (lf 8707529813608332689422) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15101075615) (lf 109964250300446) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664705601592) (lf 1134993975837704220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 61029808365639) (lf 1144046259633373248) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969569) (lf 6493947549655459119124) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1188972292462395396) (lf 3391797) (lf 8781496940485470027802) (lf 1188972292462395396)) (node (lf 130304007577741) (lf 1117010368419266646) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 1080956280149180446) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 8781496930589865377800) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161240211) (lf 3457381) (lf 129757271130206) (lf 14161240211)) (node (lf 103366442524820) (lf 131952939237420) (lf 103366442524820) (lf 103366442524820)) (node (lf 6376104027) (lf 8265006128515753967656) (lf 6376104027) (lf 6376104027)) (node (lf 7852564565) (lf 129751768203276) (lf 7852564565) (lf 7852564565))) (node (node (lf 50031738724379) (lf 13422952459) (lf 8191345268403510935620) (lf 50031738724379)) (node (lf 68723839311925) (lf 8412426949922274918424) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918370892693662) (lf 900822192135553076) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527069) (lf 127552879132686) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2751782947) (lf 131954482937896) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595545776) (lf 1135001672419213340) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071984270166769830) (lf 9298185957018279116896) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 9482770506747171569856) (lf 127553281785876) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 9445615752638705991700) (lf 1204359)) (node (lf 57727649128457) (lf 109964250480692) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 1116991671687872540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 5682236760618164142088) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 106507) (lf 3473729) (lf 9445795899922336022554) (lf 106507)) (node (lf 131403519221903) (lf 139654084452478) (lf 131403519221903) (lf 131403519221903)) (node (lf 22549364814) (lf 8486340030305348829214) (lf 22549364814) (lf 22549364814)) (node (lf 140203907735727) (lf 8781713103371979554824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810731505810817156) (lf 3285391) (lf 122057602613296) (lf 810731505810817156)) (node (lf 3825639449) (lf 116561655496788) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057755) (lf 1117024660258488360) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 8191246158425383026700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 954870333587488792) (lf 130856648556636) (lf 51131384569869)) (node (lf 1135012671898730668) (lf 900822190256504856) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15504007331) (lf 9298276004821570879540) (lf 15504007331) (lf 15504007331)) (node (lf 141304358756543) (lf 107761669537806) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13221568645) (lf 3195163) (lf 9445732846229017837588) (lf 13221568645)) (node (lf 1044936279962468488) (lf 954870336271843392) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595131529) (lf 138551887888412) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742819) (lf 6493947543058389352456) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593097067773902854) (lf 3211601) (lf 127555966140476) (lf 9961593097067773902854)) (node (lf 1369129474381430824) (lf 139647641436188) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308438262509879316) (lf 9150611968144450551838) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856689) (lf 6493920523659648335884) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671546515) (lf 3506553) (lf 8560172059089269456956) (lf 10671546515)) (node (lf 16711622825) (lf 1135030261064368224) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520908) (lf 1080989266438029356) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114816747) (lf 9445732841830971326476) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671546511) (lf 107215269134364) (lf 8781713149551467921500) (lf 10671546511)) (node (lf 12953575583) (lf 9150620972045170425880) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079493) (lf 1008916280579457088) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889590881) (lf 129751902421006) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13355786375) (lf 3440941) (lf 6936768489915630878746) (lf 13355786375)) (node (lf 59927477755949) (lf 16107765955) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794255) (lf 1135033558256893980) (lf 1794255) (lf 1794255)) (node (lf 59930565189677) (lf 130851011411976) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 9731940489) (lf 3342685) (lf 140750776959046) (lf 9731940489)) (node (lf 7084346957107568115856) (lf 963862688898400296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 52232641372183) (lf 8486313014205142695976) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 8117261023746805940236) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 3309953) (lf 8707908141265799938108) (lf 84122774184073)) (node (lf 35738222026805) (lf 837753097467166744) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025162911) (lf 963880283097710638) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768237) (lf 84671925010446) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15101075601) (lf 131951999082526) (lf 15101075601) (lf 15101075601)) (node (lf 106115691421873) (lf 1008898681950502940) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 1035953272043389028) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 84672327663636) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110511187370119) (lf 3522869) (lf 8191237158922709663770) (lf 110511187370119)) (node (lf 26941189316623) (lf 131956428505155) (lf 26941189316623) (lf 26941189316623)) (node (lf 909391) (lf 8264916051025648255006) (lf 909391) (lf 909391)) (node (lf 9298240007368015970476) (lf 8560172030501967134728) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29138736029715) (lf 3424615) (lf 130857453863016) (lf 29138736029715)) (node (lf 134153036538004) (lf 109962840899630) (lf 134153036538004) (lf 134153036538004)) (node (lf 8255168603) (lf 1008916278968844328) (lf 8255168603) (lf 8255168603)) (node (lf 16712114405) (lf 96766418878476) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073901723) (lf 123158389719136) (lf 8781650085962545086532) (lf 120409073901723)) (node (lf 33538661785629) (lf 6641584554839210524696) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329693) (lf 8486340042399976734772) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131228) (lf 6936768483318561112078) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6912598055) (lf 1008913530458210348) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 954858784151683100) (lf 680003) (lf 680003)) (node (lf 57731273498665) (lf 1144046261780856928) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162371) (lf 7231916391796985692180) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 9445624759837960749076) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 1116999922052169780) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12027664488512300269574) (lf 954865381221548060) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474212521) (lf 7231763262812585050120) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1206980094170578948) (lf 3195205) (lf 108863462883376) (lf 1206980094170578948)) (node (lf 16040583343) (lf 756688309945958424) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 900825489194090526) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 78074720927756) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087049461892) (lf 3359091) (lf 140749300564016) (lf 954862087049461892)) (node (lf 8120705081) (lf 126457260146790) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 6862999537914772619308) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905574121656) (lf 122055186694156) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10478164998020038557708) (lf 1116999920173121560) (lf 130856782774366) (lf 10478164998020038557708)) (node (lf 4362592315) (lf 8412553050711841521688) (lf 4362592315) (lf 4362592315)) (node (lf 59930162520133) (lf 1135017069743407162) (lf 59930162520133) (lf 59930162520133)) (node (lf 1153061709118554334) (lf 8707745986390446866446) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 882786900221427845) (lf 3490077) (lf 9445804903823055896596) (lf 882786900221427845)) (node (lf 12550791341) (lf 1035935129564659776) (lf 12550791341) (lf 12550791341)) (node (lf 1044945627757707400) (lf 1117009263874179100) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13355992209000642732130) (lf 8117261021547782684680) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 96217938927759) (lf 3342673) (lf 1605700) (lf 96217938927759)) (node (lf 106114751783081) (lf 954849992085504030) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 9298194927933650157598) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 81373255860236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429642887) (lf 3375485) (lf 8117459208518689669180) (lf 14429642887)) (node (lf 1414197357364871227) (lf 1117019161089736806) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 69825498701911) (lf 1144046258291195948) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 81373390077966) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966841503) (lf 123158389325852) (lf 9445804944504986124382) (lf 14966841503)) (node (lf 17114325179) (lf 783713199668314140) (lf 17114325179) (lf 17114325179)) (node (lf 1099005867797004484) (lf 1117002671636545600) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 14167680482238421467232) (lf 8707854072781503954958) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 8117360110635189665818) (lf 13355901063)) (node (lf 12685025453) (lf 1008922877850550356) (lf 12685025453) (lf 12685025453)) (node (lf 1925339) (lf 1144052852273938460) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517228) (lf 96766150443016) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 792713258540826760) (lf 3375457) (lf 1933420) (lf 792713258540826760)) (node (lf 8855301943827497287824) (lf 1134999474738790440) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 122609976631447) (lf 7822257249148155150376) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 96766418878476) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 13087408156) (lf 8560181070686570725444) (lf 101715094446217)) (node (lf 33539064504365) (lf 1035911484024258584) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245099679) (lf 1135017068938100782) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067180221) (lf 8781343811501069385742) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123158188507280) (lf 1144021518340046878) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559295) (lf 1116985074618007580) (lf 17248559295) (lf 17248559295)) (node (lf 128108608413863) (lf 1117019164847833190) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224686305) (lf 9445426601454356086804) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 110511187370117) (lf 3473719) (lf 8707755000186771390490) (lf 110511187370117)) (node (lf 61027123585039) (lf 1135030259721961539) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 8264925058224903012382) (lf 5302181903) (lf 5302181903)) (node (lf 61030076833839) (lf 9445624753240890982408) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46731190542357) (lf 3211625) (lf 7231970450385677025328) (lf 46731190542357)) (node (lf 319511) (lf 954865385248292922) (lf 319511) (lf 319511)) (node (lf 104576584825608357357961242) (lf 1117002670025932840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549845) (lf 103363488743436) (lf 16980549845) (lf 16980549845))) (node (node (lf 119859250970779) (lf 16107307075) (lf 122059079008326) (lf 119859250970779)) (node (lf 106115557187757) (lf 1080956279746527256) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490653) (lf 900825490670485556) (lf 141302345490653) (lf 141302345490653)) (node (lf 9335178535360133824700) (lf 8191147080333092323342) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766215) (lf 1144021519279570988) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 131953072652316) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311464) (lf 1080990369707769956) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3318163) (lf 8560081965106489327636) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p36401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c99a537f8f3a15b29bec6d30dae1dfa9bdc7930d454de64d281cb136d4dde37a877ea49f118c927537588021b729b9d373015915de2bb8528a6e711440be537182b602329b7c01926994db60ae830ea6d700440c0481b911e206a9b4c05101964c6a9b3c64d04e60932469c93d11a54d9632686a2850f4d8c499885b050d4d8e43e8300a6c31934128802108c14d7e0669349001e030a9aec64d08c14d6e28087930afe15b29abc58126ad4d6623c8fa4a6af11ac280856d0a6614dc3cc93558dfe1de29a9c0510196030a9a8c0e90f014d3e02880d101854d363268250a69714340be534988d603340565347804e02829a2c44726594d0e2d190fa8bfb17f42044835813e2044409893b127a20d44058173001201ba9a0c0d5267f0a5c062533d8f760ad299dc02700dd4ce635186b304e54cde35986a2a66b1e4c2b65333806e02423adc75b0ece1b72998c057086610aa971d2e3079d4cbe229844d0d5e176c34e532da64e0282995c74f04b6065c32f91df01454ca61ef83eb061d4c9e8ef865ea64b096490f5323a616474a990c47508ee467a90fc027042e487a98fc5db086210aa98ec7f50d2e1fba98dc2a101894c6646d8868a62f06f42b452cf805e4b3a98ac011262711b4059531187fa475c187842b085a07ec243802309561392987c22f02be0242986c03d08c6130420a520d88d24832985c1b703760c3a984c1f32381243e46d890e8adf119c059456b8ade115c2b553078d2a1a34230530582721392981c3bf24fd4c0619582f2a5ff01b440ec81d1276202297ec3070606070a97dc5810a6d4be644f88b6a5ef028497ac49725e7206c44788bea5e30ee41f752ef8142205403792ed92562032954c3330e4318843904949a5522522975c81f25d324f448552e7867247e2972c16906814b8e44892e19296252296fc3370e354b7627c81a502e54b6e96680a0a5b3207c44fc93d113d4b5e0b992d5a3c62042967d2cf013d4b4e3139232a5a3128c27352cf880e4b3640d888f114d4b2e456892b10414b2646c893b1169226644c889b128d21c64998870a58f040c1724885929622127e9c18d1fa54b1630792c3840217b2960d28305c94afe2d586dca57b4a5417252bb81fa4ae694482e4a46f0ea40b48325024a48da94bc319252d4ade1e186a0a5331bf494c52b5865e0ee416983ee918b1b948ed8713255223128f6c21b060247b442852b38e020bd291bc1ab060248dc4225009832e402243bc1951dad20164028876a5631cbc3cf52af92862302956d2a1029d4aae1c583270e020bca43cc3010e2621e4954c94b1259087e191821e90ab247442a52a7820a147c0b48fd8a54b2254498c9331261429e85390b704aa3bb2951c1512543200c49b529f8c2e1b1282bd057030a3bd210fc21f253b1c4c94dc855123a24d294cc6670ef14a5e38982e3252b21bc497529385a21b127e8cfd1031a401a948c7010ef54a3e4028898905f24cc417528d919623e648e88f8a5171bec196871aa5134a0c0a65287928620b248fc82b0299201e403891f0d9d4a16936882aa50721bc41652818b2217b2437c94310dd49fe39d87a2a4fb201c43c830091e7252c479527b829a0c048f6882aa4f31bd438d52778e0a0bd2418c0fd1fc5200e4018830a4eb1cec36e5273874e49c6393833ea4df23cc4a5882aa4db252c462526b8e5e1e82934c12f02c520a648b8828a4cf128c26647818a0e05f23bec7810da21df266ac31f06323352932c13524c7128c27252618dee48b292fc6fd0efe497636b85baa4b71bfc3bf525987420f4c92bc30123da224292ac2050b2e17aa2e1c6d10db2132a2dec5bd0da6170a929c33724a31be438f423786060c2411b4e0b9b96382c3d78e0ca49f1304299524d836a492e074817ca49300ec05652478e0616e2922c3b90f45490e19a8238920348542d185fd914a17f43ffc7ff1201490648688a19256228291fc46b247b00e4056523b86661c828e8c03b23a148e6142830110b648de499887c88570ff421552358076119c0575233866e1c82918c68d08c212a42ae873909a3139418587a28993132436a84d0a45f1b4436c84c690bb247442e423b840217ba11ac235060a08ea916c3370e3d48ae08984cca4530ce4390522786721c7a912c5910bd5488e37b8718a443139436c87a2a43f028490ec2b32437204c49e8862a433030c062808f011a04f41e0833523ad485e14786a0a42b0fcc2d1802b08111ff605088150ffa228420452138b461972908c817241f245c46a520d8c8e1182905c64108c148261348674a40f142436e4347868e06cc0bd5205809e480e13d91f6a403191c1348676a3ff143423051fd83f608ca050c097014147ee024806ea3f31bd438e51f7813202e28fac28d018947ce116808ea3e30cd411948a9927622a28f7c30110da47b64a58878a3d7013c05c51d9878a1cbc8ec51e99022479e49d881ca3cb056418751e3927620d28f0c837127a207a8efc90f11b620628eec51d0dd61d4a471c8e511c5476e24f84d8a3b3156c3e487a2a3af080418751d5877e1cec1a951d3892203228e8c467082d473e19a813509ce471c0b1848700ae022421551cd8d36472e10485f09c0f381c68bc5f71a2d472610085eaa38f04d427251c58456089418751c380be10ba8e0c5890ba52e4e189831d1725) (ReplayFast.packedGroup 6 0x36ca2b545ba7f6022aa2cc261015549262339248a8af098491a54558086480aa29c45f0d3951460c680a2a89f161c0ed544d87da03740f0544b91da10c40078418a893037411682dea88f12f436e5445832600b40525443807a106aa20c013049550fe2868926a87b069c441543b896a102aa1cc7930fe150de0ac9286a86b00dc02b8433011d50ce279943181c605d2a17c5cb084150b6446833ea7c74f8c8f5540587b65012a15c027013d4eee0ad93baa853118c01e84c10835509e2189260a84b1224a11c5db0d41508627c8942a83f010c05b541d84b24d1a9b6c15526d94fce2448428a7d3035414b8491018d4ee602191f6a74b1164125489991321d4a9c8c48b00ba03229bfc0e902314d8e2ee820ca6b7028400091f6a66b079c426531f84f647aa987c1a51246002405b52dd803a045a96bc63504f61a22967c5db08554a5e02e88eca50f088c114830ea463122c02e80c2a457118c986521989224e328e7c02727e517f61f985fc9a2f014490c49578d2a48c24aac097259d252e25191ce8ffb00bc3fe4943805a4b5a4a0c47327d124f6239849892770fcc9d249338dce4a5a495c491277124a601a930e924f123499a4925891a4dfa491c09b25b92486383922a880f0fcc203440b87e6102a202c3f3080910261f9840882eb026c0ba442187ea108248ec5f51a2d05ce04d81728177026405d40b7813202da20fc3f5083d027e04b809e8147025c05140a5812e029248bc4912721244e239928691db122498f489b891a4d6a413c89b104d223644d888c9067226c41948af926622ba472c93326c5039649980e4911f24cc4764801911e2002412c88f104921ee49e887a801b24f400648cd91ca2332461c8e5118520fe472883e83cf24740f348ef923a23ba483c943124113fe4a184fe8ff3250c3fc490592862502475c94311d5221e4a188869093252c424485992962162420c94b1081236e46d895691b3245c4aa47fb92561fea456c92b1159213e49d884e8fef24ec3fb48d19276244a459c93b11b11b3e49486ce9163249c36748af92461b3a440c9250d9d18fe483863e90ff241431f44ff91a213fa225c8b3089521ee458844a909f22bc225430191020c02426c87f0601212e43d830083cf21340f348499092079a413c84f03cd1fe642581e681cb209c072400d8ff20032400c80100191fee3fd800c8fef1fdc00653ed87e6168c01593eca3d711fc04c91eaa61b00dc20b52a98fca4aa2982c4ab26094ad63ea92b499ab0c8c66a442f87fa10ba213c3fd084d470e1fe91c297270c7c5c944af87fe12ba20ac3fb082910b61fe842c88530ff4214459988021662209c3fb0825106e1fd841a88330fec20c441787f6105a151c491054549861fd930c8c3b187493051d187f64742a0dc4b10a65506606a805d091647d296bc097030a038c96b80a4a82f00741218180a82b227c4055413891211829ecc50527b150461148223036606bc187540781aa056c9de822904464c2ca0381d8a81f113422b85329233236c48c540d8b5a16d436e540b87f6110420b54098f0a1a2298bc48f0a02160498b533f89224cfaa03d30b01aa0f6c15f830f00b203029f7c15b27dd50161f493fa8173013c04c83f51016207c455806d00de02dc05c841f024e0eb40f893f2a8071cd412754018132202c40f806d016e050c0d081daa7f7014c9fd53ff87b60a5416f53fd81b611ac13080b0a7d3025c9f453eb81ae4faa9fdc055061d4fbe9f78118a7f3036c9fbc46b01594fd631a8688a7e74cec036832123d921f6180887d1266216c14053f1891a14042c08568a7df005c04553ed88124906920865ca7d711ac01980aca7cb00bc9f253e9804e4f92407c88f101d4f969f28498a7cf118c92453e5916e204c04f53e384ea092a04ac22d0127024c0078094a7c31934147824aa7bf1d3c29453dd80924cea151c05b054603129edc329022d4f6628186dca7af08bc18748838602226c44153778fe24ddc3f94837927a20da9c0c64f27014f5638a87f4a7a7085c03853d19016204e49e8812a2770ffc2304f4ba2661d1c89d4f3d9e96063c0ca8f3c9e973d2c0c38f58a79f09cc69e53cd9476292c3d88a4491ab235448b88a2a7971a5c9b0508da11a3ca40c78ed8a11b062c0cb908ca7931ce43d153c78e9e197a90dc027042e028490d82b8906b009c41a53c5896a40a29e1c30302c54f0690d82b4a77f0a7418753bd80a24eee01a808aa7731e5415286a290d3236c13a886905694ede1de8352a76b0a848e953b38dae192c2f686a6961b2c5458687b11621192636e8649080211829d8c6510db94ebe23990caa6af4d6c9ab48f7926623da9d6c64d049921ae447886aa757128c36e492192421b3a9d4c03901d2047a9c6c2a10c9a4e32423c8e5108d4e9e1fd843726194e769ce86dca74b00bc2d187fca747149c485c8d3116d2036485893d116d01ce495880d00e301cc0008070a74312fc25c8648a73f0cbc11948e192622382464c93311914e76200864f08c14e6e3289396a73307ac01153978c9e1b729cac01904914e4e02880cb01894e461509364a5f7140497d538f88c2192632586490db94e36128801901914e2e994830f0e2e1fd29c4d1d504a14a1e23b84752319230694388c0a70f085c0375385867a093a9c1c50d02fd4e060f58250a66b)) (q (ReplayFast.packedGroup 6 0x5349508710abc71c0439a835306060bc2af0c7af2bbf0e941e744d18da21b542aa84d0abbb1a443d255db87460f3aaecd3070f41575e0928ddf8206053267fcddf19fe33ec2fa8cf89bbf377c2fd85f91bad377e6ef85f71bb54b2624a92c90a954fb61d192a58f720c7c38892a5079d485690a93ed1142111c45c8498abab11e424c959523ed574e3208676aba31cbc3d1457789de15daae7c0db01615736280848d08c1572e000809eab931ab424886a0ab8f11dc24c55c5927a56548f555c3851a1934248934127d2118400c81b12b79570602495bfab7650baaded481269956ee456893cab7315ec24a55b78c661d0433b55b5909e242432f55b391ee23242e986cd09b1214e10d88530b4d530e35894c2ab63117c33a48eb8a0e14ca429c8eb10a556be22f8532a90b15fca4255ad807202caa23c4c5288d56aeac78496ab53141c0c05485891a5212a3ed47d1011112e225920f0a4953a633d86750e6253a2ad3c5b3285156962d99494ab47123c0de80c2ab431da42c2853708be19c2acfc5312b3b191432184bf2b3712e436e5599921e1972acbd47d1169565641288beab27213c45a559181b648f2ac7c80f117d55f6abe84209f0f11e47c348ad915a22e2ac6d2f3013d562e45e8498ab13009c32e91dfa3be0282ac3c0272b0b24f4ac1d2f301414506279887a9f0f11cc23a8477228644047c391412b0306f49f4557f805a0282abec5f723f555ee8f38860aaf30ff42ca8591004610b4215848726094e3e1fe938eaaef177c1875575890e10aaab9c6410d45518e01d9462aae31c14178556f88824742a5bc46d296d55b60678261051a02bc06284530032092a328c50b0ca155ae28585092a9955a64418938aacf195443d5563809e558aab2c485016d558e23f80b6aac3179c353555f910a0cfaa31c0e928c64ea2a81c4372a054d4e9a983c127254e3e244938eaabb09ec05d4d178916015c2158d170851480e2429202aab70c6438755598a6e14cc37f87310db9555e39d83bf0f4152a601894a8aaab24143a8555384de02baaa8c4a30995553e288850f2a9b16bc2db86dc8ca31944230554b84c202caaa4c261015d551e2199260aa8b00d426094290232047c382815f05e1550e2348674aa8304f4274553f8c6a1972a9ac0512a694f5e11393d6a96b034c14694b4aa7b1404906553b8902213aa76d4ed014954e625d94eaa77f0a649df55378956139aa9ac0d323e954ce0748180aa63202c409942aaa5f03aca96c4dd095d54ae92a842eaa53016402d830ea85f11f4a1752af87fa4832458c8c31161231e24f84d9096e4abc463412187fa0482a93c1a1016d5496030830ea3d302dc8f4809eaa4711a43b784c30a71548632091fea99b533436e551f808601b2a8ed4ed013d546e32691fea59f1224967550f88da543aa8cc03b04d215baa8bc24b2a2b004c05955138066035c0565511819a2b4aa87c2690165543623680db04de02c2a85d2cd287554262ef842caa0f07ac2cc54cf8df6533aa82c1a51285540e23285b32619025606e8094aa03120c0d280baa9ff045c3838118a9571cd49db494ba956252aa7ec4a7099553ee93e94f990560542a7bc1bd091e4d3aa7ac0d109220a8c985934ea9e70344028931b89224c6aa78c5850a6d4d062489340a9df0284a76d2cd081153ae32294e98c861b72a6ac46929a9539e08b811929cb1c1c17854e381c6061449154e183d616faa6fc7690ced537621082750b8a1a82a6dd3d90dba191423054d98b361022a6bc3fb08ca1182a6ac6750cf21da436154d38a220d440c054d184c619d2a11c64109121aa4a1154bb890652eaa67c32d0e39533607584ae82431904a09411b8242004408d54cba68e4f4499d54c98c8e098c12554c783620322332c4650b5e16dc20793d90a72199423054c58a1e1b72a61c0d527d20a5c15181bb036e4c2c8e283e905bd530647a88eb0b4d52fe234867122771dbc3ae93d922761b72a3dc18528f552f60c984b512a952ee0d280b6a913191c1319488a97311b401980d7296f09a405754b584c608b435b82daa8a700dca2954b3a50e022aa58c7630db952be23494ad8ed219c2a55c6ad0912190406e805708ca00dc2199453082a023c214816102b24994988879d052a1a8a4a5c0dd00ae0ff423280370866514c9868415011e056c2d785b3044617ac4a554a9896a101aa53c81101491e9e3fa87f30e5e1e9aa52c3bf0e761e9a95fc5b1257d528e2d3888191de2202a50c44d08b219d2a4fc8f91099527613a82b2a937030c02c830ea93319043568674a8ab1214a2a54978b3619d2a4ac6410d5219d28f2c16123c9524e40d809ea92322a4210494b929610b2a47c3bb06a5523623285b70cf21bfc20d548b8dfe1deaa44c4650d6e16cc33a54878f264cbaa29c43300ae0232493c6af124e1e4ca2954858f26159aa41c0e3031205caa40c73d276d51fe09b813b004551f68f380b6a8f7038c0b954798e8e1982a3bc0db04c251cc00980aaa8eb005c046547384c24f82a38c5db084d47fe24691fea8df1054a36c7030b7551ae2cd84b1083551a63a3865ea8cf4994214546581c613cc04c883904ea47dc40f8837001a50cc0f293849073092c12681e5067a1fec41c8174a82b5054204546382325186382945f86560bc29abc48d26ad517622680aca8af) (q (ReplayFast.packedGroup 6 0x138c21580df2bea021c1a18ef51976313a1a1c2730a6a12c4283850106863b3465dcd391d890d0e0ee85070a0a57ac2808515182a0d0c65d8f7120a206948774ecda0262fb2627cef51d9a0fcc4aa8c4f1df53b3682c8fc701c63fda627c5a3189d34ee10b8e549a733b3469d8d390bea34da766d0131d9a3f82809c25904ae3b82766d05704b6061c7664ec584e6305476290a7170603f46914ec59ffe3b1480982591cb9305660a90949b23117c22886ab0ce104fe11c81dd0a0e14141f395eb07da0f7c1f581db08a204fc35595d304d258f414d8d909d6f1b9caad4cc1900a251a65dccbb0bf233021a1cd1918de2f7466c8ce70e4e1bb41b481690eaa0d0c750c885127d328e7668ea11d6e038c6514d918d56114422f86710a6a418c6c88f8f8b564f626c8c0df05e2140c22b82331f1e3642831c5030a0a55327c7c0570b7e1644187842b085e01ec09c811724cd397601792db080d36462668439006a4a0209fc23903ba0f9c1f683df07d6117c22b8d91027e1abc3ea86a704ea0a6c29a81dd0a0e1414af583c703b614047c780df1ff2094c72e82b5263222f47a6905b893240e623a8f6c9cbb117c22b93d9061e541c2de840f1e8a3decaea804f00863972808c04300dd3fe622f84510166004c1274f8f88a2544c22f93d903d6591a7c1c18b01453e060f593d89d5b3ab415a8f81224e3ffca828efa9d5b218c98c8813117a3ab47a6c47909313ab6756957f1e993dde7c791189e8b017c2154f418086575209fc1dd1b2208e4283850507ce57ac1ef83eb03b6117c22b86a104ea0a6c09f96451e82093a77ccf7720f13bd6832900101c63d123fec3f30ff9328e77c8eb719463bd27a2d065200244a48828ca31f053d0612981dd07ce0fb41ef83eb03b6115c13993eb014e3d048e193289e83117c9ec85990a6a077428385052bd60f1c9ec830f1ff2539c2cd84b10a0e14042768e370b5a3d1271bcf411c6e038c7c78fe09ff3166c25885070a0213b407080e71e8a16b47a0cf411c6d3d4e96c91ea9c6f3e3c82d8e371ea60124aea4f419e823e3e15a93af2632562a7bbd015227245d46518f9e9e833e3c7fc8f4123d6207c44f84051fee061c87f4f419e82061c7bb4ff9a202061c7fc4f8f9f8e101484f8f8f009e012470d4fc7a216592c7bc4f8f88e6227445091e723c622a445c91eb02e6107c24b85411efd3d162de840f18b2141c7a24f5ba0fa57147ad4f45a0820ad498c88bd127a41ea09fc5070a0a0f9caf583ed0a06140422f845b260a139409f93d903d6093c0118e05814e09ca6d5c45f08ae1f443f2869c9b2307741f383eb0a0e1414af582391b224f626cdc1a5030e32d26c8d63d2c92330e2eb871e993341947ae8c9920fd32d65e78bc106c62f0a60ad0392372455c65a8fc693af141c4eb8c14996b038c651c1872c95305660a8c5920c641f464cc2b52af647aa645d1e723d531666cd8c3502d2328a60acf4d1eb631647c749d78a0e30544eb8c271e8a3e1462cc1871869305660a8c2720cd305660a85a3208930567028dab06c636424ebc50113ae305462c81a5184e404262cccc319160d8c64c49d781321404276847918b254040d2881f198632d44eb956698b344d4613c5a31bb130560c38c59182a0d8c613564baa02248e8f08922ac931a6c34987ea8473077422f84570eca1f2c3f0869d047217849ec564784e6093ab22c45b003a006400981410405590ea829024a5034fec048423983ba1f7429683e707da141c28295eb0ed21d943f0845f08ae1f2c34e86a32c860a6c1ef83eb08a208e486e85d727b108e62f985ed250207ac187824f2c8a106c11c951304e508e62f9843f0472374e67e8dd90bf6378a6e8c5f3087e08e46e98dd10bf633d2b22c011001e0502b21c5030a024f642f084e2ac83141c280813d03865204b1fc3c12c7b4e049ec55c38a0a141c228845b08ae0a84ae1963b29024d9c9a68013269158ee0ee95eb271958e631a8477109d4cde3c993368a9f0684269854eac6f096432f5635834215a2b19c18d09e605cab18c1932c164844293562f849e092c1dd829b061d58b6277847510f558ae40a8813114222dc2038497096258a62b98534ac4f11e4a0f5625809e108229dd615268d14d629a84510a75588e09d81310119413e0c6904ea64f1e142a640a5a64e0292b10c28d07c60b72b0fc04f083d587628681b50ad1586e01b84331a2d041ea19810706c614aab0cc74f0a55520e279948291ab101c46a8526a967056c01a83db07c60fa4a7393fb01ce52cab0bc46d247958560138043277202dc99d806d075a049415581f1239d057e0af82eb022d52ce06e94b2ac27206441180a1000202dab08c45308a20d24b07c1812c1b0074127560b805a064c04f56098092107ab03d2f9080d58160c69603805e027aa2ec08d011e04c49435393806651749c9560181d20d240c055ff89224e4aafec7a50f3e0c0c916c6d10e3919ee313922c8ce719cc229867a91cf20cc47355fb824e0c5c0a6882b105a49b443784d90d8e0b92101c02304060c3aafcc12502a11cc6398873308c157de1d7878a854b0a940dd80c6abeb10d402b92ceabe70fec2318460abe311ac29952538c3a494c20c55ef8fe61fc437a922cabdb1b9c38955eb87660d4aaf4c05d09160312af3c7c707861a5c93555e58dca) (ReplayFast.packedGroup 6 0x117c22b824b049a00640f580c523a6072ca40876d073614d438393d880f3141c280813f25fa01e403d948107ce1db41cd8115197101ee03c807b0a02141c09f92fd08be1144127824d1ff2007400981e903d609d41478cb90466539c35793d90eca1c54ae9931d03962bbc164c2c91946404c702c25b2135328e854834384aa42e2164cca3026f404c777407980f61404283813f25fa04dc03c8ec50eca14d471b86f903c64c743fa82c9269a1abc8fe40798a02141c09f807b026e4bf42288013269a0a6c14782330462544c03c81e307ce09cc3b48d910b56330c9ec4137a5fa116ca4083bd06fe090c12f81c303c60c3409d8137046201e4011407b827e141c280845b0686381403d83bd048651fc0e14efb826e008a03dce05068604fc762876500f614d2762c5070a02116cb1f81c3027604dcb1e823d004501ee09f83431c0a14b471b807b0df21fd435790dc9c6f141c280845108b6072c1f383df07da02b40e1813b026e008c11e82732c7a330c6c84e05868601ec09f85070a02117c22b8cb92902093c126801903d60a7c0e1813d27b21d946618535097e1be4b2491c3263a072c045843b0c5a437265cc5070a02116c1f3876d07360e5c29a8707077a070c09d813727324f621a1c5010a0e04fc97e845f00260d0c127948107ce1db41cd81158a6a045464cc70705e90d0e009813f0a0e0d0c12f828f2b790d0e65c825300f60d0c1f3876d04ce078c29a8e050a06367c26685070a0213b437c87f50d5e466c7da90872c863c821a1ccb9193204fc280850700263b140e1813d08a20d0cad082729973326465c813f0a02141c0098ec5038604f403d80a704ca078ca4083430f961f449a696490c52437264cccb904a604fc280850700263b140e1813d25fa13b422f84570b36330c9ec8c990b223bec35785ad0b561a8413a828f047e3ddc13993eb0072029c0f183c70f9614d42588e369eef0f9c3b683950a6a045417a4efb99864f642c8845704a601ec281850508be3ddc350828f1df61da4134954d0a6a12c47908e5d22cd3dde35586b31df738142de4cb988be115c65c8cc327b2164434e86ab0d66381435785bc9c0b381401d803701bd38160f183e707da4f9c1394cc38eca1c0c29a4cb984a604fc280850700263b140e1813d00f6117c228845719721a8c34e95a104ea0a3c661876d0eca4f642eb8c991c0a078c1e38f769987117c22b869d0a02141c97e85350fd61be466193d89d8b0f041de934c99731abc2808507027e4bf41a183e70eda14d492887ee86871abc35986ab04a6004c03d813f0a0e140422b94811c0a4d340f18275053e1a4c1e381c323863dda03dc5010a0e04fc97e845f08b6115c2f9807b0a6a1da43b6876529025904b1f81c3061a04ec09b93d92c7a07ac64c828f0046093c11983430be632e26cdc53f23b5237e97088de9973110401b8438868717cc22f84571c0a1c7c0f187cb0fc21a742c88dd280f704fc283850100f60d0c0e183c1077a58f21a1c13f0be601ec1a18cb903c614b428085071d8a366a766c2af03e24962762c45b026e04ec9ec81eb0046140c35984cd1b3f00d401c80de997314b4280850725fa140c22f845b1972366c38f87ef0f2a1a44b1e81c324ea04ec09b81eb2a0e10440114d9b8fea1fc438f8795060e070a65cc29f03860c1c38f931c868701ec296813f0a0a141c280845f08b60f9c1ef83ed2bd6070c09d813727b258f40f5824f00460d0c01d84111b2209ca1a1c4570a02141c1ef81c308a2072c1f683eb07ce14b42818342993317848e14c5986f20d846cf43438be61c7c2669649247a00d462c844304e619a4590407b8a5a04fc283850108b6115c36984bf0e061be43838d9100f652041a183eb07be0fb40e1830d027a04ec34d93672c92316609e830d0be6470c21c823319fd1a6e2f9845727d608cc22184290bda33fa1a1c507290236442f985010fde1fd43ca86910d2e1acc0e19367060e0c349f582330473110c67f407b8be60f9c1cd83950fde1fd40f1826505a20ef4121869101be070c0298307061a04dc011823300f633fa09fc50103ba0f9c1f682390a6a12c409f84c3097e1c0c3838d9106861abc34d8c9918b2409c8118f49200a40342d181a5179232e41bc8c8698b3077429a84b10d36326428385052bd6140462c913122ca366c7cb4d399e9a3e6a62ccc59114a228448788b90932111c23c84751efe3f0c7c682572425326628385011932421265dd2f9093132662838fd70a0e42247ab90730b46120c018849925f2102a62cc031080d1a6e0ee85070a0a57ac280919b0d36421a627c4990062581a34dc69b2292061c812469b8d3606947da469b996a45221a1c2390a6a04fc3818d910e0e1be426181dd0a0e14141f395eb07da0f7c1f585030a021fac1a1869b269a4d9c00e801903d24fac18782310282138c2ed84231ba630d462c8d85174e03f47ed49d786d205a48344343847214d409f87031b221c1c37c84bf09860774283850507ce57ac1f683df07d60f1c22f84570d4209d414d830f06864fac7fc823104a618a42218f4513ae313a1a1c2390a6a04fc3818d910e0e1be425f84c303ba0f9c1f683df07d60d0a627c45f08ae1a8413a85071e8a316464c434388be115c35082750a6a12c40ee85070a0a57ac0ed85030a0209cc12780192c8a)))) (q (q (ReplayFast.packedGroup 6 0xaca0a8ef8807f01cc03c850308a214d401f83d503a248f42668451007e14d403c83d503a202b4007850124ca115c08585070a0a0a0c03d82c9186a004c9a69649085e2e9c9f5829b046201cc381843b19fe044486e43d580f2042c5d38535007e141c282828300f60b2461a8ff904d2140493280730fea4c74357934d270216f400c81e90d364372164c3e7070501ee0898c98807f0a0c29a8073021601e422f807b07ce1fd43f7931d0d561abc3ca8691059200fc9ec85bd2a0d00fe281850708b61c1c261839b048600fc0ac91e527f603c4106807d004500fe01f813302c50b261ca87072c7901ee141853502162e9c03980790a0a141c61a905707be01ec7bb87032c7a3e0414d8ec51f3604cc9b6803e80f701e40858ba70a0e141461a905703a2115c280853524ca01cc9b3829b2c9201ec7629329238610ec590407b8d5e042c2838505186a2e9c9b3964900f2415c0e881c707be0f1c29a807326ce0a6c8f293670536490c221807b08ae14049328443084e4d9c14d850709da4db49b38275271a3d6c1648eac870709941cd42838a6a01e408583310fea1abc0b0807308861fbc34883350d56057498e82830da6491c67f90dc850701cc28184cd1efe2192039c10b00f2117c039852d097e0a0c208838306624f643fa87ef0d22541a1c1c07305061044007890d021614b45d384c1097e3f1c03c85050a0e117c0b1830d02624f64a8396492c7a4c8c61a80df07ce077a141c073098212fc2968fc7021601e4141931d07d6058c7c08132850701cc25f8f17021614b4260850100f249947e385030a0a141c22f845b08ae1ea433e963d1f024f6461a813304960d541f3816301e20e0c3fa87ef060a0c4419a80230d22541c207842700c602d4141807b21b90a0e28081c5182a0a0c6a98d5d1a8631f437393ec85070a0c1ea82af193e36dc6df8dbb1b6a17e42a0919a87ab31946768cf519f60eb4aed812d03ee495a141c28318ca33d467d83ad025a07dc91c428383e20a0c42d8859126222441ea8d7f1b7e36ec2fc8eb6982b37046528d011baa357c1d081f1055e04b491c490d80e612fc296810b00f2141428384510076492405981d104ca4c7461a963c80e714d47bf8fc700f2140c283850108a2116c3a087690eca3c5c75a947700764d24059841b04a6166c2dd81eb0b2204cc03988658a0e117c22b963d23aa1a9a099c45b025f04cc097802280e70a7c14d936d04ea050c07880230082243470d8c151a760acc43280731d09386e330890f117a575482d490d9dea198470d890d25da01b40148fe09c37575470d4eb58eca3c5c3b48f7f0a0a141c22f845108ae41e475a841a9e2f117c78b50798eca1da4282850708be115c00990652c7a092c8ea9338a0cb0a3c14f827306a6093a75ac5bb03d61644832869d0d42475475a50658d661f1c13986a7049e0a7c1a94fc780f2140c283845108b6056c0ac803701e23f1c20d841500ee10dc01181eb0a6a1da43b285baa0af1fd498e86ab26cd3f1e283850300f2056c0ac80f1006e058408585050a5a12fc7e387ef07ce57ac03c8ec52c793f1e22d87951f024fec0114fc3a5f2125a77cc02b00d924ae01780a08c0b11e48fb45dd88f2010c97f91f682231abc318410b80f2117c22d845706723be47c0860502b6055438f86af1f8614d4088810b0046177449580630bb63e6c350492b88be24ac18745dd88be115c2ee829b0d413f0e357845f08ae1f143518f9b85360a7c1874f7f8eda14d2302cef900f20ce4281845f0e3e18143b68535099a3c5e9ec8dab8b5a3c5a302cef900f20ce438f8f810a0a141c22d860527d6058c934830b026204cc9ec83530046175c7fc8dab014e077a302c3390e3e1abc7c0850708be115c7bf86050d421a7414791d5049e4f642d582729eff117c78b93d89eef1da46c84f178bae541a77cc7650df214d276fc25919453b1614d829f23c934e669c847509313ad6127828f04e538de45a84989c5722d424d4e11a3c6479c241930e9b0b204c65cc8b7093130d68ea95eb0fdd2e9e1f686b30fe9250e2d1840892071aacae9413faabe24b208acef9202a038c83c40bd805e547203dcb1f15a617e459140798a0a141c22b8079054201ecae1963b0ed23644a408cc32c7901ee03c807b0a06141c22d83e70eda09940f181dd0a6a034405e81a1036e045438384c3097e0e54078803f0486008a08ac76d0a6a097c13282670542094cb1e838304864f6408a8ee70a6a115c281850109ca23fc48084b1027e240472e84410a0e13b47388e3d24c2250c715413f88ae140c28084e511fe04fc86e490188be115c35785d70d4123fe2f0842e827f140c2f98235004e14d4258850708be116c2208e5d11fe498407880230822541c2e286910fea1c2461a8ba71b0a03f409f48ff8be616f4a83869119fa085c883411589620a8428185070a0213b422f845b08ae245c3f786a70d5e1c242e285e109d6045426088ff1cba42fa47fc4411e42385477782351dbe085c4808d0319ee33d429f8f0a822b13ac0788023004a110411a8115027e32e470888ff1206204c40780a11dbe085c8fd8d0319ee33d429f8f169c2317fc10b8edf1286410265cce13128638d209fc13f11fe204c65c80a11c2132e69a38eb4827f17fc71482171fc1045679090871286409203dc2a10a0e) (ReplayFast.packedGroup 6 0x4cfa352d3b306a51a7e35284590d3d59c6b3892951d6d5a36074817aad171e9498183b9072d5a263938752ad0f1bc41725685830a062479656838a82054a980c70702264c02b40c6e30bf659fe191870eacfb0c94213567ba4da24fab3cc127029959de4429270aceb221443652c181fa4b040a456738dda0b92919c623246559c637382e2acdf0c9cb36c70105e147e63ee833323f1350e3738d42acd71bd438c56698e4e0d02b33c3c30f4959963d796638e4a1e32b30c7112cbf1d4c482892e8d131214344565d831606447eb52a58dc24a920b9c4f302e64b54051565b8eda14da395c72b0f1954c601380432a6201bab2cc32924ed595e2cd80bc865b1bec196565580960134472432d865a1c7aab2c31b03e2086c428885924fa0a040d1804b2ac9594e23f8ec4aca30e3c29c564f8d721dac33b564d8f9615b2b25c6d90f4159263ba8676ac8f062476a564587fa0ffc480564392ee008ab20c7c523f14bc619987d125e158fe0d89373015a005c22680c2ac7b023cb1193d6ac771be4913563584120a9ab0fc797037e15b2965d2cb285d237641288dcac0f0f243a587c2abff0a84aff55c38066035c05555bd869e4e0aad8c2b306360ad289cd13904aa3c32ad5c2552b27065c051558b811a1894045557d88f2010c10b9250aaf71dcc36e5575869205eaab6c76d2385559ea2a827b2a49556e8f38e3690bb120c42e5525aaf60acaa8ec2650165542622e86a6a4d30124934893ca6bf123c0de935ea9bb0cac177516789460472342c05d117a459c48c84490d091a2634491f6a947015c047549389a610ba485c90b0a5151f622e8022a8e3564c24a4eb584c23ad2a20d47d00d950560218027093222d445c91e725da02dc036941383424f560a181dca7870ee424787a4a73303a4925850f0f024e36a7f84c702314cee3c28b248d13208c48c8688a673006492a842aa647015c215530f84924bfe00e8180a5b311e4021849924d3563c03752518932563c99d5247927a563c9ee5243889a02ba91cc0510452088c98580c0a42709ec90e80a284d709ac05540ed81da06bc0be521186520bba8fec2650155470e1f3839a82e706340b951b9a422028a8bad2f52c15459e24588bd116a2464459854d0a96068426980c9085e09d42e2868aa2af03240e680c4a23315d423a849aa20b0f9c1f186c2a20311dc23a9176a1ff1144ad850a7806e106284dc31905cd42563a78635014941fe23b94a925f256e283ec3a9110541e6195811302c541960f9905b8b12175282bc38d0ef93f1e01588b7116a22e444f88a925da55f42044f7788ee126a7b7c3490499374623f8dd09eb718d431e94a29e2f190423495cd2792118277ac94f0f193b7e65d89429d8b013c8f388a929ba47da75ac0cf051a3ad4057800f00264e940624eb5851a113422994412ad93ab62368271016139c6406865c9c3700ac2034ddf805e101a6eac4372619374645491e7009e587c05b84d32c693706234845f0cc614e26ddc049084136de12c80a09b6b09649a24d7f827a139246bc5292926235a6b6c14303c5357e28684dd01de12ba6aec6ff099535660668d57837a48c26aac76b0ce5354e18b8dde82a704b48ed414b82a60bec0a547898e4a1e226a1c3190e2132960138ca49a730184a84405f80be5492692c11b1a431bec19682f09a3f119c20a4d01805a027c979893c99f724e43894cf3808611e4408881523ce4bb48fb80b700de3be409283ad03e20c8493d4ced83163842666c03b083532960218479193f56ac0364c99ab2a126a63ec01d00260472632d29d043530d624f84b6917722ec24b4c15a5ea027a5f3c3fd28252f962fd821110f120760218479283e207477c4ba780ba122c214490d891251c2480c13509cd231e1cf9568918b189411a489788fe587a432c479092d21760d2941e8d37064404f45e388c6104a296c46b0161109e3728710882314bc37f877687ab156c1e287a486ef3d947b785a31ee10b2623580b2853f139caba84e485370c9409288e482ab0dc41bb83651ad904ce099813717ca0d5c5f4413782660d6c1b08d2082672f9c68f836d1a49044676f813682171d949ea407986c224ca039c541118d00fe01f876d0eca042c03987690a0a141c22f82731f0201e2085c50708be115c14786b32c7a029e8ea86a280f341941254073807e1d943b6807928be00fca3b93eb0eca1db4296876900e6042c03c85030a02029c079815502ba00e491f91c7023e07440e2801d1f36141428387a90cfa14549a6886527b20d4c8ea85e3120216442f0839d0462110c14d8e83026604447388e851cbe168c1578cf88537110c118811121ba3744099829b19f231946798cf71a0604b43778543118d0a6e0f88219042e0f4c140828390ba225a099cdbf1b7217ec67641119aa6355463e8d611ab633346ae8d591aae0c6c2fd8543025a2312053d3eb007e1db403c85050a0e029c1a9830b2785029e01f947727d61d94039810b2c7a029c34993d90bae16442f08235087a374c86e40a78a02141c03c803f0eca58f4150829f022a3fe411e82750ed2094c9f5876d0e8201cc281845f08b6115c9ec95070b3616f4357869d0f96077c053813301e2008c02081112baa388208ac1310385044615082750286116c09980f10046010408881150cc2243c45e8d388223)) (q (ReplayFast.packedGroup 6 0x5e7c88c88b520925d8487057a7a7d64362bd2d5ff1c995d668f29758af4716f459d57a184ae1d3c330579fa09a0fcc87886352ec224249e390b4af3b03341509706af370144068848b085648c42ef81bb036e5cbe9eb972eaf3315ec24e5797919e20ccb4957958e9e063c2945793a61249be9379692af230124bba578f91de169abbac02b2eea01babc6c12723b55dd6b0484212d8a049cbba578b8f9649aabc4c1b10f015e1e44f84049f873f0ca545785901a1982bc1c3b507dd5e063a08534aeff18d423e887aaefb0ee43d2577baa0e1b72bbcc5e7085d5dde221842aaeeb476c9469308ae33124415089172e320322ba8c4752ea15dce12982b4aec3026cbb057718f0a1f0abb7c5db085d22c624f88b118695db612b874f2ed718d432f47f788d614e207cc0f90fed53062c494c10ba523e647c8934ae43026cb90576988862c82bb3c8f32ecb24b438957638ae61252bb0c4f32c715d7e1b79670a5374a6c387575da9524362badd29b04395d669eb808aaeaf00c476f5753aea6409abaac68316495d4ea54919482af10e459040e7806a055c0738118aea318d4b8f574f82ae039c0a05577886a24a4abb842aa78f095c9e356a5a60a008aadac6352b69545e23582652a2d59469d4846b0a0e5bccb2896a4a6d74dac330536383d24d8aba6c01326995d2eb1c88b4a6d75d2c15c4ff984ca0d24b088ff926d602caba5d2e910c55d26283817eae3f026cb8f5559aab21182b71c46b2dc55d1e4688860ae8b234448457438a0e54cab45c0512d155d06279818d0a515cfe1fe843d12e15cf61f1839aae77114422f8676a1235cec0c5819721215cee837818d22a9370623486731b8219e2b9cc4a3098d5cde06a829303760302b9ac4f309de3902b99c47708ea46bab98c0d52bd20a4c1488081086a5cbe8f28092ae5b0f8c1f6914eae57056c9de4e7d88e611d473e413b81aa1ab409d572984da560e3ba8672a59b4b34a5454d1805e3beeac184989a2f191ca68408181a657a41499231091601441148d17010210ac214813d23ad345e114822d01a657a414982912462122c1fe93b300a2345cb81842f24aa3beab93c439011d5c961369648a9b711a4a6d56ef889a5bbab91c47d2c115c8623a971f89f2213ab8ec647051a0932b8dd6a10a515c660d087830a995c5e2839600ae2b1444a62571380a2034496557118a0a3e04a47c24f291e092ab87c40725f212720bdc64702f55c36228970b88be19e2b84c8b7223154e6a9c8538ae0f123c0de80c6ae0b113422c8678ab931b4436b85bea9374c2ca4d413b852e124432095c9267e1a8c16d82dd018e04ec1e2832f23ad5c0e09e830ea9c3191ca70824eae0311a43ba92faa8131204a044efb80a24a1c0408efaadff1bf42df56fd8f0a2d12b70c02f2dc224f2b4dd69b11695bee20496f9a5f24462b45c0d3018950de06e9436a473034491c509584b64252766c31b1d994d6e958968a82e711e49ad4155831a05ca09bc155026d541627c9504ab4311a4ad055e5864a5792aebc3172bad4fb637093eca8c7518c66656f788ee56e2493c48d124d4cae04b932aace30c64b38561f8b06587a34dc0310d353e0e12d8f829c0b0964702415f806a057a1a1c259068500fe2c2803eab930a5cae454bd87e652f2a1dc031287551161339444ac7f0334b1f5665874a5992b12c0db04d51cae23f962487570eac39550658bee419284dc6e7213523fe24488fe9b57193c6d54f7f8b0a3dfab7ac0cb2725578e1c295e2abdb0c64af642a589220a92a1fc1b5287d50ce0c49432a61317dc9845241a4821022b79c46b2b5959be1c5966e9a3f00ec68f4ccd88ce3332a83c64f2a0d01ee195807aade304d496856ef88b219dab76c4092dd74be47a656e98ae614da58acb49162a1ee45a556e7adc21262b24c4692c915b9606e83e305c15b8e2838be6adc34be420456df890e0ff4a9e56dd84a6166c33c56db8a0e14dab6cc4092daf4be4ae356d588d21dd4b69c6470ced583631a868682f70d24b06817a904303a41a383e32c020d2412f845f2d1a093c1c8824d035e006400982eb04051fee3fd8820ada34db408b4cbb9976101ab67c03501d24b2c0ad80dd0122045c1948232ad9b0a3c7b756cb806a056c9bf52b7a56e1a72304c5910c124722abac0e92ae95b2628085810a65542e017950b2c15506ea0d8dde8adf00ec2b756c788664c32973c7db25cd5b160248ef89b7711cc6dd56c38a0e14e2a1bd6c3011a50dc04756c380aa014c8f2928701255b060da934aac63097c1a2828b04915116323834504994dc62779630a59700d49b85205809e11fc9659204a59b4b34a2256bf86721c728f9c037086e47cab5ec03527dd5aee00b8118ad73008412556b7890e1182b5ac03304c2036405556b382fa115c06156b1819a09a429656af84ea4ee2a00c04328015ab60848022aa87191caa156ab89623972b54c807127e1d4a49dc25912755a9e230937587fe4dd2b52c46b007203a428393a9023214e4b51c70128bd5a8622284969ce339c449e569f8df21c62b4ec64d0d62485ab4dc3f509de11ec42756998ab61e8aa05c03d28154936286924c9177149c23a920f11755a5e06a8d56ad2b191c1255481806e10cc20a417782ee5202b49d4a902995a4624180b6ad1f128c271553b89de54ea9d9c05101a6) (q (ReplayFast.packedGroup 6 0x100c21e86350ca600bc04b83f30b7a0a4c2d18409216a3764452889d0d7a243c3ff953b09ee213c1f6974109ea0b5c10785fd0c02171c37096a8852742dc72990d121f20f9cbf1926882af5cb416e82d70d76083c72c924721ad0206146816a80b301643d4816b0ca6100c0ab808127661af4ad184390b7a5f946ec408182d6035402c80810526055c0178e87052e57a4b838e7d1df50a4e017840300ca5344b258443268a028457482cf10262c2c45b87bb093902060b5805902ae1ea4329825304b60a4c03293b30d7a0202149c7a92fd20a4c06a86bd2c4239babf4c7a901aa100cb2582930d795f8e10782d6984f1d24bb54157880605ac06a80590f52194c33e86bd2c9600bca4e8081880605ac06a8657184e02040ab4c278ca6100c2de8e530886309ab25c0652ed131961918c64a16b433c72890b5259b083c923465784a6035414682da80b305ac06a964b045a5cac9d994f700b2195c9668ff30e8e00bc04b83f30c6a5dac484953b2fc5592e0b584032b4610ec32b97512c96438232bc05902d603541f9931721c20a34b8390db09de195a02cc16b29860162b25c6b101aa2c8202cc05921c1568ea0c816a80b30164ba8533b8af2125202cc16b00b24c5e1298293a68200649f0405984b6094c0b58059045a035414990b0a16b035485a829387c60a3416b4059a1c24364201816b283210ec06a80590b020a4a02cc40302d6506421d87a901aa0164149c25b04a61ea485890db26b64cea02cc0d52b464c5c0de8501091e5c1c02c84e70ada0a4cb2557e78b4643e28efd1df0cc15f962d190f6a443176c4868f450d3a4adc91057e3af523fb2959c39725660e42bf0c483109d5f3e8d38e892bea461abe6c5e12a0d5f26147825f05b15eee12f93e0ab33206431a9598aebb015c216574b8bb2541aba0c6350cb558560c89152a01340248165441808651020b5c16b2f763da2b06c5a321b92086b00845b1041416e2bd974082d705ac7b44657812e13feba595c682d75f240b580dd2f991286405881f2c2905aebe48f692f9e096c129802f012e0fcc116816b21620f8c16b827508f23d34bef88b70342204c44f809f0812101cbae865703b221ec0ad851b1fd505ae116825b04a617cc017809707e6145485883e32dca0b5c358827508f23d34bef95d5116e22f4026804f1026227c48c809f0812101c32b887b094205ac870960d27ea416c47a87290a8e13fabefc4791e9a565405d57dd8322065c81957dba1da4b347fa57d988921492bebc25f05ad5f56bdf8f68814b18d405257d382b60252052c74903220292be8cf49259a3ec2be7d7c91ed25f3672684790be63d34be5c8b51172479c9769614af933da4be3c02f2f7d5f169a393d12a3d53be2cd94eeaf87111c32f57c180ae10e2bdfc4791df55ef60da83492705473e2428043102220548f392ed016e47dc8e7806ca3bf00bc8ef413183c604c40ef57bb805e11e476f90dc95c70dbc57157b5a7021b72317c6bb0912176c3178f452f6a4712317c6bb0c5d5ee60d081dea94710d4a5157b782b6078a84ac19721294b3e9268f508c5f12242ed92cf0c5e3d140308717061e5ed614a87950d3d5ece0d081dca39f04941d6827d239d5a7624485db2d395ec6ae38f72a837227ca0d57af80ba10a29d8c25127024ec2a53c185013d135e26b90a0a93b11dc77d5167a60a459c272533d830a41a4a534943841e527226bc94309ae4cf4bd7825921bd4cf601790df04b236dc77d95851032204c86584751b6a4c6445b805d0bb6436c24e896f037a249c13a933d21c55ebe01780a11df639744098477096222dc8d4849d1b6a15cc28e87410a6a465a4a1c4d721be00bc6db88151142250c86e57ad896a13bcb0c57ab87ce07720f3c1f503cd5ea60c98747014903e607c806c9093162c42488e90b4d5e9e192871289ef18f427b884eaf3f1bf42e048df8f1a237c2be521da43a36dabbac4772c195d4623b94d0ad7700bc76f4f5b8c763d6ab59c327061d58fe30786bea4df11d48dd5085a4de58fa834c4812e3d356607584c692df123c0de80c889af3b9cbcf90a121be03341f984d7001e49bcad1931b21b611d424c88b520925d4487044d7a1be03341f9963f09ae5acc4b7911923fa22dc45a92e921c218d4bb093c720d125be86f96b309ae58fc03283f3210a35644b795c69ab3467c6ac9184a10b437cb5984d72c7e01941f9893d2eea25be45e88b512325d844b79084ad67135c86f83f32d7611d424c96b311695aee26b934921be01948cb95c7117a22d448c919112df11dc066840307e6123c0de8d592e0e10ec13a896f16424fd4b1c86c10f0613b42c1856c89af437c01580cd0cfa5aecbd3847522323b7c45b889f0812167c26b82a12bd2432abd3c67d2eea436c6ac90caad77033415182a526925e9c23a8499116e227c70d84b12f524c6c9b696baaf533fac44f975caf4f5e749a490e4ad674d24b1f96b30c6a5c7c82556b3a69243aa937c00f002203340d896b289af446445a88a908ea582488c88b925da22d445488b7113e00ac9348dbb2d8a135c10a821124de174abbac049005611cc49e88b7116a22e444f88a925da386cbba8408af4b1eccaf2579f9dce5e9486f8e4d29ee00cc9f5963f2f3e445488b83f3223222d482e976122395e7e019963f29ee03341f997a723fa) (ReplayFast.packedGroup 6 0x10c23c80e9249a060492580ed29a612841a781a1238a227ca2080b7080e050c8f384b11a4a046c45a81192cde1c04432800f0ef615cc3d3504f869219dc3b894e0a07f03a408b4fc98b36345a7d5d6571a2d39be0178e6f0b365bb27afc385023d039e21a842881cb3d7c0728fab01ce45227c8c15b006a024cbe0808a85170a2ca2240e7806a094c01780dd02b60f8c7c881e30ae6219445b889f080e12c40738119250e0074b184fab84a608b47d584791bb61adc01a802f01ba056c16d808b04ea01048fb881f113e101c25893ee9f5708b41298f9181ba056c1f181d905ae195e0d086569ebf03947da803504a601641168f5f1f2203740ad86b705c3022ca0282e09ebf094c11680591f6e1adcb72416b82d6345a447d0ff0a1e4afa072c0e5216e03947c48ddb1cda00bcb7686b704a6166c87f8f5d008611e401790b30942204c44f809f2c0a101c821851f111e492a7aec59b1d131adc2348d169bb7016485c47db8c8e11a49ec86770eba1b749ba84bb241a14cc23897628f4f1f6c3d340e5805e03947da8ddb2dd939f6a8f847910ca02dc0a185732f65376e017847b1bb62c2a737c77508d22294448845f09625ba4b874ddb8b36094c32388a521ce20848274b0b80b243d2452c77508d219e2072c0e5114a00bcb7648a5817a00bc20488a11172094c58588a49b07137c2b44d5b8d6e191cb924b0b9616360c7b5924d22323db2585c6b715d25c943ba84690b62117ca9c48a5805e102445088b9114e203c02c8e251616083c9ee8fab2d3a2292585cb0b07c65f244524b0b8d622296ae38fc8911f21940d0959681cb0394129859b1ca605b635b94a081cb0394452802f013e205c907881525da0fcc4aa84b107c6166c12988210b8e2c2c44786b70ce61d043b58dd70286547c744816d20b638f2585c2530b362084017809f102622dc40b920f00b23dc435b86730e821dac73e8fbb0af65c6a452c2530b362ba41f1805916160fcc4aa82530b362ba4017809f00b20aa445291cf1ca9059e8f393b881cb059c6ed825307c6166c02c88211ab6223c35b80e482db39bc74840e580b20aa412e885702da166c129867300b211e401780e5080e3b1644f84a0911f01644474d5b9ab61adc3398e7d031a39bc7af4e7d9f8239be14793e1275a511400e801303d2578cb684e5380b2437a6edc2530b362ba41f1805916173dc4447ce5521f611e4358969d0c9a5f248698ec5041e20249ee416d9c9e063471a41678b36094c02c82a91616376c410816d0d6e19cc3b5816720aa0634876416784a605b42cd867302da1214017825d10ae039420388a1113e22e4b7b81298942393a072c88f04a603cc01783f3012e12c43778dd70b4e050c366858b1c9a010c2509441001a059c09480e49bb7094c2cd80591ab61adc87f96011b05375e323811b2bc6093c63ec01d18f9360e7a8818d1ed5356e7df8821031a3d72585c59b04a60164154971715d205b45854d29890a13e40d2932698fb004c08c416d890a00bc1f9809704ba414472a885700861284447889f080e1bbc2d3858b0c7600340b6887a9617016401788a52dae101a574c6b72b052296129859b09623edc448c7751b81216639588972ac647ac0fb91c1251a5a0a3edc6b10c9a4f841479363049a31f416c83b32d650f5e14583d705ad1e3632692168caf09d4bef45fd805e11ea2e3c02f013e13d640988b72b8d11eeac68f4c88b30d247b7824908be4bfa1f4c79307cb0a3c9b2416b82d622da1e9c4791dbd0f46b00845f1edd0a4e1469390850b4b843c642838fb6533a112c3e505b105ae44f94d882af1e0c58687b30f6a2cd2040c18d1f99016602c816b01aa055c0288081018206dc112973708064a1c11dc3ed01aa014406081b12d161164af4973727660b5c12f9727002609449db86d7047617a4106423ba3ca10e40494059847605ac06a815700a2020406081b1034208949d994f700b200bcbf38293081246fc84c889d247213e48f1972b28f640fa11dc16b01aa055c0288081018206dc11297372766194c12992870cae0b5c1f686bc844b055c040822504570fb435d9448844b05ac06a805902ae08b4040822500a203040d8968b08b2115c226972b045651241f181c7039e022c0098251276e1cd411d422b80b205ac0ab80d5045a02041128051018206dc0d8968b08b2115c226972b2e6e08ac0f4820d04960944306825f276e025439a81c9047714dcbed422b861e0fa411682d704be47941879759012a004c310825106764edc36882f6844b094c12d972d05ad055e0b58157268200649f481b101aa0a5c11283ed0d660b7414b934d122e097c39d93b6844b05ac02c8157262e08ac06a82972bd2100c21e867d016a194c2de97e71a52356c6ec82a905960b3c67c82251b7108ae0b594c302af055c201816b01aa0204af4843d08f6016405a82a90ca616f4bf290fd1ab60fb46dc83a1044a33e411d8dd703ee0a1442c889107a60f44189831f06aa360c6908dda844b0e840f8831b050a0a0c1e9415782d60354040805908f643f41f686bb05be0894115930b018201041078157005e4bbc72b447b82ae5d42149c6352fce49020abc05902d60354129825b05260204af4815702d60354b8395e9005e435487890f708f63b7a149c16b01aa0204af4970712260164129825b02ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11ccaf1cfc7093156eeaa696c683df1e049a881eeab470fec23195ccab1b480caca849cab0703141e080c2aaf711a43b48902aaa7063404f553b895604e4078553984c2573aa9ac0432d2154c637c871caa4756ec6dd54e980ba122c21554e188ce48f2a6dc47927714dee246937aa9b311b4066923ca99b571caca9454a96b190423495cca9430c5ca7d545d814a135aa10c4650b6610c420b53718aea4dc2a07c8b7116a204c8f3817280fb575400097be80eb01f403a8022a80f00bcb1580a0a80b11942d98670a80700a49f7c21724d14ede1b7835d1af14ece134824ea74b11242955397804e3bea9c9c8b51eed2ba6232843115d14d962348120a6c730c41b18c1aa6ab09c4989534582320cac08f533d8b62536a993c05d09160ff4bd793392d49001e003800b2c710d36074834d03014c5e3ad930f8fea1fc438b8797061d4bfe38286dca55f5dac48788bd12794a36013949ca4f75d8445a4f8f8b623e3a738c6351ce103ae01e9261098250a423186170b5a16d430f93d905b214e41c5876101d6047a91cc46507f61dd493084c1285219948b9c4570a7109ae01c826aa26b1ae47624fd1916e22e4409889f25da50ac70d80ff2d893b163b486729cdf191ca6b4dc1891e54f2574c5b30825255613685b315d113a60c98940877b11b4aa9423b814a3932115c3230435088e2838954814b02949d990e081a7098cb8e40a5a80e01440699737014a00cc111822b01150296a7b80a51cde0144069823b28320a34274843922ba030491c900b1e0a3b140d081b1284241c211dc0a501a64ecc20e828d09d248e421c809304760ef435e8fd089d3034cb0d803707f60144b9b93b3051a030491c81b70362022c8f281e90046083407886db0bd10a462318536845747941489392814b3ad40524135826a13a2052c0d300a247cc7378f0724f6034c02891f3045a39bc05292af25dd0296069822d255e0144b9b94f724f6194c73780d323e6490c115913523ca0a4406081a1036237040529003212a403a052d28d014a42548b951359cde034c02891f32e6253dc116808b0022403431a916d014a5ea489a912f22660fd4bc4933d20cd4bbe12d90aca55f0f8c7f74fd180a25cdc8f282911fa14a3689a942120cd49ee069805123e639bca5a9168a4873b8c0168fe484532034a9f4223844608a401980512e6e034c91c949b0576490a737ceb51cde3b9a115c28d0455490614694c8a42f1004227845d0cee5bfc33a515588ee11d479a5151a9ba024a321c6770ce6190c2df504f830a41aa7f7c28d2fad39be02c8e6f21bd370602880d32a6a0a34060822b03923704a0786d90da21332737ce6f080652d4a0c84389fa3014406980c1038e0b7a7d5c3ed0b0a078a7c6cfd10316065c7ec4f87805e227c4074ec584a60144069808f002654d414693a49d13147c8104e6f851a394c1dec05101a60304131971d2d2a0ef4009945c8ec31d84abd4e3f84be092a6e0c457089a503c9aa85369ab712d480c4b0b897603ac08c48c19bc637742fc8cfc901712c4448469b896a465232bc18d211103eeb08904f0ce9039607280fb0cae4094a5e91928caf202c32b80fb01ca00bcbdf8fef04a639bc7a688b710261a6c8a4480f8812101c2cd84b11b81202e07d8fb48caf2c2c07dc0e501f63fa4a5e90d881f7394c07d9241217200bc744859b0812229c40d85dd8d3642c223dc473092d07be07784cc81f703ecbe380fb1ca6039446097d081f749047298d5b08f652f472985dd1d02016415480fb07da195c01783f303dd195e23c94bd04a606140c8906b2f96453c43295c70af245548a893e10a1a06d400e817c8bbb17742fe81911cd91776729846908f21adc0178d170b363b14204447ba482394c6ad825307c603ec73794bd005e11ec32381851c7e3dbc32b817a81f7094c35b802f07e6025c0219217101e101c07f80fb2a3e17744058275001a0794b4a4d5b9ab652f47d884690d6e3eac129802f055206140c88f550a0e3e3423892af1f0d3e3623486b70c8e345c33b859b0b5616c43b4875d08121b748a788a101de22e43c08497036a15e47c64d5ba97a356c7d8524181ca3fa290bc4792a6250ac107881105b2479cb5751cf88d25cec29b416b805e05aa87cc275041e0b6a73ec6ef09663d6a4aac349261d07be05e8955013e205497688110dde025c02195312a3e03e40a381ee901f010c44e88a71142479c40788b91cf91dce2838349072e06043b08773003a03bc9cb824ea09f191c82750f787da1e4caf750f5a806523a7aec26d11211e9e1908043277202dc0f887a685b70b640eb82da81cb3d7407297c6a1cf11a4a9185390eba5332868c2630ced42e611686b704da5b9285bc26d0ce61dc4a744f5d9f6a03947ae50b5986a049c094505b906605322bbc74b0aed3d7601780a1102622dc7ae893d1f493d7601780a1102622dcb4e97b09a4b117c29c48c1805e028440a88a11eba10223edc4771f89162e01a80dd27dd07be0f7858b10a5128625093468f4f04941d6927a85c307a4128412991820532072d0dd1ca6039411686b704a600d406e815b05c103960728e531ed204a40798e4d005e027c250c02f19e504a61aa818b032e1adc01784a10b3616ac2d884091142227c45c825308f21f6c09444a18d6e094c01790ff0ce6345c2348e4f2096) (ReplayFast.packedGroup 6 0x381c70142398be653741958d212ae24c040e3815b249608d422d84512d5a510c1058238962f0ecca6e832b05e25acc36881e9305e57ac36a8109021e59bc690957126023a0c1f781d503a2071c0ad924d0f524dcc925890108b6114422f96ad2fee510c103824b04e6364433894a50d6a10f458d8b25163a2c5c5698b19164614fcc009680b05f0cac1fe805f2d593a0e1d9832b05e21b44af594dd1a4255c49808e82af8b148c2908a5e9d075acc0f4828929920424087814303a2071ca599373249660bc22d845108be5ab4bfb94430496082c12982cf0c523a0c79097c51ca63e72c1dc20b2d595f1601397c4b073148c2908b269bbb33f42fb8ddcb06f5ab422d924b210560d6084810f26025ab4b21897312be451628f9144b06760c4556851d155560c655a8b2b0a3e2cdac17c05b018160b62ba958cb043108c2735801925a24dc93688e302a62b0c550851f0af944e689c825704b23bf26edceff1bb644c2b56c10f2d595fde0ff9820aec707f405f9762afe30334a705743834a5fdaa3ac93d115a225a9edc15b2e85024e049947527b65fc2b7cd6f929515bb6b769800af2f1934b9654e3809e538ca174c9f88e600ac024847b193e22dc45a88b9113e22a497684072c1201bc259812706425e5c26c55d1a56e5742c15c0e51e0551ce0099472b053221463b582788f2227445091e7115222e4c12d563112e150424b5823a6061a7a9d6c28f275960860fd8022b03f14bc264568786c203f4b43581d8e6e1e7ac0dc4690a021da429b581983fa0a9a905c4912415605eacc80a2ab5f114cad75555aaaa24bac0ac6470499604e39e948eaa83428cbe48e4ea4bb1b4492e45578aae5502c08c6db0dae144ac07c6db0da6131a6ffd5ef05bd344e6ff8d0f0bea344a6ffc5fb0bf237fa118c309060608c2c06c2692de5602eab590fea7cb11cc9f256a7aac6565423d46638eba198c3b796a6b013190424694d6b00f1934ad1580588ca52029a7c1b1269d600e01e9420a72758e49c9575f81ae10eaa71c8ad1e994786a7191e110b908a61148f76ab5b117cb2953e5812e4f92938c251003a060a750c46d04e256b2707c7270ea234d675083409a6307c4155821a9a5b0ca4b364c7b86520c3a63bc3a924e131d663a8d2d18ee152469a4c759a6231d429f8c7a9a6315042a18d309c175d7c7058e0f1b9d600602b8433006e514c04792650c125d72a3dc03728f502be23680aeafff01744b755bb88ca56eab74c4632dd15ff601b843300ae0242be4c21721b95d7e3c1975e9b8f1ecc6e34f5f88c63d7aba0c4692e81485e1fd921687af097c1eb417b84ce05ea96bc48525ad57c62c095f086bf1bcc1af56a988da5aa2a97c5092a5d079e2c781e6ae9f014cba7572b81a25caab66c64d2d9954de09e97c8827304e4a9b546583125192ab2c2af2ac902e623f80b89073026c41c466587f61992988c05f262120d604d88348d0b120434257fb8e6e1182149c1b105255fe638184caa3e703748f9524f8a0e00f42609351249e07249bf55f18a0257c242cd1e711522162bfbc4790086565c24b57f581b600e4a2c57f38a82451abf8d47529cd5fbe24880cd05460a94a4d557780ae55da99bc48d266d5fb69269066afd7098cbf4c64708d2537aac2c02f2b09519eb6390a7089a519a99ec5ab26795f9e01d9420819f033c26b57e58932563ca8f462f886218ba063c491018d02be1348647015e11840098177049d5f8e87a8678afb723b40079420993f11cc64f57d78db616ea975d53f25d64c7abe8c69d256e4f220f2c1e521e958de31a9636aabb1b6c36984ca818f4c6c32682a10032006c23080c702ee4d32931c4852ab93d167a29262af93155c93156cd84be5b32be0c4791dbe0004aea57b38e8e1d3c8a757b184b2434aa3ac01128e94c2e194930aaf5f533c08b4e05902636da651c69707861e821e0ce05194504561e08114af5b096487457a9ac1a437abafce0b1c1e5d7abb1c3c1054d383e3d98e0eaebf1eac6e64e0f8f72383a6e3c7ab0f62371abacd19922da12d48155751a20e445425a8ffa865f0afc1979782a5670c0c1ec83bb25653bb677685a31ddd5496a9291f6ae8700d49cc56c389825942aa2c1a529064784ab154a784ca15ba1a6c511069951eeb63843300ae55e4a3650e7a7b2439a96ac02d28f64b54a5353e7819a4f9a7afc03701d21304aa28f5f2d855d063b494f0ae6f166c6665731832a5eb207cc02901f1193e01b930d082a1c0c327572d891a1a9c35087930d895c7626b80deae37128c21456b78a1a0ff4b5b570f84e20b22b83c0392a1d5bfe008950eab3b5674af956ed890e015c2158609011d5ba626096c88c9f193c2dd56e5836a1e02b6bc0271026554ab68c6ad07d312341f454398b0650e2b57cd1f27434e84ad156a984e2240e3b58902a8db5b1ca3694808bdb0634a154597840a165c2f64f5f81d23d7cba1458b8982162ab52c0a501c95a4606b924899f7049483e8cfaaaa31be4aa8568b85ca066c41f8874a13703f484d47e786661bdc3f3871c98371ee4baf435f862e040c17343598c2a488a09bd09d04aa42b2099c133026e0d7c6028359180d0d7e1b5835f18353b3e2bc96309d733c0475c81891d9d595e2bc857523312c4e3d58b12ac97055c59c5631a34258ae2bd9190ac430a84a1156018092)) (q (ReplayFast.packedGroup 6 0x62cc1a4073afee59144dd89a5138e26fc4de905f0a3a04b40394077865659b403b41358a7a04d414440779a42074411c82f305f22c1c0e88239160a25240e8823900ee2b3a2a1c7250a860ec446f407783a2075411c8b01047201dc19582bf06120fbc0e881c70a462af43d48d91126e238c2be8543065601dc15f830907de074411c8b090faa2c0a17cc2f3065601dc15f830912920fbc3d481c703a2223429186eb06d21c9c55b8945127e24c44428aa105f2071c0e88ac695430ea497242f99b22109c17c834102d22ae2446c1c703a22b244a4823903a2071c0ea93010a6a5374b468b3085e707449808b2b03aa4c0429a81d1164e25241958077057e0c241f787a9038e08e498085211542329c6d283a902d20da4393834120d62234b46894705e61b7c55b4aa1929214841958077057e0c241f787a9038e08e498086e115420c8c57f85fb0bf230ec55b8945188324c43884c3ba6020cac5148da11b461c1470182f295ff074457f4b398a860ec4b314aff8f521484370967f125e241457f8ab786d25a22550cc6719be0ea40b483690e4e34d4b44494983a24c04555832b00ee0afc18481d5156e34844a483ef038e074411c8aa10faa2ac2470c8e10af92a865568ab30e82417c5504ab79a42252403b82bf04720cac18481d1038e0fbc0ea9301156a1f2c5568ab7236125262f9832d16710afe4a485f3065a252403b82bf0be60cac1194c2d9372008a15fc949057e2ce6a3081d11671308e6118e0718a1308e6118bd90bea2f6a611c5f90bf631325a5c4552a112526195966d12912ade55586e515652a9e02880c095432a8455b8aa692934c0411c8eb32d660edc15f832b2ae207546908b4b18462f246298c3b18a231042a1905f12912d2e69081d5057e5acc1db8eb304724c049488c5f185a2d2c62e8c4b188d4a4637186ef187d46c65538aa115662ade4a48ab698bf07548d84b4b98be2d2c624894918b546c69808535057e5acc0e883df306646628b9c465288525263d88948a11b2ad455b87ab1565417e37286eb18b53a0e1918d309bb70aac6324d918646109a63ac51d18ea31763db87ad18b931d655091b0969731245e7854318bd2ce65578ab30bf62a8a59bc01d04a12a865568aa10a862ada4a4c70d12920eaa59ac46d0ce10afe0ea82be958311348b942bf857e537255fd83930611dee890905f1cc25d0c7be443f86d23ae215fc2391d665acc1db81d107be0afca67968d26021dec2b5964513ae2afc21f8ac116624a4436c8731090e139a598cb0730622cb60b49082958314845608369160a2b2e3db9198958314848a7906b0f6e05a45824abf8ad6533c5808b3516722afc2b6850b25222cdc1b48e82957f0cac243966f1201275e22684510ad91deeb46877b228e1034b0b877d2c622c041b48b368ef70a248e386d50db21dec4eb8b01164e2b0c59b81690a460da483549d7887e150c58489d7169510fe55f8ac71596147c3d8919885132cb41448acb0a7e2b02206d08d228d0d968a78579228d0afe980832b18e90a262a08543166101de94e845304720a2400c82bf06ca4a740ea81d1081a0a246c8832b00ee0fb4a6783db2ae25acc02f820b087d364603b930106560b3c6c88c752cf50a26a6e8ddb272a043c11c8288acf711bc35b8442881b376c9ca967b08194e561958109272959ee94e8453047200641ed96b3040e0942b2bc9010ad1103611c929d06ca1034144c3db05125acab18d6572c6159be36a82f0a53b4c04195836529ba056cab8944308760f6cc1781e92d654a2e3d88c5ea26f311c6248c4b8f56312a144c28903d251f4128508780c21224bbc504fa2f25a9479d443f8c5210fa7c6c8f70ba53c0e28e967b0ea93ae63db914e9bb708e4b3794dc9b2302ac08794dc9a4b113c22d853290ef21dc6928f8d0326413a692c8771d7131d6b36853498cb07c4632422b83e208ac19186e5253918c63f2928a86cb0cac1b282f086cf60ac89b43658c623494a6e810f059e0b540558d9104720d941b38f0322a6071cb46906d031a2aa21b3c3650c621c14a6e810f059e0b5498084190d6e043c0558dda86cb18c438086fb0e0a3494a6e810f059e0b5405586d10daa0b4c11c836707b65accb37908703aa071c1f686b10c5a177c3d08e03120215ac846965718ea0d94515566f838e5a32843c6310e0234946c88239059e421c1b3545f8326400a692d3010e0218c416282cf047209342298d24a29315240a95087a326421c0c79148a2e311342154631a8be1c1437d91710c620f6c8e251719b224372596cb39165a15245614f4baeba10a4244925497d72fac7a5914a97d71d2c3a4917086cf30dc60e836717d53ace1dc96b2962f2c5c5494877acde21dc759818f1d8121de0c38876acdf06447c6539585e61b5407853738322403a6c8cd9107b65aca741c7ab229d364619594dd0212043c690957104723644bfb8e0316320b3c162939529ba0cacab88d21047236440f496ac9c0f31542fb8bde985b308461487b11859380e102983a9b23008422e8d91057f0afc1284d918042006c6c8820d058a2c626c8c2091a27117458dc02104a12c5e2fd89ee84730cac1d994dd2ae20bc469086d12d6657ac0f48b170472344c22d8b1a9a270a240f48109021e5ab4bfb820b16320b3c125845f1637071c9254b199a26) (q (ReplayFast.packedGroup 6 0x2da6e4cdfb1bfa1ee46e454418d5a574aa17c1850326420a040c08120414ffe3b586b50ce54f46082851f2d154e8e281845726794e56ab598088ec71d5c3b19374a6ef1d7c3b89374a3c707a414c9694914709a4323849105425a541268019004203240bb8ca690530334756410781c613cc25a94a9113a228c8f18829241e041a972c253292d4b6e01787752c9219c412994ee9aff157c6bf52a5886212e42f1529d83ee1a0c8e0434187520d040d59291908e222a93bc1f1055e086a8d8c3a12549452606a97890362005c06045259146228490788b92d42149283cc8d310f656dc294505f8002565a819c57509de51c245dc57509de22ea77ac48d113a56b46294ebb8d6208b406e93ff00a5244612c953f121224448f3881b240600046db4eb38aea45d2757c057086a0242707c46328f5381e01b96ec9c072194ac790109ba30a84bff4dbb8f26451a6d2c4a90aba144a6c8d0f50ced34d6068961a9a6300dc231922b0f021054253940c99bf558caca893c994f191c236846098eb1f443d04c678e4e2a8262fc21725b1314e44e88a11ba222e42b9847a83ff0d2412781eb03fd15fe2bf981a989708d467e4c3b80c2179c2154495a7461252598c2692d292cb6ae394c11b752cae28b9636964f1ad4a6f48d184f62424488890f000e234443588bd25ae0ad43da8f76961319043569724857f00f4323948d08ca16cc20b82bf0cea19e425e860d0ebe5dea583c0992fc12c168f78adc8a8714743d68542960303f40a692a11a8512de2908379020a12da57fc3250dc2598257cc31f2bb52bd618f86e515e3575c94192c685fb03fc3dc92a505fa5792575c3330e352b961dc93c89133148444c95e095bb1bb41b782e295ab1be4b5f4acf824e05424a8c54907624524b3188cd12a1230e3718712829f049c0a746cb89460a7a25bc6eb05ca21d440288c3128e12dc3658752959760749588676811b12c4b9b4053811a0154029972e811b0234047822723c92b2623c84771d5d14be29784c6958f479c42e4ac38f264dda55fc05d09165dda55ec48b00ba2e9c306842e957717dc86e4ab9809e50ba559c59b2b112aae0138aab01412ab613d84852a492aae9e893dc8177479c45a95c6800f11dc48488d1122221ac8f3827b25ae480c05d82b52b620e9400385472caa1ca477a4aa58a421d4a4a4c9870f66260a49fc4751df5237e2bd8c98901b203424d488d90321dec48784b12f021982421c8ed001e10c448684530c96105420b84a328190cae015804308f21264aea813525b222d40f8832123ce34c405b885102130eb4092927c80e736a40b48cae80b701cc1ec805b07120df4195810902c5016e02d832b02b649da3bdc02f25b6102a39fc3ff07f6113c29b84ce8c871cfc9ba410f8c8616f2084c10f0211191639c92068c633b4478481891d7501ee09685410356211442188c9110e13643658aa080b701ec02d441b88a211341db83b90ae10ed623c944085f300cc05542898fd21b1211cc3b7076a2a9a103c2f3214507ee8179685211d016e039832b00b61bec1f3871c82135acc08481fa826b11e4bf2405b80b60754103813521460f8c039420783a201cc1c5823883f707ec0f482070491016e14481d1026a016c039838907160cac0ea82f902c6043c055841a85f301cc1c495c302b60f640e381d50512074409a805b06fa0e2c19582f50da20be220dc41b15e62bc411c8acb15d50be620d82f90f464e0c11c8ae5154a2cb455d441b84720bca17cc23915e62bc457a8abb15d61eac2a142f3af5a3ba2144c3e700e507fea99834d298907ee0f4947d049d04d60ea8073071601ec29a405b80e6016cb5983b52889016e039838b0712016c339837d058a605202dc1d103f601cc1c583890ce60df41aa805b0c6204d40ff8891038e075432982392a822a8c56f8ad515ba2b645678ab90dca1edc1d481691c1d08e655f983283ff41e409ac07b00e60e2c1c4867300b618c475681d506fa224409a86ab0c8219e40e3815b08a211940bf81ff04720a241798abf1e62061481942f3aeb22aaa144c28905e605a455687b715690bce58387b716010a2656187b7159108e65598b0502d22b1a0ffd08b21062afcc188aad0f6e2aca09ac07307160e2402d91050ce501fe75f96471e3901de227845d0cf1016e039832b07160e24339830903aa07ec35a86a9038e01dc03d889100b64fec047843502b60bd436a86d112021e8409a9631051207fc556405b80ee01cc1c481fb00f60afc1c5970506560c2433986b5038e016c44881d506fa08e41fe80610bbe10ac21792a902c60424176968d05e619e422f864529d6080caec84dd2c6201fc56c8aeb15f20aac3bd42f388a6080c12642bf88ca106a11cc07307160e24339970506121ad40e381fb00ee01ec44886a903aa08e408494cf087618b4102820b2c8658c409a87a10e721b64b2b42398656058a02dc05b018504d6b8289d72e1615b203fcabf30622aac63a8aac80ef01cc1c5838906560c2433986b5038e043c35481d503f601ec17a88910daa1b4437d87a102c601fca81862d0bbe24042b58077026a07fe55f919083f701cc1c481fd03f60df41244077955a2ad45598aab0f6e5d62039c2bf03aa07440e380772d465374980853503f607fc079810f021234840398abf0046113c91e8f1d306e) (ReplayFast.packedGroup 6 0x1a5c34a88d926c101ee16a83b90faa4ad41c483ef060a01e436b87390e6e2dbc39781d1039656b418892f100f60b9c41686970d2a23642308a8f13d62a142fd899a905b0b541dc87d507124bc495a81d703a2072c1f783112b5a0c1403c86d70e721cdc5b782e70e5e5df429e86c10cde1b0c2f9899b08c2158c24782a71382230c4168c55176e37b44eac0fd2bf5270664489d519ad20b6461914f105a2ebc3db8bb8905b230c41687b717b6315a416ccad1a0a358c4168c42933727045478a911336286c1b48bda96df1a44aee85f107fa121c23083018cde1b0203dc2d507721f541c481d1039656b41f78311060a4bc403d82e70d22180c912407b8cd201e4397873905aa0ee43ea81cb2b5a075c97886c102fe1a4434b88d9260e14dc4e08a8f15220da45bd407985aa0ee43ea8389256a07440e595ad07de0c440eb92f1078e1e8c65187a10a7a4e0c34888d900f60b9c03c859b0cd24a6497d830116de37c46c98c55176e32f4704852111861bb40b480fd2d152dbe5b78b7b06d20d8c6094b7ba29e452c3a387b720d632b40b48c4296df315c65f8d69105a2ee2461c36106c6315a180cd0519ae34545be8b6e80f70b541dc87d507124ad40e881cb2b5a328c3d088d90f460fbc18881d725e201ec180866925324a7c66e85f71b3a07cc2fc88c31add2dde95187129187230c5ce8b570d9b1b345d248c3824a57b4322892d01fa219e0848bf48f8303f4322d5ed254205322fbcc8319362f0c5b58c9d0bf20de45ed43018cfa17dc1808c83193632545e18b6b261223d4437909a86030c040f9867d0c8a36b45d18d512612049443346458cfa19146ba93090dc65d9a322c67d0c8a1f02433c3ad293d1f060f9867d173e2e144c89309075a4c1c47e855d110604b45cd464583e657b449688f302124c246a645f798c62de46748ce319a6332c37385f503ee0424bb243018bf217dc6d6407b85aa0ee43ea8389256a07440e595ad19461e8446c86910cfa1e8c9c1853d07de0c440eb92f10f060f1c46187c100f619a41809375260e541c32243018f4656b465187a111b219b497d867d11861a349c18251002619a433681f30d2219f429e801d0042045c983826910ee1574611886716ee0c0203dc3c705aa1e0c3ea83b907124bc495a81d703a20fbc1888ca30f421e8c29e81cb2b5a4e0c33e88c30f82236403d46cd8f6e0de48a7430186022e3a03dc1f307521a3433e9383091a14f41dc87d507de0c44978838904a24e049b39361003a004c9ab855d0c8a045c36290570be6219c5bb830117162e345aa8b9502d20da403d430187520494441830111fa233c42385d303561b340b484d918192dde1d48b77024a220c18088e511fa24e442388890ba606ac3648169067e0d8caf68c5a96ef0ea45bb812d11060c0447288fd108e22242e981ab0d9205a419f836316c52dde5d58bad16b61c0c9538ba890cf07cc98488fd20fa0494096886717152366054866f26cd219e98488f3125a23d443785f70de20b8c1b095ed16c11f061d4825310ce1f0446c8bdf19a22e040fb95b691b30ea42fa88d9169e2f4409281f7172123661b08169229e440c83682b90d52218c98c914b25d222f424e84990f6e5f0a433cbd316ee336c5de8cc88f83094c5be914f22060ae44338b7b11b22f7c6848b810f8205a4290959696f72dbc5eb8b7b199e2ef60fb923696fb0d841b18be125322f625b7c253229e440c3db82b910c64ba4330914b0cda19a468848c391862ef46388c6118d22d941b0914f17b61edc2fa8c73253231aa461c8c316fa2dbc5b98c81196e2f3407e83a725320d846628bc92ce52dbe37385f916de2f1c6558b6d18fe0d8494c80fd074e32c41728bc9acee21b25b7cb6f17924a645e7cbcf196a3ae25b7c361229e1edc5ed8b6f25322dd25edc6e701fa2ed695e95ec96fb32346428c8717824a6421fc43f191d230e2fb930911ea23cc437892d16fa230c6464b7d8de20b8c1b095ed179901e63d086910f4614f465182e716fa32f46368c89179632cc2fd807896fb2ed45ed8cd716fa343407e9687024a4a225dac9d51a8e38045da8d65105a31326a3c3a91a8e359c62a8bb703e256deb43812523dd351e2fd8d4700f22d7a6a3c3a9024a01e45fe81f1172355a4af649d59a8e364c6098b91105b07c491b42e793aa35dc5d08daf184a049437380fd029a20b443782e6ab5b1cec98191d50f424d2c286801f2b5a4c1a4eac9d5192e1cec98191d50f42546cad6c0a90cde09ca1c4c32707120fbaacbc0fd0dda0de4b45558f8c2e10e29cec651273955e602b808f2c464c42a84c46508293b163a3857b2a11192632086a90d3912ee25d84c30c9138fe35a8ec495db5834576480d8af62034a3c46a58c9a4d3471f91d50d4955669d1920aaa67141429c552588f24bdaa84cdb51b6d53be6f98df50f72370aa75c5852cb5537e2319481097212fcb638057086600dc28295790db9537634887eea5eb11d42bc8db7a5ea36daa62c463006e10dc6ea84150b5a16d425c93d90ec214daa4bc6a92ba551f61eb9436a8c30684b53400ba3ce18d4427800b2405511632382672c91510e9ec9558a0c7418cb86541384ce191c90693a3114906160c290489bfb12e436e940d2e95104e23185030a0a503420984bf08ae117c9ec85d90b3200642154dfba826)))) (q (q (ReplayFast.packedGroup 6 0x133ca6b80a91db617de3a38edc8a2f05a428a8fe9030a03f40ce8d8f1076221463343f185aa0ee43ea838900ce0d541c680690396075c0e88b6d190a32c418b80fd07e105be12982d507721f541c4806706aa0dfc1c68069039605fc0eb81d10f060f1c258853502de2db46428cb101fe0c5c1f8d67310da2214939812b18fd05be0b4816f171a2ecc08282e78a463f620b7c0ff1fb23f3c7ef85231b1e1f0c18b86f312b20b94435886d05720b9c15a40f782fe075c16a83b90faa07441e3801f002a113c08b853701ee5df43d086d10e461cfc0b7899913a626fc5408a5f01fe05a4be28fd882df14f42278537002a007c08b83f102fe067c68982750a2e147c2fb89dd1316256c4e586ed01fe0c5cb3990311fb23ff4402816f056a251c43096390ea917de28f92a702d2263c07f8fd88a2f27444cb843f82d210fa0cfc98926f226bc4e389bb062e575c08192832ce503de2278455279501ee08280ff131d01a60e5806880e700749a6406980ce0e341bf835505aa0ee43ea838900d201cc03d8d7b193630a46d98317024a03f4b39886d10ea200c0a4806501ee1b5c39c87370256354417f8daf0d2257745b7820b0d8225bc13880de8257019c3ea82d50d2e099c36040f799461e846a8869105fe36ba03dc07305aa0ee43ea81d100ce0e341bf83550712075c03d80f70dbe1b4437c86f719461e8429a811b0cfa04ac0cf8c051afa35cc6b88521096f03fc810419f80ce0dfc1aa819f096e145c436887511e6200c8e081f72bae352228bc31705ca4b1c07e8c1e896f1f542f9923a833f0c5c6d08d4d258e07dc0cf412b8df214d46418c931786327429080fd204103de3ea83330e3901ee19987d507721c7436f86d10df21e843488d77192e368c18b8af080e7019c1bf82d507721f540e8838900d22e8c1c681d700e62e945ab8b9d0a422e2429a811b173204148104073866654c2034c2d507721f540e88067071a0dfc1aa838900d21e8c65187a10a7a19f434881d700f62e245ab8ba5170a2e845ce83190f6e07dc5cb820916f201cc2fc812a80f70d54192807b0412307407b8125192103de19280f71afa35cc37087b70a422384388407b80f6334c6418d7d1a8235dc6b981250dc207c41d685f90f6e0c06ab4870e80f701ec6158c25178630845ea8bf511b217e43db8109125a3ada03dc6e701fa0b94436807b19ca318c66582ff83ee042203dc6e701fa0b94436807b192e353c173c1f1021104ae3648eb711f2174a034c06706fe0b541dc87d5071201a418c8325171101a60eb806880f71b9c07e85f9176901e634b86c080e701cc5b58079174101a6033835506fe0e3416a83b90faa0e241e3806900f635cc6108c9302562e72104c087118901ee107873902fe1c8c36886d906aa094c03d8209180a30ac5ab8bc30f6e447c57f8d430572145428e8517125e24dc4318c1f10de200c40988372ce657e4051943101e6019476e84cf046a231430c91d084131c8c36886d900e62e245d286e70f6e148425b87531732251443889312ce63adc07985f5099a2e5c2078b9e80d31cdc39c86d700ce0e341bf835505aa0ee43ea838900d201ec6d38d731842324c5ce8b6f0dce03f40f6820905ca352c0cfc10910d901ee39b87390e461b5c36886d906aa01ec0398ba116de082410293b080e701cc64e8d7d0257049407bc6e7257501ee39b87390dae30146158b57184a2f0c3db8b6f1a8607b41048867125901a6391870900ce0e341bf835505aa0ee43ea838905ce01a403c8c0518562f543db85f92ce101e603c8b7917122e942fc86e70f6e1484b2f870e80f304940958d7d00e71edc2908afe80d3019c1bf82d507721f541c480f680cf0b541dc87d50712094c1e383ef25e24ad40eb81d103960c44ad680790e461ce4397817f00f601cc03482e700ce03de6b98c2119c22e7407e85f9024a1912033c19f180a30ac5ab89b117aa26cc37387b7024a07cc2fc911f0e1e19144968935020203dc0848855043a0ad4033886303ce00320cfc19f0d9a2e22173c5f718c5067e092812b19a635f42fc86e10f6e1c4c8a78937100605340c3908a825703f458086450f6e17e467540699af62e8c6748da9193630a46d980fd03e60494376852106f259cc881886d10ea20140848803107e251c15a8149033e1d5443180691c0901ce03d80790e720b541dc87d507124ad40e881cb2b5a0fbc18881d725e204ac03982e72ef901ce39c872f0e4614f43cc817f0d821b0c32986690cde17cc29b807317be2f346288c1716c207cc2c486f10f8223c42d3407386020bfc6578073176210fe092834086030da41b08d9685ff453c499857b02d232dc6468b73198a1bc4b438cc10ea904ae03d82d507721f5495a838907de0c1403c87390e6e1cbc39186d903a2072cad68311060e075c416977d060214f4ad6817f0a6e230c2b1848f0d821b0c15386690be60bfc21f899b229e440c0958b6d0f6e2dd2095c169068241bc7aa8933025656324cdc36906c22e52499d14f0af641aa21fcb6316aa0d8c49942ff85fe10fc5e783a9024a236493e892d0e2657b43718c1091b307cc0fb8bd08f83049483e443f97f62f1c60781f7021224b4af642ff85fe48dc21f8c8519520d844ea443f887e0d845ed42ff85fe07cc0fb87c11991230e2b4846107fa139a416c73905cf) (ReplayFast.packedGroup 6 0xc5c09283a90e4e0d04afd95f902e20404415884124da49f40d684db03ea07e43fd91ea81530ee43ea80610e721e8434881cb00d20b540e88067071a0d541c480a91796304c62b8b5f062e1c9c0b78290815301a41d380670faa0184572855d0772072c16a81d1071a0d541c481f7035208245b18b5b025a02a416a83b90faa07441c48b550632054407b420984120ba417f8291905657e2104c125062e0bfca7c41a9978a2d345e081272941067603383e100c21f5439c81cb194604fc16a826501bd054618c831516c2188c5a7412b80be10ba07bd23b16c102a6425888718ed018609582d50faa019c12983b907120d541bf838d00d2072c07b80a907c2018406f813f8faa0ee42258695278502a613880a90d81018612982d507721f541c4806706aa0dfc1c68069039603dc030910504121b12040cfd9030a3b5a030c0d700ce04fc03082d500d2072c0eb81d107721f541c4835506fe0e341f08151010105fe0cd8185033902061bf817f07c20e341dc87d5071206a433786a92a0614dc3d0922f023601fe03f8185010106a6360868d0d2a57d49c0829106021b643cc963109c614d4ba781a886031e8c6c186dc82a317cc03286d50dbe1b443d187a10a7a19f434886952bea15a4ba684e7024605441ac848f06020c945bb430196d20c045ca448f9b2e0c046464359a4661884940415182a20c5c960415186b2123c1d3815103ee0c6418a84cf02d208340d586c91f1a2112267cb7324662d92247cb6706022e1a1accbb916e20c06393820d82d20d020a8c3a703ee220c47288fd1112174c364833e827f018412982d507721f541c4806706aa0dfc1c68069039603dc1f081d703a2054434886970d1a1a54054820d0daa1b7c36887a30ad204fc225848f16c62d4c5af9307074e07dc06f866f2e5a17cc1ac95f516c2139c18c87b702460c02247c48f0d1a1a5c34882092e59123e18b86970d2a112c2b486df0daa02a4348867d0be60d6406f80652bea139c0918b7718aa30045e681f705fe1f0441588fd2bae470461f870318a1112ea9480c886b31aa405486970df218543108535260e11bc20c90a7001e25bc06f413f8dbe1a3434b86910cfa2f045aa8c1917e6304c39381f7260e19bcb9685f305d21f0409f88fd182e470430a8c1085d30c941908c1724662f4a106c25305aa0ee43ea838900ce0d541bf838d00d2072c07b81510152083410482e8827f0ea409f871285d3019c3ea82d50d8a491436c868d0d2e0f840e583b903a20dfc128921905c2007400c80df061e0504afa84e2841b019c1bf81cb02a21a5434b81d70f3215a410684a32f6902a60549306841b072c0eb81510d2a15a43cc868d0d2e1a4412982d507721f541c4806706aa0dfc1c6806901ee0f8429a8209041a4c1c054846f1b561b7426f829185c20c3a106c2d52e590826337930682a3018412982d507721f541c4806706aa0dfc1c68069039603dc0e8977d0f4214f436c86d10e461cdc0a88b6316aa2d3437686c10d86194c33782712e0211842b1848f16b6037ca8184c704122d620a8c3b90faa1e8439b87230da21b64bbe853d00c2094c16a838900ce0d541bf838d00d2072c07b81511782306436086c30ca619a433782712e02304423086e90ac6123c60680df2a0608242638c0a84133c0c0a9415185aa1f541dc838900ce094c1aa837f071a01a40e580f72efa1e8436c86d10e6e04ac0a8853d06aa2fcc36086c30cde09c4b8084610ac6123c5fc80df2bf6540c0798103099e2fda0a8c3b90faa1e8439b87232efa094c16a838900ce0d541bf838d00d2072c07b831706aa1b04337827108c2158c24780df00ca08240a895f9024e2f12104c82b02df0e9caaf406184a60b541dc87d50712019c1aa837f071a01a40e580f707c2075c0e8806116ba2f1c6248c0f02560c5c376816f01e6040c61c8bfb2a62311c0d487a30f425764348868d0cde310cb9681f70be633ea0d4c6d90da2170c14884cc82df0fc4c14886c80c3019c1f081d703960b541dc87d503a20e341aa838902de03cc08d81a916da3214658812b062e0fc443a88032cf232a4251814d02460c3c27393911942046c25184e700c20824c108d9f25ba08320d4c2d507721f540e8838900ce05bc08d84b101e6075c034838d06aa0ea40b482e91766363c53f8a7d024a0d6441e88451112066c0d481ab1542120c277872d08950d6618b887105ca5a1c3738def06b237e2174c06902d20b541dc87d503a20e24033816f01e6075c1aa8c67111221c428b8b8d0dda0ba228bc87100d21c9c1d482d507721f541c4806701e60d541f081d7024a0d0429e92452bba5df4368869707e2362c6a281f705361c746c643f1862e59ca0b7c1d700d2019c1c6835505aa0ee43ea838902de0fc42fb85171b1237ac18b80fd0dda319cb3a82e48bef01a41f8816904a60b541dc87d50712019c1aa837f071a072c07b817f03ae07445d9872718ce222c41f86cd0cde17dc0c28fdf03361d1c7ee45f7815206742fb86448d9b1f541dc93072bb25df439b853d08c20d042b1812d17551916054866f1db5145e03483f102d2019c1bf81cb02fe3f3416a87d507720e240338355071a01a40eb81cb06fe05fc1f88517024a05a412980f7030a03f46c7872718ce0d04445853d107e4914bbe819d0db21b4439b8695260e)) (q (ReplayFast.packedGroup 6 0x16c48687b90f5e0f5454d438187020e34127490d8f721eec53d48ef933e1ee44c948e7818a072c06445e98d2217a2470c55509c52366397937491ab0c4c56e432f865e4ad45a5486790ce294a462c5f914b1230e28e89be912b0fec1fe8087087921ae09b8ee284430884501486190c227ca36dc6db12c5150620083fb0a81219e2fa8a5890c7117422792790e361bdc338485190a22a42252cf4d094a22d2430c9e50f7227c2428ca8f0f7228fa425ca3514b21ee452d483d952e2a4c3d98a42905b009c9a388130171201654a8a930f72290a3fdca79152a1edc54947dd952e1ebc54a47c1831a419a3a9c0491f8d1b6e2fc89828c9f527c2e945418dee16fa23fca1506c628921dec24b04ea575215dc44f002a547202dc05b057603341de8f7485770aec77943bd85763c9c02d80d71cb20ef4327854108fe447c2fec02b25b21796108821500565bac2038409009e11e449e95232baa22d445c930904f2479c45492ed2f2223f4a1e941e8a8311fc88f94cd090a11fc88f82bb0ea6556c98f447f8576016c06d8ef284370424428821a85770ff486b83fb07fa016c23f80dd057602d432780e50be610f4729804f2b7e150474d86ad14ad150602784792bc511fe2a083bd0576193c22d844f08020fec00a83ff003e17f423f84b10bca04640c89759229e1d8429c447f88fe00bc65d45e58a82005400f84b1023240aa2a0c09d057602d402d80df07fe0ff40ad890103a60714042801f08b605f422a85690042005400d8a4f14a2273c6168541030a40da1dec3fd230d0aee1fe90d7077a447c327802f00b63eec06884d70ca6396423982bb04a6145c9bb80770ab3166cb7343bd80b603547ba42bbac0224ac3fe8e5d1556204440986ef042222a445b8b2c80b7193c02d911f089e0054aa48ef3077a016c88f83fb07fa0aec36d80a5209e3dd47a688b51152435c55c90fc85770ef402d911f1ca61b6c22a845d0d5a10041fd801500360ff4b9392c305750ef62f285f300b6447c07280150ab20ef4793455980b6447c22780152a9215623d0c7070999156602d911f07f615622f2c05b223e006c22a91f485771a8415d921680b7113c1fd801500b64fdc91e85e480b7016c7934755896a313a3a9c44f07fa3c6ca898e7e80b7016c38ec3fb07fa10ec4b8405b87fa461c378897100b6260c310898080b725c4378864f0e3a02244b181590be6561412a82b12ce225b402d89688e3b005400d958b13011bc64b886e787fa0fec21c46db87f65cfa366ca4714420d5c5184107830e00c408345b98dfa16e22f2c4c90bc9193e1fd916c8bcb5d644b945bb87f600541ff801f02b64e322b8c9b7144a0da45234559a2da394c7934149824a05222a9c127064a4ab438844ab88f2126445a91e724c6558c79795f51e29039e02b80e6894b479c9f1447d84f63cba1dfc03708a2142498697f9082908269b1835706de30aa09cc15b027216040e485530ab2114c228844d003a56f4a9d84ab0ae104e60ad815902c200dc23e844d090e123498684150ab204e425f84a701e206d4ba492fb0ad61cec93a9641077e12942c882092f16077c04188c121b911f60ad803707f611f498684150ab212fc25385012be6164ca21447d803a114c23e81bf13ae12ae1df86cc88fb1194228801702b6058401b91e5286e193c2dd81c503a215a409c953b095610ac61d85df2706179435f873b24ea1e8423e84192c761bfc3fa447d88fa1bf43fa45bb88ca005c0ad815902c200dc0478053262204e4b0e80f10daa1b6c25385bb0831193e228816113ae159c0e295790271154e00b815b02b2058401b858103a6023c8eb85530ab211342288571264604e22acc037261a105438194fc8aa705640b08037002e074c04791d70b06056c2ac85550aa64794a1b805303fa193c37387a10832542492e464fb0125cb4229864e8dcf15a42b885810b06170c3d046cd87860942364c50726c91b1e28083fb097e12e49ce414b8afa239c0a546a5851e1a9234ac1b102f51a361a482672c1d19be08d8d59022d02ee05d931e8c8b41e445b45f788ea4cea2ead42f1fa6403a2b1c7dd15d5145e8a78255223d137e9ca8465082d133e6ee8dd8895f0a348a444a5886e34c2247c259155a09ec000921c88fb1bdca06871e889700a425a88d4874f10c4486438ba5d2234c2bd87472fb251a21acc6e10e4a2a921a0c10307e10cd62fd8e8286030e2c3f08327058a5e0a003c0072ed50bfe39a877e85d30d6c1b68d788523118c25c8533095e52042ab422194221ee450742098f8e49aa0fcd29b044106a625284c6833b1b94389419b824a0e8c93e41718dc21edc388416f862e03f43768379257105460938d52825f0e3cb364075866a04bc03a8162812700d404940a9825a15043de8af9063e225449888c9015104fe18d858903e61bc4171886d10e623cc4778855261217542d3821b24ee18d423e82b127ea5d1432f41019b0a028a07bc1272cf220ac419926d127202a626c86c70e2101a6b34819b107e222a033c0690772019c1f080610faa1ce40e58ca3027e117c16a81d106fe0e246cf8b37022d01a603380610faa2b941c6845125f614340ce806501ae01fc1dc87d500c21ce43d0869119462b9429e855d039601a416a81d100ce0e341aa838901522fcc5a98bbf180626ac4d48bfd17f2) (q (ReplayFast.packedGroup 6 0x71c1f789db138a319c51785e98e760dfc651824a8587050c43a8803020a291450f849f08b6113c1fd8015003e260c0e589db0a6e045caeb8b528247041402d8783024626a416187ab148a127e0eb898287870b544c1431588ba116c1d9864285c70fec1ff89208587048c0828a4700b61e0c4d481d71309048e02d82c302460f0c2a08a65299e0c5451086f324761f9c2f982e314b50c5602d81230786150453286eb058648ec3f385f314ae0b8e969861100b62a543928a1d150e27bc54683150b1217a4b228a6d093e201c43688e905c61d242d345e9943a12c400a801f023a26742adc1031fd10f0e54a87ad14f1048e16192a914b6048c1c68a7f14a5048e16192a9024605462a08a4c8247016c3d682c307fe0ff4528923b0c16188c52a89e703e6533c50b831502a2293c27396450aae048c4ca89cf06be0ec48f7415180b61eb452886e90e4a127c1e1815103aa26521e1c5890d9d05464198150858704145218a7f1469041602d81050f061ebc49987dd14fe296a082c3c700b6041454e83c3100a2a642ad8a8b058617cc2fa85e910a10b0e0828a9d00b60f0c1e38a99063e156c54586e305865d9c3a242c3820a2a7402d83c3121a0f1c54c831f0ab62a2c42588e114e21b8c1ea89dd074604b443c805b100a10041fe81ed0c2a17c443088510c4a07dc36182c304411d16402867d0d2e1a44110885103ee47022adc05b078e0f0c2ad884a8c2b20140f981f110a22514110455b8786016c1e3880507f60ff4ac743c3820a0f0c1c68a94878704141e18a948a830fec00a83ff003e283a1e1c1050786130e3108a5a8787041454e83c31522296c9698a8b157627ca1e1c60b0bd106b6310969e820b04140d689c2871b18542a041ad820a06b453f89b8870710041fe8a55258a279a0e4c84710bd06b602d87b9138905be0b786910d2e21440fb822082df07b402d880508020ff42f8885103ee07cc11088610786599c161853d054e02d40d69291067d041602d87b9078e005400f8375020a03cc1c68805121a24cc56e81c9022e53fc08c8af1145e0e7c1c189db078a156caee816e87070fec1ff816900d2145426341c980b60e34486893315ba0f1c40280f306ea1ee41fe81c913b6130c1d181132de2287c1c18a6f062659cc517812d10da21bc39d930324fa21044498ca30a7a06b41e582770441130e0798375002a007c08f8a6715e2148c517839f02d201a21c6c015003e0e3456a94cf023d0e3600a801f2f5d05be428816f00b6243449983c7100a03cc1ba87b908020ffc28a84c324ea28bc1cf83830226267c18e806902d2276c1c695370d2e29bc110812703ee23944449272870703cc1ba8015003e287c08b83132ce621b44428c6716a905be02d8933121a0f1c40287b907f60ffc263922f0e0e13446518a1f14de08841899673074207dc436927d025a276c1e29698820b04141c1874500b61ee45a6816f0f42287a0b7c05b121a24cc1e3880506ea1ee420083fb07fe0ff4189967310da05bc47796f114de13343688ca304420e8446a8861258a21445ab81f724f905be02d87b9121a24cc1fd83ff099a1344537812702dd1d1602d87b908b6113c29c874514cd0e0e0828b17169a2d643dd83830c4229943a2c5231fd50e0e2f994cf162e2d341ba805b078e295c305861507061d1c3a285231432298c53083132ce61624bc788728707401c1c18ec08f770414a678b17169a1b9c3dd4b59820a533c58b8b4d07f60ff45ac84390f770dd402d87bb14a2285c5268a5d24520c4cb3988e1132a21d4527880302a12d6608294cf162e2d341ba8b590a4629943108a4c96b32c5c1e38a3f07fa406c803839b160b094cac24105820a533c02d83c7089e0fec1fe890d12662b743d0884b0876544c03f47a188b6113c1fd83ff0f4104161ba805b0f720f1c22d844f08020fec1ff83fd020a14dc29c8b17100a24cc50f831301fa23bcb788a6f099a1b4465182210742235443092c510a207dc5828b57825a2d560e489da91ab0e8418982af11aa21bc44983ca820b016c5aa8b4d169e29fc5268105142d2d563dc83fb143e04145a9c4c914cd01ee03d8a1901fa265a5a7ca65020a28725a6c3fb09912cde37a88d8962f116c22783fb07fe14e437c84cc96031bfc46c4a8f951e4f3257fc25115f309948ea49b188ba00844d84af188020ffc8ea82ed24e92b7622d801f03020b3c0be493392661ee43d98a9c8f431e8429c4ab983a625b2556c6ff07f60ffc26342c7858e092a555ca790f7a2a4a552c2af18c92a3e5478a830f6629ea547c7bd0f6a2a6a542c40107fe1d8253fc3fb07fa188421c48e187fe0ff44704a7d8e0a170251fc3fb217d286e20083fb0dee1702507cad5299e1be4501c117099927c63d88a928e7f116c37c873e93d7016c00a801f022e047c0ea8ad50ff5275601093e0859b113c00a80ad059a02ca4e0c45d2d7126ce2278015016526c634b8250859f156c98142c5859e117401082c5049517a620083fd0bd126ae36d897a8c632c5c54345d58baa18c24d4c9a913562a0c3d58a8093571ec43db8a9c93532a6454d87ad14f5266e1be824e887f274c4df8a2b087e26624c5c2a70495256e1fd83fd0875256643b89c2928f019421d494588020ff434991ca921b243454c87bd150114be37f852e92672a6c3d78a98871b) (ReplayFast.packedGroup 6 0x7544ae435f86b2260c16989790bf61b94034830103aa25a44ae835f252a5e9a1acca7f12e107b602d80690f62260c4c081ed0c4225c2198c069065f1f844c042d392c60cbc4c0806905a61f844b886250d850cbe4b1806908ba100401083fd13024b143f08381065d01a603489810662005400d871d011e1bc4310898280d30cc400a801b0e3a023c03489850f5201943708359087e0c8c37385f303f112de306843886b30cc41ac8962893f437487085cb21950eae1fd83fd0d6a10e21acc32306b20eac3848069078e1fbc18c833113020abc4b3894513561c740328021003e005400d9643130a5d6c0b843598e1225b437885f3130a01a44c08359096e259a1d5c331002a006c38e8069011e26041fd83fd0fd210e42f9843f12da01a44c283231302257c1ba87a90dc21c3c49c928f0fa6577c4c343598f52260c4c286e10662258c191870f125a4b844c08021002a006c00f87d50fd2261cb21822112c2127c1d5896b047e25941ac837b12bd0d6637083230e1e24bc482835912bd12de3d48021002a006c00f82af12da1f543f487e5130e590c4c183af06461b84388892d25c20884b318961093f14f429f838d12e911fe1fd83ff0e0e131a21fc33112c50fc601794ec87df47341284317862e1b321e1c40107f629f21e0c3292ae10ede20083ff25fd0c5e18b847e87670f047774399952629b44ce8a1d07322992198c331130104f622d83ff08aa0ff427184e7027a15b21ccc1030aa50e361ff83fd027a13aa1c4c3250e210dfe192831d14890d064c9899f132226341ae91b086630cc437843338d0657da198c62512e104160828067148d048e033812315390c6620083fd03e207cc4b391cd12f50c5e1b7835d14250c56323868c85fb09c444842e784da593a171c317258d0b3e1ba82fc859b015c7a542c58f523b3a15ec02f081108863d68b38833b0c940ce420d80724dfa103c2c12ec507ee23295a483db1bd42b141cf895235fa0e3c489187506b61dc978a80cf1d04033417f802652da0b7c3a12ac902e601380b881fb00ac679408b842a2f92040c489244101e624084f680ef0fd4bbf4069930a019e082845b089e019c03480771476290c0408537299e01e2040c3390e4228d203cca151486005400f899300f228dc08e851d0206408203cc1ad146901de034810500ce150451b845b089e26dc29c8523157226dc51b8015003e264c08c84b680d3019c22d844f00d215040eb853900ee01e4091898680f30f641aa801f0a8207540eb81cf0666006c4708141061e07b4040896b299e01e2040c45d00420dfcb17955680f3007c00a811908b605f403c89cb131e26bc50c816901fe0b9a03cc01f002a046422780ad08b605f403c807b0102148c4cb89d1062e04941f883a923dd0206040816912c101e64dd89a513120ea418b812523de0d0203bc01f002a075408c844f03ae02b422d81cf02fa15cc43b82c280d3019c091845b07fe11541fe806906160ee41db83b3062a0f645418a3313be15b437d84eb144629cc1b197f280d301a4033833307de022c03b806706fe01a4091845d0042094413392a900f2297203bc06700d226cc1c680770246117422d844f0042093c2f4853713922a0c4ff8521040d022e034806706660fbc22d844f011614dc22e80211336117422786771366048c54b8067003e0e644f5930314361cfcb6089fb13862a1cbe2865903f5022e034806706660fbc22d844f06fe0e2429b89eb0e7e05fc07e808b003e116c0c08a79143a28b40b789c28117005400d81c7039658f4313808a82ff0ccc51f8aeb10c61bdc4e18b4f150e5f1481685a3205d05be53292a713b103f61fd83fd0876295a034c123058a2a5c1ed8067066601a49168c7480d311744ea82bd1636048c1628a9707c6116c00f91d5260606d40be406780b601a43db8123020a019c4028a4b147603f439d93032aae0b3c65185550d2227341108a3910a20eb409681f702de05fc55c899282ff0c94a7d416f87f60ff4032843b109503f602d80690f6e04140338a3b01fa07344b640fd80ce01a400f845b030604144e68a250e4e0fec4db8571154205a4444888b10e220fc0bf85150a4628dc07e899305c62854264831901e659ca07ec3a902460414525805b100a04940b7829a80cf016c03487b70246116c01080150036007c161820d13521fecb2183b900ce072c0e889f713a605f44cc837b01fa28ac39383a918ce10fc444853d05365df4aee869714ea07dc503420d80b61edc161845b003e073c0eb81d502fa26044b0898712ba083407e896a841b04941dc89810e4e0da41d48aa1041a222429e829b2efa577434b897b03ee259a161c9bf03ae257a07ec5e923a901a6091810508ba00845228a9b077201a419380fd0712266c1f740fd820a291402d83c3093e1fea034c105148a287c376806907c6271416683790786271450f812315360414522805b0ff627ac0e781d515ba276c4cf91d510ee0c5c07e8a2f0a2a05a4b454069943e01a41bc89c480d304145228a1f093e0b0c034899f07e203f44e2406980b61fec53d8105148a048c54d83b908b6113c00a801f066207440e383ef13b605f44e28537015a14842f48a2f075205a404080f300d117a622e80210bd10b0e02d8105148a048c54d849f0ff60ee422e802110da2214161899f0662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113c89d801f002a04743a08fe921b212d4a54857b0a4903de034845d004203dc3e395e704960b4e336929281ef006c0348895166e03dc31890dc858327244e287b3136d0a1621f8a96845714843f9805a8443045c264420780d2075c08241d5a39a092a0b8c2c104950546370831f2aaa1c3a089c45d0042579c12540f78dfa236200dca570226054407b801b0f9a2cdc082401b82a2044c52b80f7146a294452c87bd063e016c3e38a5b003607540b88939251e081c4e795db06aa0dbc9808a16840f05440898a5701ee006c0e2806883ab296452d8a35063e29443de8a4d0a3a109c496893724da238c5268a5100d20ffc1fe857d0a7a138c5279683038a273a00dca59146a29443de805b0f8e296c01080150036007c4ca81d5149a0b3c61641d5946a294452c87bd00b61f1c52d840107fe07541b7835d142e289c383927483ab294452c8a350f7a016c3e38a5b0dc226541c48939251e24d442a831f00d210041ff93ed23620f3c4e78a05073e4c74513820724ea08fc38181d481ef28d45288a5d0f6a016c1108a590fde0c7c11580f714a229743da805b08b610041ff845507fa0a1452696f10ace293c29f875b228d0a1618f87b5084e24e494795de8457294452e822104560a141aa845b089e008400a801b003e30b4299836d06e20d6c50b89f5144e1c0433682fe850b0d5401080150036007c9808c2d06da285a115ca59063e294452e87b501ef265411586ff14ba29441fd83ff027a133452780f30a7e03da115c99514b229745288a4d2cfa04f44968a4f24da14fcbc642218f6a016c3ec8a5b04420d541b78d21142d08863da805b0fb2296c1108953251e2534482872523ba2934af0831b063a279c4ca86232c750886b3282210a7a14fc4e7838d149d044e0348113045607444ca8015003e236437f8701149a04742ad8a168457044c0a88a5114ba295c3f0805b0f6247e452c411394b6019c08987d514ad044e52d80670f5205440348a5d0226279c09e8a4f050a29541698a59118a1b84386892d25c208ac0e589ce850b04f452d8067050a0b4e3f28a56850b29745288a4f0a7e296c39280670f5229643f58323128a05c4502892d075e0a12089ca5b14ba019c0a88a51041e295c3f28383027a296437080670f52293c29f82d3129e24c446481710e1a350c1c482fb10ce285c4ca8d9b2cb2044c52642d38e4a019c3d48069066608ac3c48a05139e19f4103415182a2295a115c3b10a92598a0eaca5913ce294c2fd89f5066a437450289450c5905460a889e707060c6452c81d50f521fa43ef87d3146a296c52e831f0e4a0b4c199822b140907560a889e7063229641c1805b00ce296c0ea819d14a6219c51a86e3063e1ecc52e91d92bce23644e78a0509a20e8c0fb8a4f025a21e218cc7e324650b4e03387a90dc231044a7422b874a1c9403387a900d20ffc1fe96650f1614f433e84e3040e293c2a489ce82a301a40a88a5904560b4c18c8a5b0fbe016c1ac81d714690d663d982af14ba579c502431982a2296452986e307fe0ff403387a90fd21f4cb408a3514ba24b4157872511e64b845029665128a14f452a84e30b12419452784d5100d0b4e0ea8a5b00ce1fa451a82af056228144fa89450cd229541e185f91836285a115c15114b20c8c11581d514b6019c37087a90fd21f4c51a8a5d074a1c4449c928f079a0dcc1b789f5142e19a41e141d58dfa0752115c15114b2294c11582d30662296a169c3230042005400d801f00ce1ea43f487d32d0228d452e8939074a4a3c169422b82a2296452985fb0dc60c8c01080150036007c3898939251e08ac52d80670f521fa43e98a3514ba0e94169c3cd06ea30b2115c15114b2293452985fb0fbe016c0ce8a350f662974af3822b140906760eb806882a3005400f87e30a82533c0a88067142e296c973811d0ab62652034c98106b206740348970833b0e040ce406993020fec1fe84390876019431285f3096e260c4b982d312c61b940348319055e087a09fc9c506da287a034c0691302236438095e70f060fec1fe84390c1a18942f9958f096e1d045008a0b141227844d6836d027d0b4e25b82d31292016a169c069033a1f7c4c0419d833a25b401080150036007cb2182d300d213ac3de835e85a70b4c02d452f80b61d649ba42d380d20b4c3ac876526e9075620083fb03a914865558a42896f06744b642d385a6008400f80150036590c25b84eb00b601a427bc40107fe1d6a275c19d12da01a43da88d9130d12de0ce896d00d21d9c37a805b0f7a260a169c19d00d2008400a801b003e0b4c0b294d312da257cb2184b712d20c4c1b693750dbe1bfc9e88972896f01a4197c40107fe1c0436e42d3833a01a401080150036007c0ef94ab12d625b44af964306b62ab48a2897283db005400f89bb023221da0cec069065e01a40ce86ff11b2261c0f682d312ed10fe4f88a78870301a4198c3fb07fe14ba169c06907f60ffc297819d833a25ca0d6d26d23b506761698069033a06b4198898086bf1bd44c143318cfa01a4397820f08020ffc34886dd12f61bf437a87010db625e44c18969261223e4af6419d930e2604034840107f6067437e81d58cce17020cec33103da25dc1ac898305a60fec1fe897912e217ec1af8967033a4a7425b897a833b0d644c182d312f217ec479892d033a) (ReplayFast.packedGroup 6 0xcd40ce80d908b6113c29b83fb002a007c110845b089e14dc23f405b81b22a52010c06903ae019c03080f70be6044c1dc80d908b61fec010818100b60c9c03d8a6914ce297c4dd86e10e1a24bc49b890511c62adc2be8a290a7a1cec1be94a506a603b47cd407b80c2036422d844f0a6205a409e81812042270c07f899c80b7044c0b480d900b60d5409e845b089e14c4034801f039605f48ea8123204201ec4c48103135d016e0b4813d00ce036403087fb00b6116c2278531078e01a41f3900700f6067a0e8c065073105a60e880688043019c06c806102261fec02d845b00d21174010801f02d107b65348a9913ba26844e3812503ab03fcaf2416983960f9c0be9388824729a44dd83691451019e08980d90fa2019c5348069040e074429a813d02d1018607b811301b201a422d87d500c20b5403384c300ce17cc06c845d089e006c54c86250c2e19e43608697024506060c08a69138e147c5404181af8a230c4dd41699342271c54080ff1d11044e0ce811282931a6c813412393e629a450889fd0dca376a089c01b00d20ccc1fe845b01b2113c29883fb003e005408c843b02460f1c034845b003e035c1f381cb02fa21dc0f682c302264de209ec015003e0462089c9c90a86271a07bc6e70035036600d806907f60ff4baf811300360fec00a83ff003e03dc69286ff066a03642668117065e1d64a6740d980d203dc0898d2506b2037400d86ff01b214bc5478d25066a1bfc22e83fb002a0ffc22a801f0f520a1409e86c50d82183435384cd0602045a09ec45d089e100422a913a81ef006c03483fb07fa0c8c08980d901ee006c034845b07f6115400f83fd087616ec556813d01a2159cb188a5f137e266403f80ff02fa4064a308f4881ef006c0348015003e03dc1d58169010a0524a7f81719fd24364a5e8ee6829303dc00d8069075605a4042840107fe1d6c0a4416980d20fec1fe81690879052608980d908b6007c00d80f707560bfc0c0813f07f600541fe8aad023221dc0a4843a82d31aecb8e40f78226036400d80f706e61d8c0b440f780d2116c00f818102fa1cd40e580f7045505a600d80d9022601a4b8e816900ff16ec03f416980d20214043814980ca26244d38321137e2724556813d137626f429f8127159e4a148ed41138036005400f833502261c04198828302920e3c0a7c11905ed052600d80d9022605240a7801f066a005419881192556113c059845b107a016c0b4832f0e6a1d640c0895882d3044c00f801b066a00541988119255603640a4814f107a13dc02d414f803e0cd400a833102324aac380806908b61f7c53f805b058207e417b8385030207340b881690f66267c0a78a2e82d328cc4d1814f82d203fc7e6413f827e01a20a4c113003e006c19a80150662046495589b7132628dc07f8fe8827f189444a411380360cd41fd8015003e0ff40ce8113022e04fc39a981f137626bc4db89890de60e8c18982e3020621d4401895b00ca05240a789a50aae26f209fc3fb003e005408b981f02261cd4391819d027e0fec00d801f002a045cc0f807b02261cd4391819d01b201a43ef8a7f00b607e40ea81cd02e107560ea8a45142a28944c986e506c22a84b3a82e283ab0f345c981d50f66288c57a89a283ab287c51786f305ca59d4550417193b627343d989de827f01ec0348a2d143a290c1748a650de60c4c172886d110a2a840e689d88227006c1fd83fd0876067406c80f703aa016c41e82c1022604fc00d806908b6113c00a8455003e021408b81710cda02cc1c8866310ed05c600f8015003601a40428117033a036407b81d500b60b04208817083f329ac53387b3146d075609f801b00d2100400a83ff003e1f7c9ba875b0dfe1d9408f895b1386035c43b4113827e036400d845d0802008422a83fd01ee044c02d87df03aa1a8c125838706a60c249ba85f10dfa01a41fd83fd087210ec043862883ab10041ff83bb0eb60d4a089c0f7033a0364034845d004220f408982d1058d044e06c80f7033a20f416087a9027e006c08989c107760d4c9bb80150f5201a400f841103a6047c0b8c07b1fd1044e034823f0cda044a09fc06908b6007c0e6817c82270b4c360860d169503de37a937481b3005406c801b01ee01a404382fb089e044c034845d004205c2089c0b32e3903de59b80d905f604fc08980f708ba100401083fd03aa18a209fc40107f65e7a089c11301b30bec034845d08b6113c01080d90f8e579c1688b010d8204fc15d877d06be14ca09fc06905a226c41c3827281b30e0c1c087c50f961ea417d80f70be61cbc197801b00d20fec1fe838d0dbe1bfc21d8085010e036415480d704e503660328015003e047c03490b1027e33540fc807b1ff6394c06c8ebe83f307e44d343cd874626bc1ad8a1287470db41ab89b4827f04fc522438d8f920bec397832f0036116c22783fb002a0ffc00f877f0a660cd4501438389ee0e0659b82fb01ee1cbc00d806908ba100401083fd06b2021c1c08387150a1ddc37e83ef0c510e06397845d080200841fe87790efa1bfc37e8629239a09446928add23a90ba61748a4286e701a41fd83fd01ba10ea1afcadd27110bee58082fa86b3256c00d433580d20cce1fd83fd06450bee00d806907f60ff417d8323810a10ea18cc8db0f850bee397832f0ec6016c200845d08aa)) (q (ReplayFast.packedGroup 6 0x5490540af802a02ba22ac0152a41113e00a8dc0887f005499e4427802a54f2208c0151e2d100600a935c87ff0054a8d43fd802a1cc21fdc0152b99080e00a820287df005432843e9802a47fa1e7c01524190f3600a9306878700544ab43bf802a1182011c01500450ee61a2829d04990ede00a864100a2124490582a1276a05dc9a685970d421a9c35583c50ac205a21d5c77103fd0e963ba83a3960a3e1c1cfc8b712790e669089150872b0054a5a43918b8a52421c6c92329750e2635983e8870f49ecae34383896a32ea1c0c4bf0b6a33320f2c64708e60fd449e96e7116e166c00681e50cf10dfe13d95d486fb0fd4279809b116e22d441b887b115250cca41872b07521cb42c68373a85a18fa1afc195096a149a1acc2750b8a5cb21a0c74b0af6242c432433388e60ccc24c43358b465e1424c4333916e22d446992e90a5614a442c8660804306940104331adee1d2c2bd890a865f604c1274323896222ea18fc19511750c5e27785750a51099635a94ae818f099406343138c8e364215dc0150c8211b490586a9092252d415d93a30bae2cd4a5795d10c910a0e00a82832a364752180c10910550a6e2cd8f4119be0eb4a9185cd009256fc49e88b925da22f43ff80f70502086442d80710536180217fc21901ed086ea9181f724d204d4190821a85f706ac42288c909b10bce27791190aea1912174c4732dce32ec49e96012a4649a42c486ef117207cc976885306425b12161c02b05850b96280948480f301e445842e387920ae2169d6e719761bbca6042d18e8e1efa167d7932dcd0b1e1088b2c858711cc49e875308e624f493496e71976548c45a88b90dde12d42c488a925da169cb0496c511e2049c190905a835b11cc49e96e71976548c45a88b90dde16240f988a925da169ca6097232d8a23a409381ac8583065c9ef42bb802a190424884692ab252fa142c75729610a0e24683e484a30054074803d004508ae323825084430344553421fa1be3b9cc0b90e0843b049c29f84da84171da48e78253280d081ea37930c840b0694241818d23d107e6b9c84a308ca105c01e84ca83e31c0c9d541ed819a49220e8c4b1214d067ead483852db506763d787b3168d066e00a9557296a4c0a0c0c015040a082c0114169802a4f24bfd87a282a30c740cd891e829f33dc67e85850d8901fe239807f127904fe04b8b2b2c7104f669d85a31c91048e28083be820b53743fa40f799be51d4ae2812d01b30eb443e4069af92449c033c217214901861f387f480b73bec783401b8c6a234432e4015947e01a400a8359010e006a010c5752d4d005600a83350035005600a80d907fe0ff407b8021020a016c030871526ea138c3c885830fe1018600a80d901ee0084082805b0e2a26744f78a4314da019c03081f3151a184400d406788020ffc1d2839f152e49d45164061824e0c8407b85f3109a2154033821c80b703dc2f9801500c20364010810508020ff43f68629239a016c51e8a8b151227a450482af0dc207c4033821e80b70ff4200801501b2008408287ed01ee018431491cd0be6016c37489ef148628345528a92820751747db407f915a1082033c3fd00360fec4a3405b802a016a00fc3751131005607b80150c42006a00ac3fb07fa006c21c80d9004204141ff83fd002a040c03387d309c6006c19a80d9004204143d480690b0a07340f6812301b2008408287a903da007c4dd89bd12a2269200fc3fb00360ff421d845b003e05f403480d700fd048e5258a9b14d6272416789a280cf036401081050d5e006c08180150d761ad4306813f00cd0476015813480cf008406c81050fde529422d844f0a620ff448984d7003601a41fd83ff0876138c0428067023a12647b488bd1232008406c81050fde52943c183fd0246461496b9112824722d445491e7003601a404280650042013c8f59563083e108413a83ad025a07dc1a0837f29f504768ca8fb7230646a488d919d009e60b2089c4b51fd1040e00a80d90042041435d86b508b60364227853909ae006c010810500d20fec1fe85830302044c081843b222a035c179411388b60ffc22a83fd0ad224040ee4103803601a41fd83fd034210ec7d8911501ae5f1c255407b8932417c65d401580360cd41fd801507fe007c03d84c729fe132203dc0d90042041403d85850fdd01ee06c8021020a116c22787d30a6d018607b80610c2e006a030c0f707f60ffc0308703099a040c079807b01b22a5401081050f520fec1fe801b0fea2a4c19a88e108761b844ce8a6d00ca154a081c0f701b2008408287ed00f7186c00d406181b2008408280f708020ffc00d861f0c36181c3fa87ed066a23840308705076e49d4391806715260f0c32980f701b2006c30f85f3004204143d4807b13ca278c1ae815080f71b841e186530e0a036400d833501ee17cc01081050f52005400f967f125e24143a88355029d019e06c8021020a1ea45238a69134227cc54c8a71152228c418f86e50712049c0f988c680c30364010810501ee006c30d87f50fda0cd4470806108020ffc93a86df0f520fec1fe81d10875018600f801b066a005408e806101b2008400d839501b2008408280f70c361fd42b987ed0b36019c06c8021020a0ff4ae3849708f611d46dd914280cf22dc44f840900623f8a030c02101b20c5a010c0210036) (q (ReplayFast.packedGroup 6 0x9ac233940b0ade166c12982f9042e01c4191c15105710be672a8661294e1d3c723426b846a10f472485bd099e085c67f86c500e21f8c3f293d4825304a417c826b28ba0c8c7b542f982060c8c094826b002e035c17c825308e6517420185bd0a820ddc49e8335155e22dc2919786864704a4b5a810304d604a400b951302b6035c226845308e60c8c2b981db0342556cab14323880616f402795bf08e6125cb5388b50342076c0ec82892ca64d0c59d426ba97204a6b838017083a09ac094832301b614c48744323ac02135c2018e611c463a3c05d85251d2104a61359707002e10748d9812901b614c2094c01704d65c1c8d98e8d080603cc26b81290a4a46d2135d707002e100c20e843d08e6040c19180db04d614c4554914b031e414472a924d0ea60e4688c90ee8647040cb8383232c0216ea191c1032e0e005cb00822f809e100c20e843d0b7a08d472a8e450b46575403f8dd919f20abc2e286c51b721f9467f4103a1ba005e01c950f002e437a02ac4d71f6d005e02a803908e6194c081969102b6035c11786b104d608b49dd96bd2966005c020980f03c653fc08b85c10ae6348424b8629072222d2117c22f020601542398e3701ae0be40ad803923fa024ca898453089a479cb2985a723d6562c306924d04ea0c8a2d3d1e72ca6558c35785698342513a191c01915fe1a9a117c653045e0b3e26b8f68845f040ca89844d2d2201549b48f9682bb53d4117972a82070154a3b815d0ad2040c02a82cf1c8a015433e85f304364272167ce4d0cfa049c85f415d8ad2040c02a82cf0ca6057426b8f7a82bb00e47bc9085019a5fbcbce9059263647f40ae910b002e440c08c818f06450b3e2b481030ca601542398499116e234c97485a70b520b3c2ddc4d71c410b3e01c8e1f1cea0334bf78575263647f40ae80171cd60b3c08c45a9af3a38622d3c5690206015433e80392a4617140938f650c9a0a842489085019a031435380ab00322bfa167c4b105f5049e2398499116a22a4b04952311724bb445b889f00565b149348127042a0b3a2b4c1030ca6015433e841a8a4b19f4329841b8a4a4302081c0550206436420d90a089fb5a6c88c441b88e6126445b88b523ce22a439585c50072119c2b782530836558c0d092e911a6013ca5384fd2162436c2ba94bb05f64124258946289fb249c871441ba5d251e4a35838a85f71d3cbec93c682075fc47b4405580aa040c17d951308da46a217dc10300aa13f4b838e96820700e42d3841b2a2611b417d80550ad216a408180bb2235040ea89846d020516a688780bb1f3d15a6236857088370bec02a84fd2e0e39e473384d70176389217dc05509fa5a44b838e8480ab5fd417d865309fa15a402a80cd09ae48f473d844d2e564d4c11782272935015617d8f73215600e417d84fd08e6126445e88b52632479c4549563112e06842698e572a26056c06b82f92e9e07640ed8253078e0ae410793bb002e015408b93292d66106c2c3456989fa0becb488e8685f700e42d384fd0ad216a4329803907ea571c1c388bd26320bec2dd9085019a135c71d80ab20b25cacb7a85cb84a6250a2ddcf612b8e22dc97483f5070e5db42e5456989fa16a431a865308e60fd4ae388b50b763dac84284d70ad239ccb8f94f722dd16eeae388b523ce4c7c85145a9ad225fc4a7080db1d0215bc12986352b8e22dc45a92e923ce197c3a7857d263e529c881457da94e387227ec0390b4e13f2294c573280113f62dd857d2e0e17cc27e852909ae431a294c5f32e0e15f42dd84fd0a52447210dc02b009211cc24c95d52dce32ec10d88b510b25a9a294cf730bfa431a27ec03907ea175c05a9085019a135c05582531ce24abc37484fd070e1d3c294906689fb548c2e795c7116e15a404d80770b5213ec27e88808baf0fd40798129070e571c45a91e7116e175c7bd80992ac6152403b81a120b213b492545d787ea0e1cae388b523ce22dc9748635278e4c7c2e5cf891ff23d5a094c4732b8e22d4454960911724bb445b889f0b963df47cc802b080e1024b6292690dde30d409382150251172eae388b523ce51542a491088b775384bf880db21c216ec88a95c7116a479c98f8f6a8b7715f487095c7116a479c2b78253255e538406d97f10e9e529c881931f1ec5169e06d94588b13571c45a91e7263e3e7c1618fbe8afb5c1c86f45678ace548a2b8c4d722d115a67ac84d720e9159e015847324d207cc16945638a0e0c522b0c64704ce22922adc23b1ed112ee246850108d60fec32584bb2b5d155e32094ac8aa719341fd41ad805606b49344549817600ac293454380623fa20c1c77504e25c3c012880e80e7558c8f581a104ea01cc0c145419ee251748624531880658342de843d163914be75a8f488a573ad47b24529870e3fe48224527809e571c45a95d523ce086cab1452589ae393c85185fd1ed5136e24683fd09b5148632382e689ef1024278c59b09d50afe13382be89d711b4323920889b7123490383be89a31d04900420d841a5a8c9d444c78e8614a2261c09b228112de7ad887a8957050c1064483891a0fba23fc2632af5107e2bd8c1485f718d4027809908e60fd4ae383872baa40cc45b88b504fe01dc8f388a909e2558c20f812d05f5005600a941288f700549ce4075802a01d2230c01528fd117600a8ca688b7) (ReplayFast.packedGroup 6 0x22d48558837098622a4a4194330c66068419e92191ec2013caa295d50e560d6485240cf83ee0934063833f0076033c01d84731c8a570401490ab26aa09bc4518f60867f0934010909c849b031c0fb824d067e41241fa837721be3da41c395ff21c10dde49e88b707ea11cc2618633116a22a42f992052a8a571439582750b8a436cb9690e0867f500c71a9403127a22d445488b7106e17cc23983f50986520ca19863303420cf472a83871cae486470c95452b8a1cac1ac8e50849b031c0fb80212972500c19f8e350076500c49e88b523ce22dc41b847307ea130ca198633067a09a4a5b824d019a09d48f58e1884df0fd4027826e867f500c72440c7818e4282137c64704d251920a9c1032219031e0108153018e41140f68f50818f054c0fb802104de031c19f434182b24efcb7a40c788ce0fd47b480cd246a031c86f838721c10cfe1fa833f1f2e45a4aff838722d50cfe0c480e309e60fd472490c51eca01240148387019a548c86385c50c9a124498d82a10d4e006457f883884df054c010833f007609bc7b4433fa97210740818e771f3a08d421e97c92a21054e0a99048866706543a793c708920cca19ac6370c9d0a261448e4082a707dc1cf8153009e0dfc23983f5106e130ca19872d05f222d449e415383125514279804f06fe11cc1fa815285f3479c45491eb0e5609dc2c685d311ee21fa0a9c4992baa22dc45a827704f2234c41b84c31152520ca1986390c6e1cac44b85d311ea23ec44388cd067e054cb0c42c382064372137c0cd296d067e23980311dbe038c027809b07ea067a010c02121b1067e49e95d52dce32ec45b88b504ee167c42c800d23ce22a4b5388272976225c46781528043067c239802100560e0c0fbc0171fd10086239875500410796ab191eb0e56225c1d681f7025a06acad988448043005c0f28fd70042005c297402187ea005c0108e291fda00cc13796251fc509be1c38ff309e6063c1a083891fe9079600b8e290066035c13781e51f9909be32984d71e7d079600b8fe123fa0fd41c384f308e63f8c3a7818f04ae0cd4199419f84de420c13790e9033e09bc17c82c301c6026c024802b1ed620a4236826903c90be6b0082c3035a0bce071802b0436609c0d28e1b01fe0ed2161c017204109be0cf802b08e60b0c1c180171f9a005c813846d04de14bc01580212dd6327c204859b29320bccae08ff285e7166c2bd847307ea0e7c26186330cea1adc35c903a8587067c0328403002e107416184c908760bcc25a818918650bce0328403002e409cb00810320490b0e01584730706005c7e6426b802e040c7ff421b809e0e320cfc19f01ae00cc10d84730eaa005ca5c9026843752dc8ca419f9c9e11cc3aa813d802e38a2067c0d7296d005e00b846b0072552c00b821b2d86033c09e910680c700e49a493512ca203a428396f3247e11ac01c93eb01da07140e68117033e505ca728023060a018a10dc0cf002e00e49fc93491ef6033c01c801727f24174067826b027a0bcc10d82c285e700e400b93f92de6094c235858125f65ba425d8741255e4442161c0cf0072005c9fc90a48437069466f413d819e00e400b934927f23dec00b96f304d6094c09e9215019e152410d413d819e005c01c93eb27f2397a067c017027a5b0c06790be827b04f400b803926923da209ec13d0092033c00b8473083a09ac49e95d5116e22d413d92e923ce22a4ab196090342134c03296f304a60b0c93084c1285211042cd83810b5a19843a093d90fed0b0e82290c710ba4fc4861413d88e6005c09e80cf05865bcc129803927d64d247128e1f098250a424c859b116e4ba4330857d0e821d2429a85851c4d0b0e00b80cf009e575413d8473093222d48f39563034222a444b84d327d60b0c1448e5085875ba414dd3f11cf50a260d28e3c84d704f486f40cf81e6005c28a80cf02ff00ac0248473127a49a465d96e7116a22e410a86ef11524bb4b0490b51df1033e06793eb002d033e09e8017247e033c2358e19017624f472b88b50c9a479c1fd95631ca206840d293511c6904f6c0680168207005c06580cd210a20a4081813d2b8e22dc41b8fe5208a42b4134864702fe13cc0c79385286104f641488a3218d040e3298017058620a48428102825309a4323817f2fc5040e7148e35020e391a065c0cb1f2e194c1618e208197032c08180bb2139040e3298473020642b48638fe52d523fe486490450af60df424e41038c8e09a404c846d08e60fd48638fe50d525254a4b81950b5616c426d82f32185032e06586530585032e06580bb1c89032e7148e5729521aa477a98271ca1005e00b812904d614ac2339590802f032cbf8801704d63ec2065c1292182005e081826b0252005cb8380cb2d22119c20e940b0b3604f4bf88f60827b5fc47b8893d116e4ba445e87ff263215bc12986610e9e15f410b8601057246c415940cb827a427449e88bd26323d9406580392e565bd42e580aa827b3d9484e841d087a08d42de80cd163a2b4c10b813c84d7436413581032e0e04a400b97f52d22013cadf8cdf2b8a01fc0d082750b8a544c0ad80d7089a114c0ed81d905121a84863426bafea040cb838129002e10741358e45213a119c14d940a84d7013c20e893d28ea571403f88b7117a22d445c82770b8a4c648f392ed2ac604b40d092e901e6)))) (q (q (ReplayFast.packedGroup 6 0xdfc87040ef804200c4283856f282e013c23995d5093209d445a934d23ce0d4405b81a102fa03bc86e83811b561b7207ac4ef0aea242c88c40499eca52a479f4031806200848428f68806300c402780db04c2573c055845300260ef2018c0310092013cadf801708e603d407c90c72eae3fca07cc0f50092013c018807f0b8a575413a8cdf034224f445a85f30ca603e4292951301ae113422996530d4e1b143ea87d303bd03e6065804f00fe1714aea8275127a22d42f98653004211cc07c97571c92544c06b8ff90c9a113485696530d4e1d3c0ca86c50f8e2ad207cc01708e63f942a18ede81eb00c402480cb009e56fcb4880f901ea395a07cd6911c9d03d6233893d116e234c01080171c523fe41ff8e471ca21d3c0ca83168197013c03f85cd127a22e497695bf002e032c7f0802905fe47ea065c04f00fe1734a3a893d11724bb445e931919be04b400b82172806061c038856f04a60c8a024c049214101ce1a880728093032c0188021009e005c1bf81030ade094c07a90eb1fe601247fc90ba81eb119c49e88b51152225c8f39563025a548c02795d504f209dc45c92ed06fe008400b83f501ea3fac1ff802921ca40442a28b07042a0cd207ac0210ade094c49e88b523ce22a444b9523009e575413b88b925da22dc97488d306fe02640b2801707ea3fe40f285752c5a135431b86390ba623d43fc8127005203e409a800d01ea22ea093cfe3120e1d3c17d86ef0cc1040e027837f00ca194c01080170836049c7fc81028197032c09e96911c8904f685180171fc2427472294a92df2544c852844d08a2314a065c0cb2d2200c474080210ade094cb488ff9027a012473640cba1b211cc0188499116e227c01080171ff2032c081cfe5215a095c02440cba9523fa2024c473093222dc974804f06fe0cca018c0310196012408195c1225a5464010803101960124081824d036a5bfc9a54103802e48140c3803b2a1e43ea024c0cb0062013c00b810302a6544cb48804882a756fc7344103a40a43eca5c8e56819700c406581032a32446a081d519009e0dfc87d40e3a3ce22a40f240cb8196005c23980e302a6443c80081032249054e851806508e6054c135810380560e0a071c0cb006202d4071858921f5038e05d80cb00ca00c405a801703ee43aa065c031019600ecb4882c3009e54641bf8e968197005c06582892a260126a5c844d08a20122065c031009e005c065837f1d2e40f48db917b2a2652a42268451304e314c8dd40cb809e02d400b94b906fe3a440658e94806300c4081829b0076038ca8790a881c7005ca8780e28537019410d8021002e11b422a8187049b11cc851909d214a1d4c88c4187ac02500c7f2410382065a44a8c8e54820700c432683130be6013c10d893d2a26035cae2807f116a113413a85c523ce594c35395630d8a1f543e997b88063061c018810322d219f42b3410380ca543c01290dd02061aa414d90c0806300c401d9691049a0b0ea878e66849b008401896910076119c33e8099002e11cc1fa8ff907fe543c8a58e931d1e38cc0ca8575223213bc45b88b5109e234c26382f8806300c42369169002e11cc24c88b7113e5d4a024d001224a443ca54982718a644a2018c021016a11cca898049049a00c47fc83ff05860a6c3548cbb096a3a32161ce8f22963a4c25a831e8537543c27580130b362cc420482751ea50a267328e610206399a126ce79058639ca0fbc0cb21b9012600b8e2d1c66032c7184021804211aca9c80492141067e01f94ea81c7500c7f840c788825aba037c3951f650126824819f004201bc9f380e3002e031c79f80e3033e031c2398499116a22a4b0484d30092479c010801706fe558c42e81a11fe64fc47f6419f804201bc9f38473093222d445491e727d6067c70b804f06fe558c44b8e430342134c9f88288833f4fac9f38e1908e6126445a88a923ce013c1bf9563112e52ec0d084d31cae4fc4728406f81c6067c0fb804908e6126445c92ed0ca60aa482284d700563d44037837f0bc907de0cf802127d638d20cfc0e30042145400b819f018e05fe0bf8fe4833f026c23980e3093222d4329802127d60aa400b83f51c52067c70c934926be033426b800f1cea4c6c27c96391cf5067e2398499116a22a48f3804f06fe558c44b94bb0342134c0cf829b1ce9067e027837f033d038e07190892a32038c84480e303ee411210dd1692c023952071c0e3030f546486f40e385520cf42b8833d049a00848b493eb08d6038c7b880bb05e643ec2a990ee81c700c40718e2501763a5c32683fb1d26069410d98272d4e061c2038579229612c47bf8e98867b0084b5883131eca07de010893d25f207da189c2692a1e004c32384a484df191cb24831283ef543c009802504d2191c0fb424d8552005c126826f09ae4052137c0212d62093600b8f3f002e3fc43238021002e543c13480250026092c13a91eb103e227c7f281f7901e060c87a41f58cf21dac3614021804243620f3c48315850516ae08526818f00a402480e3013611cc1fa80c6819f1234200864d065d031e49e93ef116e22d445c9523001a22a4976960900da05142c781f501360fd40f38827119623f42e9863500ee41a427d84d880430084a2b80c68043008485f40c7849a410412680c70be607dc23983f5019e42a449e8387116e) (ReplayFast.packedGroup 6 0x4374075808f017200c486c90db0bda582c04ad049249a3fa2047c41d012a393486c81d1045a00dc21b80dd011e5f4ca1b90e11fd200b484a83d7216102562318e4d21b600dc21b930d0b02105404a943709725bc40df940d0f3615aa075c01f0552437423981ad0172436488c97cb105902e686e801f055202e44168813285603ac86f95a712aa3fa40c890b081d7094c01382a9028a096c87090b1051e5b3407581851fd106b60d681d1012e0fd472690d9086e023c2ba84ef272643820d6c1ad03a33934a8190de835b06b412d8e4d216208b401b843701ba51f20d6c4631c9a4e9c21b808f1baa3fa4870859b2b3255fa0c3d0bf003e43740d681870ab605747b441ada912437a0aec0d504b6057485841878ab64a347b494c321c105f60528f6882bb0f8c9668fee829f03540699241051a006416e80c501820f8cb7781b12955031e239893d24d2250409a88b5030a479c3d3408f806e3aea03cc1851829007e850801f018d01de172889b161606e427340558f0655ca00fc01f00ee01e486e814f011e01dc239801f005e008402a815d04a609549f296e10ace166c72b8e4f1c8e52540c696111c690576726892b102622dc40a92ed102222a472e87fd0dde11cc0178021058e4f720a7c08f00ee007cac2825504a611cc01780212dc2159c65d859b1c8e202c72a408f80ee007c047807988e600bc0108078811f007c03b808f21ba00348708f6902ba05c2076d6cb209102ee8cb80a98aea467a047c077003e4374047846907461dd4ac296e104a609542cd94952175023e239802f0042100c2a0807988e624f445a91e7115247ac395827705a501de239801f005e008404b80bb09323bec9f296e11976094c12a807700aa02a403c86ef08e60fd40474079916a22a4239802f19765b84377809707ea01e472740a9916a22a4239802f197612c4b7086ef0b36025c1fa85151122391c03ccfd12a465c8c0d685cf00f101de00f802f21ba5b849f2809700ee007c2398cbb0dde0fd486c808f8966147c28d8f5b28e101de05d8473005e00842018efb0a82126445e88db197612c4b70859b04aa094c33e83a31c7e22443a085171ec6113caa19147256215e43c287c3056203445708625164901b6b169708803f428485f90dd018e01b4870801f00ee437ca8195a71c9a3fa44a08191030a158c8584077a1b2437ca818e4d1282064c0cb8fe9057e42c200fd0dd001a107412c814f003e01dc7b484630ca6393401b93a7086e53dc02880d1261a10547f4808f00a6166c30e968f0c3208e40dd821f04522d045978b0f158a0644054407780ee03b40be817fa9ee436a076d0dd02fa10dcb8990d901da3fa20bec14f1c9901de7b4801f8c6a096404b8473009e4c7c13d92eb103e208c344940f10264ba403b93190936028cbb58729056a56c43d686e9003d05963a793a52655054e14e81bb044101b685080c700da42fc86e94f308e63934013814f21be07ec1298efa80db01b47b4414f88e6040e013802080db4374063806d020642fca8190df086e118c01b8415097237549d3814f08c6154c86d414fa14209647f4940d2afe5414408904923ce01ca081d0a10206031a0a3c3952185040e0818e4c80db436403690a0827b03a4a7f81fe824f065c2bb40ed8aea11cc8ba406da1ba03b4063806d217e540c09390de825b15eca92412784b2049c13a91eb103e204cb0580a31fd2436c0c6924d2091049e2398259086e032c87186af21b619349bd40738a2201ca077d0f3229e5ef482a40eda1ba031c03690bf2a06038e86f857509de013c239849b22ea22dc45a88d323ce0b04ab194bb03423fa485895752091032e2bd849b116e20341c5859b03a101b60368e81019601b40718f4d116e204cb058e291caa392486e82bf03f6391c129959281c703b4036c0c7004e032c00680b501be19f4239806d02064494884912303f6094c077406d804e013c2398103024e446424b85730af6500488f88132aa6027c07181971012440c03683e71ad9049e23988b7116a22e440991e725da14ea081c02708e6491c49e8efb116a0aac64540efa68e4bdc40985288197032c72640ed801a3852065c473018e009c01090a0818f00347734031902602e2010c2591df5005ea39954a801b00349fe8030801b00848428f69002e00340188021016a1074283826908ba4c54b728492802f031c00680210062013c2398016818f546400640178a0e5d042358641077e1154134950f0a5a4c5401280130f025a540d081cd0d3202dc2999543103e479c258859b113e22d420590c90bee430a006c03127d6003400b821b002e003488d85f3083a00c401085070882347c07692d1046a11ac69d814f189633d435f83cd018e340c29f90ee802f00342f98235009e00c40108507083a337c49e81a1116e01fc0be92e90b8a00441648253019608bc72485f30a0e11acab7859b0882198468f87410a6e1614b4f86c51181003685080ef002e00c4010850708e6013c24c88b523ce02dc0d0817d01c23934239804f093222d48f380b71152225c096872b11724bb445b95d504ee09e41fa800c802f00c428a80171c5205fc7f040f98eb214da006c0990052547c00681470b1e4cd2077d0df01de00c401085070ade094c23594a701f2440c88e95c7116e4ba4bb58c270e8253c488f40f9809e)) (q (ReplayFast.packedGroup 6 0x31629e8491018a474c8ab81a10376072c2a6816919de1a9c3d9832282e353cc0b8438d805a3f9a199c47f06650bceafa82f2862711d4b73429588d219043ba838a847300248f441d1806a08e20b8d4b91ed20bfc0b8846903a2190414a8775062642fc1c5c02f08f25f1cb6e96e686271b2478387752e0211e424c88b7116a227c8f38ecb1dd652ec0008267101d0a5617f8171052a1b240e8864106263b9c017847908d25f1cb7382531e9a32ec2cd8679116e12c44099603030a0cd40ad8dd6866b3f8412a8fe286273c1c1ca9165066a42b4822831321910dde2bc916c866b00fcba0429585fe05c41ca86c92bea122419986ad018e16143b483ed052a1fd418386f70e3d0a5606e86ad018e16143b483ed052a1fd40e186f7244e51320b8cf6906ee3b9c17f81d1066a05c486c8479070741246c2960482e305c4175c03502b64e6481f96cb01d253fc0d981af05d65ce4843830e8703430c7598fe486ef3b9c17f81d11ed242fc1bb8479214242c41bec25529a10dde35695f500ae436401790b1032e027c40988b701ba05c4bcc886522324eec871857321ee436a189c18b06250dce7b182551ec10d660cb8c1486a3428c12a90b2867f00d40ad93992d96068419ec4b100f50cd60e890be86671ab413193ad26060f92191c5c50bfd0c4e23c85791c2238aa0e8c1d105fe537c9b241d183a20c4c17f431fa4ca0c5ebfe8233060e1392189c4652d8e5204219805727e616bc0f884a3038e00dca8185c302b65ff4119830709be139217fc00d21950be60068f1285e710cca299435038e47c20e8c0dd006e540c4a581d085d311d423c8fa883a31ab42328641051e098c9f0948d28820b742cb81eb03a21f2c34f4295852a1e541ee8dfe85cb031cabd859b04a60fc2169c4ef032a1252168c15b285213042c583c102350b1e1508917263647549b742c39a5a046a15fc511111d08ee1339611047502c6236826901610a9624192bf29290a8e32082a12a2e228a14dc2712c9109be23482692a1e004c13741e5806e056c58584c12852138c0f2428983625a32140c0e929cd09ae0df8924849b004ca87423b84ce0c54a4a850f0a224afa05fd2bf09d5015624881a1017e01542a6423981d2008a117d54f077d03c601184ad01e1088e25a8ebe827f04fc7bb421f88d21904abd84912fa2116a0d6c259020105fe129859b2a8505d680481932c2905767c5818d043d01de0ad80768277065c0c9818d228e5fb480140f788725c4a071c74d0b42196a063c4690d56155a00fc4f32f290036006801f1dcd013e323804e80e74adc0b4869c809f099c7b7401f803e013c013894127de01cc2748197031a428403fcfe9216220848244073809e009c00f93ef083a17ccae080732142436411c90e080e701fc039801f009e561c129802727de428486c90df04b60a3c0638223216101fe00f804f2b824382039c01f009e561c129802727de57048708073214204ec7b44073809e007c01393ef2b0e42847b4815d21bd013e039804f045e007c2f9841d035a3932027c22f02fe123400f80e329c6013c0ba80730552437c49e95d500fe22f413a864d0b8a173446d93370d4e03dc87187830e1615ec168417fa1b608bc071817500e615d4277817f21be234c66f82c1034a42c4b669048845f007c07194e321c10886ac092cf1e7d05d60ba80e3045e088211cc4690c821ab414782631a2e5a54a20957b0dfa165c0f581d0845f007ca7190d921c20e5486d422182ea007c07194e300e6394c86c90e121b6601c85f417581c601cc0ba90d882ff11cc40f88ab116e60920bac01f29c6438466f81a1034a412428396cd249642c47f481911a01038e2ad8073a142038c3298221003e24f445b88b51026479c454960b02fe538c39581750b8a558c0d0801f0be610747268fe9093e41240ad8035273201ccb6584bd288e5534a83422d9cae3dcca7b90f082eb11cc0c6817504aa04020bfc93d01c6088411788b5115222dc409801f0be611cc20e8f69093e1084000809f2aa6065c82486952161038e00f817f29c6013c11085f32b8a01fc13a85c501c64384bcb90da82ff08841168e4d02fe3da2116c09709fa08b4117ce4d29e63da2116d0df0c6a4382110c01f08e6428472690d9127a22dc45a881323ce22a4110804f240a47ac39590e104ea17143268239045a0e54017802d21b608bc85f4239a14217cc86f972d2d76096486d90bf2afe08bea5d8fe91ebe4122110cf69003e17cc20e822108d208b4000802f005a56fc85f8fe921c248e41db422d927a22dc40984731df6027c12a90b1074a158c85f818524723fa2110cf69003e11cc86f8021000256fca7990e0843f451c7a1924d1ea907267a488211ead06ae14081c90355086e23287690b0a5cecacf867683f73f94822924d218507de0cb88ba82eb24f445b8837102611cc1fa818d09e6130caa98001000601fcb1981750b921cb41d4837283cb16dc2d790e6835b03740d641d1851e4eb426d9822828b03540a241ad8d5a0a3c13193e1275a0b742cb83db07da1e3434f848d24fd061e34a9044829f49549204145a7d24d0415282a3092206c400c86a481d712cc25b401f801a007c77340b98d6e00c6131814e803f007c154803100b200bc174801f006208ec072408fa09a451c1e88fec806342fc0c3801f0552) (q (ReplayFast.packedGroup 6 0x228c7b3806f219e09a4097406f808611e488c88b523ce47dc13a8269049a092a034c00d002e05c4725805521ba228c7b3950d213e317c01497071fcd005e02a846d002e115413480cf00264c4a00bc171002e393c72885751c8e0154236812109da446445b88d304d202542b78e2906be392200bc055002e02fc03c401780aa005c034856e802f437402a801700de4304851802b18be228c7b5406f80d2015400b90dd08da0484276806f012a08bc015823b0aea44640a388b718be227c024423ba14a317c7b6422f9fca42747b2802918bd051e8818fe1032a112a09ec7710db904be2368641091a0efc28482a481fb122432086a90bb65f42062ccc719ce2f741b0835b06d233646788d19064e04ba03cc46d0242122432085db00f2192400c91d5276502fe23681210a1e144435480be817b06fc3ce856a812b00e498940798912176c324842f0e723692037c8a300a901a61348054802f11b400b406780ba531a02ac00d21963b9c24480550c8203f402a86c9091205c432080671c6a01bc7228069012a392403c8e19017a109c72840bd89f2069496a8e29285216bc2db93d9079d01e6034846908b60e5428285031ca2553406394291cb238a42bc802d00f101a623a8068812b00bca6896e704a609542cd88a51c8d01be0b88489161201bc1d18e4880df05c41de8e190d9238d45848e470316580c4088e1100d30e547284067a1ba0154364848902e2190409e823500d201bc06f8095017a0e5403340bd84a6437423a8499116e22d440991e7285602f41db88a5018a5f24abe8ad30cca3d92062d04110ba3d8205ec2550316410204ac0272fa901be86e80270d9211a422d839509da1414281806f0d56025412980bd0eea418c84e90c321925f2423a85f70af222f445a82a10ffe22cc06240bd90d6145c10f954d0af211d4a148c15030a0cd204ac02704763bea037c46908b6140c2828395012a553403782532daa04da037c93f218501a60b88055027a08d436484890c8201a406f80bd0d5601bc12981470eea0a547c38f75116e17dcb808f6c828f094c234837307161dbcb8883ce80df009c1e08efb08ea01ba05ed0dd08d24b6c1db814720823d840c583c125ca02f20a3d7c915b501a601384690c82017422d83950a06051c35580690eea08bc12988a50b365b9c11dc47521b508be9a38e5d102612c445b9629093901a61ca80270d921224234864100d2094c28b821f08ea17dc2bc96e7197622dc60a859b09623e1c0c2913b066a17842cc88ff238e31f210fd0a504aa451a034c027268e3bec40c847526324294034914705c643ca0a3c395091211a432080950b360af4453881b1256094c33b821f0bc244ea09ec489027a094c58486ad08d24eb41418332827b122432086ad077a4d1c408881323ce22dc0a38395027a536c13a86a10bc208ba09ecf6d0bee04f47ba414784760ef43648f65208a21740a3423b877a2c2435686c9091211a432084030476094ca2094990ede166c2df82bd017a164444e86a123ce09d4a6d8f5103163d8a11dc3bd16121b249a383c110263d447b188b703160b947ba83950bee3db2117c48908d2190409094bf0b6e4f6209ec0c70b6e16bc9ec936481fb1aa42ed8649256e190423483bf08223e3c063409589121904be694be80ab05c472690d91dce0034865802702e2190404a822f00aa037c07e84750aea0e9486e91191d664bdc45b88b51172094c40991e725da50ac2f68197076e08ecbe4957d00e23d9479f8f51028600f409e423b88ea009c97b82530a7a42747b08465194a54d448181430ad103f607e90dd046a019c85097c92afa2b6c35583aa80cf4294abe8f6c80ab08bc02a8066845f025424480270c821ab41de823b0a7a11d42ba911925ee22dc45a88b904a6204c8f392ed285617b40cb822f29b6404413a820f2ae60b641f683e315ca535c856422f8c823d947a88465045e52621d2d4232fb609d47b283a529b508ee04a823b21b50eae3208f651eea1194bcc83e9116e5b5c7a8423bada20ef432080271ed211e485f90e308ca15ec1f48221982a063482440fdafb642fa04ac02702e21904a5e809501fa11d42ba911925ee22dc45a82531026227c8f3942b0bda386c0cb85230442037c1da90dd046a0edc11d8f3f1ec23d44be483ab15bd0ede7b1957d22050ed6a118275052f536c7b4422181fa015688c88b7102617b445a88b3117a1ffc23a857509de01741db8221054205c411a90dd2bd24e440d8805520824154be480c484431aacb8c40fd80ce03f411090dd1ed255f4850423b804e11e409a92d92ab61e9a110c4892846176c13a86490f263da4871847911be536a07ed4bd214a3db4250957d04aa437407e91470bda08ec8264067ac4243746e8848900ce0a8402e9391298e06841da904c812b52f4013809521b611d42ba84ef223222d445c91e711664bb414b8f69194a1e9c8084095a97a0ef411080fd0bda02521e0c0272f7d0886a5e96d11eea5e6445b88130bda08821dec05d26810ede23a805d0912176c324842f0f06134c96443b5831a13cc41a429780ba1ab414b933f00aa4e421d4c4d30a950316355805d09121904af4939122ae03140d081cb0cd6153467787af1a150e968f388b522310e8e23286410d5a0f9413193ad1a2e08bc8ea439f831e38420b4c18d1069) (ReplayFast.packedGroup 6 0x5ae6fb92b12db5049e00b810f009a049c8508ee708ea15e424d88b7102605ac7b2892b0c8e094cb24837282d711d42bc849b116a479c45e8919116e204c234827b240605cca04800104a618ccb2486750ab221aa093c57921563bc48638f73005e549412982552daa42ea026c017024e013487884771dd64394017857b182a0afc0c6914701f64132026c12708ea15e40268e9f1ed600bc60a82bf031a3d8c07d8f50809b043c3d4822f0f0a11d42bc801702d6428413d849b117a22d446d91e724c6480ca808001009a092c7748ecb2c0e03ec770424b834e06842bc90a10f0a11d43d4952504a6095412691750496056c14194a526b65a3482142839bee2d145dd81d702a2373a126c35101f6412a125c4750af208de8ba8fe882d7037c5998b450f4a5294bbe92b12cce0f541ce8231161e093457d8ac515b60da418d83cb04fa069c92b4127a186005c880810f06de431c24d88b51166479c09388b681f7099c323828301f5049e469909d024e3d949318d29034205ec822410faa1a3b9c087816b0be60392117c01721c105ae8b28017046e0af41178579220245ac3c2824a821f005c11b8469021e05ac01790f11f925b620b5c46902d617da087d0c3021e08be8638785045d043e08790c2857b1ea43ba972504da0f8cb9e981d299e382a087c10f218e1e1423a8579049742b47b28e49004e126460a9525117a0dec1b88318821f11a43d487752e4a5ca413683e3303a043c37b8e0a845f03741178b44846f08dc00b824b045e3c7c06e96fd1e49092e11b8017049608bc15e9147233e11dc861802f21ca0afe2bd8358857b0374b7e90e0845f03743d4977d0f3e4ac4b3394490da208bc96f82de849708dc3d490b904950a5642e88dd1a510a0e15f8314846f08dc2f9801705060fcc14a847701ca3a7c7098eeb1dd20264015806d197639f4b73429581ca3bc2141c01706de440414a801706de440424d88b7102643047718e4922ea17b47f28821208908de3d4824b046e0f1c00b82c5060a437424e88b7117a22e4409889f11b64bb41418e9f1dc2384c7788eeb1dd200ac80896d90f0a1d2c2fd87be850724acb0182bd04a6166c33987410f860a0c0cb90e50f0a43aa141d1470f0a42ea11bc2830f52005c125838b0f4a52943cf92b106120c0c11b86d10dae57242f582f11632031c1b3438b85061ea41c54305858a440414ac49b116e234c093d0ad218643040938ee28507005c3d48363058a59ac3d482828497005c12592b107c60e2c12587710e31092e12582712dde5cec22e424b802e0c14bbe923b04960a52182c017060a0e941d583632c620a0a1d5c465002e08bc70580df0f4a60743cf8309060619c436c8739244a08cca6b849308665ff48e3975c8507161c14143a588ca09b4b694305802e0e94182822f2efa0a521d2c017060a099c33995c90f3e382c125c1d72c62092a182c3a504ce005c33986f70b7e1c6c2ca8593060a0c0c4c543a5802e09b41f186732b921e7c9118e0a80f301e41d287bd0f6a38321d2c0791b9e1ec46e543958af60e541d1c8d7088a107a1cac027005e39acb9a83311cf50e2eb18858700f10dbe2bd857922dd0da656d8b0f055e2bea15dc2bb16850d8e3d2879f06061b4438d42bb961e0dbc57e418983120aec0c2901a86c3115cbe840cf87fe033a0a2d41902890d7e2348b26865f117c197435d8a1254b2174c47305d1002e04c800a8657168c195408b8dc6022a1adc4630d8d0d5e00b972c8667005ca6a43278f522faa148c50305210c4e218841285cb103c70342e3ac1a42fa164c46103850aee0c4818d030a3f520cad15b2016065489741899e2a3af40c48ed2854b075c29b42a3a926152a048c057038e4794048424b9be6092c6fa42a19cea50ac7854157961a055cb2587bd16910a6e2ba8f36852b2d045a287ab16850a0e6fb8df50f5e370a126cb0f16060d745a1424b8f5637da11dcae715c62bca117cb4316821ee4587406980d2453a063c0c71b3236041b18dcc8093071c0244209aa76008a0b8c17118b235bc1b48d86833b30bc5ee82af17fd05c661b8c1d06c630220a3c209180a30641ae8c06825f2c540ce8b131621048689b8c5d2516316a07ecdc91b8e37e43d78dc4818f4edc6ca83571b6102fe3c985830fe501e66fb8df30f66370a034d7dd1d920654798405f88ea3aca02acf3b01ca45e2024d70300be4fca00bc00d00d2015400b804902e2392c15d8f670d5201e485e802b2dd613da03cd51900a9018e98a8780809301a40068055002e0e54867847502e2392ca86909f2f9201247b38063208e556c42e40638a0e018cba08fe721ae00a42bc8e0280d3015400b839508da1224090850300d203f421f80c680df4294189909c80d305c402a80170c821224034827105920a6c007801300762cc4349977680d3190402a801708da0484b718269049a0cba024c0550546005e02a800d002e012486696a921ae3a847f39799116e227ca5490bd00764d52024c055002e5aa4138846d0242012409780fc8093015400b8ea102e201a40248e4f1c3238a423c935500761d54724404980d2437402a80172d523a840b8950d26aa009401d80492a824b647b540498092228445c9799093211e47ba4049845e0124a548c5f1fc101a602a8829002f01540b8800d0c82005c8668e4b00d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5a4400d82fe82130034078c57522f9031600690cc8037040c078846727ce15bc12980c50862474468f859b09720af400d80f98452438200dc59b0ae6042400d80f92359042607c8fba818b040c07894a721623934a5382350ade094c01d84672f920314122823f04860424ab3811f02f2438208fc56f04a6474468f92610b3612fc17b811e82134f9c7b440f181e2040c86d94a7021210c48e88d1f0b360af41b381d11ed643ac85982570035042604e8475046a0d9c10195410936341c56d88bd116a22e40e981cd03ae4c648f392ed0ade2f745bf8c6f19e2094c18e82b31ed6393c808802910ba09dc0cc81091075080ea5381d1a23222dc46992e9011a42c2078c10300ba122c01d8467019a4214bf892352bd248c412081b7047a03c41df408daf42023417d4103a1b6040c77381d105fd057e00680372b560634857904706925b2c1a680e92d1a131425e86dd068e057c0d7938127f6080a0e8c47500ae10cc69a836f1b6e00b418b95f506f20744a13837b9ed605cc87541d188ea126c45b8db7000a096440980a3012e13bcad5818d272642ec82996cb03a20d340f5944686f33cfc0b98ff286df096421985730aea4364231947b1a565314139408190860202081d0db02063b9a1b3c57521b10d8eb1b87412715040e726847502050d6678e8f250c6a01b2166c057094e128c166802286731134a40411f99b22f741b6837926d5045e9828117023d0b060cb82c08637035c18d43178866015c01b947b089a10a4998930503020c5c2518339214d0c5e8e38316858346e416040618b0a1db403043398daa5f5a157ccc71a3a0abc693433184ea4ec218dc46729025b1c17982e4863355c408f40f9862603e4a064305afe20ad208bd265022d058e2c283e70eda04c40f187f50672058a181c057086e187430991711ba90a1e23c96ba808f011402383a1050d05e62448be70d461a8457c842502f2008a178d60d2f450b7e2588f7f22950b16231831329d50af621885db09123d141d342b58862474468f8ba70b5a170c0f842b185665d1cbba4173891e083c13d82591222166c31585c52eea245448d8813104a05ca156c4352f350a8613d9774852b00bc0104271a73657ca0f9c00d22fd012e12c863504f61214488848f24064b5c98f92632b621a1c0f9906500960ec4a4f403f891200fc200426f8a3a1dea125c31315d2122cace41bb88ca5b1c1729804821f1ea46fb977d25620d8ca7740a580565b9a031d81d0f3e1ce41df404d891601743c284750af222d414a8685116609d42e293910a9e10ba018c04d00c600c40878507001a0f3c245917e8063018c087803104de3c7a018c10f009a005c125914700620f2412a800d218600bc495881926320ad413a949d212646340c5805d0916239c6174031a28e06ec1388031014a445a018c0311cc509c6ae388b7055a204c0c5942a84975114031c04d00c642140878eeb002e01340878063049609c48a382a12e6600c41be9120854300bc2bd874b032e0afc22288d684e3013434a806284974214785916f01f6451c09d824b221656ac97982a08497421478580a5052639d44a0915c80c7043c0268017049609c415880631e510ac613890f100c6451c20682b11db1063e0c782b189e60cc2138d147013a103413882550146204c45b82a1005e52748cf42a1a20256e48b74271a28e09c40dd82a100624482156c03120c10a8623b802f057d09c604e840d228e442c8b780a50e960e52125c10f009a20a478f804d1052043c00b824b005e09c423b962b182a41340c690e484e31ea400b91af212615ec0c685871889092e8bb916f20ee5bdc0c688b710260a840688ab0837700c4895410f809a1ea400b824b0f4a5df49589667021e06ec9c895fd0876378c6f287b91b79092e11785790f0a01346fb82ad049609c2156c57900ba122c8ab82751eee0a56245805d0af212043c288bd116a1a1448c88b30b8a5024217844907510a0e00690bc84e310ec6f3410f81a2043a125c0d11689043e3d2966703762a9a037c37b06e21f0a031c0cd016101360878017009a018c03793eb21e242947b694cd1ca101be0318fb300de005c0268063233e430c1389147079252e4ae3827b117a092c98c9773012909c61388ea12b86571c125c8b7116a227c8f394551d1638bc278943a80df043c88b8063809a15e423a822f0f0a092c9f5944500de018c7cb8f630792126c45b88bd113e236c3e187411c3200ac134880e80c751149f584750af209ec0b5849b117a22d498c91e724c654040d0828307920ad471a825300c50a0e9f58e3904d2018a0b5cc9928a901be0878f61021e0134125816b27d6391401584f100dd05ae08787a9009a092c9f5822f0f0a15e423680171cb60a5482c8269016205ac98a824d839a1e02125c22f0f0a15e402687a9021e005c1258283049a1e1423a857908da126c45e88db1f120f2426887c2849b11b47568271049a2b2c6fb8d3f03ae0ab46e742838f0a11d42bc87a904f6093424d88bd116a236c8f3945508da0a0cb0395131c9d0a0ea5c8e46849b11b475682711d422b2c6fb8d3f1ad6075c9598dcf30320ac468d424b821e0134851909d223222dc44f84eb0b365c1ca1d8fe0824f005c7dc404d824e3c7c087804d024e005c8cf91171f6609ec8619445228e087c1e493c11255) (ReplayFast.packedGroup 6 0x121c169c43501ce3abc991892909c20b4c9884303a49a42240e8c51505c60742170c00d208d024e2c180d729c2056c0f183e70125082621493390411014e21a94a300a64c8c169c79707be184c3f940938b06035c019923d02b64934049844d08a2114c0f181db2c3e0fac0dc830f28b64fec9eb81fd040210e4217856505c252acaf587eb0da219ea09cc43501ce04e499140c78fe21fd48ea832d018d0a16243803502b607740dc9577065a046c37c866e833b015c214842f010e58d40ce413989c213742ec85df26520a14987408587ce160cb6081b505a65eac042813885df160c21982ef038e056c8f2812304d50bee231835b08290bbeafa879300ae160c21997fd27e6071caf784e126510bae1f397b685bf118c1ad948085a706d40ef42cd8606494a03bc03500ed029e32680a726cd03c600294b901e1045e2ba82d281e3001400b811701e20b340bf81b3045a3c9a166c0f105f107960068f1882ff056c0bf40f1822e001407881e5045a438a0f2c01702c600340f291872032086c016825329390a8e006918083cb551c0f240f1800a045c00680f1054606cc8bf42a3801a005c0ad817f22fd03c60068475054606cc078849b116e204c8be960b20310a8e006801702b605fc8654237801a43347b3827b23ee057cae5422da9be5d020d9c465006e540c21994812d8e16dc16684ca82ff1194a81843329025b1cbfe8057097a16bc8e4842d053e0c3418f412b9e3a3afc2ba8fc2822f3b9c0d98117001a0ab48654117800a045c0d9801702fe43248b2800d08d2034409585850ed25b6c8ac9073201a48c427c81a125a905fe00281b3016a005c032817f08ee11d4116417f800a045c01796e702fe3bea08bc1b3000a034400b8117046e4404151848b269e17545584237846e0b7a0d9c1b3217e001417582ee85ef11e43ed42ef9f66468423c820a85d7001423a90e30417161410541af82b600d40d741b38366436a16fd191297a408a0d9d0bf046e00bc23a82df2d9612c465d41afa7b640fc0d981af18f508de86c84750aea08da16fd0d9044311d42ba822082571614068815b2e264ef4bdb84392e8256840ed83df07d6122c0e786090255045e02880d1006a056cb8993bd0872122caf492312b0607f40db8c7b0236045cc0791c9085d0b26164937322650b260cb945e858f0b1c899818b20e90b1e0cb87c0854700348ae915b1d66402a114c22904a615ba049c0d702b6024a122c44d08ae53aa120c00d2225001600290a084630faca73420d911a24aa00dc4ef0aea0b02002c01b000a42fa025d3191232479c02541ef84b255fa0e9cf97201a070e01697be834b33b44088f82832b217482840f580564b62039c02f29a2095416f8cba800b437c26b8f69000a03d486d8195001a11ac23a81a50386435c0398e59299a43f2039c4890bb6193403941c3ac1a029472c41a5800a03d40ca82ff08d600fc72694cd21c1065600293eb01e9058e00690d481eb03d4167413182e646b208acf392eae3b1a07ad0db09ae001400d80f52e3a06540b181a50b0a0f9c0ef813103c6070c08a823106d1058eb8e81952e2e058c0d2c1ef1de611d4a68419584e6404c57740f5832a03d48718f7f096211d40d2807a81eb09cc871901315de161469981a518f24bf40e281cb17da2e0c69381d305de03d44188d2283a74bf401a94e7003a4c141648d2f078a14fc69f41a5834a41220cac475032a074c87141ef84b23bca0e9cf7f00c212c437c81ef034201ea0cac4752026534477340f586ea0db469e8d230eca0bda00fd4552b2a3dda005c0012405001686f801b003e458c86d84ef0aea007c00d800500163d9406681d312fe25f49c990c68017436c006801f0036001407a90bd21b6446445a84ef08ea002c45991e7003606548b584ef0aea11d432694250bb6122413a869d0c0a1e0c02082a2832b446445a84ef08ea002c8f38575046a431c2de864d0506122472497c90086343c68389ed23ee2c1c13a86550d4643243e48d1881eb00cc06b91fd09de446445a80d708ea002c12080f52bea45aa07ad119116e4ba446988b5001a15d4897874f073e0bec07a8b4320e212c41068194848316f41718b3a847b1224bb7401fa1b208f486d84d7000a446445a91e7003e39347b48ff910ba412200fd0b1223222dc97488d30aea007c17d9731096239347b48fe9209212ac08e423d800a436c27785750036035c17f805705e210d4afa92cb09920fcc4be8b2927264f12101c00d2279075e3be8b4283a7033484282c72636003c8fe41d186aa095c3a78d371a7a4df42dc4005800a006c14190db000a0be423a802f001a03c46db40059dce00140e890db08ea096449d802f125636dc40c88110aea4c6448c91e709ae074c7d8804b232d074eafa9192800b006c77181d121b6006c8b18259012e11d42ba84ef223245d46db88b71fca001440993932b56028c86390ad031a0bac82241d1a1b6006c23781d72e3a07440e98ee883af006c77190db003611d40eb857522c5075e6db80271c91074e88c88b5116625f41f9806d0c6615d423a976906b22ccc27784890bb62f9c34e83610f061f5c3e487cf0a9a2c3c5a18b410e9e4fb20e8c47505290666006918282f3118ca4084b908664c3438194df271d047e30493308037006c86f4103a1b615d48ca401b8206)) (q (ReplayFast.packedGroup 6 0x166c87f964d0ce5001e92690c70afe00bc23c8f4d2f7e5b9c45b82530b36204c339809f0ed64242001d0a121be001c00180f100c20be479384870866048cb0f8077090e10cc02b842909c24cc478e809b1c1d01dea7b8ea705de10cc09184872c3e015c21484e12662171401b8f2501360a8448a820925d20214bb68efe80c3001c00180f129ee01847dd80f10006001c03094f700e601dc24382df1f6101de243933100ae10cc21484e10246587ca7b809b05de052c01b8f89010a0822039c00d29ee3e92030d0e3006e018424384332662171403b807303de206448c82ef054201f204dc5df27ae4794bfe407d890e0bec8cb4073890e10cc01b82ef00fa0964039407d85f640c203bc487266217140a580772c16206448c82ef0542121c21980570852137427093310b0600dc8a6808507ce54ec1048181013501de0a58057090e10cc01b900505de02148148173041101ce13d807c80c3096400681c32031001e078800700c23c8c8b494f71f6e46ac23c80732329018600180f129ee0184793825900ee405c0e18fa280ef01dc7dd407b84b25efa030cee701e2001c00180a704b253dc49d892b1032243c030850100f6121cb0f8077090e015c2c194f71f6a10d407395f5085613847dc85df06c501ee00693590529018617080c5086a57d41bd40078006001c8b48f23297a409a003c00301e253dc0038f27001a01ec8b6800d00ca24ec03097cf086a04c47dd400781e2000ca7b800701463c1c7538ebf08f21d52051c3e701e2160c05180a784b253dc0e940a385fe121c030843501ce4c8c27084dd0bbe026e2ec931680c324ec81282e32a15001e07885830a2a000c264846f29ee018424380071e0e026c051850d036a5adc6af961d086a587c2b6873709c24c8c9eb85df0bb24ca48f2830f27161b7438b87010675028e2438583013614340da943f2d6e15b456486330f06126408a88b7117a4ba444f8919278e52a496b8f428137145443b82231879001e2c1851529ee096400381d304b20fcc49588191022205c409890f241e22dc09f9029229a064c25a8164810f3d347cb4061801a44f49d78f13032e06b2003c48d287e21dc05181e71032029c1e3886880074284078800700c25ba404390ed2356056c04d8057090e10cc99897fd0852080427080bf1e4e53dc7dd825906aa49340ad853d08f2000c0ee8573093622dc409945101dd02fe1f083d9061d000e23c81a10006422a04dc00d230d021e043800d02b6160c1f381dd037e06e4b74809b22f9021e0ad858307ce07740df81b9010e026c0cc408782b6160c1f381dd037e06e40d0924d29ee021c04dc057090e10ccbfe957708521594af74087801a3c4c00682590011000e0c68155000608e2030c0f1000e0184871858305d501ee78d8faf22c201de23c829480c3438c00380f1010e01dc791858307ce06640ad81dd037e06e42439577232a3dfc03084b1065a55b41298e5d218901dea7b80771d3e160c1f394f702b607740d0809b08f202fc7bf84b100f63b8a05fc58302b607740df81b9090e55dc1428f091e5602fc23e97c08137003478a8ea51e0a3dfc23c833c80ef056c2c183e703ba06fc0dc94f704b201dc24395770136031c7bf84b11cba3e5a063cf9912763ef204dc58307ce056c0ee8259034211e4b09891901361db47bf94390fe212c43c192d71cba431a04dc58302b607740df81b9090e55dc181407784b20034a7b80771f4e3e54b558f7e80ef09640ad858307ce07740d0800d08f2584c48c917d00ee1db43f8878325ae058a043c0f1000e021c791851502b6160c1f381dd037e4934a7b8199090e0a143f980bf0aca195c0ce40878a2a03c40ad8583000e0f9c0ee81bf037200d4a7b808705f2015c24382852aee1fd43f980bf0ece1594337842f071e0e1492a96350491021e28a80f102b6160c00383e703ba06fc01a94f704b2026c02b8487050a1fd43f980bf0ece15943378429085e0e3c0439635055d026e12c815b01e2160c00383e703ba0684006924d29ee002683d818d02aa000c0048fa508f247a2003c0072356026c003914f04ae03c40ad80f30a7a46642c081d08137001c8d585150efa453c12b874f279d001e078809b2dd249340ad94f7001a001c063914b2312423c7968fbf2ffa062c12a82ef041e484c8db40c7800e0034078809b2dd2056ca7b80c71e023aa478a8257090e4cc4bfe82ef0b8a083c797827b0561031e00380f10136031cb74815b2ffa083ca7b8fb1091e0bbc8cb40c781e2026c00680072dd245f2003c09b01e2001c8a596e90b0649340ad819900ae121c21993312ffa10a410084e105de4ca430496c708a2587c9eb91c926fa031a003c09b01e2080c77f82570e9e0be4a7b8ea705de001c792420381e2026c0ad814b04065ff410794f705de3e24247914c8297065c99584470359026e078858302b6026c1188eff229603cc29e806504b2052a118c09b01e20b4c791825504610c0e8b182e19276464a169c0f104ae026c118c58302b603cc29e81d180ca052e1398d3302962e0a067cf232f8e3eda04dd0b104e61454237800d01e2160c0ad803505c2026c27980cf0462015c24382d304e616f40e883b31a6e5ea48b44231a306404c3a793af13f256d48c240cf8b06033c0f3801d04610b862c1924d02b600d418182e100ae) (q (ReplayFast.packedGroup 6 0x53ac7bf83e71986140c1cd84cd1f02043401a8022801742fc000800727d6005c17f95f50096002c7bf84b121be583401984052dd63a7a019c2590ef5002e00b90df1dce583400b81110b0a0832003c00701ae00cca5b80010016014400380d700664c6c35f958b02c20d02005c00701ae00cca5b8f69000e0bfc06b80330002014c0059163001645a423c800701ae00cc8fe8499116e4ba489882e32f41002e00382ff01ae00cc000800b00a710d4a51860f26461134a89400b800e0bfc000804b0d7e4364326803301ae47f423c8499116e22f4974889f263252a40298ff100163f8a029c03301ae122423c805702b64eec19f80ab041e094c15982b904ea0f1c0ec81e30b061f4c97e80a2800f014c8608053000e53dc0688001012657a415692310176005c88080c707023c1a05dc48b00a211bc35f86930d1e10bc0e78be681270a0c029d0d9000e135c00b94f700a6455404980bb018f034491881b700a2122c15695e929ee00d40ad972b03fa4c2c0639167085d031e2f586d30cdd024e00394f709ae005c02991550002031c04986b5019604ac79b907f1d85032e79a96f91d8d031e00394f709ae005c029915508725c4c05dc12b1e3d014e00394f7005e014c245934f018d014e000800d000e135c00b94f71226014c04986b52032003425a917526e215ec8c74053800e03dc0294007a17e001c86c40a78af60a6a003cee7000e52f47f44053801a52f47f34007a1b23b9c00680a7000200bc00380bb2196021421a82270c1e014a05dc001002e012c05d90e10ed6094c23b91c305da191c0ff8382800f001c00086bf005e0bfc04284352c7e089c029d323090e436c0d78220800f000402980071f6a24ec7db4053801a01942f995f50d5e5f3c0298198800f11e401790df04b2001a053cee7014e005c05d80bf84aa42c205dc92b102622dcae390e081630954a4e40a78162029c0ad8035000200348be80572b1602fc05d825704aa3cb205dc0bb232902c608880cf0002056c05380350162015cac580bb84e616f457640a78002003405380cb22fa57d421a80850222183c8ca932308e2121c774802f125636dc05d802d1ed5032e053815b006a00040588057086a0214494860f26465d74243930529cd031e11090da8163003489e819905f2065c3a780b0817f452c7c58f01050e454a058c02f1b6a06b2053c27300021afc326804b08de056c01a80a7016204449d794d105f1029e0ad8035050203a4b65903f07d6534c690925b27b6029c0e683cd0fdd02c65f3832f003a029ea7f81a90231001e0038db681475584119409380a2034401a815b2b15021601a815b1d5d012e36280170d8500b640c804b1021002eb0697a0800f583413791de8003428417f800701265b7c00087a900160bfc0039503012600b4c0284b929be005c0dd8d35063602143ae95ba8127002c17f800708ca5b1c00b81b302b605fcbfe8487023d021623287a9054a0eaa005c2ff000e00040188487084e001ca5c8001000e00c400b90e11dce53dc7b4853d010a458c23b857b2dee45d445b88b503f6204c8f3800b2aa5021623b90d9005e15ec15f8c152162063407d9048810745d47f34007800e437a016c433005901f62bd9194805b48a403097fc800f001cb4890a11dce0004003825900fa118c17f8d350866537caa396c7290251ec2cd8703097257d41bc802d2afe4bd440c890f2a7e43c4243847a80fb436400382ff086634d40008259019611e47b4407788f211d47554061806e0b32003d0df00c2000400393eb01ae00cc8fe87a9064e075a003d3eb01ae00cc1788007086a2c82003d1fd001a1ea43be800716861d2489f4061a142437c85f8ee728ba018417f84352bea3da40b990e080c3000412c802f25ea014c49d82e123361604b06820c80a700bc7624003871e046c37f866e80030004b4880010006035c05893eb01ae00cc8fe91990efa46ac003d7b31685000e00080d7016203c42c1800101ae00cc001848700a642fc078800127d6024c06b84c916520bc40a4400380024fac078809301ae13240068b2922fa356c8ac4001a1c603c4001801700c2001c000824080c30004001801701e253dc12084871dee109c88e95c7116e204c44f8f7b00c25d446ef8ff72c164422030d24d1e9a22dc4099107222a581482e400181e2000c00b800100c2001e23280072d8d01860068f130006005c006800101e201840b195c7116e204c7f3802d2c1655fc04f825304aa061410d8085227d018600b800d29ee5ba48c284772b8e22dc45a881323ce08da003c487266208b430481b302b65ff2000cee701e2000c17f8061090e005c003800080c3121c2c18138800353dc0308f970b063d3445b881322d609ec1bf940f0002094c04f97e905921dac1f3839b065a1fd2030d4f7005e01847dc8477293a5b9c12982550b3635547c440618afe00bc2c1847900c209ecae3949d2dce5f7c45b88bd04a6166c0d08813123243fc33996030ada1dac3e587c50f0605d40ef81dd0d16020c48e406188f200bcbdf96e704a609542cd86730ed64532003c2ff01e2000c00b815b01e6121ca7b80071f7211dcae388b710263d9429e802f0afe5b9c49596030b36094c12a8d5502b9001e9268583000e09ecae3837f2fbe503c45b80010342094c409809f2fd207741f382c72db2) (ReplayFast.packedGroup 6 0x1ce01e9173268a0c62027d0bf01760bfca0c804e80db19e433a86b92915013ea2b804e80d712f4a97404f9dce013c858819709ea50aa027c04f00d63b9c23b8091004e194c1f1835508ee19f4021806d1e9a3d049cb9251026a22dc45a827504a6083c0a1881323ce0b642f6960b016e1af40d081dd0b06023a036c043004e025c31a865307c611dc33e857500da4464a9288b7116a094c97491e7277202dc13a827d04fe06840d380730f5243740719251026a083c10c8143044a07743e983f707f23b344418a490f0e1b3a039c53d0a2a1af42c380a280d7013c7738f69004e17cc1f184770086033c03990e30d765ef4824818d0bda47a440888150346479cbb092ed2772290413e816f24b20c740354073804e0d5423b857b00e645d40c6807e819f0d5423b90db0086009c2ba820522ea01fa027c0cf1dce11dc0278091893222dc40985ed2c160722027c02706aa11dc021804f09324e5c96c8135116e22d412e82191026479c42b960b016e20bc092814c809f11dc8d1846501ae22dc45a881323ce17b4b0593b904ea09b414594c9302a013c00e801303d207ac1a580911fb5035eb7b8521234d033e17f80d71e46035c1f18477004e3edc02180f101de03dc07985732356422435d818d0bda47a440888150342068c8f392ed019e4ee2079c02701e503de01384770af603ce32b8c1481e3010c013857522320814a9288b504a6479c9dc827508b24222077c0d72f7a467206bc6b70862119457494210b6609b4007816d2e3642da05dc0d70175039e8bf8389230d036600b90de81af034406b40c1851a490400c80c081af50640b140d1a986051205dd0bf1ed202ec87040cf83ba050c0358ecd185d032e8cf91a515d2600c2589371205102ee05080bb01370bfc040d0dd0136020205dc027008611e47a68f41017622d496c91e70426086405b81a701b102ee013804308f23d347a088b7116a04d496c881323ce084c2f680b7075a04940d54091a6da0242051c57514ee01b2050d4571dcd026e358848d08620e9c2ed84e109ba210c34e92b70f324714a06862a81031ac4218862f01010246a23811880e715ec3a383a280c3005c7db4053886247442d68d1f08ce0e9c15e848303e101460a78abe80933d94ae388b7116a204c8f385ed29b6411413a804e806b11b4133864709d619e43b5804a80131ea435780048003000401a82fe8003001c029800100960024231876d29d6020c024400980a20024003969105f206cc024c001000e014cb4880090096012417c405180a6056c000804b07ce001c028858303ba01cc02b8433090e5ff421480610aca1fbc3b5804980921afa028c00700e60c5c00b805080e7001cb4882f900130004025805300121afc3b5800708ca01cca75808384ce418a039c00100121afc00380a105fd002600380530002012c00b809b00920904a79800d002e014c000804b07ce001cb4880830b0650fc8c1917d001201cc0c48479035900260ad81dd03420034bd8800d0011020e00682e903e60424866808305d20034bd881f30212126c86688b70202204c0af4083801a020a024c48926621784348843300ae4fcc1f38037062e51b42c184dd08a2275c3ad826b0092041419b80908137118c0cf4085801a3c52029c09b006a02140294035800e540cafa803480a7001c04d800100a61afc050c1b300a31194b6385af02b65ff4028817e80a7000402580070136014c881801709124cc434880a309124cc434880a12205026e120805385fe021400382ff0866015c05d8053006b001c219803700021afc36080352ffa0564063860301365b1c20c844d08a2039cb0f9264818f10cc02b93312eba1b2c19c40bb800e0bfc00080172bea122402593310d221a4c05d80c709124cc42f087a900ae10cc9f981c72bea19f418d82f3062e0444139946d0a7a160ca1f84e113ae21dc99481c517e22f8c5f48b51075e1e3c18e92e2818f10cc02b815b266601840e395f52d9e122499885e106360c5ca36939f0b06275c08294ab26cd02ee05080a389124cc42f0805708664fcc0e395f5063600dc18b827328da160ca1f812309c2275cb0f9329012231ec030813329560412050c43300ae056c9998061038e57d4b6784892662178418d831704e651b49cf82330b06275c0828329295604ca049c48707dd0216003800129be0214049804b2e821afa049c463290212e4219922b00ae00d430197fd2eba056414f408582f2001a029d50308ca06ccb63815b02fe16bc9998051890e472499840358c1e1864998844d2d8d00ce99584490581001e00390a0801711d417b40078016054c068800700020bfcaf482ad09160a64025949b23ca16141f581e28017002c85f402d86fe3bc2005c00700164fac773400b800e000401682ff001600cc000802d00161ad400382ff2dbe02fc7b4802f2a4a436c2bc90e2804715e467690988017001c01682ff00ae191c00580010096008c01780351ee60dcca4e4035805e11e4bdf96e704a6166c199402d8016001c00086bf0d8200d402b843500a209147bf83e70eda10a4991860f010a499c383839b04a600b2028c00700164fac088802d9ed200bc05090e1005a437a01ac00d005e5ec40508f6721a600b486a4033886a1dd42b086190b62180c042975d2646499c560402388d21da42c2856104ce)))) (q (q (ReplayFast.packedGroup 6 0x15e43c2806e80ab039402a8e53002e002caad941f29b617cc201844300ee438203fc6b9041501de1e082530be6005c01583f32db2571c03b88b7116a03d42c28f870bf64ac4b358de90a8e1a04583405581ca015472940778782094c234802b2db2571c2cd88b7283603bc87f40558be6005c201844321e20f0412985f300565b64ae3859b116e03d489a88131f0e083c2fd96030eea59ac8a38dd316460dc416a8dbe80633a9c0368051009e0154018804300ee100c221807f01ea029424c820f0b3622d48f3860504ea11a400b82630c8e532433c92552cd633fc790407f88d201fa018c4030d6e00c479386b72fd501560278055011f00ac07b8f2280ab013c02a82f92d3a3c9202ac0551e4501b6028804f00da394c0478469002e00342808581283622dcae396df1f59023e23c8e5308d214042c0941b197101b6036808f00a1024600b8f24811f00340478ee480db013c02c802b01ee013c036800d00b2036c778406d809e0164753805588ee571c45a91e700563b7c02180f5023a5754a0f8125064209fc13e91ec80a3014475a805528ee014202acf6921b20144027805500d90216180969280db00ac130806d2dd6101ca86814880ab438423c809900560fccae384ff1976029445b851925d20cacbb54051809e014402a80171ca501560288055077a0be202ac051002e013c02a80851dde024403b802b1dbe3cccb0696fa8123003406d408580ee014400b804f005602140488f2c80ab014402780d101e6005c79180170056100c1c48eed0812228445c97991d620f4c02a40f79e420f4c75340f3801a014406dd69d1e2503460288017009e00ac75480851e5a11e4048cedf2d3a3caa028c0db01a2013c20180f301ee03ec05c809100a2058a048c00d01aa5064ae388b7102617b4048907a81f703dc00691832d2e0a4c1c888b7102617b484440f7801a506486640f381b60034a0c8ee481b7438423b80d1009e00ac1f98ee7012e0394ae396d90b3a169445b94d11976204cb0180db032e12cc28d887b0c7a0974457885681b7571c45b88132c0611dc0158cbb116a479c7298f6b09620474a6d814301fe09d47f58c7d2991035e0d0814310390346027805905f2013c06880591e4a0fcc774838705263b2a068c04f00b22b24792802b07e618d4ae38ee91d3e5b9c65d88b701320cac974887b0a32197a055c4310916118c20b84150b6a12e41898270810f118c4768431001e10549d082bc809f4284726804f28ae42fa040c0291fc901b601c80db0155013e03680d101023e5c027806d1dce0204860801722d2035c1e092ef2186021cb6688b5158e411206bc58108f24e5c06b92ee810301b477382ff01023da4013867d08f23d047a6813525b222d4190821323ce507c1d6812510f903c678f885d1da901fe3b486b900fd03be0218477004e571c09a9415116a050c16a91e72a4e076a036d0bf00da0bfa074cf1f2e423b52036d41900d9038e23b926e80db0bfc027806d21b2118c243835b2d91035e1f19414802310c4231848706b60fbc20a85e300220d74a06408f890e109c791406d80da0bfa03cc25b215d01b6027806d1ed23b9c86c90db0016438401384630c6a023c1f18079284e0b147f491e101ae094c3b9904880f30f8c32980e30d7a009c77d825300f1038e2c29414811f18d40138463011e42c412d81a501af549499685730af21d04b6d908a811f023c2188635004e118c2c283ed0d76042c858825b268e562499688110b361d048f38417254a1fc4a6d8013294a0cc2047c0d70ca61af402180271df64944aea825304b6083c13a8365229e0b6c3c2808e81af16141f69414811f1af408740838626118c29b85330eb237f203cc043004e4b64aea90f9282901ce12d90b280df01bc858406d80da097c03980831e46465406b83e3011e15cc0058499116e22d440991e72856061407184c128523dfc911935b0d7a01e484b8fcb10ba46f2047c0270016305424d8185116a479c04780e39fba40d442e8f4e811f0f8c00584c11efe1af47db849b116a479c01380430c0a023c87c92d881073b9c232864705ce097c1f180e30eea0e5c1a585610b5e16dc3ba84650106566c29c40e3ac62002c24d88b523ce002c2c38fb1011f010c6fd8ca480e701cc12f83e30ee64652039c25f2912023a036c06d1dce01cc86f40d7a84e42247db902723c24672039c00b04c6038c06b807301d20d946c2965d285503a635c821a81af002c6c280d72855038e13180270016305406b80732cba42c206bd0b30316412a039c64708ca1304039801d291e43d4a99406da1be01b485886471dce035c28395f308e2126445b881301c650aa06bd733093222dc40980d72855038e0c88fe880db1194074924f29a601cc25e954d00d9035e7f581911e3901b6323826300d9028e245805d0146019a067c3ef281903062728587060e5e0c07e40bb88ca191c1338e6f301655ac0fa403d807a1194245805d0c8e099c73791e3302217ac21784a909ca144c18386d10ebe1cf417a8677220a0e4a01ec03d264e1194245805d0c8e099c73791e3077260449b685eb085e4c1425481190a26103c3af8678816f4e447378177039e54ac11540a38512091c128404f809e4282048c1b10181013e0278e4c811f0d24323831502f6093c22b81cf003254aa03fc64721a1) (q (ReplayFast.packedGroup 6 0x2e9ca6b83fd09465c54289405f85520d4410f805f06690156001804f00aa016e0018ee280ab0aa40138137009b440477d402b8056437a01fd13922f64a34786402b805611dc243803f1cde10c4a1098030b662ba4284850d0a16003c43b974b0dba357421480210df215442ae86b5024243f201fc477000645aa01ac003217d00ae323802b090e1434a6b924d0006013c154924310d6016a018c2c7285500ae32384870006013c154802b0d6a00c473784312842600c2d98ae908ca1424007887700de2aa42af855d0aa2037c9c884cb0e0e357437c8679024208fc0b8914e80630aa44358499116e204c9a38f0f1dfa3c24768818f1e2100ae001804f055200844358499116e204c9a38f068043191c2438e6f30062ba4a0285091ab90026246805480073934026803500ee000c042800905fe11e424c88b523ce010c30282752dd600ac20490e100421224235864d007e5834a1285db0d4e4c0c1e1934d003208f2010c64d21de5b8c0ca4009810a00c402680350006008403b82f900420aa4792848908f2126445a91e709ae023c2ed800908f2507c0d080430c0a09d432686a726065d24078402188f200ac0598efa800700c402696eb1c3612c4015840918be010c23c80350552003403b840300060084aea859f01ea047424c827704f2085445a91e7283e068409280852be25c7417c8f25113601fc03e949f0ba1021602680310086575407a821504ee5bac08e8479093222d48f3941f024a021486c4003806a00348c18031009a5bac70d802b08121bbc2588c5f008611e41548077006a100c00195f12e3a46a407a811d0932084445a94c123ce1814a0f82790342049403e889b00fd01f62ed8b1f167a188403e4003805600c40268c5f006a468c01a8077005600c402691a92dd6386c20486ef18be010c23c85db000603d408e8499042222d4a6091e7163e2cf4302941f0c4209e4092807d81162cfa001c03500ee00ac018804d23525bac70d814908121bbc2588c5f0086026415484d707e6037c6cf8003235601f424e80f5023a22fc10881430232038442488008007000c2ed85830d5e249ca438091015901360188035009902460e581e680ef393401882a9006a135c04b404d85520b3a01cc039157d011624594e90073099c2b0801523c6489201ace4d006a011401c82f9002e003486a802b08ee571c0528cbb116e166c258889f05fa01da01cc04d006a00e405c8031006a013401c800d005611dca668cbb1f4e12d4b838f468073003400b882929b2421406680392316450c80e8107210100e623b80a50b3611b40944035802e02fc2348039006a02440c1877511424bec45c800b0931024600b80390122002c01a80bf0056126465d88b70962227c03bc4690c8e09a4a87852d00ee203a048d6df017d00d60228091017e11dc052859b0ac2034401a8031017e571c45e88db08ee02942cd94cd08d20aa432396df04d20ccc1af86790e823d8c7b68f75079215e4bb840d1806a00c4a6680451d4d02fe01c80bf017302e400b80d108f23ee2068c0d10056005c65d84b52e0e3fca068c045012102fe01c8031299a3ec40188477005632eca668039008a12d474f8269012a3d2205cc017232d00e601a804500a2024201ac039006211dc052859b008a0aa4773864704ce122c236803508ba13ac33c974b157a1ccc254813c80730114773848b019a00e2026cee7008b0bfc0188017008a013405c80bf01663dca05fc02b2f7e049c05cc2a90056571ca66949d116e094c7c3877506e5013601880b904aa094c0268045002e113c8788475093222dc7c38775217502e6026804529a211d400b96df233d01360228031055200acae3949d116e094c12a8f870eea1da428b804d2dbe451a022c031008a025c11740b388f23d3407a88b50556059a04bd4cd1ed1011611780312b8e22dc409942b08ee0294015949d017e02cc20180970172110ca7485c52b8e22e497688bd0ffe00ac23b8cbb2322464c0268217270e4f4c2ff804503a902e62cd825327fe46440269198812f00c4ae388b7102650ac45c92ed117a1ffc23b80a5005632ec377809708060fcca5e84b30a3621ec31d863d0172201c2f98217270e4f4c4158443008a0534a748325064502fe11780312ffe09d4015840308ee571c0528cbb116e22f445c8813263224643ff92ed285602fc2f98217270e4f4c55f82b7008a03fc2e2868b2f4a17fa05fc09721b202e637783f30a3603aa059c031002e438401580bf293902be0e0923080ff012cbb44077a62a004c87a824d11d501be217860d085101460668829091600e60579230800700e42ed84030b061e4c1f386af124e4cbc0289439038a000c05940558f261abc34e403180624282028c1df01ae078a018c0311d6a00c4028804f00aa113c00b8403283201bc00680b9087a461400b891300fe0354146826323c6034c57b85ef03365d5458f406f802e50640f2844f0806506405c843d002e02e4037828d04c6478c25780d30bde066c1f98f271e3e17dc3c288b51ac2378433f80e880df035435c87690b0a0fb43fa85850a6a58ec7d5406d88ee11d48df40558062013ca0c81992832016417c403180a24ff4028804f00da00c4729801700160154a68849904a622dc45e88131f0e236cb018f6d1ca6005c7dc8e53002e002c03f87751f76) (ReplayFast.packedGroup 6 0x340048021002a002cabe8f668017002400540218012000c02780130016085c00a8259272e487ca65847108ea09d402080c9037a07ca00ac009001e0be2004c015003e000c02780090026004412c93972afa40e200ac00f0006013c154801f01be002400280130ca6005435f864d2b46008413a8f41264a3a9a010c00f0006013c15480df000a08d410b80130ca6005435f804b0f262b843d4864d0cfa2b4c29e800d159a0d5c1d784230bce1e3c56b894f12a623249478583287e02f456c856b043a06840dc8071153e4ca4187880926da2b4418891e71546577cb138f3c803f0024001804f0026004412c921f272e09d423a97ff21b50046773800f806a529c0048003009e085c00784791e82317c24c8277005222f445a88b92632479c976962700e20494001804f002642c40a882570571003e7b481ed0012004c0028003009e085c15482350ca616f422182e319f1002e00282a280134374002c009006a0bfc0088003009e004c15486530862474468f859b0b6a002c15e90db0ade094c00785730af2001404186c0801f03e4009400b8862347c00882bd0862007c00890db001643648e8859b002615d4114400b8016465c054800f294e42c200fc0350042003400f90ca804300d418282fe80230044004c0091dcd004601a82ff00220bfc01080530069008601a802105fe00ec2338431082e529c2cd8003009e004c01191970c6a15bc129865d1212479ca2a8fb08047000c027801321c242c4bb680231211008601a82ff090e00ec23382b50862105c03580ce801f004c001804f093622dc46992e90119002617f80130006013c01a80210012003ca0e881123ce20644878259004e438415e944b1086021c2cd865d088e0a5c6db82752c621abca12400f80420092004c003009e00840098035004a0964870800911da003c218846307f6105c3198ab28013176ca0e881123ce0964013800908f2507c0d0892721b204b487140098bb63ec44218ec500123eea012c003009e004ca0e88110047479ca2a8f688043004c001804f004200d494b90e0804313d4a0e401385fe393400990de803f00ec05540138026008400f82690ade000c02797c904d2025404080030045007e001804f003e005cbf396df04d2191c1af91011eca430c86390c90af205aa00fc003009e5f9c00b80251eca430486190c70aea007a012c26908da191c24380932d6e117428492bf2e9619e436e87712a2a0cba011d2d91f2d00860288012802b0aa4be4823515b5004e86f8013002a000c0278021002e010c0164021aafa437200ac013002a3b9c7b48647002e000c02782a909160174a6b97c900421414281954d0ac20ccc129934710324c641598275016d008624580170006013c15480210176005c34a803c8043005c01193210041008e323848b29ae119400b8003009e0aa4bff80932d6e55ac2848275053a0d4c86e921f04a6602c12786790d8607aca584021804e000c02782a909324e5c02f88b704aa0d4440995530146410a00ac01300b600540108003002e440402780231eca000c0278017055200942218044804b04dc9cb40239eca4304245805d018606840d897c92186411427781688043000c00b9101004e013c15480df0046008486340238006013c15480df0916005c01c8003009e0aa409b8efa8043005c01084f500d9008601382a910d6013200ac017000600540108d571f410086b6f8017000600846ab80491f3100860138003009e015400180af09ea00c200ad6df004e000c02780170552037c863853d2b8e527445b82551026027c033813b2265004e001804f0552005405a80df21be02d415480170c8e42fc21894210b662ba423280130042099c2b086792d2a093c3b88068804342fc0108ee7284216ccba5802508ca2ba43238017007e00ac13292a5097e1b743ae867904a654949a3857306ca20448cf96db004500fe57484b1300600fc030405f80be4e5a030c0170be6018a01fc0430552480c40f8813268e087c1a8937106690086a108013001e119457498030862191cb6f848701265adca6b8429004221dca47855d2aa21ad4336908d21c500ae0219203003e207c409934704a609541af8364802b000c01f802b21be000c02782a90c8e099c0308015086250842d98ae908ca004cba585610cf25a54127877100de01a61dd81f91a720a9a00ac0031f2e000c783848b002a0184001806880db009c0334069804e440424c88b71026019e8609553030d01861338647090e00d42d9846529ae5d2c04986790a1204f2015c003005600fe00b9169252e0182015c003009e00fc01580e300ce3bba015c03f00563da43238003009e0aa4245824b079e44047c7886b04ca3b8c0019347102622dc24d83770006430a02acf8501623e8201fc02b0006013c00896df007d00ae01580550006013c79180e306864d1c40988b70206126a033c02706863bea02ac02b00a9018e06590ea80ab191c02a85b32e96000c027806d22aa2ba4258980300c63aac74e8ea3022e3aa2031d15508622ba425884653006122c5d3806f29ae128caa894050d6a018c77484ed174e122c001804f0552029c24a887700d20304033406d8862508457484b1004a600c02f9347293a204c45b807700de501435a8499093a01b42bd973280ef3e4c7e081f71f8901be37f84650916))) (q (ReplayFast.packedGroup 4 0xc00b803701ba0f8c00982d705ba0314359923308c64c0c103808903b2435c1488761025d001600480170032000c24493310bc257d4a368451051e1934050801b003e10cc02b93f3013a00dc06e94372596514ca1a839907b60014008800e803f0024244800308c6537c200401ba162000c00c8009002e57d470780a100e657d4707843300ae00dc06e94372596514ca1a83db0732001415d82cb04750066050800d0012006403c913d0066006c2bd80e6803300640be8002803302840068479000601e406282d1071a3bea00ac25f068a4eb2009c48d07c60374326825f051e5eec9d682d7003a00642cb81e9068a4a1c35391e5037205042aa81e0801f42c43a7800e802350441a79270801f21dca9d81471862306403a824306d62fba002d25f0efa0e240024009801a0024005c0010005002686580030012118ca4096c701ba0b92004c2ff000610cc02b8037000247cc06e9437259650d41858309018e48948e4955d214d001602b843328cd000e72680130006013c0068005001e00240058f0522be096410b93972afa487ca6584751f2a09d4020896f22b9002e001804f0026004412c8027283a205440992ed116e002c10b921b2afa487c9c395c700e20c74023400b8006013c0098011003e00240028f9d004e01ea004c003009e) (q (ReplayFast.packedGroup 3 0x34004802f1976171c25890d902260634076400d801211e401780050006001c00796d92b8e32ecbdf859b116e12c412988131f0e3d7400685dd1fd100360028003000e03740ad82c30019003e86f800f0003000c1548000801f42840058059001100360028f910005002e0058ee72d6a000a004d0bf000b000c000800901b2001404d8008800b000c032855b0012001400a8003006e004400785f3000a028400684790a2a002412f93ad051e000c06e83e300260b5c16e86b324664c0cb18858722ea5edc0ab901e801f00240028015000600dc0078011886650da007c00d0be6002400297bb03d6007412f93ad051e) (ReplayFast.packedGroup 1 0x4850800302fa00140018007001602d400685f301ca0022006c00f002e4384001800b08f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36401 : (runProg 6 (evenMask 217) (s36401,get4 s36401 0) p36401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h56 h78 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u40 := (R (R (R (R (R Z7539 u18 18) u44 44) u82 82) u104 104) u108 108)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,Z7235,(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z4372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5112 u78 78),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z5854,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z183,Z3578,Z7368,Z183⟩,⟨(R Z1170 u21 21),Z4668,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1972 37),Z5232,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2821,(R (R Z6863 u44 44) u108 108),Z2821,Z2821⟩⟩,⟨⟨Z473,Z3799,Z7634,Z473⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4842 u8 8),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u101 Z2304 101),(R Z5380 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z6986,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R Z4036 u8 8) u56 56),(R (R Z7778 u44 44) u108 108),(R (R Z669 u69 69) u78 78)⟩,⟨Z1530,Z4949,Z1530,Z1530⟩,⟨(R u80 Z2465 80),(R Z5604 u56 56),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3210,Z7114,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3385,(R (R Z7272 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R Z1015 u18 18),Z4464,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1788 u36 36),(R Z5131 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2690,(R (R Z6741 u44 44) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3635,(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),(R (R Z4751 u8 8) u78 78),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2070 57),(R Z5270 u36 36),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨(R Z511 u78 78),Z3835,Z7673,(R Z511 u78 78)⟩,⟨(R u27 Z1402 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z5432,Z2345,Z2345⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7018 u44 44) u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z724,Z4116,(R (R Z7826 u44 44) u108 108),Z724⟩,⟨(R u27 Z1558 27),Z4997,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2552,Z5674,Z2552,Z2552⟩,⟨(R Z3259 u123 123),Z7135,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z7308 u18 18) u82 82),Z88⟩,⟨(R u85 Z1072 85),(R Z4539 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5172 u78 78),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u101 Z2729 101),Z6774,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z347 u69 69),Z3708,(R (R Z7525 u18 18) u82 82),(R Z347 u69 69)⟩,⟨Z1233,(R Z4776 u8 8),Z1233,Z1233⟩,⟨Z2161,(R Z5307 u56 56),Z2161,Z2161⟩,⟨(R Z2909 u104 104),Z6911,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z560,Z3874,Z7700,Z560⟩,⟨(R Z1470 u25 25),(R (R Z4898 u8 8) u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2389,Z5509,Z2389,Z2389⟩,⟨Z3158,Z7041,Z3158,Z3158⟩⟩,⟨⟨Z765,(R Z4172 u78 78),Z765,Z765⟩,⟨(R u91 Z1596 91),(R Z5060 u78 78),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u82 82),(R Z5715 u36 36),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R Z3286 u56 56),Z7161,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,Z7338,(R u65 Z130 65)⟩,⟨(R u85 Z1124 85),Z4600,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5195,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6823,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3760,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z406⟩,⟨Z1253,(R Z4798 u8 8),Z1253,Z1253⟩,⟨Z2214,Z5356,Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R (R Z6948 u18 18) u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z608 80),(R Z3984 u8 8),Z7740,(R u80 Z608 80)⟩,⟨Z1506,(R Z4918 u78 78),Z1506,Z1506⟩,⟨Z2424,(R Z5550 u36 36),Z2424,Z2424⟩,⟨Z3194,(R (R Z7083 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z828 80),Z4260,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u80 Z1644 80),(R Z5086 u78 78),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2632,(R Z5782 u36 36),Z2632,Z2632⟩,⟨Z3305,(R (R Z7203 u18 18) u82 82),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7244,(R u1 Z9 1)⟩,⟨(R u91 Z980 91),Z4400,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5117 u36 36) u78 78),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2677,Z5866,Z2677,Z2677⟩⟩,⟨⟨Z187,Z3593,(R (R Z7380 u44 44) u108 108),Z187⟩,⟨(R u85 Z1175 85),Z4684,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1996 101),Z5242,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2830 u56 56),(R (R Z6868 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z488,Z3810,Z7646,Z488⟩,⟨(R u91 Z1387 91),(R Z4848 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z5400,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3052,Z6995,Z3052,Z3052⟩⟩,⟨⟨Z678,(R Z4052 u78 78),Z7784,Z678⟩,⟨Z1537,Z4979,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z5618,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3232 u59 59),(R (R Z7121 u44 44) u108 108),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R (R Z7276 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1032,Z4480,Z1032,Z1032⟩,⟨Z1813,(R Z5135 u78 78),Z1813,Z1813⟩,⟨Z2695,(R (R Z6750 u18 18) u82 82),Z2695,Z2695⟩⟩,⟨⟨Z289,Z3642,(R (R Z7509 u18 18) u82 82),Z289⟩,⟨Z1201,(R (R (R Z4758 u8 8) u36 36) u78 78),Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z5285,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2886,Z6895,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z524 27),Z3841,Z7679,(R u27 Z524 27)⟩,⟨(R u91 Z1422 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R Z5467 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z3117 57),Z7022,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4133 u78 78),(R (R Z7830 u44 44) u108 108),(R Z745 u16 16)⟩,⟨(R u27 Z1565 27),Z5021,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u18 18),Z5690,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3264,Z7140,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3477,(R (R (R (R Z7313 u18 18) u44 44) u82 82) u108 108),(R u1 Z92 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4551,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1885 37),(R Z5176 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2738 101),(R (R Z6796 u18 18) u82 82),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z352 u69 69),Z3719,(R (R Z7530 u18 18) u82 82),(R Z352 u69 69)⟩,⟨Z1239,(R Z4782 u8 8),Z1239,Z1239⟩,⟨(R Z2165 u108 108),Z5327,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2923 57),Z6916,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z586 u16 16),Z3880,(R (R Z7714 u44 44) u108 108),(R Z586 u16 16)⟩,⟨(R u85 Z1481 85),(R Z4902 u8 8),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2401,Z5523,Z2401,Z2401⟩,⟨Z3173,(R (R Z7046 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z810 80),(R Z4188 u78 78),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1621,(R Z5067 u78 78),Z1621,Z1621⟩,⟨Z2597,Z5737,Z2597,Z2597⟩,⟨Z3293,Z7170,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z155,Z3550,(R (R Z7346 u44 44) u108 108),Z155⟩,⟨(R u85 Z1131 85),Z4616,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1939 101),Z5201,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2792,Z6827,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R (R Z7554 u18 18) u82 82),(R u65 Z437 65)⟩,⟨(R (R Z1332 u18 18) u25 25),(R (R Z4803 u8 8) u36 36),(R (R Z1332 u18 18) u25 25),(R (R Z1332 u18 18) u25 25)⟩,⟨(R (R Z2221 u108 108) u123 123),Z5360,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u57 Z2951 57),(R (R Z6953 u18 18) u82 82),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z621,(R Z4000 u8 8),(R (R Z7751 u44 44) u108 108),Z621⟩,⟨Z1510,Z4924,Z1510,Z1510⟩,⟨Z2430,Z5579,Z2430,Z2430⟩,⟨Z3198,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4292,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u80 Z1649 80),(R Z5091 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2641 u123 123),(R Z5787 u36 36),(R Z2641 u123 123),(R Z2641 u123 123)⟩,⟨Z3310,(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7252,(R u65 Z21 65)⟩,⟨Z995,Z4416,Z995,Z995⟩,⟨Z1758,(R Z5121 u78 78),Z1758,Z1758⟩,⟨Z2681,Z6714,Z2681,Z2681⟩⟩,⟨⟨Z191,Z3614,Z7386,Z191⟩,⟨Z1180,Z4704,Z1180,Z1180⟩,⟨(R u101 Z2000 101),(R Z5248 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2837,Z6872,Z2837,Z2837⟩⟩,⟨⟨Z500,Z3817,Z7650,Z500⟩,⟨Z1394,(R Z4856 u8 8),Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z5406,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7000,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z688,Z4076,(R (R Z7818 u44 44) u108 108),Z688⟩,⟨(R Z1547 u78 78),Z4986,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2516 121),(R Z5639 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3240,Z7125,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,Z7281,(R u1 Z44 1)⟩,⟨(R Z1036 u82 82),Z4508,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1847,(R Z5146 u78 78),Z1847,Z1847⟩,⟨Z2699,Z6760,Z2699,Z2699⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3663,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),(R (R Z297 u69 69) u78 78)⟩,⟨Z1212,(R (R (R Z4764 u8 8) u56 56) u78 78),Z1212,Z1212⟩,⟨Z2117,Z5296,Z2117,Z2117⟩,⟨Z2892,Z6900,Z2892,Z2892⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R (R Z7690 u44 44) u108 108),(R u91 Z544 91)⟩,⟨(R u91 Z1426 91),(R Z4882 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2376,Z5487,Z2376,Z2376⟩,⟨(R u121 Z3136 121),Z7026,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4141 u78 78),Z7836,(R u80 Z752 80)⟩,⟨(R u27 Z1572 27),Z5039,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2578,(R Z5703 u56 56),Z2578,Z2578⟩,⟨Z3270,(R (R Z7152 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3508,(R (R Z7317 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4564 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1891 101),(R Z5180 u78 78),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6801 u18 18) u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u80 Z384 80),Z3735,(R (R Z7535 u18 18) u82 82),(R u80 Z384 80)⟩,⟨Z1243,(R Z4788 u8 8),Z1243,Z1243⟩,⟨(R Z2169 u108 108),Z5337,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2931 121),Z6922,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3885,Z7718,(R (R Z590 u16 16) u44 44)⟩,⟨(R u85 Z1493 85),(R Z4906 u78 78),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2409,Z5529,Z2409,Z2409⟩,⟨Z3180,(R (R Z7054 u18 18) u82 82),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z820 80),Z4220,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1630 u16 16),(R Z5074 u78 78),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2615 u59 59),(R Z5762 u36 36),(R Z2615 u59 59),(R Z2615 u59 59)⟩,⟨Z3297,Z7177,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3566,Z7353,(R (R Z166 u8 8) u36 36)⟩,⟨Z1141,Z4644,Z1141,Z1141⟩,⟨Z1958,Z5205,Z1958,Z1958⟩,⟨Z2800,(R (R Z6841 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R Z455 u89 89),Z3783,(R (R Z7559 u18 18) u82 82),(R Z455 u89 89)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4810 u8 8),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u37 Z2281 37),(R Z5369 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2955 57),(R (R Z6957 u18 18) u82 82),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z630,(R (R Z4012 u8 8) u36 36),Z7756,Z630⟩,⟨Z1514,Z4932,Z1514,Z1514⟩,⟨Z2434,Z5589,Z2434,Z2434⟩,⟨Z3202,(R (R Z7092 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u27 Z941 27),Z4304,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,(R Z5101 u78 78),Z1659,Z1659⟩,⟨(R Z2646 u123 123),Z5844,(R Z2646 u123 123),(R Z2646 u123 123)⟩,⟨Z3314,(R (R Z7212 u18 18) u82 82),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R (R Z7258 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1009,Z4436,Z1009,Z1009⟩,⟨Z1762,(R Z5125 u78 78),Z1762,Z1762⟩,⟨Z2686,(R (R Z6734 u18 18) u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3619,Z7397,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1186 85),Z4724,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R Z5254 u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2842,Z6882,Z2842,Z2842⟩⟩,⟨⟨(R Z507 u78 78),Z3824,(R (R Z7669 u44 44) u108 108),(R Z507 u78 78)⟩,⟨(R u27 Z1398 27),(R (R Z4860 u8 8) u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2335,(R Z5413 u56 56),Z2335,Z2335⟩,⟨(R (R Z3099 u108 108) u123 123),Z7007,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨(R Z693 u16 16),Z4096,(R (R Z7822 u44 44) u108 108),(R Z693 u16 16)⟩,⟨(R Z1551 u78 78),Z4993,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2537,(R Z5659 u56 56),Z2537,Z2537⟩,⟨Z3251,Z7131,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3445,Z7287,(R u65 Z66 65)⟩,⟨Z1040,Z4524,Z1040,Z1040⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5158 u78 78),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u37 Z2708 37),Z6768,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3691,(R (R Z7519 u18 18) u82 82),(R Z323 u8 8)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4768 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2148,Z5301,Z2148,Z2148⟩,⟨Z2900,Z6906,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z554 91),Z3864,Z7694,(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),(R Z4888 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u78 78),(R Z5499 u56 56),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3143 121),Z7032,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4152 u36 36) u78 78),Z7843,(R u80 Z757 80)⟩,⟨(R u91 Z1586 91),Z5049,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2588,(R Z5711 u36 36),Z2588,Z2588⟩,⟨Z3277,(R (R Z7156 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,Z7333,(R u65 Z125 65)⟩,⟨Z1111,(R Z4580 u36 36),Z1111,Z1111⟩,⟨(R u101 Z1896 101),(R (R Z5188 u56 56) u78 78),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2771,(R (R Z6805 u18 18) u82 82),Z2771,Z2771⟩⟩,⟨⟨Z391,Z3750,(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),Z391⟩,⟨Z1249,(R Z4792 u8 8),Z1249,Z1249⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5348 u56 56),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2940 121),Z6927,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z596 80),Z3892,(R (R Z7734 u44 44) u108 108),(R u80 Z596 80)⟩,⟨Z1502,(R Z4912 u78 78),Z1502,Z1502⟩,⟨Z2416,(R Z5544 u36 36),Z2416,Z2416⟩,⟨Z3187,Z7062,Z3187,Z3187⟩⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R Z4240 u56 56),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R u80 Z1635 80),(R Z5082 u78 78),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2623,(R (R Z5775 u36 36) u56 56),Z2623,Z2623⟩,⟨Z3301,Z7182,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z179,Z3572,Z7359,Z179⟩,⟨Z1156,(R Z4660 u56 56),Z1156,Z1156⟩,⟨(R u40 (R u37 Z1962 37) 40),(R Z5218 u56 56),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2804,Z6845,Z2804,Z2804⟩⟩,⟨⟨Z463,Z3789,(R (R Z7563 u18 18) u82 82),Z463⟩,⟨(R u27 Z1363 27),(R Z4819 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2291 37),(R Z5376 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),Z6977,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z663,(R Z4028 u8 8),Z7765,Z663⟩,⟨Z1519,Z4940,Z1519,Z1519⟩,⟨(R u40 Z2443 40),(R Z5594 u56 56),(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3206,Z7108,Z3206,Z3206⟩⟩,⟨⟨(R u27 Z956 27),(R Z4355 u56 56),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5107 u78 78),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2656,Z5850,Z2656,Z2656⟩,⟨Z3319,Z7229,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,Z7238,(R u1 Z5 1)⟩,⟨(R u91 Z973 91),Z4380,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1712,(R Z5113 u78 78),Z1712,Z1712⟩,⟨Z2674,(R Z5857 u56 56),Z2674,Z2674⟩⟩,⟨⟨Z184,Z3579,(R (R Z7377 u44 44) u108 108),Z184⟩,⟨(R Z1171 u21 21),Z4672,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨(R u37 Z1973 37),Z5235,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2824,(R (R Z6865 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z475,Z3800,(R (R Z7636 u44 44) u108 108),Z475⟩,⟨(R u91 Z1379 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R Z5381 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),Z6988,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4040 u8 8),(R (R Z7779 u44 44) u108 108),(R Z670 u69 69)⟩,⟨Z1531,(R Z4962 u56 56),Z1531,Z1531⟩,⟨(R u80 Z2471 80),(R Z5611 u36 36),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3211,Z7115,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R Z7273 u44 44) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z1021,Z4468,Z1021,Z1021⟩,⟨Z1799,(R Z5132 u78 78),Z1799,Z1799⟩,⟨Z2691,Z6742,Z2691,Z2691⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3637,(R (R Z7506 u18 18) u82 82),(R (R Z271 u8 8) u38 38)⟩,⟨Z1193,(R (R Z4752 u8 8) u78 78),Z1193,Z1193⟩,⟨(R u121 Z2093 121),(R (R Z5273 u36 36) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,Z6890,Z2856,Z2856⟩⟩,⟨⟨Z512,Z3837,Z7674,Z512⟩,⟨(R u27 Z1403 27),(R (R Z4865 u8 8) u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,(R Z5439 u56 56),Z2348,Z2348⟩,⟨Z3105,(R (R Z7019 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z735,Z4120,(R (R Z7827 u44 44) u108 108),Z735⟩,⟨(R u27 Z1559 27),Z4999,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,Z5675,Z2553,Z2553⟩,⟨(R Z3260 u123 123),Z7136,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R (R Z7309 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R u85 Z1073 85),(R Z4540 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5173 u78 78),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u101 Z2732 101),Z6777,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z348 u69 69),Z3713,(R (R Z7526 u18 18) u82 82),(R Z348 u69 69)⟩,⟨Z1234,(R Z4777 u8 8),Z1234,Z1234⟩,⟨Z2162,(R Z5308 u56 56),Z2162,Z2162⟩,⟨(R Z2910 u104 104),Z6912,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z565,Z3875,Z7703,Z565⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R Z4899 u8 8) u56 56),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨Z2392,(R Z5511 u36 36),Z2392,Z2392⟩,⟨Z3168,Z7042,Z3168,Z3168⟩⟩,⟨⟨Z776,(R (R Z4176 u56 56) u78 78),Z776,Z776⟩,⟨(R u91 Z1597 91),(R Z5061 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2593 u82 82),(R Z5734 u56 56),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R Z3288 u56 56),Z7164,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨Z139,Z3546,Z7339,Z139⟩,⟨(R u85 Z1125 85),Z4604,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1936 101),Z5196,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2781,Z6824,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z411 1),Z3762,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),(R u1 Z411 1)⟩,⟨(R (R Z1329 u18 18) u25 25),(R Z4800 u8 8),(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5357,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2948 57),(R (R Z6949 u18 18) u82 82),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z615 u108 108),(R Z3988 u8 8),(R (R Z7748 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1507,(R Z4919 u78 78),Z1507,Z1507⟩,⟨Z2425,Z5567,Z2425,Z2425⟩,⟨Z3195,(R (R Z7084 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z4268,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨(R u80 Z1646 80),(R Z5088 u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2633,(R (R Z5783 u36 36) u56 56),Z2633,Z2633⟩,⟨Z3307,(R (R Z7204 u18 18) u82 82),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z7248,(R u1 Z11 1)⟩,⟨(R u91 Z982 91),Z4404,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1737 u38 38),(R Z5118 u78 78),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,(R Z5869 u56 56),Z2678,Z2678⟩⟩,⟨⟨Z188,Z3595,(R (R Z7382 u44 44) u108 108),Z188⟩,⟨(R u85 Z1176 85),Z4688,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1997 101),(R Z5243 u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2831 u56 56),Z6869,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z489,Z3811,Z7647,Z489⟩,⟨(R u91 Z1388 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z5401,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3070,Z6996,Z3070,Z3070⟩⟩,⟨⟨Z679,Z4056,Z7785,Z679⟩,⟨Z1539,Z4983,Z1539,Z1539⟩,⟨(R u57 Z2497 57),Z5633,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R Z3233 u59 59),Z7122,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R (R Z7277 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1033,Z4488,Z1033,Z1033⟩,⟨Z1814,(R Z5136 u78 78),Z1814,Z1814⟩,⟨Z2696,(R (R Z6757 u44 44) u108 108),Z2696,Z2696⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3644,(R (R Z7510 u18 18) u82 82),(R (R Z294 u69 69) u78 78)⟩,⟨Z1202,(R (R Z4759 u8 8) u78 78),Z1202,Z1202⟩,⟨(R u121 Z2106 121),Z5292,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2887,Z6896,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z529 27),Z3854,Z7680,(R u27 Z529 27)⟩,⟨(R u91 Z1423 91),(R Z4874 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R (R Z5469 u36 36) u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3118 57),Z7023,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4135 u78 78),(R (R Z7831 u44 44) u108 108),(R Z747 u16 16)⟩,⟨(R u27 Z1566 27),Z5029,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,(R Z5694 u56 56),Z2568,Z2568⟩,⟨Z3265,Z7142,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3479,(R (R Z7314 u18 18) u82 82),(R u1 Z99 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4552,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5177 u78 78),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2740 101),(R (R Z6797 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z380,Z3721,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z380⟩,⟨Z1240,(R Z4783 u8 8),Z1240,Z1240⟩,⟨(R Z2166 u108 108),Z5328,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2924 57),(R (R Z6918 u18 18) u82 82),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3881,(R (R Z7715 u44 44) u108 108),(R (R Z587 u16 16) u44 44)⟩,⟨(R u85 Z1482 85),(R Z4903 u8 8),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2403,Z5525,Z2403,Z2403⟩,⟨Z3174,Z7047,Z3174,Z3174⟩⟩,⟨⟨(R u80 Z811 80),Z4204,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1627 u16 16),(R Z5068 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2600,(R Z5747 u56 56),Z2600,Z2600⟩,⟨Z3294,Z7171,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3551,Z7347,(R Z162 u8 8)⟩,⟨Z1135,Z4620,Z1135,Z1135⟩,⟨(R u101 Z1940 101),Z5202,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2793,Z6829,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R (R Z7555 u18 18) u82 82),(R u65 Z441 65)⟩,⟨Z1345,(R Z4806 u8 8),Z1345,Z1345⟩,⟨(R Z2222 u123 123),Z5361,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2952 57),(R (R Z6954 u18 18) u82 82),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z622,(R Z4004 u8 8),(R (R Z7752 u44 44) u108 108),Z622⟩,⟨Z1511,Z4925,Z1511,Z1511⟩,⟨Z2431,(R Z5583 u56 56),Z2431,Z2431⟩,⟨Z3199,(R (R Z7089 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4296,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u80 Z1651 80),(R (R Z5092 u36 36) u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2642 u123 123),Z5800,(R Z2642 u123 123),(R Z2642 u123 123)⟩,⟨Z3311,(R (R Z7209 u18 18) u82 82),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z7253,(R u65 Z22 65)⟩,⟨Z999,Z4424,Z999,Z999⟩,⟨Z1759,(R Z5122 u78 78),Z1759,Z1759⟩,⟨Z2682,(R (R Z6717 u18 18) u82 82),Z2682,Z2682⟩⟩,⟨⟨Z192,Z3615,Z7390,Z192⟩,⟨Z1182,(R Z4712 u56 56),Z1182,Z1182⟩,⟨(R Z2009 u104 104),Z5251,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2839,Z6875,Z2839,Z2839⟩⟩,⟨⟨Z501,Z3818,(R (R Z7653 u44 44) u108 108),Z501⟩,⟨(R u27 Z1395 27),(R Z4857 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,(R Z5408 u56 56),Z2325,Z2325⟩,⟨(R (R Z3076 u44 44) u59 59),(R (R Z7002 u44 44) u108 108),(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z689,Z4080,(R (R Z7819 u44 44) u108 108),Z689⟩,⟨Z1548,Z4988,Z1548,Z1548⟩,⟨(R u121 Z2519 121),Z5644,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3245,Z7126,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,Z7282,(R u65 Z62 65)⟩,⟨(R Z1037 u82 82),Z4512,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1848,(R (R Z5148 u36 36) u78 78),Z1848,Z1848⟩,⟨Z2700,Z6761,Z2700,Z2700⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3666,(R (R Z7516 u18 18) u82 82),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4765 u8 8) u78 78),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2122,Z5298,Z2122,Z2122⟩,⟨Z2894,Z6901,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z546 91),Z3861,Z7691,(R u91 Z546 91)⟩,⟨(R u91 Z1427 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u78 78),(R Z5490 u56 56),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3137 121),Z7027,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4143 u78 78),Z7837,(R u80 Z753 80)⟩,⟨(R u91 Z1580 91),Z5040,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2579,Z5705,Z2579,Z2579⟩,⟨Z3271,(R (R Z7153 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3509,(R (R Z7318 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z1095,(R Z4568 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1892 101),(R Z5182 u78 78),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,(R (R Z6802 u18 18) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z385,Z3743,(R (R Z7536 u18 18) u82 82),Z385⟩,⟨Z1245,(R (R Z4789 u8 8) u36 36),Z1245,Z1245⟩,⟨Z2170,Z5340,Z2170,Z2170⟩,⟨(R u121 Z2932 121),Z6923,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3886,Z7719,(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1496 u89 89),(R Z4907 u78 78),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2411,(R Z5532 u36 36),Z2411,Z2411⟩,⟨Z3181,Z7056,Z3181,Z3181⟩⟩,⟨⟨(R u80 Z821 80),Z4228,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1631 u16 16),(R Z5075 u78 78),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2616 u59 59),(R Z5765 u36 36),(R Z2616 u59 59),(R Z2616 u59 59)⟩,⟨Z3298,Z7178,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3568,(R (R Z7355 u44 44) u108 108),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1147 u82 82),Z4648,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5206,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2801,Z6842,Z2801,Z2801⟩⟩,⟨⟨Z459,Z3784,(R (R Z7560 u18 18) u82 82),Z459⟩,⟨(R Z1356 u89 89),(R Z4811 u8 8),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u37 Z2285 37),(R Z5373 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),(R (R Z6958 u18 18) u82 82),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z640,(R Z4016 u8 8),Z7758,Z640⟩,⟨Z1515,Z4934,Z1515,Z1515⟩,⟨Z2435,Z5591,Z2435,Z2435⟩,⟨Z3203,(R (R Z7093 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u27 Z945 27),Z4308,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5102 u78 78),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2647,(R Z5847 u56 56),Z2647,Z2647⟩,⟨Z3315,(R (R Z7213 u18 18) u82 82),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,Z7259,(R u65 Z27 65)⟩,⟨(R Z1011 u18 18),Z4452,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1763,(R Z5127 u78 78),Z1763,Z1763⟩,⟨Z2687,Z6736,Z2687,Z2687⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3620,(R (R Z7501 u18 18) u82 82),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1187 85),Z4728,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z5255,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2850,Z6883,Z2850,Z2850⟩⟩,⟨⟨(R Z508 u78 78),Z3825,(R (R Z7670 u44 44) u108 108),(R Z508 u78 78)⟩,⟨(R u27 Z1399 27),(R (R Z4861 u8 8) u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2336,(R Z5414 u56 56),Z2336,Z2336⟩,⟨(R Z3100 u123 123),Z7008,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z694 u16 16),Z4104,(R (R Z7823 u44 44) u108 108),(R Z694 u16 16)⟩,⟨(R Z1552 u78 78),Z4994,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2541,(R (R Z5668 u36 36) u56 56),Z2541,Z2541⟩,⟨Z3253,Z7132,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,Z7289,(R u65 Z68 65)⟩,⟨(R Z1041 u82 82),Z4528,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5159 u78 78),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u37 Z2712 37),Z6769,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3692,(R (R Z7520 u18 18) u82 82),(R Z324 u8 8)⟩,⟨Z1228,(R Z4769 u8 8),Z1228,Z1228⟩,⟨Z2150,(R Z5303 u56 56),Z2150,Z2150⟩,⟨Z2903,Z6907,Z2903,Z2903⟩⟩,⟨⟨(R u91 Z555 91),Z3866,Z7696,(R u91 Z555 91)⟩,⟨Z1446,(R (R Z4890 u8 8) u56 56),Z1446,Z1446⟩,⟨(R Z2381 u78 78),(R Z5503 u56 56),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3144 121),Z7033,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4156 u78 78),Z7846,(R u80 Z758 80)⟩,⟨(R u91 Z1590 91),(R Z5053 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2589 u82 82),(R Z5712 u36 36),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3280,(R (R Z7157 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,Z7334,(R u65 Z126 65)⟩,⟨Z1115,(R Z4584 u36 36),Z1115,Z1115⟩,⟨(R u101 Z1898 101),(R Z5190 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6819,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u80 Z393 80),Z3756,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),(R u80 Z393 80)⟩,⟨Z1250,(R (R Z4795 u8 8) u56 56),Z1250,Z1250⟩,⟨(R (R Z2195 u44 44) u59 59),Z5349,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2942 121),Z6929,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z602 80),Z3906,Z7735,(R u80 Z602 80)⟩,⟨Z1503,(R Z4913 u78 78),Z1503,Z1503⟩,⟨Z2418,(R Z5545 u36 36),Z2418,Z2418⟩,⟨Z3188,Z7064,Z3188,Z3188⟩⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z4244,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R u80 Z1640 80),(R Z5083 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2626,(R Z5776 u36 36),Z2626,Z2626⟩,⟨Z3302,Z7184,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z180,Z3574,(R (R Z7363 u44 44) u108 108),Z180⟩,⟨Z1158,Z4664,Z1158,Z1158⟩,⟨(R u37 Z1969 37),Z5221,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,Z6846,Z2805,Z2805⟩⟩,⟨⟨Z466,Z3791,(R (R Z7564 u18 18) u82 82),Z466⟩,⟨(R u27 Z1365 27),(R (R Z4822 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2294 37),(R Z5377 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2976 121),Z6978,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R Z4032 u8 8),Z7766,(R (R Z665 u69 69) u78 78)⟩,⟨Z1520,Z4945,Z1520,Z1520⟩,⟨(R u40 Z2449 40),Z5595,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3207,(R (R Z7111 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z964 91),(R Z4356 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5108 u78 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2662,Z5851,Z2662,Z2662⟩,⟨Z3321,(R (R Z7231 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R (R Z7241 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u91 Z977 91),(R Z4384 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5115 u78 78),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2675,(R Z5858 u56 56),Z2675,Z2675⟩⟩,⟨⟨Z185,Z3589,(R (R Z7378 u44 44) u108 108),Z185⟩,⟨Z1173,Z4676,Z1173,Z1173⟩,⟨(R u37 Z1974 37),Z5240,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2827 u56 56),(R (R Z6866 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z478,Z3805,Z7640,Z478⟩,⟨(R u91 Z1380 91),(R Z4846 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),Z5398,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),Z6992,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z676,(R Z4044 u8 8),(R (R Z7780 u44 44) u108 108),Z676⟩,⟨Z1533,Z4967,Z1533,Z1533⟩,⟨(R u80 Z2477 80),(R (R Z5613 u36 36) u56 56),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3219,Z7118,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3390,(R (R Z7274 u44 44) u108 108),Z35⟩,⟨Z1022,Z4472,Z1022,Z1022⟩,⟨Z1801,(R Z5133 u78 78),Z1801,Z1801⟩,⟨Z2692,Z6745,Z2692,Z2692⟩⟩,⟨⟨(R Z272 u38 38),Z3639,(R (R Z7507 u18 18) u82 82),(R Z272 u38 38)⟩,⟨Z1194,(R (R Z4753 u8 8) u78 78),Z1194,Z1194⟩,⟨(R u121 Z2096 121),(R Z5275 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,Z6892,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z518 27),Z3839,Z7675,(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),Z5443,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7020 u44 44) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z739,(R Z4124 u78 78),(R (R Z7828 u44 44) u108 108),Z739⟩,⟨(R u27 Z1560 27),Z5000,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2555,Z5677,Z2555,Z2555⟩,⟨(R Z3262 u123 123),(R (R Z7138 u44 44) u108 108),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,(R (R Z7310 u18 18) u82 82),(R u1 Z90 1)⟩,⟨(R u85 Z1077 85),Z4544,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1879 37),(R (R Z5174 u56 56) u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),(R (R Z6794 u18 18) u82 82),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z349 u69 69),Z3716,(R (R Z7528 u18 18) u82 82),(R Z349 u69 69)⟩,⟨Z1236,(R (R Z4780 u8 8) u56 56),Z1236,Z1236⟩,⟨Z2163,Z5310,Z2163,Z2163⟩,⟨(R Z2911 u104 104),Z6913,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z567,Z3876,(R (R Z7712 u44 44) u108 108),Z567⟩,⟨(R u85 Z1475 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2395,Z5514,Z2395,Z2395⟩,⟨Z3170,Z7043,Z3170,Z3170⟩⟩,⟨⟨(R u80 Z808 80),(R Z4180 u78 78),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u91 Z1598 91),(R Z5065 u78 78),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z5735,Z2594,Z2594⟩,⟨Z3291,Z7165,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z141,Z3547,Z7340,Z141⟩,⟨(R u85 Z1129 85),(R Z4608 u56 56),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1937 101),(R Z5198 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2784,Z6825,Z2784,Z2784⟩⟩,⟨⟨(R Z429 u25 25),Z3763,(R (R Z7552 u18 18) u82 82),(R Z429 u25 25)⟩,⟨(R Z1330 u25 25),(R Z4801 u8 8),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5358,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2949 57),(R (R Z6950 u18 18) u82 82),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,(R Z3992 u8 8),(R (R Z7749 u44 44) u108 108),Z618⟩,⟨Z1508,Z4921,Z1508,Z1508⟩,⟨Z2427,Z5572,Z2427,Z2427⟩,⟨Z3196,(R (R Z7085 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z830,Z4272,Z830,Z830⟩,⟨Z1647,(R Z5089 u78 78),Z1647,Z1647⟩,⟨Z2636,(R (R Z5784 u36 36) u56 56),Z2636,Z2636⟩,⟨Z3308,(R (R Z7205 u18 18) u82 82),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R (R Z7250 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z985,(R Z4408 u56 56),Z985,Z985⟩,⟨Z1751,(R Z5119 u78 78),Z1751,Z1751⟩,⟨Z2679,(R Z5870 u56 56),Z2679,Z2679⟩⟩,⟨⟨Z189,Z3596,Z7383,Z189⟩,⟨(R u85 Z1177 85),(R Z4696 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1998 101),Z5244,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2834,Z6870,Z2834,Z2834⟩⟩,⟨⟨Z495,Z3813,Z7648,Z495⟩,⟨(R u91 Z1390 91),(R Z4852 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),Z5403,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3073 u44 44) u59 59),Z6998,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z680,Z4068,Z7789,Z680⟩,⟨Z1541,Z4984,Z1541,Z1541⟩,⟨(R u57 Z2499 57),Z5635,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R Z3234 u59 59),Z7123,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z7279,(R u1 Z40 1)⟩,⟨Z1034,(R Z4500 u56 56),Z1034,Z1034⟩,⟨Z1815,(R Z5137 u78 78),Z1815,Z1815⟩,⟨Z2697,Z6758,Z2697,Z2697⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3645,(R (R Z7512 u18 18) u82 82),(R (R Z295 u69 69) u78 78)⟩,⟨Z1203,(R (R Z4761 u8 8) u78 78),Z1203,Z1203⟩,⟨(R u121 Z2109 121),Z5293,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2889,Z6897,Z2889,Z2889⟩⟩,⟨⟨(R u27 Z531 27),Z3858,Z7685,(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),(R Z4876 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2361,Z5481,Z2361,Z2361⟩,⟨(R u57 Z3123 57),Z7024,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4136 u78 78),(R (R Z7832 u44 44) u108 108),(R Z749 u16 16)⟩,⟨(R u27 Z1570 27),Z5030,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2570,Z5695,Z2570,Z2570⟩,⟨Z3267,Z7143,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3483,(R (R Z7315 u18 18) u82 82),(R u1 Z100 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4556 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1889 101),(R Z5178 u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u80 Z381 80),Z3722,(R (R Z7533 u18 18) u82 82),(R u80 Z381 80)⟩,⟨Z1241,(R Z4785 u8 8),Z1241,Z1241⟩,⟨(R Z2167 u108 108),(R Z5330 u36 36),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2926 57),Z6920,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3882,(R (R Z7716 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨Z1483,(R Z4904 u78 78),Z1483,Z1483⟩,⟨Z2406,Z5526,Z2406,Z2406⟩,⟨Z3175,Z7049,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z812 80),Z4212,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1628,(R Z5070 u78 78),Z1628,Z1628⟩,⟨Z2604,(R Z5748 u56 56),Z2604,Z2604⟩,⟨Z3295,(R (R Z7174 u18 18) u82 82),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3563,Z7349,(R (R Z163 u8 8) u36 36)⟩,⟨Z1136,(R Z4636 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1941 101),Z5203,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2794,(R (R Z6832 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z443 65),Z3778,(R (R Z7556 u18 18) u82 82),(R u65 Z443 65)⟩,⟨Z1352,(R Z4807 u8 8),Z1352,Z1352⟩,⟨Z2276,(R Z5363 u36 36),Z2276,Z2276⟩,⟨(R u57 Z2953 57),(R (R Z6955 u18 18) u82 82),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z625,(R Z4008 u8 8),(R (R Z7753 u44 44) u108 108),Z625⟩,⟨Z1512,Z4930,Z1512,Z1512⟩,⟨Z2432,Z5587,Z2432,Z2432⟩,⟨Z3200,(R (R Z7090 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z936,(R Z4299 u56 56),Z936,Z936⟩,⟨(R u80 Z1652 80),(R (R Z5098 u56 56) u78 78),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2644 u123 123),Z5829,(R Z2644 u123 123),(R Z2644 u123 123)⟩,⟨Z3312,(R (R Z7210 u18 18) u82 82),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z7254,(R u65 Z23 65)⟩,⟨Z1006,Z4428,Z1006,Z1006⟩,⟨Z1760,(R (R Z5123 u56 56) u78 78),Z1760,Z1760⟩,⟨Z2684,(R (R Z6724 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨Z193,Z3616,Z7392,Z193⟩,⟨Z1183,(R Z4716 u56 56),Z1183,Z1183⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),Z5252,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨Z2840,Z6879,Z2840,Z2840⟩⟩,⟨⟨Z505,Z3820,(R (R Z7667 u44 44) u108 108),Z505⟩,⟨(R u27 Z1396 27),(R Z4858 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z5409,Z2329,Z2329⟩,⟨Z3089,Z7003,Z3089,Z3089⟩⟩,⟨⟨Z690,(R Z4084 u36 36),(R (R Z7820 u44 44) u108 108),Z690⟩,⟨(R Z1549 u78 78),Z4989,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u121 Z2523 121),(R Z5648 u56 56),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3246,Z7128,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3441,Z7284,(R u65 Z63 65)⟩,⟨(R Z1038 u82 82),(R Z4516 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1854,(R (R (R Z5153 u36 36) u56 56) u78 78),Z1854,Z1854⟩,⟨(R u37 Z2703 37),(R (R Z6765 u18 18) u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3689,(R (R Z7517 u18 18) u82 82),Z300⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4766 u8 8) u78 78),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2135,(R Z5299 u56 56),Z2135,Z2135⟩,⟨Z2896,(R (R Z6903 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u91 Z548 91),Z3862,Z7692,(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),(R Z4886 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2378 u78 78),Z5493,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3138 121),Z7029,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4144 u78 78),Z7838,(R u80 Z754 80)⟩,⟨(R u91 Z1584 91),Z5042,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2581,(R Z5709 u36 36),Z2581,Z2581⟩,⟨Z3274,(R (R Z7154 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R (R Z7319 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z1109,(R Z4572 u36 36),Z1109,Z1109⟩,⟨(R u101 Z1894 101),(R Z5184 u78 78),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2758,(R (R Z6803 u18 18) u82 82),Z2758,Z2758⟩⟩,⟨⟨(R u80 Z387 80),Z3746,(R (R Z7537 u18 18) u82 82),(R u80 Z387 80)⟩,⟨Z1247,(R Z4790 u8 8),Z1247,Z1247⟩,⟨Z2181,Z5341,Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z592 80),Z3890,Z7721,(R u80 Z592 80)⟩,⟨Z1500,(R Z4908 u78 78),Z1500,Z1500⟩,⟨Z2414,(R Z5542 u36 36),Z2414,Z2414⟩,⟨Z3183,Z7057,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z822 80),Z4236,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R Z1632 u16 16),(R Z5076 u78 78),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2618 u59 59),(R Z5766 u36 36),(R Z2618 u59 59),(R Z2618 u59 59)⟩,⟨Z3299,Z7179,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z175,Z3569,Z7356,Z175⟩,⟨Z1148,Z4656,Z1148,Z1148⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5214,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2802,Z6843,Z2802,Z2802⟩⟩,⟨⟨Z460,Z3786,(R (R Z7561 u18 18) u82 82),Z460⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z4812 u8 8),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u37 Z2287 37),(R Z5374 u36 36),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2973 121),Z6971,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z643,(R Z4020 u8 8),Z7760,Z643⟩,⟨Z1516,Z4935,Z1516,Z1516⟩,⟨(R u40 Z2437 40),Z5592,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3204,(R (R Z7094 u18 18) u82 82),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z951 27),(R Z4332 u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5103 u78 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2649,(R Z5848 u56 56),Z2649,Z2649⟩,⟨Z3316,(R (R Z7214 u18 18) u82 82),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,Z7263,(R u65 Z31 65)⟩,⟨(R Z1013 u18 18),(R Z4456 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1765,(R (R Z5128 u36 36) u78 78),Z1765,Z1765⟩,⟨Z2688,Z6737,Z2688,Z2688⟩⟩,⟨⟨Z247,Z3632,(R (R Z7502 u18 18) u82 82),Z247⟩,⟨(R u85 Z1188 85),Z4732,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z5256,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2853,Z6884,Z2853,Z2853⟩⟩,⟨⟨Z509,Z3830,(R (R Z7671 u44 44) u108 108),Z509⟩,⟨(R u27 Z1400 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R Z5427 u56 56),Z2341,Z2341⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7016 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4108 u56 56),(R (R Z7824 u44 44) u108 108),(R Z695 u16 16)⟩,⟨Z1553,Z4995,Z1553,Z1553⟩,⟨Z2544,(R Z5669 u36 36),Z2544,Z2544⟩,⟨Z3257,Z7133,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,Z7290,(R u65 Z70 65)⟩,⟨(R u85 Z1069 85),Z4532,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1867 u104 104),(R (R Z5161 u56 56) u78 78),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u37 Z2714 37),(R (R Z6772 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z331,Z3694,(R (R Z7522 u18 18) u82 82),Z331⟩,⟨Z1229,(R Z4772 u8 8),Z1229,Z1229⟩,⟨Z2152,Z5304,Z2152,Z2152⟩,⟨(R Z2906 u104 104),Z6908,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u91 Z557 91),Z3868,(R (R Z7698 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1447,(R (R Z4894 u8 8) u56 56),Z1447,Z1447⟩,⟨Z2382,(R Z5504 u56 56),Z2382,Z2382⟩,⟨(R u121 Z3150 121),Z7037,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4160 u78 78),Z7847,(R u80 Z759 80)⟩,⟨(R u91 Z1591 91),(R Z5057 u78 78),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2590 u82 82),(R (R Z5713 u36 36) u56 56),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3283,Z7159,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R (R Z7336 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4588 u36 36),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1899 101),(R Z5191 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6820,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u80 Z396 80),Z3757,(R (R (R (R Z7548 u18 18) u44 44) u82 82) u108 108),(R u80 Z396 80)⟩,⟨Z1251,(R Z4796 u8 8),Z1251,Z1251⟩,⟨Z2207,(R Z5353 u36 36),Z2207,Z2207⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6931,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u80 Z603 80),(R Z3976 u8 8),Z7736,(R u80 Z603 80)⟩,⟨Z1504,(R Z4914 u78 78),Z1504,Z1504⟩,⟨Z2420,(R Z5548 u36 36),Z2420,Z2420⟩,⟨Z3192,Z7065,Z3192,Z3192⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4248,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1641,(R (R Z5084 u56 56) u78 78),Z1641,Z1641⟩,⟨Z2627,(R (R Z5779 u36 36) u56 56),Z2627,Z2627⟩,⟨Z3303,Z7185,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z181,Z3575,Z7366,Z181⟩,⟨Z1167,Z4665,Z1167,Z1167⟩,⟨(R u37 Z1970 37),(R Z5225 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z6851,Z2806,Z2806⟩⟩,⟨⟨Z471,Z3792,(R (R Z7566 u18 18) u82 82),Z471⟩,⟨(R u27 Z1372 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2296 37),(R (R Z5378 u36 36) u56 56),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2977 121),Z6982,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R (R Z4033 u8 8) u56 56),(R (R Z7776 u44 44) u108 108),(R (R Z666 u69 69) u78 78)⟩,⟨Z1527,Z4947,Z1527,Z1527⟩,⟨(R (R Z2458 u16 16) u44 44),Z5596,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3208,Z7112,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z967 91),Z4364,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5110 u78 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z5852,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3322,Z7232,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z7242,(R u1 Z8 1)⟩,⟨(R u91 Z979 91),Z4396,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5116 u78 78),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2676,(R Z5863 u56 56),Z2676,Z2676⟩⟩,⟨⟨Z186,Z3591,(R (R Z7379 u44 44) u108 108),Z186⟩,⟨(R Z1174 u21 21),(R Z4680 u56 56),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1995 101),Z5241,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2829 u56 56),(R (R Z6867 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z484,Z3809,(R (R Z7645 u44 44) u108 108),Z484⟩,⟨(R u91 Z1381 91),(R Z4847 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R Z5399 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),(R (R Z6994 u44 44) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z677,(R Z4048 u8 8),(R (R Z7781 u44 44) u108 108),Z677⟩,⟨Z1535,Z4977,Z1535,Z1535⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5615 u36 36),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3225,Z7119,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3405,(R (R Z7275 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1025,(R Z4476 u36 36),Z1025,Z1025⟩,⟨Z1812,(R (R Z5134 u56 56) u78 78),Z1812,Z1812⟩,⟨Z2693,Z6747,Z2693,Z2693⟩⟩,⟨⟨Z285,Z3641,(R (R Z7508 u18 18) u82 82),Z285⟩,⟨Z1199,(R (R Z4756 u8 8) u78 78),Z1199,Z1199⟩,⟨(R u121 Z2100 121),Z5282,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2858,(R (R Z6894 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z522 27),Z3840,Z7678,(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R Z4869 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),(R Z5460 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7021 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z742,(R Z4128 u78 78),(R (R Z7829 u44 44) u108 108),Z742⟩,⟨(R u27 Z1564 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u18 18),Z5688,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R Z3263 u123 123),Z7139,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R Z7311 u18 18) u82 82),(R u1 Z91 1)⟩,⟨(R u85 Z1079 85),Z4548,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1880 37),(R Z5175 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6795 u18 18) u82 82),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z350 u69 69),Z3718,(R (R Z7529 u18 18) u82 82),(R Z350 u69 69)⟩,⟨Z1237,(R Z4781 u8 8),Z1237,Z1237⟩,⟨(R Z2164 u108 108),(R Z5323 u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2917 57),Z6915,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z579,Z3879,(R (R Z7713 u44 44) u108 108),Z579⟩,⟨Z1476,(R Z4901 u8 8),Z1476,Z1476⟩,⟨Z2398,Z5516,Z2398,Z2398⟩,⟨Z3172,Z7044,Z3172,Z3172⟩⟩,⟨⟨(R u80 Z809 80),(R Z4184 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,(R Z5066 u78 78),Z1606,Z1606⟩,⟨Z2595,Z5736,Z2595,Z2595⟩,⟨Z3292,Z7167,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z149,Z3548,Z7343,Z149⟩,⟨(R u85 Z1130 85),Z4612,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1938 101),Z5199,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2790,Z6826,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R (R Z7553 u18 18) u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1331 u18 18) u25 25),(R Z4802 u8 8),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z5359 u56 56),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z619,(R Z3996 u8 8),(R (R Z7750 u44 44) u108 108),Z619⟩,⟨Z1509,Z4923,Z1509,Z1509⟩,⟨Z2429,Z5578,Z2429,Z2429⟩,⟨Z3197,(R (R Z7086 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z852 u18 18) u21 21) u25 25),(R Z4276 u36 36),(R (R (R Z852 u18 18) u21 21) u25 25),(R (R (R Z852 u18 18) u21 21) u25 25)⟩,⟨(R u80 Z1648 80),(R Z5090 u78 78),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2639,(R (R Z5785 u36 36) u56 56),Z2639,Z2639⟩,⟨Z3309,(R (R Z7206 u18 18) u82 82),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z7251,(R u65 Z19 65)⟩,⟨Z989,Z4412,Z989,Z989⟩,⟨Z1752,(R Z5120 u78 78),Z1752,Z1752⟩,⟨Z2680,(R Z5871 u56 56),Z2680,Z2680⟩⟩,⟨⟨Z190,Z3613,Z7385,Z190⟩,⟨(R u85 Z1178 85),Z4700,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1999 101),Z5245,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2836,Z6871,Z2836,Z2836⟩⟩,⟨⟨Z499,Z3816,Z7649,Z499⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4855 u8 8) u56 56),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2320 101),(R Z5404 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3074 u59 59),Z6999,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z681,Z4072,Z7790,Z681⟩,⟨Z1544,Z4985,Z1544,Z1544⟩,⟨(R u57 Z2503 57),Z5636,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨(R Z3236 u59 59),Z7124,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,Z7280,(R u1 Z42 1)⟩,⟨Z1035,Z4504,Z1035,Z1035⟩,⟨Z1817,(R (R Z5144 u56 56) u78 78),Z1817,Z1817⟩,⟨Z2698,Z6759,Z2698,Z2698⟩⟩,⟨⟨(R Z296 u69 69),Z3661,(R (R Z7513 u18 18) u82 82),(R Z296 u69 69)⟩,⟨Z1206,(R (R Z4762 u8 8) u78 78),Z1206,Z1206⟩,⟨Z2112,Z5295,Z2112,Z2112⟩,⟨Z2890,Z6899,Z2890,Z2890⟩⟩,⟨⟨(R u91 Z541 91),Z3859,Z7688,(R u91 Z541 91)⟩,⟨(R u91 Z1425 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,(R Z5484 u56 56),Z2367,Z2367⟩,⟨(R u121 Z3132 121),Z7025,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4140 u78 78),Z7835,(R u80 Z751 80)⟩,⟨(R u27 Z1571 27),Z5037,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2573,Z5699,Z2573,Z2573⟩,⟨Z3268,Z7144,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3486,(R (R Z7316 u18 18) u82 82),(R u1 Z101 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4560 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1890 101),(R (R Z5179 u56 56) u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6800 u18 18) u82 82),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z382,Z3724,(R (R Z7534 u18 18) u82 82),Z382⟩,⟨Z1242,(R Z4787 u8 8),Z1242,Z1242⟩,⟨Z2168,Z5333,Z2168,Z2168⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z6921,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z589 u44 44),Z3883,(R (R Z7717 u44 44) u108 108),(R Z589 u44 44)⟩,⟨(R u85 Z1487 85),(R Z4905 u78 78),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2407,Z5527,Z2407,Z2407⟩,⟨Z3178,Z7050,Z3178,Z3178⟩⟩,⟨⟨(R u80 Z813 80),(R Z4216 u36 36),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1629 u16 16),(R Z5071 u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2606,(R Z5749 u56 56),Z2606,Z2606⟩,⟨Z3296,Z7176,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3564,Z7351,(R (R Z164 u8 8) u36 36)⟩,⟨Z1137,Z4640,Z1137,Z1137⟩,⟨(R Z1957 u104 104),(R Z5204 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2795,Z6837,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z450 65),Z3780,(R (R Z7558 u18 18) u82 82),(R u65 Z450 65)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z4809 u8 8) u56 56),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u37 Z2278 37),Z5366,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2954 57),(R (R Z6956 u18 18) u82 82),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z628,(R (R Z4009 u8 8) u36 36),Z7754,Z628⟩,⟨Z1513,Z4931,Z1513,Z1513⟩,⟨Z2433,(R Z5588 u36 36),Z2433,Z2433⟩,⟨Z3201,(R (R Z7091 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u27 Z938 27),(R Z4300 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1654,(R Z5100 u78 78),Z1654,Z1654⟩,⟨(R Z2645 u123 123),Z5841,(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3313,(R (R Z7211 u18 18) u82 82),Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z7256,(R u65 Z25 65)⟩,⟨Z1008,(R Z4432 u36 36),Z1008,Z1008⟩,⟨Z1761,(R Z5124 u78 78),Z1761,Z1761⟩,⟨Z2685,Z6732,Z2685,Z2685⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3617,Z7396,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1184,(R Z4720 u56 56),Z1184,Z1184⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z5253,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨Z2841,Z6881,Z2841,Z2841⟩⟩,⟨⟨(R Z506 u78 78),Z3823,(R (R Z7668 u44 44) u108 108),(R Z506 u78 78)⟩,⟨(R u27 Z1397 27),(R (R Z4859 u8 8) u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2332,(R Z5412 u56 56),Z2332,Z2332⟩,⟨Z3096,Z7004,Z3096,Z3096⟩⟩,⟨⟨Z691,Z4088,(R (R Z7821 u44 44) u108 108),Z691⟩,⟨(R Z1550 u78 78),(R Z4992 u36 36),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u121 Z2529 121),Z5650,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3247,(R (R Z7130 u44 44) u108 108),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3443,Z7286,(R u65 Z65 65)⟩,⟨(R Z1039 u82 82),Z4520,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z1860,(R (R Z5155 u36 36) u78 78),Z1860,Z1860⟩,⟨(R u37 Z2706 37),Z6767,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3690,(R (R Z7518 u18 18) u82 82),(R Z322 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4767 u8 8) u78 78),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2140 u44 44),Z5300,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2898,Z6905,Z2898,Z2898⟩⟩,⟨⟨(R u91 Z550 91),Z3863,Z7693,(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),(R Z4887 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u78 78),(R Z5495 u56 56),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3142 121),Z7030,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4148 u78 78),Z7840,(R u80 Z755 80)⟩,⟨(R u91 Z1585 91),Z5048,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2584,(R Z5710 u36 36),Z2584,Z2584⟩,⟨Z3276,(R (R Z7155 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3530,Z7332,(R u65 Z118 65)⟩,⟨Z1110,(R (R Z4576 u36 36) u56 56),Z1110,Z1110⟩,⟨(R u101 Z1895 101),(R Z5185 u78 78),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2760,(R (R Z6804 u18 18) u82 82),Z2760,Z2760⟩⟩,⟨⟨(R u80 Z390 80),Z3749,(R (R Z7538 u18 18) u82 82),(R u80 Z390 80)⟩,⟨Z1248,(R Z4791 u8 8),Z1248,Z1248⟩,⟨Z2188,Z5347,Z2188,Z2188⟩,⟨(R u121 Z2939 121),Z6926,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z593,Z3891,Z7727,Z593⟩,⟨Z1501,(R Z4909 u78 78),Z1501,Z1501⟩,⟨Z2415,(R Z5543 u36 36),Z2415,Z2415⟩,⟨Z3186,(R (R Z7061 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u80 Z823 80),(R Z4239 u56 56),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1634,(R Z5081 u78 78),Z1634,Z1634⟩,⟨Z2621,(R Z5774 u36 36),Z2621,Z2621⟩,⟨Z3300,(R (R Z7181 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z176,Z3570,Z7357,Z176⟩,⟨Z1154,(R Z4659 u56 56),Z1154,Z1154⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5215,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2803,Z6844,Z2803,Z2803⟩⟩,⟨⟨Z462,Z3787,(R (R Z7562 u18 18) u82 82),Z462⟩,⟨(R (R Z1358 u82 82) u89 89),(R (R Z4816 u8 8) u36 36),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u37 Z2290 37),(R Z5375 u36 36),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2974 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z660,(R Z4024 u8 8),Z7761,Z660⟩,⟨Z1517,Z4939,Z1517,Z1517⟩,⟨Z2438,Z5593,Z2438,Z2438⟩,⟨Z3205,Z7107,Z3205,Z3205⟩⟩,⟨⟨(R u27 Z954 27),Z4344,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5106 u78 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2651,(R Z5849 u56 56),Z2651,Z2651⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,Z7264,(R u65 Z32 65)⟩,⟨Z1014,Z4460,Z1014,Z1014⟩,⟨(R Z1787 u36 36),(R Z5129 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2689,Z6738,Z2689,Z2689⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3633,(R (R Z7503 u18 18) u82 82),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1189 85),(R Z4735 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u57 Z2067 57),(R Z5258 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,(R (R Z6887 u18 18) u82 82),Z2854,Z2854⟩⟩,⟨⟨(R Z510 u78 78),Z3833,(R (R Z7672 u44 44) u108 108),(R Z510 u78 78)⟩,⟨(R u27 Z1401 27),(R (R Z4863 u8 8) u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z5431,Z2342,Z2342⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7017 u44 44) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R Z697 u16 16),Z4112,(R (R Z7825 u44 44) u108 108),(R Z697 u16 16)⟩,⟨(R u27 Z1554 27),Z4996,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2547,(R Z5670 u36 36),Z2547,Z2547⟩,⟨(R Z3258 u123 123),Z7134,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3456,Z7292,(R Z87 u82 82)⟩,⟨(R u85 Z1070 85),Z4536,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1868 u108 108),(R Z5162 u78 78),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2722 u21 21),Z6773,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z334,Z3696,(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),Z334⟩,⟨Z1232,(R Z4775 u8 8),Z1232,Z1232⟩,⟨Z2160,Z5305,Z2160,Z2160⟩,⟨(R Z2908 u104 104),(R (R Z6910 u44 44) u108 108),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u91 Z558 91),Z3873,Z7699,(R u91 Z558 91)⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z4895 u8 8),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2388,(R Z5505 u56 56),Z2388,Z2388⟩,⟨Z3155,(R (R Z7039 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z760 80),(R Z4164 u78 78),Z7848,(R u80 Z760 80)⟩,⟨(R u91 Z1592 91),(R Z5059 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2591 u82 82),(R Z5714 u36 36),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R Z3285 u56 56),Z7160,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,Z7337,(R u65 Z129 65)⟩,⟨(R u85 Z1123 85),Z4596,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1901 101),(R Z5192 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6822 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z402 u104 104),Z3758,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),(R Z402 u104 104)⟩,⟨Z1252,(R Z4797 u8 8),Z1252,Z1252⟩,⟨Z2209,Z5354,Z2209,Z2209⟩,⟨Z2946,(R (R Z6947 u18 18) u82 82),Z2946,Z2946⟩⟩,⟨⟨Z605,(R (R Z3980 u8 8) u78 78),Z7737,Z605⟩,⟨Z1505,(R Z4916 u78 78),Z1505,Z1505⟩,⟨Z2421,(R Z5549 u36 36),Z2421,Z2421⟩,⟨Z3193,Z7066,Z3193,Z3193⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4252,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1642 80),(R Z5085 u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2630,(R Z5780 u36 36),Z2630,Z2630⟩,⟨Z3304,Z7187,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z182,Z3577,Z7367,Z182⟩,⟨Z1168,Z4667,Z1168,Z1168⟩,⟨(R u37 Z1971 37),Z5228,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2819,Z6855,Z2819,Z2819⟩⟩,⟨⟨Z472,Z3794,Z7633,Z472⟩,⟨(R u27 Z1374 27),(R Z4840 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2299,(R Z5379 u36 36),Z2299,Z2299⟩,⟨(R u121 Z2978 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R (R Z4035 u8 8) u56 56),(R (R Z7777 u44 44) u108 108),(R (R Z668 u69 69) u78 78)⟩,⟨Z1528,(R Z4948 u56 56),Z1528,Z1528⟩,⟨Z2464,(R Z5598 u36 36),Z2464,Z2464⟩,⟨Z3209,Z7113,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z970 91),Z4368,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5111 u56 56) u78 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z5853 u56 56),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3326,Z7234,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36401 ok36401)
