import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124213952) (lf 140749300564016) (lf 57349)) (node (lf 8412526040113757855876) (lf 963886881576763476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 8265006128515753967656) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 96766150443016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900812294652502148) (lf 3391803) (lf 8117504250012521594950) (lf 900812294652502148)) (node (lf 1053937981860438178) (lf 138548935098396) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1925339) (lf 9150539922645040398388) (lf 1925339) (lf 1925339)) (node (lf 69826572574823) (lf 93462515236876) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619751945) (lf 3391869) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189365801) (lf 126457259802696) (lf 26941189365801) (lf 26941189365801)) (node (lf 103972048137830297449857048) (lf 9298276031209849946212) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389566565) (lf 9445498655749859262478) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606218043535) (lf 954870334661230632) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 6420223628153316507676) (lf 3825639449) (lf 3825639449)) (node (lf 53332555735073) (lf 135804450734140) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105067180253) (lf 127554087092256) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 873787397950718084) (lf 3244301) (lf 720956) (lf 873787397950718084)) (node (lf 26940786663433) (lf 1135030264486920288) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 1144006672785473576) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 140746616209416) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1220755) (lf 3178833) (lf 8781695128555888640080) (lf 1220755)) (node (lf 26941055082509) (lf 123156577386536) (lf 26941055082509) (lf 26941055082509)) (node (lf 15034097864) (lf 954868681635692608) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 1071953475719790604) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828750302635278484) (lf 13087637548) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751766697) (lf 138553498501216) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492374438441811996) (lf 114361222430732) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 87970862596116) (lf 991351) (lf 991351))) (node (node (lf 88521357631641) (lf 1026927928967725100) (lf 88521357631641) (lf 88521357631641)) (node (lf 16711622825) (lf 7379481341585722294300) (lf 16711622825) (lf 16711622825)) (node (lf 141302345474209) (lf 16577839214) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711701987074490430) (lf 7674611236765148987428) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4764803079) (lf 3178785) (lf 129755660517446) (lf 4764803079)) (node (lf 128104447402121) (lf 1144052856904466556) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468220762355195910) (lf 8265105209906579554348) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136904835670185) (lf 792711602964119564) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190675) (lf 3342687) (lf 99516071190675) (lf 99516071190675)) (node (lf 129753983303844) (lf 139649520484396) (lf 129753983303844) (lf 129753983303844)) (node (lf 134154714497172) (lf 9150611991234194735176) (lf 134154714497172) (lf 134154714497172)) (node (lf 70926084153425) (lf 108857557303308) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1286173) (lf 878294296514854936) (lf 1286173) (lf 1286173)) (node (lf 93089501971846011145191444) (lf 7822194189957278826520) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 69825498701855) (lf 1112518859862933518) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956283577) (lf 9932603412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 2885984291) (lf 878304193998700596) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504349) (lf 8486403079600620503068) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418583777378) (lf 1112516666074136668) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841377) (lf 129753378816036) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740205143286557491204) (lf 3260715) (lf 122060555403356) (lf 9740205143286557491204)) (node (lf 8560118009301034107016) (lf 139648178307096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 8486367060699206123566) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 1044916484389896204) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309060) (lf 3309935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131404458762415) (lf 126456320278586) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106603593) (lf 1035945569556414550) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 999920069864292364) (lf 2056439) (lf 2056439))) (node (node (lf 120957017759892) (lf 954870333855924252) (lf 120957017759892) (lf 120957017759892)) (node (lf 1564857) (lf 9150539907251877609496) (lf 1564857) (lf 1564857)) (node (lf 1144036915530088606) (lf 1112518861070893088) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17114816747) (lf 8560280123490093989908) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565667) (lf 1135014320964337722) (lf 125905692565667) (lf 125905692565667)) (node (lf 95509714830349899516968988) (lf 9298275991627431346204) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892455) (lf 74772696367112) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 129753781469226) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 8560226095687728234544) (lf 286727)) (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 9150485872852442087464) (lf 1581121) (lf 1581121)) (node (lf 57731273498697) (lf 891787497708158984) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 148436083138566) (lf 3309885) (lf 9445777909713082318918) (lf 148436083138566)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 663565) (lf 8265006138411358617658) (lf 663565) (lf 663565)) (node (lf 1648386740367253606) (lf 990885382684229644) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 48930482233353) (lf 3539325) (lf 48930482233353) (lf 48930482233353)) (node (lf 62126769446959) (lf 139651399532616) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810651) (lf 1144050653250650224) (lf 1810651) (lf 1810651)) (node (lf 7852564533) (lf 990869989521588238) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342749213) (lf 1035935127954047016) (lf 35736342749213) (lf 35736342749213)) (node (lf 8120705081) (lf 8486258964412544385052) (lf 8120705081) (lf 8120705081)) (node (lf 70925010214945) (lf 16577593424) (lf 70925010214945) (lf 70925010214945)) (node (lf 139104664527069) (lf 891800693055733792) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 15838576700) (lf 2483101701)) (node (lf 31339370061833) (lf 1117018065000661092) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194036617376) (lf 9297969755648862617644) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129453998121) (lf 8707754990291166740488) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1728659) (lf 3342673) (lf 1062970465587003480) (lf 1728659)) (node (lf 59926672416781) (lf 136350717116456) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 9150593972437638709312) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 120952453562380) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671595667) (lf 13087801408) (lf 10671595667) (lf 10671595667)) (node (lf 105564995961000) (lf 136354743648356) (lf 105564995961000) (lf 105564995961000)) (node (lf 139103322218709) (lf 122057803939852) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 9445453623052120358932) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954585) (lf 1135014320024813612) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638710399019) (lf 7084360458003596869660) (lf 34638710399019) (lf 34638710399019)) (node (lf 1153045214564843680) (lf 1112516664597741638) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358887647) (lf 7674638258362913259556) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134560903) (lf 3326241) (lf 120960238452816) (lf 10134560903)) (node (lf 101716168319113) (lf 95667712540696) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 1008900882047959084) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117020816129196200) (lf 990869989521211404) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026184060971) (lf 123156980039726) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232775721031) (lf 1135017065582559304) (lf 52232775721031) (lf 52232775721031)) (node (lf 111225898279995991999184976) (lf 1062958370958917644) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 33537319477261) (lf 954870333587488792) (lf 33537319477261) (lf 33537319477261)) (node (lf 101716973625493) (lf 9150359763266782461976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576329145255452702) (lf 135800423940128) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 9445854497302812360888) (lf 9932832788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11476983971) (lf 1026927929504596020) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 8265105201110486532124) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132963) (lf 1112519964743286878) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 96768432144426) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152083657170948) (lf 3211569) (lf 140752253354076) (lf 9740205152083657170948)) (node (lf 1342104577880981547) (lf 95667980976156) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 57730333745161) (lf 1008901981559586862) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389501029) (lf 936836688792256524) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893331) (lf 3482023) (lf 10268893331) (lf 10268893331)) (node (lf 105015105904783) (lf 109964048269376) (lf 105015105904783) (lf 105015105904783)) (node (lf 53332287348761) (lf 1035951067114553440) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056419) (lf 1153042459476590604) (lf 2056419) (lf 2056419))) (node (node (lf 52228882882575) (lf 107212853608476) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564851) (lf 9298122867041077215256) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 16577232932) (lf 70925010329693) (lf 70925010329693)) (node (lf 16846119099) (lf 93469226123296) (lf 16846119099) (lf 16846119099))) (node (node (lf 125905692598437) (lf 963877535526600768) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 1152996279987568648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002361) (lf 8707863095373921501226) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 8560280138883256778800) (lf 1335429)) (node (lf 15503532199) (lf 1035945575126450262) (lf 15503532199) (lf 15503532199)) (node (lf 70922862469153) (lf 8486529186987256873000) (lf 70922862469153) (lf 70922862469153)) (node (lf 62129454243881) (lf 108860778528776) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 96217938911367) (lf 3522881) (lf 1153035862406791248) (lf 96217938911367)) (node (lf 59926672416811) (lf 138549069316126) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 8412670162993851039802) (lf 1712209) (lf 1712209)) (node (lf 1648386740300070958) (lf 96761050169356) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 84122774184073) (lf 3441023) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 136353669906516) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794259) (lf 16577003528) (lf 1794259) (lf 1794259)) (node (lf 16712114357) (lf 120955809267726) (lf 16712114357) (lf 16712114357))) (node (node (lf 53330676293661) (lf 1144021519011135528) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953526453) (lf 6641602571436743295004) (lf 12953526453) (lf 12953526453)) (node (lf 123710025212113) (lf 16577691740) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153060609606910172) (lf 9445624766435030515744) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 120952453791804) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 1117019164512288870) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9445602264933327044768) (lf 9298023798844391161900) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608659657) (lf 9445669789237164769288) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801187861) (lf 3227993) (lf 1153052355081388120) (lf 46732801187861)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 1116998268758130752) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084202577) (lf 720908) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12550660243) (lf 15033983072) (lf 12550660243) (lf 12550660243)) (node (lf 417827) (lf 16643981424) (lf 417827) (lf 417827)) (node (lf 1135030266232520916) (lf 135805658841100) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2039929) (lf 6494019607249497178132) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454621) (lf 900827139535339566) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325099) (lf 7084387479601361141788) (lf 12819325099) (lf 12819325099)) (node (lf 15772459235) (lf 1062963873282097232) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099734106334) (lf 1062939679261163556) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 130855843250256) (lf 11208351879)) (node (lf 128105521225897) (lf 116558433779736) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466154191170060422) (lf 1026915280557473836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 1152999578522468364) (lf 16846266603) (lf 16846266603))) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609976631447) (lf 9150593983432754987092) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007733) (lf 1071971067906097164) (lf 1007733) (lf 1007733))) (node (node (lf 51129237020685) (lf 107212585173016) (lf 51129237020685) (lf 51129237020685)) (node (lf 1098979476296319124) (lf 8265006119719660945432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025162911) (lf 16577200160) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 129752305074196) (lf 2056315) (lf 2056315))) (node (node (lf 55528894308389) (lf 1135014320561684532) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221912093) (lf 9371954881531346681884) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132901) (lf 639585914816921608) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590897) (lf 990885382684377130) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 110511187370117) (lf 3391797) (lf 140752387571806) (lf 110511187370117)) (node (lf 102816082665643) (lf 109961632350236) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035209) (lf 1116988373153480750) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 11006148620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 131404458745999) (lf 125357211287616) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769429) (lf 9372063005305799114848) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 1153049056546455564) (lf 1859763) (lf 1859763))) (node (node (lf 14966595743) (lf 878296495940796446) (lf 14966595743) (lf 14966595743)) (node (lf 1564823) (lf 9371954879332323426328) (lf 1564823) (lf 1564823)) (node (lf 53332690018337) (lf 12013928496) (lf 53332690018337) (lf 53332690018337)) (node (lf 70926889492541) (lf 8117360113933724549152) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125906229502117) (lf 107215269527616) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 8412724190796216795166) (lf 4228243487) (lf 4228243487)) (node (lf 131407277777063) (lf 8559955857719852957704) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969537) (lf 108863462883376) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 8707908134668730171440) (lf 1597575)) (node (lf 15503581351) (lf 1144031966183538774) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228420168508112928) (lf 9150620980841263448104) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66528037642341) (lf 122054918258696) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11678236815) (lf 3227975) (lf 8560289163674697580624) (lf 11678236815)) (node (lf 33538124898317) (lf 102265856147496) (lf 33538124898317) (lf 33538124898317)) (node (lf 15034097864) (lf 8486529196882861523002) (lf 15034097864) (lf 15034097864)) (node (lf 139654017663206) (lf 990888681219162124) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 101715094446217) (lf 13087473688) (lf 101715094446217) (lf 101715094446217)) (node (lf 11216124835161333661736) (lf 14362214486) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53332555767837) (lf 16576380940) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861))) (node (node (lf 87046201075363972919820312) (lf 878307491996762156) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953526441) (lf 8264916049926136627228) (lf 12953526441) (lf 12953526441)) (node (lf 123710025113761) (lf 16577790056) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023726687) (lf 9445669802431304302624) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1105927) (lf 3277077) (lf 13288276038) (lf 1105927)) (node (lf 92919941079177) (lf 138551552344176) (lf 92919941079177) (lf 92919941079177)) (node (lf 1859779) (lf 9150485875051465343020) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 8560289124092278980616) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840614172431630340) (lf 3211615) (lf 9445804950002544263272) (lf 83418980840614172431630340)) (node (lf 96768634470564) (lf 126455380754476) (lf 96768634470564) (lf 96768634470564)) (node (lf 121510330785941) (lf 9372062987713613070400) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129722695729) (lf 15838576652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119857371906194) (lf 16644595832) (lf 119857371906194) (lf 119857371906194)) (node (lf 1466515) (lf 139654620758136) (lf 1466515) (lf 1466515)) (node (lf 1135030266232471708) (lf 135799215980558) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 113643749955258445950812216) (lf 7305703368091958116372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1008911880453079196) (lf 107214061568046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772442787) (lf 135804450734168) (lf 15772442787) (lf 15772442787)) (node (lf 9408965512754617893054) (lf 11006574628) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7305658333200028598407) (lf 3457321) (lf 15570108504) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 126454038577176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 1135001672419770412) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 891794094777597964) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822122132367603810436) (lf 3162479) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131403519221931) (lf 138550545711156) (lf 131403519221931) (lf 131403519221931)) (node (lf 1108003719927611542) (lf 9298276022413756923988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 127550328864780) (lf 2056437) (lf 2056437))) (node (node (lf 10805813397) (lf 878296495806578716) (lf 10805813397) (lf 10805813397)) (node (lf 516135) (lf 8265042148516679974936) (lf 516135) (lf 516135)) (node (lf 1144037465621479638) (lf 1112510064977739808) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114833147) (lf 8191291198819703324692) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044026257412) (lf 1008913531397734458) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 68723570810925) (lf 9150620974244193681436) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062977070778040484) (lf 792708304429219848) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889525313) (lf 11409227818) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 900803497552822404) (lf 3522869) (lf 130857722298476) (lf 900803497552822404)) (node (lf 129204361715875) (lf 125354795368476) (lf 129204361715875) (lf 129204361715875)) (node (lf 127556839325832) (lf 9297996781644673400884) (lf 127556839325832) (lf 127556839325832)) (node (lf 138554371817644) (lf 999889283538255884) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 8781505959783715651726) (lf 138551351017536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526426865689) (lf 9298194966416557129828) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389599349) (lf 87970459942926) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546511) (lf 878297596123529256) (lf 10671546511) (lf 10671546511)) (node (lf 2023575) (lf 7895918118056491204636) (lf 2023575) (lf 2023575)) (node (lf 53332555800657) (lf 1466428) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852675792889672658419772) (lf 114359947362336) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8412526040113757855906) (lf 954873085252239432) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 774711502401011752) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394310) (lf 90169080578056) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224555201) (lf 122057602613296) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 1157564758855778496) (lf 8560181059691454447664) (lf 155653)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 8412616109902717845544) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 8117360100739585015816) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 3440955) (lf 9445669823322025230406) (lf 3020136461)) (node (lf 1053944579064430763) (lf 139648446742556) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15705260226) (lf 9298167918430513791028) (lf 15705260226) (lf 15705260226)) (node (lf 62129856897071) (lf 11408850956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48930482233365) (lf 3416479) (lf 48930482233365) (lf 48930482233365)) (node (lf 62125695688749) (lf 13422690376) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967087323) (lf 1117019159479058534) (lf 14967087323) (lf 14967087323)) (node (lf 8389566549) (lf 96766553096206) (lf 8389566549) (lf 8389566549))) (node (node (lf 122608365592719) (lf 963877533915988008) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639541) (lf 6862945485923151052828) (lf 8120639541) (lf 8120639541)) (node (lf 70925010280529) (lf 13289021510) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304224719085) (lf 129753110380576) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3260685) (lf 14764703804) (lf 1089541)) (node (lf 26940786647049) (lf 1144037463741677664) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197695665) (lf 783720900679024684) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731139051561) (lf 7674737322161552801800) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161191059) (lf 3211601) (lf 9445777915210640457808) (lf 14161191059)) (node (lf 59926672416805) (lf 125355600674856) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 9298113881832055013440) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 491532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 13087653934) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864788446912544936) (lf 139653010145376) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103322218715) (lf 12013207564) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040503) (lf 7305631310497920057364) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910173) (lf 1035935128222482476) (lf 106113677910173) (lf 106113677910173)) (node (lf 16711622809) (lf 7895990175650529263644) (lf 16711622809) (lf 16711622809)) (node (lf 141302345375905) (lf 17181335680) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304358985967) (lf 8781415881189735350308) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4764852231) (lf 3211553) (lf 130855172161606) (lf 4764852231)) (node (lf 101716705222821) (lf 85772107743256) (lf 101716705222821) (lf 101716705222821)) (node (lf 1468229558448218118) (lf 963864885774172204) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1117020816129425608) (lf 9529573388) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117108257235091) (lf 3440993) (lf 117108257235091) (lf 117108257235091)) (node (lf 129754184655012) (lf 102266258800686) (lf 129754184655012) (lf 129754184655012)) (node (lf 1098999269653364884) (lf 1035937872975020104) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084153393) (lf 990900775847247884) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 18143888187405) (lf 878297595049787416) (lf 18143888187405) (lf 18143888187405)) (node (lf 93091568025198314593337380) (lf 7895981166252251250712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825364418591) (lf 12013699092) (lf 69825364418591) (lf 69825364418591)) (node (lf 136905641238713) (lf 1044916484390223892) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11208532131) (lf 878307492533633076) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 900805694897848348) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280612) (lf 1062970466325332060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023841345) (lf 130852890460196) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740205152082650513412) (lf 3309867) (lf 127558113624156) (lf 9740205152082650513412)) (node (lf 1400875) (lf 86871887822876) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 864786793483468846) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930661) (lf 1062930883167813644) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080579607) (lf 3342703) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221903) (lf 12483166266) (lf 131403519221903) (lf 131403519221903)) (node (lf 66526426882133) (lf 9150621006130030886998) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 1044956066809085964) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 963877533110681628) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 8265105198911463276568) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 1112519960582537248) (lf 1843297) (lf 1843297)) (node (lf 17114816731) (lf 9445723839029763080212) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 1144021520219095098) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592315) (lf 9372080982320913285148) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 999873890375270408) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926084087873) (lf 130853293113386) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 8781587024572645507120) (lf 286739)) (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 35738221944865) (lf 9150539916047970631720) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273498665) (lf 74772696760328) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 148437156880390) (lf 3350935) (lf 9445804931310846591046) (lf 148437156880390)) (node (lf 26941055131685) (lf 125354929586206) (lf 26941055131685) (lf 26941055131685)) (node (lf 893021) (lf 864793390553235514) (lf 893021) (lf 893021)) (node (lf 1648379043718676526) (lf 999892582073188364) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 84628054252200188107210772) (lf 3359103) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737416605737) (lf 123159530176596) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070931) (lf 1144052852273938544) (lf 14967070931) (lf 14967070931)) (node (lf 16980582645) (lf 108861181181966) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293663) (lf 107213658914856) (lf 53330676293663) (lf 53330676293663)) (node (lf 3825541145) (lf 756690506821730332) (lf 3825541145) (lf 3825541145)) (node (lf 106390194929471084095537232) (lf 1466456) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345131228) (lf 8191246169420499304480) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 15972810812) (lf 1409392645)) (node (lf 57727649128457) (lf 1135032463510175844) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231119024) (lf 7084387488397454164012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500509225) (lf 936823495189987336) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3490133) (lf 1153042459476590680) (lf 1220629)) (node (lf 33538124849165) (lf 138549740404776) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 9298167925027583557696) (lf 14698602707) (lf 14698602707)) (node (lf 70926084202601) (lf 127550328635404) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550660253) (lf 13423370312) (lf 12550660253) (lf 12550660253)) (node (lf 105564995944616) (lf 138553766936676) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709890928797) (lf 135804584968204) (lf 123709890928797) (lf 123709890928797)) (node (lf 2089207) (lf 6493992585651732906004) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454623) (lf 1144021519279570988) (lf 123708011454623) (lf 123708011454623)) (node (lf 94905178124558541550665770) (lf 7896017197248293535772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214430625952) (lf 114361222496336) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 141304358887615) (lf 8117360116132747804708) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 122059750096976) (lf 11208302727)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 9150593961442522431532) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020815994978472) (lf 999877188910170124) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026184060943) (lf 11677859886) (lf 61026184060943) (lf 61026184060943)) (node (lf 48934106488855) (lf 1144024264971518024) (lf 48934106488855) (lf 48934106488855)) (node (lf 111225898279995991999184944) (lf 1153030364848504844) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 51129505521677) (lf 963877532842246168) (lf 51129505521677) (lf 51129505521677)) (node (lf 134702322458773) (lf 7896017195049270280216) (lf 134702322458773) (lf 134702322458773)) (node (lf 12913288357932668993566) (lf 10737836064) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 1153058410315284664) (lf 120956211920916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15235113123) (lf 1035935128759353396) (lf 15235113123) (lf 15235113123)) (node (lf 35738221977645) (lf 9371909845535072895004) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108474425509) (lf 1071984266676387944) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743073) (lf 7674638261661448142890) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 92919001325703) (lf 3244337) (lf 127558247841886) (lf 92919001325703)) (node (lf 1342104577746755618) (lf 98966515908636) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 128107132035271) (lf 9150593962542034059310) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429613) (lf 1044923081459761164) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 131404458746027) (lf 116561118134336) (lf 131404458746027) (lf 131404458746027)) (node (lf 66526426882121) (lf 1117015860944175200) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056403) (lf 1044957166320730124) (lf 2056403) (lf 2056403))) (node (node (lf 10805829783) (lf 1116999920441557020) (lf 10805829783) (lf 10805829783)) (node (lf 1466535) (lf 9371909843336049639448) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 98417699684394) (lf 53332690051105) (lf 53332690051105)) (node (lf 9372081034554964132026) (lf 7674611234566125731872) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229469349) (lf 1008913531800387648) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 8264916051025648255006) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777123) (lf 78074452492296) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002337) (lf 9445777894319919530026) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 8781641067768174051376) (lf 1597573)) (node (lf 11745419427) (lf 117660831318102) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241712) (lf 1026913081534218280) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500755017) (lf 114358336749576) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95668115988614) (lf 3547567) (lf 8191345275000580702288) (lf 95668115988614)) (node (lf 33538124898341) (lf 139648580960286) (lf 33538124898341) (lf 33538124898341)) (node (lf 7584096337) (lf 8486457139288823463994) (lf 7584096337) (lf 7584096337)) (node (lf 131407411994799) (lf 11811553292) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954929289) (lf 3473791) (lf 88520954929289) (lf 88520954929289)) (node (lf 11215908654132681343016) (lf 138552693194836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056411) (lf 98415820259340) (lf 2056411) (lf 2056411)) (node (lf 16980549861) (lf 122055320911886) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293657) (lf 878297596391964716) (lf 53330676293657) (lf 53330676293657)) (node (lf 12416622761) (lf 6862963500321660567580) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490653) (lf 14899634270) (lf 141302345490653) (lf 141302345490653)) (node (lf 1139548161054703836) (lf 8191291205416773091360) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 1071977664975962172) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 1135033563021803622) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027619828400288) (lf 9371810775139363586092) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608659625) (lf 8191345235418162102280) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83417800140907063963435012) (lf 3277145) (lf 9445732885811436437596) (lf 83417800140907063963435012)) (node (lf 130304007577771) (lf 102266124582956) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 1135012667536048192) (lf 1744981) (lf 1744981)) (node (lf 70926084202545) (lf 14764703756) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14698143891) (lf 15302418532) (lf 14698143891) (lf 14698143891)) (node (lf 1482931) (lf 16912449648) (lf 1482931) (lf 1482931)) (node (lf 1008927827197329564) (lf 140754065293324) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926621024345) (lf 93468420816916) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 123708011454617) (lf 954870335063883822) (lf 123708011454617) (lf 123708011454617)) (node (lf 16845856939) (lf 7379535384781250838556) (lf 16845856939) (lf 16845856939)) (node (lf 15369789603) (lf 1071971072536854608) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106302) (lf 1071946878650122276) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 140751448047696) (lf 13355835527)) (node (lf 128104984289417) (lf 117657945423896) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575395639430) (lf 9150611975841031946284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 792714901499052044) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3408231) (lf 99516339626117) (lf 99516339626117)) (node (lf 97318524510375) (lf 109963242962996) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976533143) (lf 1026937270790029396) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 1153035862406725644) (lf 958563) (lf 958563))) (node (node (lf 51131384569877) (lf 1116999920173121560) (lf 51131384569877) (lf 51131384569877)) (node (lf 1098977826827436180) (lf 864774698855563288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862815) (lf 1112497970349654048) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523849851) (lf 130851816718356) (lf 8523849851) (lf 8523849851))) (node (node (lf 55528894341157) (lf 1144021519816441908) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311917) (lf 8486529180390187106332) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705812644005) (lf 666607512983797768) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590881) (lf 1071950177185005610) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110512261111941) (lf 3424565) (lf 129757942218856) (lf 110512261111941)) (node (lf 129204361732267) (lf 116558702215196) (lf 129204361732267) (lf 129204361732267)) (node (lf 127557309112518) (lf 1144009971320356910) (lf 127557309112518) (lf 127557309112518)) (node (lf 139104127590573) (lf 891802890870751244) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 7010555477762724118670) (lf 126456722931776) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53332287332377) (lf 9372081019704308629600) (lf 53332287332377) (lf 53332287332377)) (node (lf 1728691) (lf 1153051255569743884) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 878307491057238046) (lf 88521357582479) (lf 88521357582479)) (node (lf 2023615) (lf 1026904285441196056) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 16577331248) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926889361469) (lf 10737909792) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125905692565637) (lf 1116999922857476160) (lf 125905692565637) (lf 125905692565637)) (node (lf 8523341871) (lf 7822194198753371848744) (lf 8523341871) (lf 8523341871)) (node (lf 128108608413863) (lf 8707529810309797806088) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358772929) (lf 114361021104176) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 8781695110963702595632) (lf 1335443)) (node (lf 15503515783) (lf 1026943873429831776) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 9298194933431208296488) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129454227529) (lf 127552476479496) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95668115988614) (lf 3260743) (lf 8781650092559614853200) (lf 95668115988614)) (node (lf 59927477723179) (lf 105564391079976) (lf 59927477723179) (lf 59927477723179)) (node (lf 15034097864) (lf 9150611983537613340730) (lf 15034097864) (lf 15034097864)) (node (lf 131407344877742) (lf 999895880608120844) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715631349897) (lf 13087506460) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526761) (lf 139652339056726) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725987057693) (lf 1466380) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547829) (lf 140747018862606) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225564) (lf 900827139401121836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526425) (lf 774704905331245084) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 15839158380) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747998) (lf 990879885126467616) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 120959567364166) (lf 1006706695)) (node (lf 128104447402149) (lf 139651063988336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 7896161321232462676012) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 8707908112678497615880) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371454885892) (lf 3277151) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1062946280693907620) (lf 11543642156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134705007206549) (lf 9372081002112122585152) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084186193) (lf 15972810764) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119859250970780) (lf 16913031292) (lf 119859250970780) (lf 119859250970780)) (node (lf 1482805) (lf 139654889193596) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 12013649934) (lf 1826911) (lf 1826911)) (node (lf 113643491687329514818043960) (lf 8117360107336654782484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1008911880453079192) (lf 1116999921649516590) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 8634112179769926238370) (lf 135804584968280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2105473) (lf 120957285662756) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3162411) (lf 15838576728) (lf 1122313)) (node (lf 8560081976655523119240) (lf 10201464856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453641) (lf 1144008871808729132) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772442795) (lf 936830091722391564) (lf 15772442795) (lf 15772442795))) (node (node (lf 7822230220957885309074) (lf 3211631) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524477583) (lf 105565599039546) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568553853078) (lf 9372081013107238862932) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 129749620555788) (lf 2007267) (lf 2007267))) (node (node (lf 14832378013) (lf 878300893853155356) (lf 14832378013) (lf 14832378013)) (node (lf 319511) (lf 900803495874592792) (lf 319511) (lf 319511)) (node (lf 1008928926708973726) (lf 1112511164489383968) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 16980599019) (lf 8560226080294565445652) (lf 16980599019) (lf 16980599019))) (node (node (lf 95119098552483) (lf 1035935129162006586) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570810909) (lf 1116978477548830748) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099005867797004452) (lf 74770817318920) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889394241) (lf 120957688315946) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 900812293645844612) (lf 3359031) (lf 140753327095916) (lf 900812293645844612)) (node (lf 129205167055019) (lf 126454307012636) (lf 129205167055019) (lf 129205167055019)) (node (lf 127557309112456) (lf 8265006135112823734324) (lf 127557309112456) (lf 127557309112456)) (node (lf 1135037413930598572) (lf 1062939679260966924) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715618958) (lf 139650862661696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769369) (lf 9371981942711529554020) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131109) (lf 90169483231246) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819095695) (lf 878300894658461736) (lf 12819095695) (lf 12819095695)) (node (lf 9076653869361316282518) (lf 8264852999531353325596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313305) (lf 2023484) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852675792889672658288700) (lf 10738139168) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8412490009117514285188) (lf 109964249923656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 9150359772062875484200) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394278) (lf 8117306057544056471560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 127555160834096) (lf 141303956119745) (lf 141303956119745)))))) (node (node (node (node (node (lf 286725) (lf 1157563659344150720) (lf 8117504237917893689392) (lf 286725)) (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 8486403086197690269736) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243941) (lf 8560081958509419560968) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1206988891270258692) (lf 3522875) (lf 9445723866517553774662) (lf 1206988891270258692)) (node (lf 1053944578930204834) (lf 109961766567966) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 761937) (lf 9371954894725486215220) (lf 761937) (lf 761937)) (node (lf 69826572574767) (lf 891806189405683724) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48929945329673) (lf 3441021) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737416622121) (lf 136352864600136) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853203) (lf 1144040757645934694) (lf 14832853203) (lf 14832853203)) (node (lf 8389566517) (lf 7674638246268285353998) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843072142) (lf 1008913530189774888) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 53332287299617) (lf 16577511494) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224719069) (lf 130852622024736) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3293453) (lf 14898937916) (lf 872488965)) (node (lf 57727649128485) (lf 1035953271707844708) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197695649) (lf 6862999537914772619308) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642313) (lf 891787498916200456) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1237139) (lf 3244369) (lf 9445804936808404729936) (lf 1237139)) (node (lf 33538393350157) (lf 126455112319016) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 9371900858127027437632) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 108856349261836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 828750302635278472) (lf 13087703092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318457409704) (lf 126459138850916) (lf 97318457409704) (lf 97318457409704)) (node (lf 123709890977949) (lf 16576610316) (lf 123709890977949) (lf 123709890977949)) (node (lf 974951) (lf 7674566191972782178324) (lf 974951) (lf 974951))) (node (node (lf 123705863954589) (lf 107213927350316) (lf 123705863954589) (lf 123705863954589)) (node (lf 9150449853405299277976) (lf 783712104586002460) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564942032) (lf 17181892736) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304358985951) (lf 792723698397610020) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 4765048839) (lf 3244321) (lf 140750776959046) (lf 4765048839)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (node (lf 127008023060679) (lf 9150548925446248644652) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425576) (lf 891790796242665484) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 9150620998433449492552) (lf 134155184283796) (lf 134155184283796)) (node (lf 62129454063665) (lf 999907975236206604) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537319477269) (lf 878307490654584856) (lf 33537319477269) (lf 33537319477269)) (node (lf 93091568025198314593337364) (lf 8264916047727113371672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1576329145255452758) (lf 1112479278651703328) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141303956185273) (lf 108861583835156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11476967587) (lf 954870335466537012) (lf 11476967587) (lf 11476967587)) (node (lf 33539064438813) (lf 9150485866255372320796) (lf 33539064438813) (lf 33539064438813)) (node (lf 13134568226422340206628) (lf 1112518865097424988) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 70927023808625) (lf 8117459195324550135844) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 129757136912476) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 92369446043676) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852041) (lf 8265096203806836424750) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129722662957) (lf 1153002877057400844) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838675991) (lf 3441009) (lf 5838675991) (lf 5838675991)) (node (lf 96218744414351) (lf 136351925076026) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106603545) (lf 1117010363386036310) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023635) (lf 1062970465587003404) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165839) (lf 1026927927893983260) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515671) (lf 963853890657894424) (lf 1515671) (lf 1515671)) (node (lf 53332690051161) (lf 1153057305031344160) (lf 53332690051161) (lf 53332690051161)) (node (lf 17114816699) (lf 90170691190816) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517413531813) (lf 900827140743299136) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 7822176178857304195102) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365639) (lf 1044909887320064008) (lf 61029808365639) (lf 61029808365639)) (node (lf 116061638510497148122693696) (lf 8117459198623085019178) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 990888681219489840) (lf 1106053)) (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567473) (lf 8486466136592473571368) (lf 70922862567473) (lf 70922862567473)) (node (lf 66528037642343) (lf 990866690986704904) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 148437157003279) (lf 3375425) (lf 990906273405534288) (lf 148437157003279)) (node (lf 33538393350187) (lf 10604118046) (lf 33538393350187) (lf 33538393350187)) (node (lf 761869) (lf 9298023806540972556346) (lf 761869) (lf 761869)) (node (lf 1648386740367253550) (lf 1062942977795899404) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695672361) (lf 126458065109076) (lf 62125695672361) (lf 62125695672361)) (node (lf 16846151899) (lf 135798813327368) (lf 16846151899) (lf 16846151899)) (node (lf 16712114405) (lf 114358739402766) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342732825) (lf 1116999921246863400) (lf 35736342732825) (lf 35736342732825)) (node (lf 8120639529) (lf 9150341751067296202780) (lf 8120639529) (lf 8120639529)) (node (lf 106390194929471084095537184) (lf 2023512) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606975724) (lf 8560181050895361425440) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 17180917820) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 1144039662764933220) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1153027620231119008) (lf 9297996777246626889772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751488355205487591464) (lf 8191291192222633558024) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 29139004497941) (lf 3539285) (lf 1153043558988234840) (lf 29139004497941)) (node (lf 59926403915789) (lf 139649252048936) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 9371954901322555981888) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 13288128524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14698143901) (lf 14228676692) (lf 14698143901) (lf 14698143901)) (node (lf 434227) (lf 15435956326) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 135805256138764) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023655) (lf 90169885884436) (lf 2023655) (lf 2023655))) (node (node (lf 106113677893785) (lf 878300895061114926) (lf 106113677893785) (lf 106113677893785)) (node (lf 11585104751533025091634) (lf 9297969746852769595420) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6913040483) (lf 999913478498795600) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 8707655926492527198244) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 127557308317776) (lf 13355786375)) (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 9371954890327439704108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 1044913185854963724) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 3457381) (lf 99516071190661) (lf 99516071190661)) (node (lf 61027123585067) (lf 136351119769646) (lf 61027123585067) (lf 61027123585067)) (node (lf 103367511432038939215151126) (lf 8265105231896812109908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225898279995991730552880) (lf 990906273405468684) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51131384602653) (lf 1008913529116033048) (lf 51131384602653) (lf 51131384602653)) (node (lf 828761849185206420) (lf 9150395792063801491480) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202833862875) (lf 12013797408) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933496) (lf 122055723565076) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8338730055520019054755) (lf 107214464221236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738221977629) (lf 1008892085954936860) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681061) (lf 1112519965414375528) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743041) (lf 8560081977201117233194) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 110511187370119) (lf 3309873) (lf 129757271130206) (lf 110511187370119)) (node (lf 1342104577880973346) (lf 102265050841116) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 114912455614601) (lf 9150620984139798331438) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639781) (lf 1153009474127265804) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 131403384971407) (lf 117660629778496) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106505241) (lf 1135030259722092640) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056371) (lf 1062971565098647564) (lf 2056371) (lf 2056371))) (node (node (lf 10805829775) (lf 1135014318951071772) (lf 10805829775) (lf 10805829775)) (node (lf 1466519) (lf 1008889886931681304) (lf 1466519) (lf 1466519)) (node (lf 53332690018385) (lf 12013879338) (lf 53332690018385) (lf 53332690018385)) (node (lf 2072701) (lf 96767761055776) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130181) (lf 1026927930309902400) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228341791) (lf 9371720695450234617886) (lf 4228341791) (lf 4228341791)) (node (lf 128108608643271) (lf 81372987424776) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002305) (lf 11811651632) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 8560289146082511536176) (lf 1204359)) (node (lf 15503515811) (lf 1117010368419266646) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268288176160) (lf 9150611973642008690728) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500754985) (lf 9127526408) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10604372102) (lf 3162439) (lf 8560280156475442823248) (lf 10604372102)) (node (lf 24741897609229) (lf 94569274638376) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 9150539925943575281722) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 891809487940616204) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954912905) (lf 3539327) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124826914795126824) (lf 123159664394326) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1810525) (lf 135799215603724) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 127552879132686) (lf 16980549845) (lf 16980549845))) (node (node (lf 10625612834976808796184) (lf 878300894926897196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12416622745) (lf 7084324429206577840156) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212065) (lf 16577708126) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153060609204256988) (lf 8560226086891635212320) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11074183301) (lf 3195157) (lf 1071984262045827132) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 1144040762276560998) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630403) (lf 8412616112101741101100) (lf 1630403) (lf 1630403)) (node (lf 136904835915977) (lf 8560280116893024223240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980732527781374738436) (lf 3244381) (lf 8781713149551467921500) (lf 83418980732527781374738436)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076821) (lf 1144019866925006912) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856716849) (lf 14898937868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14698373279) (lf 15436636262) (lf 14698373279) (lf 14698373279)) (node (lf 1532083) (lf 17046683760) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520860) (lf 1112477078420455438) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955258445950943320) (lf 7674611227969055965204) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 864779649745649816) (lf 963877534318641198) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1126004372998078634) (lf 8264979100320919928860) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15772475619) (lf 1153035862406725683) (lf 15772475619) (lf 15772475619)) (node (lf 9445881521099733975230) (lf 108862657576996) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13355901063) (lf 3408169) (lf 14764703832) (lf 13355901063)) (node (lf 128105521160329) (lf 123155503644696) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 16040943843) (lf 81367887151116) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015240155307) (lf 123157382692916) (lf 105015240155307) (lf 105015240155307)) (node (lf 1108007568553951430) (lf 1135023662652325972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007715) (lf 120952453791756) (lf 1007715) (lf 1007715))) (node (node (lf 51131384569869) (lf 1135014318682636312) (lf 51131384569869) (lf 51131384569869)) (node (lf 516153) (lf 9150449835259330035736) (lf 516153) (lf 516153)) (node (lf 122610245099679) (lf 936847139521822752) (lf 122610245099679) (lf 122610245099679)) (node (lf 8389615675) (lf 936830092259754004) (lf 8389615675) (lf 8389615675))) (node (node (lf 88253503491431971867082756) (lf 878307492936286266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311901) (lf 9150611967044938924060) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 738665108095467528) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590849) (lf 108863060230186) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110512261243017) (lf 3473717) (lf 130857453863016) (lf 110512261243017)) (node (lf 129205167038635) (lf 117658213859356) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362699792520) (lf 7084387492795500675124) (lf 114362699792520) (lf 114362699792520)) (node (lf 138554371817700) (lf 90165859352588) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 8781505959783715651750) (lf 12885819456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865737) (lf 1035953266137808996) (lf 66526426865737) (lf 66526426865737)) (node (lf 9224480056518695862450) (lf 81373390077966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014166282383) (lf 1008913529518686238) (lf 105014166282383) (lf 105014166282383)) (node (lf 1368215) (lf 1134990677303492632) (lf 1368215) (lf 1368215)) (node (lf 53332689952801) (lf 1112510066051481648) (lf 53332689952801) (lf 53332689952801)) (node (lf 68726792364093) (lf 891800691847692320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229436549) (lf 1135014321366990912) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575611) (lf 8264916056523206393896) (lf 12953575611) (lf 12953575611)) (node (lf 131407143526599) (lf 87970057289736) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751841) (lf 11811881008) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 13288128572) (lf 1597587)) (node (lf 8486285992611741450374) (lf 123158389456992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 9371981909726180720680) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454227497) (lf 129751499767816) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3293511) (lf 9445732879214366670928) (lf 1204243)) (node (lf 59926403964941) (lf 109962437656616) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712328) (lf 9298194943326812946490) (lf 1712328) (lf 1712328)) (node (lf 139654017663150) (lf 1044931877552914444) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 6789122479188201341064) (lf 13087522846) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 15033303136) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820701) (lf 2023436) (lf 6241820701) (lf 6241820701)) (node (lf 16443416757) (lf 9445777878926756741134) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225560) (lf 954870334929666092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 16711688377) (lf 9297933718055750565916) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474257) (lf 16577822828) (lf 141302345474257) (lf 141302345474257)) (node (lf 115457138711704186634747966) (lf 8560280130087163756576) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 122059079008326) (lf 1543577607)) (node (lf 97318121824393) (lf 1135043458626453624) (lf 97318121824393) (lf 97318121824393)) (node (lf 56630687899719) (lf 8265096202707324796972) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899561) (lf 9445777875628221857800) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371656237060) (lf 3293535) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1062946280693907620) (lf 136350985551916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134155184283858) (lf 8486529204579442917448) (lf 134155184283858) (lf 134155184283858)) (node (lf 70926084186161) (lf 17180917772) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 119859250954386) (lf 17047249022) (lf 119859250954386) (lf 119859250954386)) (node (lf 31339638464533) (lf 7895909108658213191704) (lf 31339638464533) (lf 31339638464533)) (node (lf 69825498701911) (lf 16577052686) (lf 69825498701911) (lf 69825498701911)) (node (lf 113643749955258445145505848) (lf 8560081965106489327636) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1008911880453062808) (lf 1135014320159031342) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 68723839311931) (lf 864776897878818844) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 135805256138840) (lf 1876069) (lf 1876069)) (node (lf 70927023841401) (lf 122056797306916) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 15972810840) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745223) (lf 9372062976718496792620) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 81369766199308) (lf 16846250155) (lf 16846250155))) (node (node (lf 7822230218758660702340) (lf 3260783) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403519221927) (lf 116560715481146) (lf 131403519221927) (lf 131403519221927)) (node (lf 9076798001593970114710) (lf 9150593984532266614870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 130849266401292) (lf 2007251) (lf 2007251))) (node (node (lf 14832345237) (lf 878307490923020316) (lf 14832345237) (lf 14832345237)) (node (lf 93696104730989123072213014) (lf 7896161310237346398232) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465621479582) (lf 1112516662047604768) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 16980599003) (lf 9445669795834234535956) (lf 16980599003) (lf 16980599003))) (node (node (lf 125905424130211) (lf 107214866874426) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570745373) (lf 1134992876326748188) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820260004) (lf 9126903816) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089889) (lf 122057199960106) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 7379454317793297612932) (lf 3522871) (lf 140753461313646) (lf 7379454317793297612932)) (node (lf 129205167022243) (lf 10469900316) (lf 129205167022243) (lf 129205167022243)) (node (lf 1794243) (lf 864790092018352180) (lf 1794243) (lf 1794243)) (node (lf 138554371768492) (lf 1153011673150554124) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 8781505959233624260750) (lf 117661166649416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103971162662587912732344344) (lf 1117018059967430756) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131093) (lf 93468018163726) (lf 8121131093) (lf 8121131093))) (node (node (lf 14966579343) (lf 878304193193394216) (lf 14966579343) (lf 14966579343)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 135802974158908) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304224768237) (lf 120957017227296) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8412526037914533249156) (lf 1135017070347386952) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 7822257249148155150376) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 93467615510536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157564759124410592) (lf 129754184122416) (lf 1157564759124410592) (lf 1157564759124410592)))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 8191291214212866113584) (lf 155655)) (node (lf 6912548903) (lf 116561319690324) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 900812291967615016) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 9127297032) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3178813) (lf 8707908146763358076998) (lf 1171471)) (node (lf 1053944579064422562) (lf 117658348077086) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 893009) (lf 1144013269855240244) (lf 893009) (lf 893009)) (node (lf 69826438291503) (lf 93464394285068) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188937) (lf 3473789) (lf 31338296188937) (lf 31338296188937)) (node (lf 62125695688745) (lf 138551887888456) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846135515) (lf 1135043453861691504) (lf 16846135515) (lf 16846135515)) (node (lf 7852564565) (lf 9529950222) (lf 7852564565) (lf 7852564565))) (node (node (lf 1318945) (lf 1026927928699289640) (lf 1318945) (lf 1318945)) (node (lf 4362543129) (lf 7379454319987958022172) (lf 4362543129) (lf 4362543129)) (node (lf 70925010280481) (lf 13960110160) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304224653533) (lf 140748226822176) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 15570108476) (lf 1409359877)) (node (lf 57727112224777) (lf 125357412712548) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197630113) (lf 7084360466799689891884) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642281) (lf 8560181037701221892104) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161207443) (lf 3293521) (lf 999920069864292440) (lf 14161207443)) (node (lf 59927477755949) (lf 11275206696) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698586323) (lf 1008911877164236864) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946257) (lf 5906071564) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 828750302635262088) (lf 13087752250) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105564995961004) (lf 15301738596) (lf 105564995961004) (lf 105564995961004)) (node (lf 139103053766813) (lf 135804450734092) (lf 139103053766813) (lf 139103053766813)) (node (lf 974935) (lf 8560009907512451268628) (lf 974935) (lf 974935))) (node (node (lf 106113677910169) (lf 1116999921515298860) (lf 106113677910169) (lf 106113677910169)) (node (lf 1531963) (lf 6862999529118679597084) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 999907980940656710) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985919) (lf 96768029491236) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9597689991) (lf 3277089) (lf 13959364688) (lf 9597689991)) (node (lf 128104984289445) (lf 94568200896536) (lf 128104984289445) (lf 128104984289445)) (node (lf 127007083520135) (lf 9371909854331165917228) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 78071231266828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657349) (lf 3514795) (lf 86321931657349) (lf 86321931657349)) (node (lf 26941189349391) (lf 116559910174766) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761367) (lf 1117002666804641864) (lf 1761367) (lf 1761367)) (node (lf 70926083956785) (lf 1044943972181000204) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 51129505521685) (lf 900827138058944536) (lf 51129505521685) (lf 51129505521685)) (node (lf 93091568007182266614972436) (lf 774702706307989528) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1576312652513853470) (lf 1112482577186635808) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 1153058410315284712) (lf 114359142055956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15235063971) (lf 1008913530995081268) (lf 15235063971) (lf 15235063971)) (node (lf 68723570860077) (lf 9298059818845317169180) (lf 68723570860077) (lf 68723570860077)) (node (lf 13134604257418583777316) (lf 1153057309057876060) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 70927023808609) (lf 792726996932493354) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205152083657170950) (lf 3178801) (lf 130856648556636) (lf 9740205152083657170950)) (node (lf 1342097980676988962) (lf 94568469331996) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 57729796874249) (lf 9371900848231422787630) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 10737680396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838725143) (lf 3457393) (lf 5838725143) (lf 5838725143)) (node (lf 131403384971431) (lf 138550948364346) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526963769431) (lf 1144031961552912470) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 1071977664975962124) (lf 2023603) (lf 2023603))) (node (node (lf 52231030448159) (lf 1035935127148740636) (lf 52231030448159) (lf 52231030448159)) (node (lf 2023609) (lf 9150548914451132366872) (lf 2023609) (lf 2023609)) (node (lf 53332690051153) (lf 12013830180) (lf 53332690051153) (lf 53332690051153)) (node (lf 16846250171) (lf 7305649331493499338784) (lf 16846250171) (lf 16846250171))) (node (node (lf 95119098552453) (lf 954870336271843392) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592287) (lf 8264898036627138740254) (lf 4362592287) (lf 4362592287)) (node (lf 61029808136231) (lf 1062924286097981448) (lf 61029808136231) (lf 61029808136231)) (node (lf 116061638510494949099438144) (lf 8191291210914331230250) (lf 116061638510494949099438144) (lf 116061638510494949099438144))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 8191345257408394657840) (lf 1204357)) (node (lf 11342766215) (lf 1008923977362178134) (lf 11342766215) (lf 11342766215)) (node (lf 70922862567457) (lf 1008898683024703528) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454243913) (lf 1044909887320457224) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1215997190170861574) (lf 3440961) (lf 999913472794493008) (lf 1215997190170861574)) (node (lf 26941055131661) (lf 136350046027806) (lf 26941055131661) (lf 26941055131661)) (node (lf 892941) (lf 900822187572265018) (lf 892941) (lf 892941)) (node (lf 13503584177088541540398) (lf 1153014971685486604) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 88520954929301) (lf 3408255) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 14227996756) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827035) (lf 12013600776) (lf 1827035) (lf 1827035)) (node (lf 16712114389) (lf 9530179598) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528777241) (lf 1135014319756378152) (lf 53328528777241) (lf 53328528777241)) (node (lf 8120639513) (lf 9297915703657241051164) (lf 8120639513) (lf 8120639513)) (node (lf 106390194929469984315408416) (lf 14765416540) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 1153060609606975708) (lf 8781541979780278698016) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483200005) (lf 3260687) (lf 990900775847247932) (lf 2483200005)) (node (lf 89464347790445215167578120) (lf 126456924340326) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1153027620231053472) (lf 864785693971841068) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 136904835916005) (lf 8560226073697495678984) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3359063) (lf 1062977062656868440) (lf 46732801155093)) (node (lf 59927477723149) (lf 95669054717996) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 9150620994035402981440) (lf 14698569875) (lf 14698569875)) (node (lf 62129856913457) (lf 13959299084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14698127507) (lf 14362894422) (lf 14698127507) (lf 14698127507)) (node (lf 483379) (lf 136354877866086) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 135805524606988) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023639) (lf 7674584206371291693076) (lf 2023639) (lf 2023639))) (node (node (lf 123705863938201) (lf 878307492130979886) (lf 123705863938201) (lf 123705863938201)) (node (lf 11585104751532957909034) (lf 9371756723147742019612) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 1112511167710609488) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824383) (lf 11006345252) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 129756331606096) (lf 10134610055)) (node (lf 101716705222793) (lf 109961363914776) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035937878814244998) (lf 8486529189186280128556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726115) (lf 1062927584632881164) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108257235077) (lf 3539301) (lf 117108257235077) (lf 117108257235077)) (node (lf 61026049810447) (lf 102266661453876) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976631495) (lf 9150548947436481200212) (lf 122609976631495) (lf 122609976631495)) (node (lf 111225898279994892218925104) (lf 1044949469739221004) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 33537050976269) (lf 1035935126880305176) (lf 33537050976269) (lf 33537050976269)) (node (lf 1098979476296319140) (lf 837753101091291160) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862871) (lf 10738393120) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315186360) (lf 127553281785876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1351717) (lf 1116999922052169780) (lf 1351717) (lf 1351717)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 1112519965682810988) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023611969) (lf 11408998442) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325701) (lf 3326257) (lf 130856782774366) (lf 92919001325701)) (node (lf 96218878664867) (lf 105563585773596) (lf 96218878664867) (lf 96218878664867)) (node (lf 128106595147913) (lf 9371981913024715604014) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900350637) (lf 90163980304396) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429659287) (lf 3408249) (lf 14429659287) (lf 14429659287)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526426882073) (lf 1144037459111051360) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859795) (lf 1153043558988234764) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 1144021518205829148) (lf 12819112095) (lf 12819112095)) (node (lf 1564839) (lf 9150593950447406153752) (lf 1564839) (lf 1564839)) (node (lf 70925010329689) (lf 16577282090) (lf 70925010329689) (lf 70925010329689)) (node (lf 70926889492573) (lf 7674638256163890004000) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99517413499013) (lf 1035935129564659776) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341883) (lf 9150539910550412492830) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 7674512142180183867400) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969569) (lf 1062946276330930224) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1335431) (lf 3260681) (lf 8781650074967428808752) (lf 1335431)) (node (lf 11745419399) (lf 1135024766928781398) (lf 11745419399) (lf 11745419399)) (node (lf 96718788228421268019740704) (lf 1035920280788975656) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 57731273269289) (lf 120955406614536) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11678113926) (lf 3211591) (lf 9445723872015111913552) (lf 11678113926)) (node (lf 59926403964965) (lf 95668786282536) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271053890756680) (lf 9298167921729048674362) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 96762929217548) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349909) (lf 3309953) (lf 101715631349909) (lf 101715631349909)) (node (lf 11216124835161333678124) (lf 125358687682646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725987057749) (lf 135800423710732) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549813) (lf 129751902421006) (lf 16980549813) (lf 16980549813))) (node (node (lf 10625756950164884652056) (lf 878304193461829676) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16711622837) (lf 7379472334386467536924) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490641) (lf 15570722920) (lf 141302345490641) (lf 141302345490641)) (node (lf 2089087) (lf 8781587015776552484896) (lf 2089087) (lf 2089087)))) (node (node (node (lf 90169886703749) (lf 3227925) (lf 114362497499206) (lf 90169886703749)) (node (lf 97318121824421) (lf 136352529055856) (lf 97318121824421) (lf 97318121824421)) (node (lf 1728707) (lf 900814490990870572) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 8707854069482969071624) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840616371656237074) (lf 3162463) (lf 8707908159957497610334) (lf 83418980840616371656237074)) (node (lf 130304007577765) (lf 123156845821996) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308438262711230546) (lf 9298276011418640646208) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 70926084186217) (lf 15570108428) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 102265185861778) (lf 1597552) (lf 102265185861778) (lf 102265185861778)) (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 1135028616763703452) (lf 1112482575978676238) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 113643749955258445950943288) (lf 96766955749396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1008894837821505688) (lf 1026927929101942830) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 1153057308252569680) (lf 15504007331) (lf 15504007331)) (node (lf 9445881518900173848766) (lf 114360215797796) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13356032135) (lf 3424553) (lf 14898937944) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933703852103) (lf 1116987273641852972) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846282987) (lf 9932275724) (lf 16846282987) (lf 16846282987))) (node (node (lf 6641530511650192507012) (lf 3309929) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 97318524510351) (lf 12080513076) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108007568553951382) (lf 1144030862041284692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 122052099637260) (lf 2023669) (lf 2023669))) (node (node (lf 10478164998020239958036) (lf 878294296783290396) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 466983) (lf 9371810764144247308312) (lf 466983) (lf 466983)) (node (lf 140202699579551) (lf 135800424169504) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523833403) (lf 8117504222524730900500) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274378863047984037892) (lf 954870335869190202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 1035913683719208988) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611234) (lf 765686706262343688) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525345) (lf 114360618450986) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 756688309476966532) (lf 3506485) (lf 140753058660456) (lf 756688309476966532)) (node (lf 102816082649251) (lf 123155772080156) (lf 102816082649251) (lf 102816082649251)) (node (lf 1044949476249747592) (lf 8264979113515059462196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307833233580) (lf 990882084149297164) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (node (lf 8781442908838841073806) (lf 136352327729216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972287513) (lf 9150621013826612281444) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007157) (lf 8117234003248553295886) (lf 2007157) (lf 2007157))) (node (node (lf 122606352326799) (lf 107212987826206) (lf 122606352326799) (lf 122606352326799)) (node (lf 2023591) (lf 1143997876692451352) (lf 2023591) (lf 2023591)) (node (lf 70925010329633) (lf 1112519961656279088) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658419804) (lf 108862389141536) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6641602578041397330052) (lf 1144021520621748288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 8412490009113151242280) (lf 12953575599) (lf 12953575599)) (node (lf 131407143297191) (lf 738665109706276872) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751809) (lf 120958090969136) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 13959299132) (lf 1597603)) (node (lf 1384489) (lf 1117015865977405536) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 1116985074618597416) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500738633) (lf 130851011411976) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10134659219) (lf 3342663) (lf 8707908152260916215888) (lf 10134659219)) (node (lf 33538393350181) (lf 117659019165736) (lf 33538393350181) (lf 33538393350181)) (node (lf 1835217) (lf 900825486107148352) (lf 1835217) (lf 1835217)) (node (lf 139654017630382) (lf 1062946276330831884) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 720660063086346376) (lf 13087604776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106114751783081) (lf 136354475212896) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718556701) (lf 135802974158860) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 720657308266528788) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10625756967207516209176) (lf 1008913530458210348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12416524441) (lf 7084333436405832597532) (lf 12416524441) (lf 12416524441)) (node (lf 123709890896033) (lf 15973376110) (lf 123709890896033) (lf 123709890896033)) (node (lf 115457138711704186634616894) (lf 93469494558756) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 127556637229126) (lf 2617319431)) (node (lf 128104984289447) (lf 1144050657881211000) (lf 128104984289447) (lf 128104984289447)) (node (lf 1468229559387750471) (lf 9150539918246993887276) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 128108474212521) (lf 738668406630367244) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321931657363) (lf 3318163) (lf 86321931657363) (lf 86321931657363)) (node (lf 129754184655018) (lf 138550008840236) (lf 129754184655018) (lf 129754184655018)) (node (lf 120960574963860) (lf 1026930673720262728) (lf 120960574963860) (lf 120960574963860)) (node (lf 62129722499121) (lf 936857579513495564) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119859250970770) (lf 878287699444989976) (lf 119859250970770) (lf 119859250970770)) (node (lf 33538661720085) (lf 6641602569237720039448) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690001951) (lf 1112510063769780238) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303956283625) (lf 8707655917696434176020) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1335331) (lf 1144021519413788718) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 9298023790048298139676) (lf 33539064504365) (lf 33539064504365)) (node (lf 59930430971941) (lf 1112511168515915868) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841393) (lf 127554355527716) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 9740061028098481635332) (lf 3244331) (lf 17180917848) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 138548666662936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 48933166964745) (lf 8265006131814288850990) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498218) (lf 990873288056143884) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 7822230220957683957892) (lf 3285391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015240155279) (lf 123157785346106) (lf 105015240155279) (lf 105015240155279)) (node (lf 53332287348821) (lf 9371954913417183887446) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 140746079010828) (lf 2007219) (lf 2007219))) (node (node (lf 121506840682645) (lf 900827138327379996) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515699) (lf 8265096191712208519192) (lf 1515699) (lf 1515699)) (node (lf 1144037465621446814) (lf 1062947929088426016) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 16980598971) (lf 8191345242015231868948) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499043) (lf 1116999922454822970) (lf 99517413499043) (lf 99517413499043)) (node (lf 95507501207548606221221916) (lf 1144000075715706908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1099008067021611172) (lf 891787497707765768) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926621089857) (lf 127554758180906) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 900812294652502150) (lf 3359035) (lf 936857580050448454) (lf 900812294652502150)) (node (lf 837765199746654370) (lf 136349911810076) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1925315) (lf 9298023803242437673012) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 792726996127137804) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768329) (lf 3375485) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 103972048137830297584074776) (lf 1144039658134306916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131061) (lf 7674611224670521081870) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966841503) (lf 878307491728326696) (lf 14966841503) (lf 14966841503)) (node (lf 4362543157) (lf 9371657643955939688476) (lf 4362543157) (lf 4362543157)) (node (lf 70925010313297) (lf 16576610364) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224768221) (lf 122056528871456) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8412526040113556504708) (lf 1144024269602144328) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 9297996775047603634216) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410560) (lf 130853695766576) (lf 1157564759124410560) (lf 1157564759124410560)))))))
set_option maxRecDepth 524288 in
private def p36515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c3da42e985d20dea918c047245f00c403b52198a6a14cc3af8715243148b60848060a4572bec57787c715ed468639791a089b31cbc26c52298dea481c21c8482a44f102c18b48f3838a0a1246ac8f311a921be445886ea44b06e40db839b0855488e25286f4a443092408c8076a43f196434e521d802e07ea90dc01703ed486625c83b5242f483437a52158456484e0848066906b15c40848196902b23f441a406991d62054033c0690002019a908c371085121ae40a88eb10d5235e07588d6906f23ac41b48c391e2230a907c1c503f9483621c865b0905482e32e865b0de948260238096a35f140c8d7484991162122903c6570caa1bd2902c40b0335480e2cf849aa40300cc08d8249010147fe3d4869ca3fb1d7c1da51fb88721bd28fcc659090547de0e281f6a3eb0e6c21451f38b46127a8f8c11500f147be08b837b0de613628f6c455093547ae2cb849e904f222c41351e9802e025a423c8df108d216e42d88fb10cd479e281855ca3c7140c3d491e2a3cb140c8f1c5930ab9478638a878ca3bf028489f51dd808e02528edc659050d4766050850f0271475e397872b0ac14756397872b0ab1474e1b586f10bf5474619d81fca39f009403151cd9cce42ce2c28eb0884b107c212837aa13b0ce419b802090db22fc436509782ee156a849d093212e15b42bc90b2a12f424c84b85652139424e2b785830af6424a8e5c255023201f28e4c6530905471e03d8079073e04828e2c17302ea0dea8e1c207217547061cf8124a37f12042ad51bd81e6135a43dc72b080221ea3dac72b0f6946ee3af878ca3730e8412f51b78ea61c8c3df86850f3946d619980c9072a0d428d9c08923630184414c82911f620428d7c5950a6946b61fd842a898b1ca4262517d91d620523a7c7290e9d242e8be890aa033123c80c50f58e5243d28d5c3a321e946a62358498a34f0fe421443ad865e0eb2486c90d1215469639483a10e91468e0d8842e898b190426251a1894a13628cfc89911d620b2448c89111262422439c8f310e54676057834490ff243443f519b88060bca8ccc2110bf946361fb918ca32f14a48cac7150985464e2a1903ca323172437a518f81ba02bc7a7515b8e520e848ad518d841a0c7c179518b8e5218f43a451898e52456a8c3c6eb0f1d4616202869aa307034429950ed8e421bf4266873b115f45f44574853845a0d74876885290f30e6c216480d901a21e21a2c32d0689460639587590f610436405810ca2ff0fe4216517d921a23b28b9c38d0e4245ca42cc8e910b145ee38a878ea2f3223c478c8f311e145de389878ea2eb1c5c8b7480b901623da1a9c33306a545ce119873b22e3216447488f4a2df0ccc1c88350a2db21c4477516b8e2e1e3a8b4c80d1121459e3ac878ca2cb1ca4386915f06c61d228b1c7290e220e5c3a45161815e3cb28afc5af0bf921c6481887090f71d943da480f901e21ec1ae515d911e215e479885691a32434468515b8e161d22473c8e911cd4566376837aa2af1c4c41dc7590f1d202e405883aa2ab0cd439587650de90d3e199834e9f8f0abc7e343eb87d609941d5c755065e0eaa8a9c8d1121a214a8a8c48f1c39453e48688ae85f31d643d942f785ee0dbc17c514d8ca645228a5c15f037945260e28280a28f03a40915145969213c45a051438386087241cc8df1071450625284c0a27f142409c513d82de05ac09e8795866a0ed4370837a869b0ccc1a647918f2a1b643c8513b8e5e03bc25284d6a2731ca43868b6096c71ca489c45df86ba43b444645d98e522d8a219c72d042a16dc2fd41278bb21b6c2ef411f824e0d9408f442f88660d84217513987421c3c3a6513786c20dbc12e4d079962341c3e18d08a26b1c642eb5133873e097a46bc39b034e0492211c423083a0dea404c80911ad44c61cc825f225f0dbc215512d873a1d3a227c435089d44ae39484c587421d3a25fc4bf0dba1312894c6d90dd612f25b3c0ef0249098610885fe84b7096c1b1826096c30e843a64b5f96be2d845b384df16dd449e1d1874e96c70e8c3a64b5f96ba2d8c2718b5e96bb139c2788b5ca24b08642d785faa2471c343a35121862a447e40f88fd10d1447604a809700f601e407b8403073e435288dc46121f1446647d885a90bb0b6434d4807900e217413351178086022288ac7130de9444e014822700c5218e4048862a2231934241510f822a035a428c8bf10a1443628586f4a2171e2437a51098c9a19da883d0d704cd441647e885ca20700ec0455101808643fe165808aa1fb022c86bd0d710b943ee2878482a1f3010403150f78592099a87ac70b0e9543ce00b801121e3094c03d50ef873610c244ac8fb112943b6486887aa1d70fdc17e50e9848a01ea873c01f002e17bc22750e590b623ec40e50e38086022a870c24d00f5031e2038759018d437e15b8676a1bb207486dc8fb10514366089837aa1af23f4415484d91d62132462c8c71189133625184cc818f1cac2a987eb0f6902fe05f80c700414356396821106f5434e1cd90d1835a0482867c3e70316105a34bc72b0d2e433610c8600a1974324681861d18314326302860b183d431e3028609198d431610885faa18718142d685c2a18303bc26b50bf84a208fc1bd50bd86fe0edc20950bb8b5a17a20f3c1db03ce008239ac7210e692d361bf83871699) (ReplayFast.packedGroup 6 0xb9417452678806499a9aec033008e43a29adc4ad09b14d660ae80a102794a5e100804109924a5a9abc13d0ece0ed29aac5030a61134626884b0a6a7028c26784b0a497078c010515382f6492a47ec20722a623f29a8c13f269f10043b283b4a69b046492b534b83920dea9a4c01703f94cce25a9332a68f0b3c97c9345a1ae02329a1c43522214d060b28571267f4cd499ec1972677211c417533980ae0dea99bc28904cd4cd60b28088a667040c05a5331838a0ac40fd532f859e0232996c789097614da995c64d21f54ca60e585baa64f089c88d5325821200ec030532382020182990c20d05e94c7e1408285041a0ff417d531d858e022a98dc83910454c6638883970e954abe01992aea62f1324985531585a60a02989c0d70e3a0362988c17723b94c3e92791c523b94c362d08534a617178c21f53098ca24c1e32786f4a4db1ccc936530581ae036438e834ea6071c6c1a953018396176a97fc1f703f617541a852fd8f0e19e297dc443058a178434d52f9852a4a2245ac89911694bde2648440a5130704944510b890614d4328910aa5eb21f437a865109054bce28983b302794bc6949882900bd4bbe0e385ed0b754bb600d81faa4bf497c1a852eb888603868cf90e281b7038400780daa5d3194c1598280a5cf05b404d52e58cda120a971c5110de905ce8f782e3249e05d40b991c5217e4b86210832891a7234c46585c2a5bf19d491fc7890f0221f491f86f4a5bb05b4946481b9036227a86fc64d21bd4b6e159825306494486890808495fb132457e52d9a19201da96bc7870ce94b5601681c121cb021487290f6a46b0adc91a52ad858e4b2c415881f220a4ab404252d38f72200286ed0dd01094b463ac87b8a59f10043b287b8a323173c8c852cd8b5e17ea965c2c721c54b263f4878ea58f0b3c88152c580a64b0e16b8096a583439413352bf812a013c1bd52bd894a135a95dc2d7229948d60198245064a497419582dd246a436608d90d8a5730b541bd52b78ba219da95ac547256722ec44d52b1912a2042957c24d00ed4ab60028266a5571ea42ac52a986f64a9e07880f500414a9686d8088a54705bc09e83b511161bac950c6d9253f130429b5107a20e023a94ec1c104cd4a6e2f7844aa53301340105297902222542205295a4ae01da949c03b21fd4a463dc87fea3fb071c8fe528f884e06ea946c15924f54a2e1298328a5130b3c133528780a60b1404d5285838600828e1c159238549c601a9270a507178c221528188861a2c93fc8e1113949f6019824500ed49ee0508138a4c3106c930522f822a48ba93cc2e3012d49de85f8328a4d300ec0445235a4c201da90cc10f022e0dea8fec5cb0bd616ea8f7c2e30131472e029809aa387028406c511d8be20872876c5ef089d432611e824f06f5431e0298094a17b013421a926890a7009442950bb866a48625aec0472239245e07791ee9207138c87649018062472a47ec725238523ee27d8b5c8e4f1c9485d45e98e4a17a21d7c32f075d133639384cc8e731c8439c473d8e421cf239bc7210e6d1cee390873a8f3f1c8c3cf47a18e461e823cdc7230f351e76391879c91d7181c86448e98c0e431a1a0c32d06810d0e1968342868f0cb41a348c787c642f2449c1592469222e19a91fc910b224c442483f912620fa432c88b10c920ce4458832909723f442548ab918e22aa41ec8c71079233647488cc91bf240c48048cb9206232a440c903110122fe45f8916911322fc44448b391be22ca458c8eb11612266475889891b323ec46c48b791f622da8d5c729235546de1f991b6a3331cb48cc51bd895a46f217cc72b05f1462e1d0918aa2cb18bc8b2515f8e5a457a893c729224d448e3949122a25b1ca48964b618e522d82892c72d22490986396826088a710d4229444b886a112a3d8c72b0f612d361c48b4c8f731cac3dc47b38e561eca1dac335076912c621b84b08e9b1ca43a647498e521d223a3c7290e8d1ede39587b68e971ca43a5435186660d422fec72d0bf9433639690cc8c031cb430045f98e5a17e2862c72d218917ee39685fa8bff1cb42ff4451886a1142226c435089916ee21c85ba839b0cdc0e650c18e5e430226ac72f09a9137639784dc89af1cbc26b44db8e5e136a8e9c6e723a5453615a914ca27318f489c52758a92237646e88bb91be22ea939c2b1229149c61bd81170692035a937c1f70e3645ba936c7991a1121f6283887ca4d71ccc598526980660714010409382da44fc0dc8015014a106c210809324cf0b6c1bd48e1917e2382932c7990d19425e2818595212d498e171869aa39f04548e752618842495a92fc03503f5495e0249256a4bb106c1708328a4af012c1bd51cfa4ae0362429d1cf00c20e2c429525b8a0616542ad5259804e04140305257802a01da8a9d1530459206e030888b10350206129807f80fe003404052558e261e32929c65905b20a02928c59d093d48f6084857d033d0806020923c83f3080400881f8a49f01441778096a49b1c4c3c9524b82f20dea43ec5050de9095612a837a86bb0d74449887ca493192c32485af0c011cfe39f8804a473143c0be9238a48f08ac03352459026207e47e881ea48707a412d524188222bd291fc437090548f6084845f00c11dbe811876f205948ee2818532a47304e491bc015012948d60b691dea467)) (q (ReplayFast.packedGroup 6 0xd32a5fc14d240952f611c81c303ed52ee122832aa97317542e686f4a96f229c45088e1116e15242a28163098e026c22982c50bc21a3aa5ac2cf236152ce1c1834686bb0cbc1f6835ca963059461c48f3856a23ca97dc04321b6225497d808aa71f5054021938f113d52be22f804109924ad422054ad829202129c5c8b721b615ac99a816500724e2aa12c89521b6010ca098089098e5092221c041088552ae2c8849aa95310442c3819ea94f071413f4425812a06ec0278051084952962e8867ca947143c26794a1815212c2a4fc597093152760bb90c6a74b140c2c993a4a93715445ac54998a064722266c0e70999525e1c18738a673015499c5495867e31f2a49c583092d483e15f920f05855246a24904ea91f10d4241548d80a61132a45c0ef09b152261b883610249521e02092f6a90b232c4774a7594fe29cc2718a74a90700349a45481a2da0d1aa3fc13d02720ffc1da547d803607f2a3dd34900ed51e60818a50a8ef0ee45685475898e504aa39ca4314d602bc5395471829e4eee15580849f8f154c067c4070f6d030e06780c300412d7e26b8b5e998b070c23e8033009600825cacad715ea0edc57143d187a20f5c1e28c7497272e4c6138b91076e2e52613cb9307760f046134c09998a30243068c049d3f0adc9ec4c3980764eec0314c2b986e30d430c8c38984b12246c34b93972630941e68c2a9d233f1c748829b1cfd30b67d68e9e8e7f1e1439f4c29a8e230c461483b7185951c6a388c2b0786309aa38c3bd079e3092a37c46508be40daa36d03928d7116c8234fc7853a3f1aa34c0e7120503a607680e90041519e92b8020a36300ec8d8808a85d72a8c3138b2685cf0b9c175837aa8cb175c15a85daa8c7516475c54618b7e3adaa2fc5c910f9517640f8084a8b700ec0218ddea8b3121c757545781e600820e5c337039621f2a2ac48920953fbe2478fb18912413a7d2c2af055a3e927d6cfb11fde0aac7d64fb1854a0a847d85453853e39ea078c0f100415146244904ca2bb0f94182820522b9513e2448eaca89b511ca25c4872893122475c5447a09e51162478eaea8572a746628b02998f50ac663544385460a9c73753858dfe4e12a20c80d121150fe47888e4a87b18545eb543b90fe23fa662c6270c22331260cc60f0c4a18a460c5439a09a50de2448eb6a86b1204a19c72d0e561a629edce2327b550c601d8062a85f0154227507f806a035a712c48f1cad388e7128e2308ba11847154e239c4a41fc2348e229c4b116423384631c4933762df8d6699a30c5c9ce90e296bf2d7c47d8ccf999e13a42728cd0999f333c2798cdc91f713e447d84ef199950b6318915ea72700d406d80d906664e4aa15d42b285a18a430d8c14a85b50ac60f862319f950ae312862b0c3e304aa14d25700f9331ea14942b197e1884663542b8c3a189c6605429980e302430c8c02a84f123c839542582c6156aa11c043088550861d883b30f65507e07a80eb00f1507609e93cb0271506e3cc8548904f209c4715419873e0972a0bc15b227d5056264941380861102a08c50f02e2156a96cd0d925b1503e3298284a81b11b424d540b8f322f42a04c1150062106c210930524ae027c96c540782da0252a02c16d23b94a8e9518138a8070104220515d870a4572a00c7b70f620d8436c874aa7ff08642fd53fd8a1e04ea9fdc021213a084c1bd515d8466457420b475b8eb61d7424153f987e61e729fbc6070e4d4fd6006801703fd0bc6178817501314fce1648268a7e311bc02690eca7df196493953ed8b3e127a9f5c6ff0e754fa60d8842ca7cf014c04b53e58ea61e729f1c703070e0f3c8ce53e18dae1b9426053df89e21ce29eec71723694f6e9ed8c09180a181c60153dba7b6188430a8cbca7b733143058cc0a7b3193433c53d78eb21ed29eac50309054f4e20387b8a7a346fc2ac84070f654f3e3268674a79b216443a5379a6f249ea9e5c3ff1115024e0ad8092a793120433b53c782b6142429953c5a18621564658854a787120429953c18e6e45e420953bf8b264aaa991c02726454ef6284813ca7774a9440853b982b205c493d53b78e521912983c67d0cee1d6c98353b5848e0adc19553b386c2222a9d8c4891d494ebe3c385a10a6a4eb62408674a3a31bbc32f40b9a3a202e29d5c42706554ea641988a8a74f140c2ac53a58f0e14c29d1c1c103ad4e8644c88a4a73f122480f539da1b6219a9c3c2c721b6446487f8009270d4e6e2f9837aa733143c0c253978cb243ea9abd35709054e56326869ca3b305f48ec538d8e364e329c9c09f06f54a5e22f9296818b008406281fe8303060404a53918a1a1974241538f90664cd29c6c1f1069d4db6084936ca717151c263844ca7130b2c04653878522099a5aec04d089e2d74226538587061cda9c1c2cf21c54dfe9bf80b4a70314d429987150eb61bd29bfc00700c14df60b190c6a6f71d9420087b2a6f30ffc09e50fd859e43f4944537782fa47729bac8df0ef1177e2ef8412a20f0b3c883537382ca15ac99f53718082009c230928325624c8a9b7c8e110614db601d9340a6d7017c19d821f03ed4d9e023926721924d9a9b4c17902f643241bd9367823248c212ac0f709b509061208254a5b70b5c96d5267812a499c04b5365872a0d429b1c4b926114d860e282b503f54d7e023927c85d3) (q (ReplayFast.packedGroup 6 0x581616f8098ac071cb4397960180a6114a9b3c16d02754a8615b85d1048e4edc0fc833326cd3c7e0aa81511e3d3ece0b688930a12056c89f813b002a02a4b0183b511164a827d1d6011f660a647d1560385be05d404d407380e601fab00c2ab052a3f4a9b3d36705b60b7c95f842104a20caa9b3c09701320c940278175217d48c608a923081eb0b8caf482f10c9a1a7407a83270dda109c3da4f9d8ca60acc33b4b5d9f3a0544793424f80e64f9c16f82db218e10d402380312bae48c484e811926ce577c078c72d08a501ce9f382df218e55ac0238253049e03c4039844f089a474c07b90d481e3093c12993e705be0b6c86384352ad6011c84e8b5d2bbe114c396843301e157fe02380312bfb11cc03d55fb82c6152aafcc675090214c2141c65305ae0a0a878c047006243c2afbc339066a04f2afac09502f2499aaf9c17d012957c60ad816d246e44faaf7c24900ed57b628992e2a9ef477c0ae94f6a4e305bc9429270abd71ccc28055e982ee0262af3c013003e07daaf2c0a1027d578e38d834eabc31b6437485daa57f471495f40f585c6193493192790d3a0c94193809901ea101c1cc90d4abbf1cbc07b837aa76f1cb49db55dd8cee176c3898678abb7194c14288f3260143262f186ab0f323412078c047219201cc07855d988e21272aebc1112461572e35595998f322cd2aa8c0eb024153760ac94dca7831c04aa8534586224f02613c2cf26890f461e88c26a5ab0a3c96a49178e5e245aaafc2b72b95552e23890f0a95b0e0caaf546f8fa2552aa36c025295951aea37946c9f4b117ca354c1985523e92604cc19181123ee07e88faa7d30e449f453df8dfa4f7a95bc2b7256d43ce15a95988b7311c4879427d8b7209f2ab2c3f92ac9554e3029552aa930e0caa454bd806652f2a98c3ef2a6152ce37f94b2a7d70e0c9f548f38ca623caaeac7f523554ca632d9328aba703bc8d051fd8caa47f28dec72f2379462e386918aaba32ce457d87d51675497e92f81f8ab9f1424a4750e9809a11b487455cd88d61272ae5c253006617440fc90df03f6070c0e3867d0f0e573400b95caab9b11bc30093190c89572e03e91ab0c950cc61978331053209aaae4c599093d571e236849cab8b14240ad8534ab87104418b55c187ee0beaadfc033049a174424c807d0c9616442ce90c1074656f636e874aab77194c33c55b9849a01faadbc163027d09f63b3827d0cbd56d638d85d6a38700c408a91c2a30b461434c55438066550aad9c16f083606e2ad8c46d240556be2d78633218956b62ca8532ab57040405951df82ba477aad4c59d0931569e22d8442ab4b001c4218815016942ee2c890baab4715c42648546ab43164424f51f1806247c2acfc11524f943a601990e8ab3b4774904959b88060bd2accc033049a0714acbc5d103f556563008646ab270e8c3a551cf8062473aac8c5e319e9563e0818196ab1b0304010558b8a46120aac4d0bf0655561e3298676ab0b00ec99a5583890647ee21b91faab03058c04a557f8cb20a0aabec70f0e8d217632c885caaf7178c58055798d361a7c20386572aef154c3da53b98a1e4ee2abac653050153260b2856b299155ce09f80a102c155c60a1936caadf129426a556d88c24a0aab5c04724f155a61508084aacf0704883533f82ca4cfaab2c1a710f1558e138956187fa222aaafd54922da4e12aaec0a1026d4a1621a80572509556e34a8482a7df0b649f7477b8eaa1deaaacc7010eaa198c3bc55578e120d12aaac71d01a24d92aa9c2090d061c9aaa8c3d30cd61de2aa7c6fb0c4255361c68736875721fc1d553c1870a189c37f87df2781552e37c86270e6d552637f8342aa8f0e44a8f55458fee0e7487a54978dfe525aaa1c24503f555063858746aa7f10143db553d87fa1a72a9dc90d0f3954e6123832aaa6f237c4775345a68a4a22a9ac40527ad54ce1ba82fcaa631d5c3cf552f8e3a4502a96c48d20a954ae2449046aa530094a2e55258e225492a93c39706a154961cb874caa470e5c388834eaa430adc33c516f8e3a03548b7551f8e2e0d3a956c28f2559547621a84372915546e4988020a35b0e743f891aca23f0c5c88f8084a83f01eca0f8240aa3300c40905517a202010c8cf928291bb1a3c46e8544a99353242a348c1906623023f2c40d0ee61f92a8ad029054a3ae2a89c29f244d54460e090f6aa1f08ec2f99142aa13140ca84550d84460a8418c5503820a540aa85c48d20c954262c8855caa0f070413555058212540e2348066aa034a4c16594ffa73a0c52a7ec79929b5481e37a920708724f52a7dd33b24d153e623f86a0a9ef05ec0509356a9c3538483254f5898e151aa79c599093553c61ca834ca9df070414a868b10ca099aa5bc053296d536ea6d808aa9db013403d54eb876209faa74c0432505539e23f8020a9cb132458a54e385c64f9aa70c485209d537e7f08eb9053240a2a6ec0a1251a144489f9313097a036290ec00d2439536e41888e10d19536600b8433089d1a2623085e3088622744708688a64f00a499354d780664cc2a6ac5f90a1e4832a69c68b10cb219447154d188da533e026844ea99b1b74375878ca99716bc2fc54c9918220cc04454c7891a3ae2a62c4552405152699a85770f32059441788bb0a91446e020846122364ac494154c3814a05ac09c54c18726) (ReplayFast.packedGroup 6 0x11ccaeb93e6acb3482416d90f108de094cb8d93b7008e55acac192670cea14c432785a9219a5962ba5d4f100fd5d2602382df01360fe4194574781d64c12b0cd35f048a0adc075973f0655560e3c087890ce2560a8c3c6dd230d4a463a283a506a61b6438b9290abff109c2d081bc9abf357c6b0837aabaf0914aeb961900664d7c16d84732c06431c075970aabaf0adc01996fb26be0b7c16d95ff2bae04642e893b706f55d0e1da813eadbb1bbc2fd50f184a65bfc023807b002601fc878956b012a03acba18121291a5b72039c073291a534407585fb0dde135c2a8849aae8b154426b51598dc24562ba1c0eb02420e6c1d1832b0c9619bc24184ab0aaa135aba0c04701360ca4075973f87360482b9ec4b901460362b9dc43324bd5ce638c84bd0dde176a0cdc40f0b0e066ab9bc03b264549c60af9270ae6b4e6409e526f848a00cc0e2926f29ad5cce2bd95eaae63090c11b837aa9d70b54a75572f9132217ab96c52d0f322a0ab95d0350d6240b2b94c04d08da1132b93c37506c60482b92c2b72c315c8e00392f6ae4302a4260571fa7f6085c1bd5619848e1744b0c94a4ae3b0c8cb8bc3632e2d47c6026846d23e1312e27c84f318955c6e33e867722120cac192864f2a8a5c668668644ad931644b64571786c20bf2b8ac70b0f1d44f689e8138ab5b140c0af95acae274d648ef83ff2d9f3e741da888b0ca219d266fc56f0f32337aa04c1152d9e5022b88c3f7085948ee2c8923a9a8f02840ac80d69a8b351414a8d46ae1f11bc22654678dca12f22d8c2b1048a00ccb7d94d7038a07dcb15871b0bae1b8c21c85b10502028416a9466a69b00c403d934d00fd5c361d18120ae175bec192832b07ee108c43c565f8bc2597ab84d3190e961c340fe570786f65be4194970587f61a72b81c3ff03095c063bf8800ac3f587c80f56f985ba5be2b4ec3392d395bfe39687290c9157fe12795feadfb0de41b38120adf70ccc19b81f6a9db11b4a7656f985c20deab75c04f07f25baab7bc2d705620c92b7ad0e30d06508ab79c0a90de95bc685f8324add74edcb7556efa1ea1d2c3878536addb11acad453cba3be4d649e596b0add707f4b48c3332d2142ee284817f2175487e16c921eadd3050409e514380a2450ab73c7f526315b963cb922b0f921f3c58f56e38d06225422156e1866a0cdc14356df876a04dab6ec3a324915b6623c849ca1431eecb6c86b721415b6e2f7929b285e1a648c284d70dd61ed2b6cc6a30d4a428ab6bc33f15614d9638d9364adab013422856d38bda4ca2a6bc24529ad5b4699c84d308a55b3e930927cad9b167c29a51b3807646cab65c72b0d3d3d8e0a781551ec55b262819424ad8f045404056c586924ce2b61c6eb098149c628494c302be00d4284928d014249c2b60c7290e56200a168c03b103a208486d917d0112022c1688060ad7f1c3c2ec56bd8b461282b5dc47109415ae6416889928295ade23794eca29704548a556b58c9619242d785dcad670ac419143f18bde2172168c0e307e20b4442956b182ba58ba9aac59126a959c602395ef00664c4421a96032c3a59c205cc00b037e02e2b57c57124095ab61d39358ad57011c870530f808e57bc98756a982ba4762b53c15b2c4d5a961fe827105e95a8e0af8538a6cf056c2849366ad4310e40e38020ad3f15dc208819cad3b0ccc06e55c38d7a570ab4dc2190bfd5a66284813ead2f1c4c2ee569592161e72b49c65d05015a461c8837aad1f070c0e38600a1c300cc870568d80a6113cb45d3e70432566a61bc2bf186d5a2605184bcad0f04fc9a7855cad0b025400a80d7072206d2b41c34901b55a06397872b0abd59fe0f280daacfb45d40fe567b838a0a1ab3cc39d0c8959de3f682f8aceb05b4a0b5673aaaa0d4438b8538ace310d49f390c702ea47149fd82192cdf46f422955ef8066046caf7566d87ee10aab35c40d1f3159a60b191deaccf051405a4f55821204047aa5665820658b2b31caf5166a59861fd87b6acbf0b1434f52078efe1e14903565d8bee114a5b3d1bd01be03641ca8b66acb7071c2dd56598e8a1912b2bc40b2cad4a1e943819aacaf0b241468316acab1d0c32248d38b5a234c2f456538f261ffa9cdc119273559461b8837505e9593e1e794acac9b029401054b386660cdc0fe516da2da52cab25c6b5126d592619983370dbe1bc42eb81fcac8f00c4088809f01b15916124823906f5590e1d3826cac830bb404b563f81d60dea9cdc34920fd489e153922685d3008404f82e8920311bc480939b089d58f61fe82f4a44300cc023922122a558ee2c28496ac5700cc124962aa50f058c9435639803607da91bc17d246e04fab1bc56b0a8d58d68de80208177002c05d563381d6029489f5631814a04fab17c5090a6d58b60a2819ea28717c48a1562b869207dab14c7991969589e284813aabcb143caf2559ba18e566c9f3562585921a2a46cc68b11b2219ab11c149033553de28494f6a6b314249ac5621881e066ab0fc149029e3c92b0ec04700664272b0dc04700a611e2925c2df01320fe419341f583ea492ab0cc1f922ea0caa976c00f25d9585e121834903f15856866846b0bf55846afb96110279584e09f83392c2302a4984560f964a2c9c3068b288303013c0c0560d8136005409f560b886a11dc4955609890219e2b03c05124cd)))) (q (q (ReplayFast.packedGroup 6 0x3f0e38b8352981b01cc6ee424f8916385a039c073049e55ac6d0480989123aea039cc0d1012093c039956b1b3e41e4904930b2c312026127956b1b3e2022606c24f2ad6123c75d424f849e34749d3824f1a3a580c6c287290e5a1cbc03982452bb236346cc85e3181a13246ca95a10d2312346c8424f80e60914019935f049e044cb3888092df60adc6c18d9b00e64d7c1279311022659c496d88092c3a364c6c5869109921a9c509480980e64d7c08980472bde499a348c073048a00cc6c395d92ea5093e12788091f8601cc12786910922575c75c4fc3890e1a461278e67049e01cc3488eaf21d23ab2404d2091a364c2a348c24f00e64d7422a869123ba058c75b8eb127464ddc75a469180e600cc023954b1d5d093e244869100e6093c90491dd21d20b6c6c192212c32123c820424f80e640dc12795d7091e413a348c48d091e202421d8073048a00cc7e186032cb25d4c904930b2c321a42ba9d6fb056e5922348c69120d95966039847326b92026247848d1f8614ec21d807326be4b6c90491dd10120b6c6c5965920b53f0e0398fc324124774aec82db1b2e41ccb2cd2212c313f0e826904f2abe4122404c43b2ad6180c90482db0bfe01cc9af91dd01d6178c1228033008e1324508909d24ce0e8c6064073aad601cc7e18da08c5b20243164fc380e634740398fc3274f12246c44fc380e6580c6c2920905ae35bcaec82c51ad2366468e85e3052a53bc94e86ab10be369444c91eb1b2a4c5c6c6407380e63f0cab58eba9f8712247e180732ad6410cae390509f8755ac0398ebb2ad601cc7e193a72cb250147c25659aad6482416b8fe3052a47740b182c5091a4a7483388612b4222ec82e95a320dd4e9eab5807309124142039d56b00e64e9c6c18d1b184a5344aec91d2a74f4e9ca69cc251a354e9e6b38d1b24120b5c6b691dd02c60b1421d86ed06d21bcc1b6956b052a4a7443088bb091a363c9288da30f66362c26c854b1b2616449d3454b8f3215bc264854a85070acc1415369891240da039c07324124c2e8ee82db26d14a0e45d95a2969712247a34723891239c2039d40500e50cb621981cd2eae114a039cb4b00e6482416b832d1d0639c475b9751093a11b475685e31d624824b2c94d310be1aac44c8ebd262e47ac75a432d80e647740b18b4b065a3efc7b2849d08aa11b47dc8fb5091a3eecad093a31f790cb6039920905ae0b145a5832d0e4612742368fd5052a4a7488288db091a40ec92895a1208a5d4c81e4723ab8e40fa196c07324120b5c1628b4b065a3e047b485e3052a31443558f87091a49447be432d80e648245a5975d23ba058c16b82c526ee0cb2348d5a12a150cb639190f10bc60bfc24e8455065a3f64628848d0d564154265d25120bd0cb62f1975b253a314442f8861220a1aac41b8899108e236c9859283262e1a442658007008a3d340a1832caeb74e8c7ee47239fbe416414a929d10c222ec24690632b42568c83540738e4639c490480730e460b5c741975185263a8a391c4891f6e12240398047012e0a5416b8fd68bbf11749d1433d891a4202196c7230206516405980b5065a0cf426f819907d2177a98bc45d262d5d3694e8863104a0212039c0732e9339c4ba0c4891f6d01cebae8b4b008e01ccba092c527ce122472b8eb71cce3a0cb2c86ad0382217ca69884d11621784227845308aa131c7588585020613fc303861503ad5d060398b4b008e5d0475b8ead0d5a178c04b94d3858a534cb2c5741891201ca628d4d3253901ce0398b4b008e55ac8278eaf1ef2314421a92c5218e4f9c7eb8163058a0b6c94e88611176123482495f30a12412c241864f0bf6114c26390470ae2151a628cb4b2eba011c6288096a7471324ad192b32615314682690370bc6011c16282d71fae4a7442f9105109a226446d868b055a4c2c62895f3209531462649046855b186c31493a280e701cc90482d7052f0a5c738829d1f3d0a5e15682971d0501ce3308b4b024e01cc904831b2e825d2435185bf18a101ce0399591890e5112039cb4b2ad648248ee82db2b2211b4039559196965d0433081272ea25d34ab5920905b617fcba485bf0d4633d4ac88b730bc6040c7bb5751891e3ac2ba6d1dd2aa20e8c5a592092e8255ac16d85ff0cc2049cba485bf0d46304c67a861519f95d262478eb6ab233d3c7a285bf2b215d062478e70ae47123c7515459805e051419f80b2a5b703bc26d4b4b9696576496d9458acb30b1416b929d1d054b6e2478b4ba80a2d2a878d0f105560a647cf50f19f5e0a547e74b4babb252448788b4b2bb25d74244848d1f6e4124aec8f791e8e050c96d8fd7052a5964bad41d9867e0762b2cc0472bb23d1c7bc904702064b6c7eb81c106ca407c19f9209058a4a7442f8837109a02f40ec84b30b7a57cc2849658a1e31154ba682db21e12d2e96d8e831cce39c472b975d2eb60d941b18ea3028a0cfc14993772ea23ab472b8e671d62040c1298eb509b613245a582c5253a217c41b88992e4602ca5a5d7492e820ca4b488b4aaebb5d7472b802f1ce15d76016802b1e595d6e02395f4aeb3178c351868aaeaf1bbc26b4ce385ae4ba2670c79919cd30366068ce10c4e338aaeec43908fe5772baac0332df55d4e3559264aea311bc878574f8f0e10b2ba6c2532e8201fab0cd61923b9575eb9282b726ba) (ReplayFast.packedGroup 6 0x42b600b801100f52f366548bcd2c89342e75984b51cad341e1fb8403037532de65b8d071a1642b265bc7c50f9a1efc65b57b18dde4302685c7df0f921f5468557af86da1bcc26b57ad863e0e64b365443985e31643e18c5a98a73ab40218e42989f510c7494c35989e30d43098c52a9ff53fc045558f8ae2563a9b9c14726e55eae0b291b2af53117c020948725624962067c5770f322a240678b22ad0b025404c800d042e4864b4292beaf4f14240ae85328d271a4c10c90b2a5674bdc95995a2a61b1e1c98657a588ae4e3abd1c40f033d5e861d393f2af3f143ca47579dabc219d2bcdc86d062d0b4640e90db25260b42b1ed5f302fa48dc028963d01315e660b89416ac9f1c3c3a6546782fa15729e6c02501094e6e023809aa56b08542db85fc85d3071417450ab89924ad4a09483d868a055c41e8876a1230e7438687fb0e9533c63ea964e99730d0c9e68230995b32b415282a11f5d32b67f682ab1f4d034625f80a1273632a45e691290066495c65680d102220decb2281c303fa008438c91fa995b12fc0508ca9179a44a498984bd23f6129c010813d038a0ed2654c6d728cd2f3637986df09792ec625a902297272f7c5ed87c717990f465c983d117622e9c1dc8ba897630f2c1df8bb081db03b46568ca90f9a33c2656c7cb0fc632e2076c7df0fba1f1465640eb81d603b404a508da11a42ac2b39090adcb424c58a8b1f09c62c2a856c7bd15f1429eb728b22a11b15a42b9908ca11f424c856908f0afe429abcbc64f0b755cae81686c12e553d8635a90ff1cd74ea424b4e61812e100c04a4b5d9cc22d747354e619cc23b8c0a18f609cc3051c0a58e60a69300cc9a4807caf2b00cc0fd83932c8a495cb2657938f0e4f62bc8d0651ea212d482d578f954e2a6c1848a96af1b194c3268fe2af170fec1fa876a84ff0cdc19a82b104fd5e26029844eaf0f0cd419c816d02b204dabc2c6df0de60ccc19c84bd01bd443e018910eaf070adc12385d103f15e062608530aeff056cbb2577d8c9a4f5256acadf15aa0f0c5904aa58c1a189c552577b88ce444a42dd0f70592216c18a57798f721ff2bbbc10914a9503e19b8335281d5dd620589289ad70a7c1458d6aad332b4456d83c315f14e769ce92269a530cd419c969883b300bc0ec4d1382c60cd419c8d1302ca04fc2878d28a7330da41b68335067204dc9cc95f6aee70adcbaa577182c65792bb7c337066a0acca075755848a5d52bb6c2e32ed7193434d57698912346a94cc337067210d494c52378a1e48da5dfcbbf07862ec2bb3c35f06da0492bb2c5092bed5d8e06c839501bd4c1e98387890cf94bd62e792f4aec3091c15b85d1294a07e432587892a4d5d7e232922cae270c8cb80c36306de10b2b47ce1508c6386ab1ac46708ca416239fc053086a1cfaa4dc22700cd1cfea4694d92c6917ce26984cf0bda17cc21185930e7e1bd43d29700a3a3135c37591d0a8bf526ca46544781ee135aa22d2bd0a6d42ce2da85fa96b3051c759494782c60edc0ca45e78bce0184b7d45e79ef201862f3848900e601846ee48538b9e517a2f3c06100e6384a1d4c261299610cc0fd42cd85264a72030c061059a122422d8eb70d5a55b444c88a52166125a166c06116b2512c24482cd0663121475942cd859a511474142cd9d46116c1668e7100520a4c75885850402204c408917d220a2254452929d2b4e1a0c24b42cd8ba25c4a07fc4871d7101860309447128e4aec7eb406196b2511c4a3867f05fe073c01a8eaf01fe018480f40ff856e10ec22a8461209a091c2e881fb2d1e191a030c041004a0a64a368825103a2084431889522fa0cc4ab6844300c21c942f380ff10a60b341d48268aeaf007c13e8482ae37091c2e8971aad0f00a49164947928e3edab39c4230655518eaf9817d002a5a1a9b8c3952ce52d66a318eaf28c601cc5ac8e129f4b05f404d4b5996b2518c7bc8f4726e241325acd46300e6384c7d294631e8e5d5c0208b5928c610ec24793231022225422185e1209e091c03985d12eb711d43235757a8c63de2ba7c50f02fa156aa31c07309125beca318ddd1d6e4dc472b5463891201cc6ee96fb09122d64ba79462aea7121c731574f88b6010415b94a51cae4c8c8be88a5090a162475987871d795bee2448e66ace31e1cafc56598f0e19f2ab6c0412ad94a46afa82df06360c749484b59ae925d7403996590082251c22d84891cae399c080806122fa22942428eb30b123af47338e570202116c21d811f08ea3ac42c2929716b2164c75a45898b121ac424b565980e6586670995d789123772ab5c4c9290e1e64a44c89b11761512933d46d248a4c8a4a3cf791d5e251c82380731c2600a494b904b091a5aa48244947a4ce413c0398eaf1ef23d1c0a18e13020200a421d811f08ea411c7d2894704024a5c409904b091a207c824808529320a547eb511b8052446aa22c2d705060acc329832707ea0c9433c82512e9d4e9e2469048a237089c88d5267a4ce123c7335267a88a4e9c2478eb102124ddc758843b0cfe01cc92895a124ce3af475a948925b61a9426487990f6e339a9d3c073091e37729d1c48f26ef122c759535f871a08b29aec48b20a94c2e25a8a50a4cf10ec92895a124ce3af475a80950d4a132402784db16c9499e33f92512b42127c75e8fc71d6a4886352879916ed)) (q (ReplayFast.packedGroup 6 0x4ca23b2d5550366069c66291df035a0e541fa879510362cec5e4927b08fa2f2c3b2820e979711f4240820f2f96085c8a44bc987ea5a4439787292d0236fc6dd815514e92cee40d95550366069c66291df069606b41ca83f50f2a14ec5bc8659122e055459d969122b236e41da8bc917d20ad42478dc497931ca40aa82a51aea109c24f96e49677245c1a583f51792085cc09876517d20f745908a910a822cea3b2c34b066607c43b24bc9841e2dfe23e927a96f71324497476586ee086c3b2876924f51d961fa83b524f64ca4971465987ea0ccc3958765269e1964b4891fb04e209d4c05820e96f333140d681a707ea1cbcac69690922f245c5bc8bc90a862f425bcc5410a7e2f2a48bcb7b16f214f45bf481b8366069c66291df022a030406681ad07ea4ee4812881b1a1a383470596910aca4a14ac694e51c11206e0d38cc5277240948ef80c1019a03f40129811122e40c4817845f0082206ca434917998a4ee481289170aca245caaa81b3034e33148ef834b035a0e541fa87951afe5a44c0482173026489428b851b14e5245eaaa81b3034e33148ef834b035a0e541fa8795122e35fcb4898153011245e1ca95550366069c66280cd0182477cc08834b035a0fd43ca8917301e605610b8a771616147c912981391161d7c8a687929afb014404a4917834e06cc1fa9691122e35f4b4094e5204960461fa92851af65a42c07c0c1019a546ac04c0c1019a5554107951b125a547448d892f09be146481854e18eea48965408b130a322c82662c1a707ea0e541a886d72d221b641da8cc504e206cc0d682b1244a07bc15a827503ca1c448ba93710f2a127c3fe980b29c26024967980f0a1e24dc241580fb01a3ffc3538ff2b01b1afc3549050b017005410d81390a1e1a6c96758098246601e10e911d0bee57f2bcac6030bf133161fa839506a21b5c38d87950666331400e9795024560162478eb4aa2b545415382a91d4533160d381ad072a0d441fa86d72d2204e46628122ab1b0334060928509ba12ac93d5543872a0d4408e871b2a851e560e181c50f2919661fa839106661cac9a792cf2d2207241738659050146fe0fa95e2841f0334ac6420b841e082a34ac4810ac246fc34a84050b2e1ecac01c65709056006c00901eadab131c2f096d4ab4b05949a095a52b1d60062439028aacf0594ab357ffad922042bfec48f20515fee8c293d6aff3194c15a88f30cee19e42ea85cd0ebe47ec37a97f78a22120abfac64d249e0b8cbb6942d01321a740638674a5d7010c97557f38e8e448c3858674afe305949c4557f85b255fabf7c1e518f1082e1058020a26b44d437784c0afdb1c5c1a857eb8b5e176abf4c6fb0c321cdabf3c255237a1354255813e87e71a143e283f30e6e242c3d057e58ec21ec2bf1c20d05f558562d087870a714dd68638095009e136a808c39d2ddd3eae29687909c6b1bfc9c2937511dd380e014805e9bf7380c7d596151bf5380e7019011044638d2701c225044e380abf0c5bf20c55cbeb979486afbf0b3cbac57cd886a11e2655c61d2f9916ce2d981cc9907320c1db8caaafbb0e743a64c158c223052bedd7db2fba304c3038c16afbb188430a8cf4a127424c39b57db8c4e183430c8c10ae330c6cb8c57d9a87e1cdabebc63723315f56814848b2045244e3408912afa719fc8664449a37a008422480f909b5244e3ce86cd11ce244a2dbc2150b6e0732be8c68320e95f3e31197cd83a23efabe5c3b50142144c9ab57c9859e31a2b81c69d0d3208642fe4055a3be4d640ae80552e055a3e0129296accf0fe421553a1a742125aaacc1652b1d50ee25484a70279476e43d91da85df0bbc8a952d191aa2392849d43f0d9922463ec83bd08262244aac508da8760eb263cc3932a3d31d6199839306f5313620292d0883318c4966441588320d5420a4c4787b20f1c63a4c418202599a5f6c41322f24e125f5c53b212642325f4cbe918822fac2a18c4c97d3311c5f4853d17d9311e29f8541188d22761dc83d3079631e2316c62d113943e6014822321f137de6fb9635844658561158fbe9bef383c1128df6996f1e5c65b5143ac6a5a3a030c18700c108ee11d9142a1431aec85051a78346469a667c2192c2923ee47d8cceaa230a2ca8857978b9a5e5a9bcc0a126f14d4e2859352a74f12249d3546f856e52929adc38d28dd03ce079935a9aab5da46aa4db1aed236c2adfc4712b7d4dfe013937e818b00d4062538189024e02be3c761090501a6416822b00d1521e22f9486af8b1174a8b57c382824db2be0c1012f555efe0b690c6af7b010c3d492eb8d3a1a6416285e125d55eee92782f1257d2c463998b1092030134480417f82fe0ec4af250e1809a4382031c0290446018a97ac5c925e95e5e0e385f52f2d5bc63c396092619492e93c804f05c6492cb7841d78546075a42dc6af10b54af634c918524654916208902c99b744a48bd42eda48a48b2052d6410cb20bb400b80190906026409a91da80ab0154052844d01ee44fa66ac44b285e4af2652c1b703720e6c0914ca388e25af2650cca1194632943ec8cda99471efc3e68ca29943335465087c319ad5ee61888a94af6f5edc839907b0d863ff2bdbd7b71ff61adc80057b78d7a1ae483b57b5a33e504abacd4e924ff49fcbac57b3880a1eca7d6c00f002a01ea60ccc191f59) (q (ReplayFast.packedGroup 6 0x127c23d406b872a0d3c36d86d729e20324aa395232bc6180c098833304165a4421183fb0a3a0a24035825d0bfa17ec21a957f0b6e083c2238cc684bb09744758c9917a633dc67c8cfb078a1ef481648eb936a2ca212ecb79205a23ac597862118361ef460e406b872a0d3c36d94f12a46578c301825d00d601d4474c8e916fa2dfc67a862519ed2dfe309860f19f92df66608cbd0c1a32fa474c8e91602186c30f8d028a3b0fec1ca834f0db6548caf194f10c062df4190825d00ea30ac0358c3511d2187c62a406b872a097403590c50bfa487c21a851c96fb53c41fd8395069e1b6ca9195e30c0627e42fe85fb086a331c90f84470a3b16dc107420b872a53c406480c1019a548caf181310a3a082c10a89f896f32de41e383dd170618845db4b7996f20f145c7862117c12de664e860b17fd26d630a8aa2933b5cd409b4215842a267228ec47d02790b4e3108619131508764c68a370c3a28a2098c39507ea04c4a7895e3069e548c06486d70db25a441da81c912b2147430189b505a62de400c847d08fe49ec1409565034e0c8440d821d030a47fca6a4b7983920304066820f0416086c4fcd7db219633f460a8cf6936b180ca788395069e1b5c4ac80c92a46578c21481b3034e045493d825b08fa083c10d847909364f6a28ec3f5026253c41ca834f0dae5a4436c83b50392256406495472bc6147421481a724f611f4240820f042e0a0433a82c292b30e5419984352672083a28ec3f5072a04c41a786d72d221b641da81c905a60bfc10186dd29e20324aa395232bc65554199948b0a3a14ec9dc850f10f2049402d823d24ae083c5bc89590a6e2df428f89f914121fcc4da4b7d9d66408c0a48f7c93f3147c28d8a028a3b5a440e480c901820334aa389f90366069cb51927b08fa083c105821b0c8a127c28e49f981920e54199812524ae01cc107818516fd267610d820e9037014404b451d933a123428e47758912412232cc48d1d6d14762428ece82630fd41ca83330a3a10a43ba865910360ed43708b7d0261267684a84891dc5260e28f851b1615235e38086630d0e234a3cdc79b182e1824603479b8c16188c66147958f2a1e6c308862919791e6e3ca8c030c1e30423cac6050c3a186c60241318f360e541fa881b076a456428e84290eea196409886d906a20334942820306661b84b9887670dd24d3c44581350f2a5554107821d0a6e1a74bca839508520d44199973105fe21e4aaa869d0bf24adc4ce8bc924be18c44c1818500e6235a4c1c7fd0a761544092805b16f225645e586f913062fa44c089f909d645ca5f4c51f09c63b5481881491f352f2e5048a3f134e28dc4dd851f0d0a0f748194bc98ffa0cccb9882ff072a07c4afa81850a761544092805b16f225644da8a09147e28dc51489bb0a3e1a1433190b4936b1be44c189b51302281c5068bcb136526d637c84e31791260e50c89b51306284c5e5c38d07e52f268b9891e933b10a4b988635269a04923cdc39507ea206c1da915904061b641a883330a3a10a437097310ece1d44374934f11161dd432c813505fe21e43ca955504320c7410b82db24be083c0c286790bae180c3cd951d0ab11e6e29d87bb0ff61544092805b16f21e6c4acca0b142e263c51e86fd12b11e6e3cd89391792267450383dd0cce40a25e4c4e3125d1e6e49c86f90e6a45cc476898b1322262448686810f352de64b1895712c225b44b5870312b3138c8b9481b872a0fd428e84290f2a0ac440d915905a65a4a40dc39507ea147421487950562550c1a587750cb2206c0f589592dee06124acc3f50a3a21e45e48b790ff21cac39683952aaa1e5421487750562550c1a5881b03d64fbc2c981250eca2f2c5f4806d041e25644b7896712da25a433c86670d02373a5f4c7290e5a1cbc3248be914ea36f25f4cc09171650f45ed4bcb84f60c925e4c39507ea147421487950562550c1a587750cb20ccc8fd820f16fb495c46b4b7987ea14741ca84290eea196409a879516f2338c8ea818496f355541fa851d072a10a43ba8659026a2df43ca8b7910f12df69e191d524e60b5c0c24b798e520ac4aa1872b06961e4c3fe481b88520ac492f94d723811dd61ca91b501921b6438d811d29ae0ed232cc659072a0fd43ca8775076a1b6440d83508eeb19641ca83f50a3a10a43ca82b11036550a32cc39507ea147421488790f2a03f4b4891590dae0ed41a891b523be49ec158847d0902143c8a4820f05ae00e43b286590ac61fe4b048b791792345c6938d191a2a34bc0b2877516f92f265e48d59267e34fa5e4cbc9267e35845ce8d489793350469c8b9d855e1dd45ce4b799a5612346df46598eca1cac397849f122e19623b2c7651a2e349c0a68d188ecb1d946c081491ab11d960a581551a9119666df84851b5d14761ca83f50f2a06cc0d381ad198a0d2c3b293b916f2196428e8917179234acb484bc9834e06b41fa881a8a3b1d94aaa81b3034e33148ef834b035a0e541fa879516f219645e4969122b20ed493d84811a4e34ac68c8d250aca14748638bcb30264534a708d2e979734641fa83b504e22fa41ee8bcb28660bea5e5c42705b234cc3c78d310f3233ca28ec5651a3e132428e8ccc9793069c66281ad072a0fd43ca881a96771324543481b86ee0d2c199927b08fa1da42888bcb041e5f2c37a81f10436) (ReplayFast.packedGroup 6 0x4840d9841f171e0afc5c9420b8a3a0fe40988395028214fc0d9955d024103361a580c1019a0ccc10796a108fa11fca8e820a8a7f050428e83f903de04c4aaa83950cb20d448ba93710dba260c9fe90c10a7e4094770814f1ebd260e0a089832449255e77b814f1e11245e7f68f3b029e3a6232cc1310a3a0fe432c453f951214fc549853d150d23ae81690250ae6407a32cc1412ab914fe29f8541163514760358131072a147230fc06b02620e541fb851d88525a440d381ad0c3d12c604a82f285d70fdc10b969083c72fac847408380ae5972035c131072a01ac06080c92aba069c2588073024901ae1ca806b024101b6284853080d70e541a887110db21b748ba806b026206cc20d81a7035a109c9fe87b52182245c5c7907080d701ac09883950666050428e806d0cb253c41a8808305d62d7436b871b08365cc40f14659828204c4aae9359034e1962175c39526e206cc09041e3aaba04dc97694f0823b070c0fd406d973a050408e8131072a23ac38d95e303c618ec2e8835112ae1b8439582eb00da1e4c3fe8b7e80db0e545ce88eb2bc6078c38d835112ae0bac37080c10ba2050408e95550a721e34213876503ea01b4092476588fa14ca175c37302820474aaa839503660bac43c820f0ff21d9423e853692af2e741ca88eb2bc6078c38d8351018214740a0811d02620e54199832507ee5a444ac8957036604545ec4b9d828204c41ca8333048e53c41a786d7173923ae28e839506664edc47586450e22548c92f93190386108a475cbc70a3b04c418e88eb0366106c0d384270a392f6624f84748a3b0504b53813b2aba4ff4240923329e2127c34e82b7136a14745ec815330012f667668ee71dc23ba477286bb2b31147672a851d1cbd26d64da815091d72f640a095552c5e19661ca8121028204c41ca8333018223ac3b286592d212f660a08131072a1c5ca8f9175056e03049ac813d0a261e4a32cd55d034e581c2584151a0463a8c0a88f40823b04c408e94f126b219625ebca6714da0f1c5404bd5aa6e1dda5e8cbd115ce0f1455f4bd187ba0f245594bcf8a8613325e5d1432099257e85f864a8cb3257c38d811d29e2032438886d702620ccc32c864b173b23ac85f465980d6192632c9062823b257c09883950696434c32481b3023919264af86d70e2e1c4438d834b06660e5409890d30c922f2c36c806b179e106c0d384272e622f4497682b727fa1ed45ce8bd3a0c63adc0a88f4e973b2e3c5ce4bd1872a04c44af834b179e069c8698136979f434c08ec11d00e609147d684b1026d2f2e098839521a64dc40d9811d00e609147d684b1227d257e1ca834f12be109c98c86490366128403594388c93091c325864903e22f1a544cb23162a150c5444bc98562529a4afc39506a2257c0989358978f2cbc1924bc18e521cac3fe4bb78ba2192a5cecb9d20ee07c43254b9d8f222e4c5ce8bb397661dbc8144bb38ee61dc48324b9d97ba2f843e28be297271e44816906920f62e7475e4b8f97262e3c3eb87bf17a12e3e5f087dd179d0abe14c82af1fc1257e09891b512be21e41ca88eb06a12e262448ee0970712347784b7faaca55724afc395069e01ac199841d12be091c5bf973092bf01ac4af96ff16ff37042468d2c933b386c81f845b2099257e1ca8333084610741a880c1236a04c44ab406b82620e54199860300d61ca4388916306a246d420e8427084603044abd6071339183e3078bc3170e257c30882151781183e30789691716085430b8bd68c1f18a43078957042a2e225becbc717660f1c5cb425d84ba50ac60486130c56305a5bccb7916fa2e243068b8a96fb189ca1e4b79971a2f6c3088bd889630fe44ce42eb80da1952105c4b10ed61bd20f7c72b07f65a42041c39506a21b5c1999565034e108c0e1954280d72de4035820b064a07bc0f882eb01052de6041820b165e188c3138aa58c2a2cb2311caa5154d020e1058083165e188c4fc4b2f87ee1cb410c96908c47020c1058603072a0ccc3118aa916622b363088b2e8c471cb4b7c912484bb50ac6048d030c2e307a041c13115ca09743118083157923ae1fc955c8107020c1328acc810709740418a7e8cab06cc0924083826201ac12e8623294e0f140418e808c47082c0f7806b0c060e5419981df03e20adc5148bd5198e27e467e872d0c46085410784470bfa17fc32a97068c4707bc0988c9b072a45d468083c920521adc8168427024109760f791b50e362ca2105c06b048a082c03581eb03de0e54199841b21aa583a0f7c06b02620e540f7823704ba106c0d381ad18ea187e36b82d3aaba0d4212ec1ef00d60914105c395024907be10585bd00d609740ef831d13f21cb410e81ef041e085403684472d2201641fc8098843b16f4169821c83df07bc1ca812084bb07bc035825d002200d4aa1425d80d616f40fd81c303de097443c83732e150a6e751829b1d0509762de833308461cb44fc420b8416188c30f8aa884172c143108a9c83df01ac2de89f908361cb4b488219064a0adc0f7821b034e070c66381ad084e06cc3018395093e082c12e835122ea4dc436c86db0f6617e4222941116f223ac48b907117261aac360909a96f3180c8169029203e409485085730ede33b2475c8eb136b05540a78f4a91d73acc28ec1532ea6396a12ec5f7300e11da105c1b3022a))))) (q (q (q (ReplayFast.packedGroup 6 0xc4453742e9806a0ba2549c3f50ff210b2548c7e927ad22be37e84e3179e22bc39c4a8f873a1d22546c39d0ff629b2545c40325512a26201963e950f1c141e78342950b1c3cac94a7b806201e253cc7112a4d03e607c945694ef03a40354875919a21d2536c70f0e95298e387914093075f948c0867891ff0a4ca8348d78c0619fc3dd86ab0f3246046658d050c26185c68491a5184122162b78982909b0b5c8e54721aed2361c39093ed1b1d1c862468d1a8dcf19d415b85da8c3714a425e42ad8c3619fc6b8807306d60da437394d3055a43a4baa82450e420ac4238924905fa2132156cd1b1ae2534c0398d3b0c3619fc1b583690dce359c4428d9b2ede35b417e82ad08e2094cae69249109b128419487fb11ad0ab697c885f1132213414a82cf005a19fc6cb91d329a2360c2f194e9055a53ba442d4d30c3619fc37886df0cc2177453188ff1b2e474c35194d1110a33d2531c6f10dbe17746b8861b0cfe0d7c1b6847104a65ad453184a100fe235c2d1951894c71bc41b5847104a653b4aca461b8c365da46c395a113af267468d461ba9a6186c68d46f388aa127230dc61b27da267230dd7690de6186c6d695c71b4d186e3798d832ed2186c690804d08da5ebc226461b8c363092390cd712ee60914390461b9a9a1bcc1b68d7100e60da40c286f10dbe367c69d8d8302ca43a423693f1151a2a142ed8d970c362a2a379cd4d0de6364a4cec48d1b1d1bce379836d087613746b8807306d206144ce84551a764e3c6c5499d933a35c40398d3a933b5da40b28b3b093a36aa4c1c45f2ad5065ea7d819692b34a9442049578c1a24da19bc6f106d60cdc1b683390bfa0164a73869a922f16540bb91e69217318463787c918d9241697c90d7258d23fe66e8d9691af1b7c1af874a918754444318831220122162f18d82907f0ccc19c910e8ef70b2ca7f472180665922381cad9076e2b9a2abc557080e03dc3da86eb09b9188e2468dc68c1f188c554458f954a2cc22c6c58d171a2f143148bda8b1b16345c386251715163631586271785159e7a88eb902863e0a28ece910a370a441548e82883f1dac8fd43ed88e2049a1d6c7bd15590d563de8ac0865f1c6c2ee42d38d361eca10dc3fb0f6908560b48e6716b2395a08ec0330239069e711899c82d305a47a581431ef905a60a58f1e823b08e408e413186ee581a066c57b0aca3bba064c48d1d6901ae098806b072a03241b78429034e06b4066955d29e208e409140cd872a01ac064836f085206b40d38131019a55748ba4157926e248c183891e819b0e5403580c906de10a40d681a70262033438882d2819b0e5403580c906de10a40d681b32aaa14e4098821502ae2b9c0988ae5019a04c454c839500d603241b78429036604c456f813100d60e54064836f085610a40c381a70a3e1c0c3dd81ad09e2147447688ef11ee234446f88c50b1e086c1ca806b01920dbc21587bb040604c457186270d7e0c1c35a877715861b5459785e915c1055e10a839500d603241b784290366033421587bb034e05a428f870307921d542b3890511fe2424478887f107e055c1a8871b06aa0eb41978be72a9e2fc21d6c06b072a03241b78429034e2a3a1aac3ed07590cbe9ef83550759055e0c380ab02ad05a61ca806b01920dbc21481b316420e5403580c906de10a40d38a91019a085419783ed155604c4035839501920dbc21481a7035a5574098806b072a03241b78429034e06b40d995550a72061c215820306a21bdc38d85190f7604dc00a809516562cdc310954f0e42107c1c688ed101e05a44ab8e488437557448b4215aaaa2c4c1ca806b01920dbc21481ad0366555429c8b0b019a0e5403580c906de10ac3dd8429035a069c09895550a3608545f78c9507da0f243aa83ad110a557448483510dee159a10ac0cd0a360e5403580c906de10ac3dd8429034e04c4aaa86f90436163431086150c4e08541e48fed0456383408a83510e36334a10ad555072a275c6488c930e3608541a8458d8f76146c37c954d11de237c56e856787921dea10dcbe517fa0fb41e48755211a1dea066c39500d603241b78429035a5554539839500d603241b78429035a06ccaaa821b0eda14e4066860f08561eec0c381310ace29dc53f851709e21cd447788f711be23142c78a6d14fa1d543bb86bf2019107e27887351186163210dc0cd0c1e01ac0648131072a0dbc21481a7085606b40d9955515021fb453b890b083d0336307839500d603241b7842b085206b41018377026255543889523235a1fdc1a881cf03860454a92821b12b2033417589830c3e2a0453e8a69150629e446b8a7a9307191cb5e938d0ba2260ca358e012a2a299a10dc1c306ee086c066460f8c065494307839500d603241b78429035a07ba307c39500d603241b78429035a1c6c1a881150c0654943078b792f9a08524c1cb8716fa2e845cb83011fd9242e53986fd14fd1a1634293f8883f29b420f8a7314fe2a0c105c4f10f8e082a32cca8115061ef453f461f8c7654922b3c6fd0e062f8228ec38d27bd07be53c8a7f0c422992064c51d07f204c41ca81ef0902032409d453f8ad6159c7b741ef83de0e54064c0c921a1107e53b8a630a822a0a105c735121654c20f7c61f026214741fc813b072a55741a8871b0e2253c4b3d850922ea082c0f7806b0cea) (ReplayFast.packedGroup 6 0x35d4500847f002600642f092630d360b1418d849d08aa45e4aa58f1b20be3e1c7108109236300948d85179a01a24dc83b9173887218343088605131a443c4c3516d8c1a18444c651458872004c00c8435233217f403b836f043221e4194513f88fe1a6c518831b226b189c4c4510f8e1a304a806d00d2001435ea368e20a1ab24d483b85e320f9434e21a9044a1a3084430050cb926a1a0449e50b589123b2a850c71703f935d66ba9052a12b11f400e895d07b650744fa508f93860f0c4ea508d8a56032c25f503388be417a818d02f13320efc4e1502f87720edc4ca500d94023e1c17f8a01205a10bcbba4f9b924a0edc4934f3b925224ec1e789249e3f180c239892a9c1b11f436c8e0c9e1352e40fd4a0194023af277bc4351de3069cb054a019402356276ac6c50d6a42e2767d07b1d33123c75e4a019402127a748c6fd0e6928062cc8437086a1354822905f16f641c24a4ca03141210dc21a84fb09ce2524a458a009d03138c27c894a9a0b00640098d05003a0454acf93049cbf25744ea83c913e90436286980281cb03941c784ef021a1ce272ac04d2e1d2efe5df8bb9876e0f3c5dc4e498a124d0a711c595229538363758781253d382e4ce947e9b8b010c0b280891b5b4cec90240d58a62035429a4dab81b65a2406b4b3b8b9a17542e894652b75267619c80a929711a461b18351297905ae0b5963088c3118433686911a360034a478b3b133911862e88461006611e262eceb3090a3aba4cec4530e5a2672348c48d18ba00d47a58c5d0d22408c0a780331c2e371401a81ed0ce6408c6d58ff706564eac3fb816114fe29943138a7c9b5708ac1528a949b4f174475b4d6d891a41826b0c48d20cd34fe2468e1697bb12348344a9da0d2123475e499d8eba2f7246bc6c120011a4662e88d68b1b1a4468e446183da00d462e8dad1b8a11842c688d780261c4c3ad878e8b1b166c3fa858c88c307b46e28dad18ba00d40198dab08c21fd42c685a31ac22a722c6c161042a1632230cd6d1b8a00cc46b8ddd1a3611846d38eac91af35b46e28d3f006617342e8866d0e26267470485f91c1611847108e1911ae387a705ce0b2079267662e899d1b4d382e3898e090bf2411446b90429adb36ac6b6849d1d5d35b662e899d03da371469f85cd0ba219b46d38e090bf235b2704cc9122be1a626d5c4851b55371662e85d10c91369e006866d1b4e523a6dec48d20c536b66d684851b7937062468ddc9b7b36b46d5cc5d1b5536b66d68c5d093241226ddc48d1cad36e69d38eae9b5b12846d64daf8fee2a3a6d6c48d1d5d36ae2448eb29b4f2cec2264d87a28635867098469208d2a7654e8d61160536067ff8d7f98563c626bac4891d7935b65808a9d0c222c0a6b0c6271609356624490529a8340b4152900098bb19b40098d4098af315c55b87cb0fba317262bcc5718b61f1c6244d53af722aea6a4cabb152a0c1c5574d3f802619b469f89d71a8314242414d3f8eb21cac009866d2fee52e269cd0231a6b12347514d3186de17f48c24b3b8e5e1d7459d4cf588664b340fe4cbfaa4603725b1d52516c60372609c5db056e175a3cdc79b197e304c30b8cf4973b0b5c5ce4d2b8572349e329867498370e7c60d4d218eb21c2c3f4878c9a3f0e0cbf44d198e42353268bc311045a0d6420b4d1588120c44bc74d0d8ebe1e4a279d14509e613ec61f4d0586c20d8c1af836706ca4b62681c71922693406024964c99f7143ca3344a7894e12f267cc39b07ee2a241bd80ef0ac133de1fc83f7013133ce37c87d30e712df618f8b7c90eb0d0c43a90c299bb1f64188841299a703dcba24ccd8ce64932664c399064210aa662c1ad23e9330e30c81d3295933061c88428997b0424080916d0e75327e1c4841722f25fa2366c6832aa64b443664c9d8a0614d264dd33908a5202e3878a8e86bb038c1ae410ba7d6202c0854c99872210aa649c10f00d5324634c82190d39323e64f8cc9077a323a637d391242d31b695a85fd08720082630c64d0d31315625c84bb24511b4e83297e11f75171e150828b1d0517162e286d30b8d30d6904820d2b3930ae16382cb1fc53096326943323f621f48884c1d97c644425ffc47d17fd306e1068a88982f0b249324c1599d633b43ea8ca6980b30149864c1196422c7c3ea8aee980b214c9d74c03a4fe4c5a5ffcbe30ce92ff62cf96ba97e31cbc396844a97df1ccc2b784fe97d745f4a814be986ca0d840c24be781620d125f2c0b10a3220f25f1c50525e92f8621d85e32996340a5eec51129712f6e1c8839903f91df63be878323f52f662f189ee95cb0a2c5724bcf844600a456f4bc788ce526a5e2c75b23c12f0e1b7836104bd15562aa944697430814183935e8e4f08243438726973b59d40b6801501352e5e206829f062d2e4e32697f2971f57345524b8dadce2eda5c3c15d0a12477c9bc818496ff0134237807c95bb0a8c1118adc96fb0e64106825695c32b84a184b799a6a580c6a94b5d89123de25acc50b09052cee25594b8965f398417a4b2b854a3dca58dc481265a4d8a589c6af04565402347c2cb0f321a3a573c0570bee113a572c2c918a12b86414808a95bf00eca18882921fd2b7635495009587127c24e82e327ce5fd2556c463092d2a9615b971a84770b8c11d824724f20264194800d002e5baa54cca6514fa)) (q (ReplayFast.packedGroup 6 0x19dc33c91910ebe3a8c4ae89a513ba0ee41df89f12a8e27324aec47f0cf210dc33b91910ebe258c3ac92b70d623aec630862f110e39c41498e8282d306949cf81a508fe4adcba081a529a611fc21c895d02d1221e23f84370cee155c3ac919082d3221c0d294d308fe4adc17684370cea173c8c881691ad20d4c4b68d431e7535a61768013003a25b4a91874b0746057406b4d4388fe11f41ce978b0859341696c8a39146e1f544f845ab80320c7404b416985da16ac0b4496da42e24da2d5c2ed002610dc00e85ab097a1f4cac98cbe8fa71f4c50f8a210fa228720b4c16902c20d4c4b6895b0ee60cfc7a54887834a534c23f847d002610dc00c801d1a8619d48c888871a0a094c03b813d08fa00740d0813e9a0b34142448e129a0b341421a946a8fa71f4c51c87dd14791f4e3eb87d3146d341621a84751255221e23f867905660694176934f110e05040aa8775086a3834682847513fe2d2ea358e111c2a115c70949ff93fe27f43df89fa910f0e9c23f867905660aac0d28b4b110e446424495071fad2d2e176847f0cf20acc9a7883b074e0aac0d283df067e4e9c5a582ed269e20ec23e815f0a6a425480891e112d1350e0d294d3087211fc4aed23f274d242e74c8a3b0f9228da42fc9c70f9e274a0d2c47f256e0bb442f81a506660cd41af83690dbe1bb43908d191af2359c926842d081e27544e1895d07860cfc4fa8d4302ba1e3a42fc0130032552c23f92b70e521cac68e8d111ad235eca1982ab1b42155c15992d11ade19cc48293b71a7a0c6c04b4557935626943e289a6834b0064009954b08fe4adc17684350aae3ab47388ddd1d4600a442f867925a20acc9a781a51d663ac424f859f0b22399c94b8eb4834b11fc17692d10cea11f400e8773093e28e409e813f034a4a7c20385531f8e4b642168ac317d1217e2ab8ea308fe4adc73882ed08fa10e400c801d247e242c4b18e8305264ca442f89a5093e507409f81a51cce103c4f8831d012e4e544dc8e43059e3aea994c55705da242c9a152e3818e04fa4b1c47f003e0acc142485f9d4611fc95b8e7105da11f400e8e830526217c4d587cd0f961f144cc899f134e507409f839d036245fa42fc47f256e39c40e08ea305260064009954b1bba10d4756804105da11f400e867312c6548c9718ebb10be025c72195b7220d217e176867312c64b8c75d870b0032004caa58ddd08fe4adc73884351d5a10dc00e82c5253a127442f84551d6246ac25e8899088603743408d0b14194b8e63086350939258e4b19395063a3a6697187cd0fbe28fa4b1c439086a3aecb8c8019012e390c16789bb0f8a26fa485c47f087210dc00c84350ebe47ec8c8870b0cee3e74ab18e83269e222c04b939506de0fd47218ebb0c020b3c48589b90d0226fa2abc47f256e0bb423e8437086a3a641598557269e4b44ac1888b06e20ffc26c849f0ac2169c0c38963126d4b4623f867525a228ec51c87bd253e28da968c47f0cea4b443e887bf253e28fa968c47f0cea29043e2929f147920ee41d87cd0fb2290241dca3b0f8628e22abc93708fe4adc74c82b305da11f42ab818725a2560c50c883b26521f8c3e687df12d6287c51f80c72ae54ca6339932926874cb4063849ea65b11f400e813ea6530bb421c843525c60c7419093950c8a5c0430052e393ee1f144f9483b856628640c3801308fe4adc1768437003a548c385883b25c6551425e91ab12ba03740b052e38f9a24f2968d2d109394b6696c89f50fa227ca96cc7df0fb228f2968c47f0cea18ec95252a98fbe287a952c2ed242f24e43e8893a8aaf11fc95b8e9905da11f421b801d086a258c33a91910ed6485c7bb813f0aae3dec24f855316f63dfa94fc63b093949fe1ce842ca49b11f400e96e8a42f11fc33a847d003a127c24e863b2dd247868f087d10fb225ac0d889f2a3c325b451e81b10fbe27d24b1c2b308fe0bb423e95832122127cae4849d1432258c8c09179a7ae497431c9184a2e712347ed4a1988fa00740a0941c92c710dc21a84d5091a415481d9061099228644b187cd036227a2848c48d1ef93a66176847f003e10dc33b867923221d7c3ac828521e226944d587cd0f961f144cc899f2122269a176c47f08720bb474c8da31b4a3af483d8679247e2f728a2d5dd0eb252e2887d1991269435621b8435127213ec2738919291624ba869c01f0026006400e951aa01b1c644964a018c2a24e24d8c47d2a3a1582176c289140210e40098019086a40b46ba90d3126e403475e917913620c6c866849d206611547c390772a96388482f802500820bb4a3649b1a2f240348698d751402004c00c89b12a96451486a49b18032025c8bc8ebd126e434c8168289140226c422a8f871c423c6c83e946d103a435e86d88952de940ce301843922e6262430e8627144a443c51849b1a2f23af449b90d3205a0a245008f871c4240cc83e90d713625b8c40e5179a01a24dc6ba8a0108fe10e421a917923c2485c914869b233217f41b1836f085a0ca2914c4390026006421a831b05ba12742fe913f224e489603b97cca42f41dc8f0d1791d7a40348698d75205a0a2450080130032552c8f08097242e40ce8198e20a42f3c6ca118f871c42225c8fac81f28d9478600c8d7500264034aa5917921a60b14171849d08aa3c6ca118e21233e440a8bccebd201a) (q (ReplayFast.packedGroup 6 0x287c7f68fa7018e35fc19f928d1e6d26be23f801f050e0bb44d78d81137e50844dc869b0fbe18dc4dd4d818f9a26e26b7c40705f130ae23f863d0ce928d66c08a3518560b3c7e44a359dfa0b24781494585da05a43058989128a28d26b4c3a121e928d623e801d0572185450c8a351332269c3f087c9133e26ac9a792e2928b182c6b485d108fe19d49a7833505da222c3af837323f61c2c4a24d698c1626240b48d690ba211fc33b97ef1add365e35995009aff10342078f6c9adf24a449b8923124e249418483b71fd935a62e88d4388fe19d2609c47f0d3618cc33a4a3588fe19e24c4c91f0732262250cc47f0c7a19da4a2c93712721f1449e460b85da182c4a28a1908120e741cc8c13146a263a50cc2ed1a0a28644aec98b12fe1f644c749458c1625740d281691ff6365c6cc82ed08fe10e4009801d247e409c2068c130d6641d434c875922d645ec6a1897f1386279c1cf918f1289350e009801d07320e6c4bd8981231e2502609c98b073227c2305c60b05da06940b48ffb1b2e3664813840d087211fc91f9189131227c44f986b31d321f7483a875913d628043da917b0a9e279c82c84e313d126260b486e788fa007421583f90c5f0fd409f460b92ba06940b48ffb05da11fc31786790cea3414305836f0dce26225ecc40d204d2a1e9568fde9313262423f801f00320fdc1fd83f907ea25e44c894f901360a1c3438d7e946b1f444c6495d8bc206940b48ffb05da28d4813840d12b928d621c84350bfa276e1b1912e92bb10e421a89ef233225fa169ce93091a3fda10ec54f09a90696301847f2fe605a417689370d8635c4301895d05a610e421a8a351a0a3a640d28a25233208744ed89ec944b28c430c8a24946b180c0b482ed126e1b0c3558fff14020b4c21c84350c160d8c1cc85fd226a28c2500c47f087210d4698460b82d210aa169ca35150e28041768a35150e0f142f0816908fe0b4c361860d0c1627cc8c2839908551b9e0f4825885a70bb4301895d146a2a1c1e285e102d2289c51b89f10e660e641698d8b0dcd0b4e176847f0cf228e40f487bd2bc2096451d836f041a0b4a4aec47f28662572373c673134a5774389847f086a47ec0d297ad2ff21d7c7048a3b13721b9c4ee4a878c0618bc50c839d13e218444bf4a358c0611fcbf989db1403181c3028a3693b710240b482ed13b6280250cc3a10c5d28063018437146e341451486c31d3219cc6b88d732289276e204860305da10dc39887df0e661f246828a27147619cc39587592bba362ca5c49bd8e56261e3ac91fa92df0dfc543496d9fe23f541478eac8c2b32b47518e93053e39c2305c4351ffe178c7f843c59402247a19bc70d0bb505a60b483370c2a10d421c85f905da11fc4ae83c50cee4b7c33a896d0c9225bc51386070c1628dc8ad898a92df1814819860d22b628a24b6c47f02d20cdc30a83c50cee19d4176895d08724b7c21a85f9145e289432490330c32456c5184615886a10e42fc82ed06be0da43908d191af2360c6cb8d9f085a103c5ec43c588fe0bb40b483370c2a19e4aee895d086e52e40d297f90789257621a84390bf236146cc8da10bc61aac51743c582d20bb419b86152bba0f1400f801322c6462c0fb43c588fe0bb40b483370c2a19e43af8435087217e423e801d0aae257474c898712da28fc4f187dd0c1a288c8139075078a0efc341896f13a604fc4df840327d125b63e2896d13be0c7c37389ba930f28c43e28a3492db1f14340898d0c2241d24aec2ed02d20cdc30a855708fe19e43af95dd086a10e42fc8a37145e28ec4ee87c90f8e27c450e86e713720fdc18f95e727d228644b446e784ca1a1c7f14615886a10e42fc82b3182619cc3868d0512ba0c842d586e710ba40cc51b8a2f0c2a262a42ed0751fbe0b3c78a46e7937226ec3e889bc866f05a4176847f08fa007421a943310ba0cdc6cb896d1c12069437386790fa6341436c82b30436154c9a8496d82d2217419b8d9708fe50cc21c92df0c91257623f8679063a3412373c47f087247ec3ac86e70cf1217623f97f28c5f11fc8c487490e1a19d219bc47f28660cdc2f0869b24c6217434c934f12ba18443068605145226344ef831b231a4f644d3862f13e5257619b85e110ba11fc34c934f24c61a6ca198a3713ba181c30a8a2713160c6c8c693d9134a27c4317c1a5077235e219bc47f286605a41768439086a18bc19b8a2f233217f410e836b06c60dbc6488987144d0cde3178ac302d20bfc21c8013086a2574199833506be0da41b587211af20ab419b85fd085a48a481889da92bb11fca1982ed087210d44b691990bfa08741b1836f192225745148987834a548468295e104365724216496d88fe50cc34c913f27b20694884495d85da1f443138987034a263a317c2ed02d218bc360895d29a610e423f9433247e36e24aec2ed02d2485c317c439086a28dc5179199131618ac23989fa834b11fc21c923f22ad05a6176847f08fa06940b4836706e61ca43958d89286636843588a3b146e1e643e387c91b2a28744f891d7035610b20b4c1a502d23abc0b481a508fe0bb44ae896d0cea24dc21a8ead002600643178d050c7618f403d8ddd08b624aa317c6b11d7611fc18e869b0c5e485a4b6c169034a11fca698439247e0cc24b1c2ed22d6548c3ac8e9892bb534c23f92b7086e) (ReplayFast.packedGroup 6 0x3f024a0c47f110f0fdcb82462f85da485c1ce847d003a10b48bf862e90bb217435d86a520a1217682786b120f11cee33189a0899b122c7fe42af8aa621ea14ec16905da11fc21c801f003210d42668937053a127415791992f5a0c8426280970d360a0414d8993134e268c306885c855f0bb40b48937053a127c0098019086a0abc83986a520ea280439d887900ee5b62157c2ed02d224dc14e849f099a10e421a86b70d5641e4500873b055e10b416e839d0bfa45b449a473b8026006444344cd82d25edc49b42af88fe10e421a8a010d362504216429d853a1adc35d904c853b41cc360904e8537537c14d829d055e3f3a17cc98f13fa28acbe789d0834b289c3358a3882d3069426682f9043e05a439d842e92830d8c2fe473b8026006439d849f110f12740d992248e77004c00c84350dcf57f4778434787ee0bd20d2c4cd08fe069433a85cf068e0e743a54347834a0d1a2e2c37308550d1e266816905da1f4c23e801d085e468c11ac1ab0271069617c821f02d20bb40d286e70b8a08d41b3835f0c2a221a11ac4cd046a0be40b4873b068d17160d282f9046a171439dc30d12411716266839d046a0be40b48347934a0c04b3689b8834b1334aa28169099a276c17c821f0ce64edc0d2866105da11fc21c801f002610d432289410c024e541fb966d19320d7c1be839b17b648fc4b18347145a289c3e28a28868f10dc0e887090b8a3eec46788cb101a23bc1a380ab0e7646544a14963939a273c3e289d29287282450387c514191cee05784b50e76254a4a0c2f9043e19cc9db84cd046a05a423f84390026007421a83fb0eb21a5c64c842b0b820d7c1cd923f22f603744a18307144e27344a88941140d250e009801d01ba26dc4d68943136625060e891608dcf007c00995968c17016c23a457b891a3eea266c4cd125108d623f860b0af619d2117c23506ae08ba2bdc60b02d235cc6b884cd05f2087c176847f0872007c009923f0af627b44f886e71f4e07f48b58759263226ba373c1cf03a2258c4e1457b82d235c46b9842f1fda10e423f923f0c160bb4373801f00260e741c88bdb0af63e9a305c1691ae635c40d28ffb05da11fc00f84370ba246447d3860b0ce61d7c7f682851f920a4c443863b12d6266a305c60b02d225aa305c2ed099a06940b48ffb0c1625044fd89ff235a4a924a0c169034a3fec21b85cf05da10e431d92a5146e28e43de8a3b07f6455464c89dd139a0f0c7f6460b93ca18ec68244cd834a05a41768409099a182c7fd894112d6251468287d90c7627f24b5c45512d612747f9496b886a3fc422b8ff4928b341431d89fa928313346a1490b89123fca464cb5d1ccd182e46482f8899b06940b482ed099a2f647fd44cd82d20bb44a084cd06661c5c30591fb0eb21024485460b9ae610346bd44cd85f2087c2e0816905da11fc21c84cd128a35ec3058fed247e10447b9902112d6045425f8f41176224b24b5c013003201da4a2c2f9043e17044a0816905da11fc21c8d7f081a35cc7d3923f0af73fdc21b8ff50af625144b58715097925ae0098437003a10d406e80df291606bc50f894912bb138c50749459fea3fdc25f89451e6d250617c821f02d20bb423f8439002610dc00e87290e1643d498c91ab06be170491f84bd01ba25042068ff71fea3cdc7d38945896a0cfc4e249418e1610dc25e90211e823fb45d88311140d232618889368c371234749460b9fda381c1118fae8b83007c00985d103f90d6e1ad8984899b35c42068d7886b71f8c4c542f992ba0d6c385872905f211fc21c8013086e007487a931923560d7c1d08941247e25ec4a284bd12fa260406e83b7015e3d021adc2f912ba133430581a50cc20bb423f8439086e10d41ad88c90d2e101433b86450c864f5cab197ef0a7617041c487e10fbe2874063854f12ee284c07389030c36281a2e0c437145228dc51889df139e1f8c2d6837f076e1c2450f85c1119e2034aab80ab12d6465c504496b815602bc5f3895312d601d40d7811e91930be44c4890b05d90d6e17c898905da242c4ae860b05f213340b482ed086e1cac202875927ae46446b894d3082257246a642f992ba2624305816905da11fc21b897f05f228644cc89af0e561d6433b85d12322359c6b8940f1ad50be64c4897f12ba0bb44f882f91ad23a6217cc98912ba25fcbf789c30ce627b438489f1099a069433082ed087210d434b840513de0be49eb85ad0cfe170446488d10bd20d5c1ad898d1ad227ca4c6c53b086e1f744f5854f13d2240c4f3861b8e2a186a4aec9890c160bb44ae8c2b1a0925e67f9897389123a4a4aec98912ba0bb2266c98905da13344bf897305da05a44c484cd12fe263439489790e16262c3e68309132235c44c3498d92fe262c3ef898c92e7263c3ec898a928b1ca423f84390ebe48fcb8a44cd8c1611fc21c801f128a5b8414384cd0e5218f461592df0ebe5c52266c94508fe007c143914d1312182c0d282ed087210dc26689f3135e21ec8aa94210a76304c4f88c790e2a1f744e189e713d60e0c063854f12e651a44f449af9d3227c2266c60b131225144d782ed121611fc00f8287229a06940b482ed087210dc43d9155284214ec34d8c130c7231e438a89bb139a28dc4fd8a070fc213d450e93eb018e153c47689771426453c26649bb88fa1f7c3f18309139e)))) (q (q (ReplayFast.packedGroup 6 0x8fe0d1814104a2004c00e80d712aa2744056823e84a34c64063c939018e09442ab82ec84a3038c1768d0501c627cc063c251018d08fe1e68f40843b11f400e813d055e04e20a8c1a3028205a423e801d02a2031c11f813c818f068c0a080e305da004c00e8435018e037c06b87152ba60a74294821d13d227ac27387c71b1636344c389f6853b068c0a08013003a037c11ac715086e12f2063c0e302d208d44e1879105da038c0d1829d0282031c4fb87c713d614a44f380b11e820be479081491cad0be600e847d027210dc21a81a9298613647408f48853b050423e95f6818f1d64395814108fa00748fd8715018e14ca11ac2ed086e1f843e487df046a1c542618529143908d60b4879103460504176847d0a6608d47a0840f079a0eec79089d31382165443d4235828211f400e8235018f031c09c4235941a02c44e941518346050407182ed002600744f9823502a214a45048251139e037c1e680b11e8109460d18169249a08fe38b91ba843b1f843ef8a1c8347068c27b82511236038c176821d1a0a1f7c3f0852d143908760d184f704a2246c176821d0a5a08d617c8a1e843b15740d1c4f704a2246c0b482ed034614b4690823f0fc61f3451141a3843a068c0e784f701c605a41768439003e004c21a931903fa24ec38691650fb2175cac98a2f139a25444c58603128a081c1bf83cf0e0a017465c421da6320bb427b821f053a20ec8c581a3039e094428a891b12761f643ed89cd143a289c384896f0a5608742628877140e284c4fd88ab0946138425b41a38346548c0d184f704a2246c0b482ed12721f5449d82ed0a5a1c5c8b382348347038c17681a31a0a068c27b825112360bb429682f906b74aa450e42f98fc61f8451b4235846a288c3e48a1e846b1f843e78a3e834708d40d1829d9236094429684f705da35a41ad423f94761f3c50e41a3846a1c2c48d82510a5a068c27b816905da08fc376878c847f1c2c39491fb1a421d7c42f81d11f5e0edc4ec87cf13c508d60d185bd09ee094448d816905da0a744e8862f047e263c17c81d11f8210d44c781d11f6a16f421c8019107628e432387e30d761a5c5108fb7012e14ac11a859f0b223bec07e8f651f7a010c99f423f8c5e27f438484f706fe094428a891b05da10e421b86370a56282c41d821d142e128c27084b7115a203411f959322aa25544f083b7233918de1768a210fc628e2317c62f098a263a317c4f706fe05a417681d11f8218bc7df8635147228cc18886a511f918be17686b714710a760d184f702d20bb414e87d9139a07443348fc0853b068c38084f705da1f6c3ec82510a2a246c21a883b139a28744c5821d0a5613145098a0713f6128c27084b7115a20349f18951224e0a7481c41a389ee094448d816905da18bc21c852d03465a5c50d87e11451068e0d18a1b0f9e3484516462f926605a40d1855d92720bb427b85578faa24ea27bc0e312510b7632081fc84a30bb40b48bb304a10a76262863713f610f4517421d886e10d410e425182a224ea11fc169034628ac009801d0e1e282c11f8955046a32fc0578f510b7e3d3c3208f4909ee27f211fc70f14160e8421b84350e9e522c2628637142e27f451984e1087a40e211ac955002600745058cbf22c1068e21c870d0bb905460b48790821710e42eb85dd0c7a579a071c25101c606c400e847d0469038e176815101c60b7411f810b0346287451d852f0f8228e211fc0e305ba05a41768791176628e451087cb1481068e1288151034611f407182dd0aba06b40af8a79021628744bb8951140e273451d80af0a823d32085c0e304a205440af8a7905ba127c0b482ed047e2172071c25102a206b40d18187053a180c0b482ed0fa61e440af852f22ea155c3178a1f138e25344ba8a030706038c27c810a8c5f1f7449c4557943a25dc4a88a37140e2734071838309e2042e057810a85bb05a4690839d05da11f45368531176624ea0a8c25102d20bb423e8013003a054424f893710ba25042ab839119264c1421593ef05ba4d3c09e42dd853a0bb40b4849f126e21744a08557072210ac00e815104a2324c0099305048e11fc00f84350d321a7416e9165063a07ea2abc2ed02d2127c49b885d02a20944009801d01ae037c2ab839b150a1c543c6875905bb05a4176894105ba10aa0a8c47d02a205a43c885330e2a10dc26042dd88fe1a7490f831d0536315a11fc47f0d3a5eb434c894102d20bb400f8013086a0e748b2842b03fa487c18e8297133e1f2c4d5415184a20a740b482ed08fa007c00c87d30a6a1ca41ce8a79093e054442e95f7298625041bd842b047e0b7488e415192d228e44e683db02a1147628e85ab9ffa3f841478eb88aaf0bb4009801d01ae037c0d98a850fa5094649b842f02d211f400e862f04a221e43c885570b56127cad08fab128604f24afc01f00261c4c850494388fa00745498be90271155e0b48791053a11fc21c801f086a155c14d8281050a494c18f90cd0ebe4954322455785da155c4b183fb0b224f5a43cd5450c5d09460b482ed10ba250493f82ed02d221744a0847f2866534c317842f053a004c00c8435085a21e41b2825112860c7403b869d0eb21e34389847512bd250e21782ed02d22174317801f24a6250c7d5829b12c7267c3ee89a6928711f400e941c852f0a5c7f08eb9052a) (q (ReplayFast.packedGroup 6 0x24e437c860d0e6e4e141c7892512320ccc38d81b3034633020c4c63d066d039e07383fb018e1eb41f287ef1276062449443e58e56039c1b48439086e0fec06387a70dea1eac49d84fb1245039e49d80c701ce1fcc3f883e487d70fac16582c91dfd0fae4a28f0487cb127c06387bb0e56006400f8013003a248c49b951b1272435437c83eb04820f9449a853b0f4a1a0c306873511da23dc46888c52aa624cc24980c70f7610e421b8db30b161bd428b900c87d71be449b80c70f7611fc21c84350cfe1a6c10885fd0c0618e43198735125624cc47a84950cc6239c36443e58df2031c3dd84390f724b3c36c8927048224d4341860d0e6a23b447a88d110fe239caa9893307d624840f495e10bba18fc330892b092a1b22120c439086a4342073c93b018e081c23f801f0026006400e8929124624dc18484eb01ce062415787ef0d3624d424f951b0d06402c2ba90168313248c49b830907ca031c3dd847f087210d449c86f90712062434d82110bfa180c31c86330e6e50fc365418987121be406387bb259e249c1de8891082624cc44795af11e224d4306873681cf081c4948937061235c4063872b0872004c21b80190a761ea43d291eb0dea13ec3f785530a9e24e448e892f0482244c1c4818901ce01e4495891b211a1894481892c89d7081c4918929126e0c246b8893b018e1cac21c843709d61ea43d286f509f6166c7b644fb925224dc18480c7040e11f400f801300320074402951b055e1c3c49a8531125a1a0c28b901289d7248c494893706120f94063820708fe13ec8f984eb100a0abc34d92cf124e0ef47f644eb818e1eec21b84350fde135449c892f0df20e2420b888f11e21ce439b84eb1e3d13ee1038f6c848347ac3958019003a10d4239847509f6090403a85530a9e03ea4a2c2cf1f9522b631c85fc89f710d424f88050c8211ca273c4e7115a283c27d8a1489cf25344a984e71295039605780e492870fdc21448fd87065204a4b44dd886e10d407b84dc91cb1c1437c89ce915b13bc2748a1e90bf181c67846a1841a025a309c2f707fa23ca21ec79708fe004c00c8435126a24ac77b80790c2610f460d86a112461a1c83a904308b2414221ec9350f2e10dc21a891d13624304497843d2325184e21a872f0e5224bc49c843d0c2636a242ec71b0bb51cee10695c08d9f10d43674193803e004c00c801d03251b3e03a8476832724a4a8d819312311b364ad81e505850eae49c892707121cdc1f183bd075623b2335ca2b13da28a467889c88b5b031c3dd893b126a24e4499892912421be41c4866b0b5a1cdca4285c2866f11fc21c83370e1a07a433c85d6834b06944d4873b134906960d286670cca28aa103c2071276217412986cd12251b2e3018937018e1eec21c84351266190c33186010cfe1b2a366c603018e24dc3dd82ff0922127431f86410c7224cc49c89350cc61b34367892311ca0c7c478892907125fa242ec43510ba5b6477b485d886a10e41039199126a24dc122885d0c1a181449c83371265217610384350872466449d893708fe217418d89210cf2199c839485d926a24dc23f89230d365f42119c6631265081e17f891f12762174102c939126e10d49ad862711da2434102823300b6244c24e885f08f1081606387bb087210d41ac8205040e22b44918935127a433433f93e490bf4d6c47c916911ea239c31386f9071a031c3dd8491093e127484986cf0b2e19fc33189330c62432c3f992cf1252217c493485d818e1eec17f88fd0c0624dc11789130922127c24e87fb0fde18d4494893d10ba24d2489c43508ea2d2c495422f8c06247c009801900b601ec31d8635126624d43808663045e074449281cf2a4508be9e2822e91fb004c00c84350dce5494492891f003e004c00c8435126e127423c80770bb21c3449981fd195522b621c8435040a081c4918697126922ae21c86f70e021be42ee8a2884670e341194879879e0ef44e0487786ea0d8c0924233846645c49ad485f870a0f8c1de8cdc90bb1d4c1f48912907f0594855433788720cda41dc02718811f6e24093d08fa720fca04451f86da147a0d1c3fb0345042e386810a8edf0f345dc46bb80e630d2334c43716b119563138ba085cb0b9440d4637873619521e9c3d3188d172e2e592ee87d70f1c1f5462f8ff23eaa02bc0572a1d15563858dae895712ac2aa455d87f659da168c02505a1155e28794628a3f0d94b6844f7adfe4922270c147266512de01395aa89470ac4937442daefe49c220fc4812c250eee240961085f35dcc91a4093aefe024a157c439086a5f5a104c20912450a7686981b1123509461fa8c98847f0e441fa842c834711fc23e837307ea107a0b4c7c50f7e28f2071c4072aed031e17680e3018e20ec27b40c7818e1c2c0d1814102d211f400e878d043b1d7c09e40e384a2031c0d181410026007407180df150a035a071c0e3047e08744fa80c7034605040b482ed055e2eca11fc0c7034605040b4847d0e161d644de878b06be5bba10ec0c7034605040b482ed08fa08fc5428537043a1f6414e90650a3e281a10ec1a30282004c128801d018e08fc54280df08fa14dc4e88a0b01623d2c28c821d144108fe11f81a30282031c1288013003a035c157816905da1f6414e8f51139a02b44a842af88fa10dc29b870f09810a760d183d50edd) (ReplayFast.packedGroup 6 0x6403b832faf9a127477b40fb87ea0ed203dc32f01f6039403d8189018e1fec24f891281f70394197807b0e1a1ca41038439086e35c437a80fb2bc2175c0e7843c81f70cbc072807b0c7603ea03dc70d0026006403d80770c76176221ec32f087a127431d97cc887b3bdc07282070b823e9a197c0e5002611fc33a8207241e0cba1f6c91f124a074449943ab870224ea1a5c54112390cbe072801f002607f423f8675040e06941a5423388fe004c00c801d086a324463686988313247c49b8311125103ee24e891281cb24ec07281890466039407d893a846707a41c0418981ca198449d8207058603ee49b86671241039e21c832e81cb11fc07286750cf2039c1c9938c81cf039c23f80e50cf2031c119867503121ffc07d837d84e24d3a07dc207127611fc07286750312239411980e7018e1ffc33c80fb086a10e434b82b904c624dc49c89350c1a0df2072c0fb01ce083410383ab01ca09621d5d029046603ec49d80c701ce081c1d083930ffe0eac9a7827105de26641e7899481cb03ec073820706960aec13880e526590eae43c908e86fb031c3dd837c81cb081c073820d01ca03ec1a582570c0636c449d80c704660d5c00980190806507c32088ab018e1eec15d826304e20df61d589288467039c106820701f60e6412c8b7d08fe0df433a86790c7e0fdc009801900f211f400e82b9198a08ca1bec2c306972484177d0291832514c61640fb9276031c3dd8439086a073c07d818903d207ac49b8939124224941ec94ad0c06183488740fb81ca24ec06380e708fe10e421a86751b6203ec177834b055e1a5c3ff43578e521cac3ff434b839e031c3dd8439086e24dc48c8929126624d41c387012186233c46588cd101a23bc483896f2fd2249449c871103ca1ca437a89210ea24f02177c47f0cea039410382ef1ffa41e4b25904e85df039c0e780e51276083421c843512660d5c17785fc81f7039423f86751b62073c49d80e7041a081c23e8439003210d41cf80fb07ee0d2c1be80952b8250cc1738933123a03bc49783570d2e33e449e854320d90d5e38089370cfe031c23f801f0026006400e8699126a1fc43f98605218624e4a8d88d3119643541ab88ef19e50df66d8847f18361cb439594331b9e432c49b434b841a11fc00c84b1264250cc60d40fb81ca03ec177c24d122503ee00c80e508fe19d46d880e701f61ca460d8095041a081c17782f314020bda177c0e50d9e11fc33a8db101ce03ec15782ef080a10f449e42ef81f65afc073820d040e46e400c80e508fe19d46d8872918360254157839f018e11f400f801306f65f8c86c81110d3254943f781ff0a6209c4ab99029042a397c3b786cc81f7039423f86751b62031c073820d040e10e400c84350ffe1cac34b84051836025425880fb0c061b3c47440fb9276031c3ff872b01ca11fc33a8db1087210dc10380e7080a5f8c3d186f50dee10d434b81cf0b5a24a413180c70f7609c41d540e5818e039c106820708fa10e400f8013086e006400e8435093e12742d184eb01ca11e431f86410ffe1cac20280fb073e5d9c08f812504ae306c07584b12fc61e8c37a834b0e3e07fc846823384e204f207dc9371276039c106849d092613ac21a80e508f2180c31f864101f608cc0e785ad03ca19ac38080c70f760bbc4f789f31386430ca428d1e85df1c045a682ef1462273c1e7887485df1c0406387bb0e6e33c447a89cb119a430a119c1cf034a07942c586630cd503ee49b849d086a039423c86411272039c106820701ca095c1be893b093a031c21a84790c8211fc31f8675115613ac3ff84050c06494424f859709221eec39b88f511ce03ec89487b90cfe08cc36440fb91de237c073820d040e039412b839306be24ec24e80c7086a11e4320847f0c7e19d445584eb0ffe101439586030f7610e421b871f22aa1bd43a887a305ea098c49986630ef2423c06387bb075503962758435086e127c49d80c70b2e1354073820d093a124c92884910f76081c02d847100ea03ec12c836106fa0e841c987ff11ca0bbc1f695e12e7219843dc867f09f624e407297d90d9103963068a1113962814072894e89f728dc5098951139a039450342ef81ce0834103849d08e203ec12c83a10926127c49d80c70b2e11fc33a82ef050b13ec1428a3685df0bbc1c0c9330cc624da177c435086e135484390b716f642ba142c4fb145e181c51340fb893a039c1068493018e127c103847f01f60bbc34c87ef05090bbeace82f6850b13ac06387ff01ce03ec1068019040e101425882f326424d3c395849d00ea031c928849f0b4611f400e813d0492004c0b0817905de2f34b4e40fb8492127403a847109d610d421b849f1276031c2cb84d501ce083424992510b46081c23f801f003200741c087ff0e5610142a78285066a591407d812b01a24e4c10a891a8a9f073c0f281e9056a153c2c5ca2f13e228dc513885f1399153e27d866b0cc641ca27dca250c0a18345144381839e031c106847f003e004c00e81892a4a2d843f78b6303fe1bdc34c821502c25a9449f896712b625a44b28bbf0702198c43a44eb893e031c07385a3040e0e644a14493887210d4456416982d20fbc1f2c757066f5a549c240e788fe039c34e8241040e24ec49e8923126e24d406387bf236e244446a88f12aa624cc0c487ff0ffa))) (q (ReplayFast.packedGroup 6 0x3434666891d0e1624cc1f38c9f127107fe03d8927126e558c184892283a70cd449341a582a2037417696c100f60edc0e981a50efa0ccc49241a580f61e4c3ac893701ba01ec057810b0586073c1db80cb030e007c0098019003a546c49e80e5124a54c49ee97ef01ce244448a8919123e24cc42b9169070e187468b410b82a2037417696c100f60a746b8877d02161c5c686822e82170a740a880dd05da5b0403d8d711fda1df40658187015e007c009902f034a1c2c0858d0d03fe0abc4cb41a5853a054417696c100f635c47f6902f0efa007c0098803137a1c4c0ff81a5055e26944d0820707ce327a157c3cb05de273433289c8840f265c0958970834b273c1e589a682d30fa41f189e28197032c06ec20b1261032e06580dd00f610e421b8169066a1d7c0d286f482d3127c1038169046608bc14ec921061e24da117cfed12420ee4493420782a235c4bb48d552eea407a0b4c15105da5b0423e80af2ae603744988161015601ec23f8439003e10dc4de86f50efa1d4416182bf039e098c143816913e2277451d83e3075e2204487879f0a7614f426e8a1282d3054421c843502d227dc4ea83ef075e2204487879d0cfe1a0486689ee82d3249c1f183af11062204439890f02d224941bf83b7068105a624f815100f64f74bf78193127a06247b8853f0f3d032e06e815100f61cc40b482ed01960a740c5c9bd100505a6398815102d208ba065c07b015e05440c980cb27ba24c449487bb0712062c496892527be247437e88ef025621c449383b7068a02ac0b040dd80f61c2c06e893912620bb40a881698fc224a206ec07b0e2e1c2c38a80af002600740b080dd03a605a44a4951d040e287c26f8a14840f13c44ae41d380f61c5c492416980f605843858939015601ec3c187bb0e261bdc0a8949711fa0e0c47781cf10e20b0c1a2816913420f2c4f6416983a62482057c15100f6004c00e8169032606f410387150e2e4c4c10a893f12c2256c0578f20840f05440b48193037a0a7403d847d137a24c449e820701ca47546ad4207887210dc10386f4853b127c6aa423382a224a2117c15106b627aa10ec6fb0c0e1cda105c15112521f8c49b416982a201ec23e801f0026006400e941d2bee4bcc494891b2a3606440b4892506fe0f3410286f70e2a2f944964205803e007400980192a3601ec23e8439086e26f437a893d23aa03948124169803e007400980192a3601ec23e8439086e555438b892d137a1bd428c893d23aa03946df4151802608140a8807b08fe11f421c801f086e006400e80c70fda1fe424f94d3125a546c49e89370e2a039410386f50e5a50cc8ea8168840f11f400e821c834b1ca449c40cb81961c540d2420580f6054421b892d0e2a14bc25e41a5886e14bc26141a3887210d411985f882a3031c0a8821f00f610e400f8013086e006400e87ed0ff21fdc49b893d2a3624e4313838d0dfa03941f9820b1246249c19a875f2ac624840d1877d0dea1c4c38b895f12660fb43328fc0834724f400f801d00260064a8d80e5126e11fc23e91d5286610e421a90cd02d3432c6e440e581ca0d2a0a8c07b0872007c0098019003a247c0a8855d048224d449b90cb018e1eec3fc87f7093e546c49c90d50dfa183439a88ed11a224340b489330e26068c31f8dcb1b9a1df42eb41a380f6007c00e801300321fe4a8d855d219624ac24a905082d3090449a807b0aba24f400c872727ee248c1ac831f07ee5f8c3d080e50129054648f807b08fe007c0098019003a24dc0b482330d320abc31c8939093a24ac0a884f50ff2546c24a904682d301ec3f680c682af1d7c07d40e58a7614f426e892e80f7068c03d952502d2055c072893b126e08bc48941a382ae13aa0b4c07b034605a433083ab01cf07c40734169840e055c7fa820700f6055c06391f31eda11fc0b4871b0cea3ff20b4c169018e06943ff8435086e127c2cb84d524a2055c03d80e5040e11f421c8013003200748aa84bd027a46d403b892d1d0238040848952834b068c24e8169018e127c1ab807b0666081c23f847d087210dc388861f0fde1bd43b5847f0cea0ecc15f41a382d2031c24e815700f6081c23f867903461ffc30f81a51ff9068e063849f02ae03943f7820482d3068c06391f302d1068e03d8391066603941038439086a10a41b8836f03462504035871b0e221804322843c82d3039403d89130026006403b811300d5055e072891f1276031c3dd807b01ca06241c8820708fe11f40098019126e055c18683f7124233049c68675070224cc0b490290e02249c1e4875512360a748b791a7198a06c4496891d00ee24642988517071638dc3bb8dc304420d74484416984e20afa03dc0e5123e01ec49c838d09f624ec4728925065e180c06387bb2a9a23bc43884930686073c49b830d1242055c0c482070576249c3aa8e350d521afc0b4901f127a1fcc24f42bb818e1eec1be8271127a0aec3a986611c69124e27d80e5123e24dc18689210312055c1fb89251276081c23f801909260f0c493837d04e204ac04a84b119220bda2a0c1b321dd13ee03d84eb81ca081648f820512750cbe06384eb01ca06240098019065e01dc1cd84fb040e10a41fb815689f7004c00c843523e61b9a275c2071ff624dc275807b127113ae0728627123d124e49d892507b6246a21ec0e50026) (q (ReplayFast.packedGroup 6 0x4414a888e828a9f14241f342ed8c9a50cc176453faa2640a228cc83110da544c813451790da544a27dc40b2cc913d62249001081e3fb2275c7c31669139e432926489bf004c1bd44dd82c64e6a05dc02f053e02ea261c4572c75076600581d88963197c1ad44958142124e9bc83808177051405d4483a86a475223fd10105964e7223ec029252d11262059244887b50cc886835a88730acc33c435980860d62009c0131a010436009810c886f004c9724435802631ba20bc01317891056009958a8827004c95343f380262a2a1f7c0132e3d0fb60098a7681f3004c07c40e9802603a2107c013041d0fa600991be87cf004c88843e5802611221f1c01326550f6e009977c87af004c97a41f5802607d21e4c0132c390f1600994f68783004caad40c38026030a1d9c01329310ebe00991f88757004c9cb438b802642721c4c0130eb50e1e00993d4870b004c9fd438180264d5a062c01301890dfe009939086fb004c885435d802643ea1adc013090502fe00980be83cf004c0f34021802600821abc2b70ba20d5a1acc2cf25010d5ea3792ed279250721a7c23325290d2e1228073056e43cc2e893b5064a047487542e98026011c0e282b5229a58ac174434585264a221a1c5cf06a508d6a60974a8397004c3269111046a2f8c9e486db0bd616ec0e582b88683115c2b693a125ed0cde00490fe865f1934bde42ed80261934888977d046a2f8c2f5867525ae5fec63042bb8e5a5b2a157c64d2eda50cc2f58234853b0a4c87e428787f61fb49eb42858082436c44a808b2cbe569a140c503277d09060128e66846b004c3268c1d25bd08ce088806a845f07ec0fc81c70e3a1bd2116c1592ab908762e596d30571082e3298286819f004c8e440bd8e32488a05dc33f0176076205bc53b02ca033a001c0bd000602da104d3a92fe1081e5f4974703090816aae928d0a2603ea101c2b103f107fe1ed83d7157d074e5718a7d07822b5a0d2c25d224a331a0d1c01324665f1c3da419388b643e20c8cb270c422cc20c5ccc722be09720c4c0130b22120c90691d5270105a62478ffc82a30c74b524019879e0062085c28122924c02073d067091a3aea072c4891d6103762478eac818f132402194c8815f1234764407b86ca484200fc6b90d5240d200ec3670b890066382896f28821de2009c0c70026054403d847f087210dc3dd87f50fd608cc00c85e10d3200741c480af06661c5c06e80e5126e24f486583e9003e104c085877d0dea1d443af879d124e24441dc88f112420874073410b86ce35dc6e6951f048e54e40f8864481cb178421c8603078a0a140f585da803f2234486888f11e208cc1f4801d0712006403d80130f761cdc36886fd0f3a1a0400f8a0681bb02bc119807b02a20372057c01300f61fac49e801d00321784119801300f61fac3dd83e9015e0a740ff8757126e2494865860d066d02be00e80190f7602bc49280e5122223c44ab938481cb08cc1f4801d071200642f0801300f61fac3dd89372196249c306879d270a2fb436a88ed0796234449085e92ac60822057c23307d2007400c85e1002601ec3fa87bb124a0e2421c83b7118e2fb44478603050a21cc38985db039e552200ec01300f61fd449c4019802601ec3fa8939126e007400c89350e5a02bc0728233002601ec3f587bb087210dc49e8925123e0fa49c2934511ea0f2c7cd885912420cd43af95630dea248c38983ed0ca9039605780e50466004c03d87eb0f7611fc12086330d3a042c492893312420f2c661410b846601ecab1831b1f363fb2072c233002601ec3f587bb02a2062414e824103fe24f4492867f07c60f9206ec1892fde0a72057c01300f61fac119872d0e2e10e421b83330dea1d7c0b487510f7610d405788ed121a24f4342879d2fa6248a057c07b0e5a1c5c21c843706661bd43bf823307121eec39b86fd225224b200fc52904690066009807b0fd6006200ec01300f61fac3018019834624d2009c1511252007c0098019003a546c10580af00f60374297892d087210dc17687850efe0394492837f02160edc49383350256455437a891d127a1cbc394892f115e24e2085c07b015e1dfc3c2810a81bb02bc03d847d123614cc38a80dd05da1dfc0728925079a042e6bc820481cb01ec057877f0f0a054421c843706661bd439783670e525fb4072819309ce042c29781bd1aad042e394872f09ce1d940af8d5681cb11f49ee918281971d6438592c8815f054403d8439086e02bc17f892902161ca438580dd05da1fa424f8937127a534c1f486f50efa1d443af8927019624941cb834f03160cac07280e781ce24ca0c5c247048a3bda072c43700f6042c38580dd05da1ca421c82ff093e534c3be87e9127a054449489370dea1d441f4875f124e032c4928397069e073c00f801d00260064a8d80e50f3e24548b4891110ae247c19483850c3a433c20b822d123a064c1018a888217007c00e80130032546c0a8892905fe01ec49c87e105da042c49283330e2e062a085c151125224e41c487e121aa525c47c9169219e231c48e89270256246c0c883cd0829032e1db88c7203e40a444686a72a7502be0a8892902a2037417696c1093e01ec0578fed203e24dc35f90292ed21df2057c07b015e042c0a880dd05da5b040658187034a074c3be81ff00f6249c49b875f0256) (ReplayFast.packedGroup 6 0xcbc07a832f1a32024c02296fb1c9e34bc171927923de493c178804f238a5cc497040f5856e03d4721432f9d26121c75c8eb108ae0d0419880452df61b2c26a853d065d0d062438331008a3ae42e080411d26170c75883db1d6a12441a086c52871170e3269769012647f42e886750f021e2461245c19bba5becbb48045012634749878e428a7b228431e44d5adf6024c86d889521c6445c9659413058a058c263914d24b63a2a022c0ff008a3aea0d0c2b52b0d011602296fb012606842e883310a7a016c22d84d5056e091c7ce96591c86024c2e8849108763a0c75e86b106b21784bad44d5adf601140d083310a7a116c04985d11c8613540e282b5229a23cc329867b07fa1e2417d97e306c6497a29ec0930a7a557c6ee453d8126390c6ee90f309aa115c75844d580863a4c51a86b521fe3d84416856329b622643cb9413098e14f475a81710abd06860228491034250e4020845b0126178c3568e4325020d641628459a29a3a0a0d0ceb70126124421d84590bc6068415b84731bba00cc1d48b0083433a4c22c95171c8505ce22c8eb6808b3aec19880932df606849508045046210ec75a83b302e508c622d84d50bd208c226ac8a1112a521c758443f801e51f21c6c6510bd50986327965a83430114b7d849128720cc40c98ebb0d5a3ad43448797122d064e75d86ad03263ac2022c0870cc25da421d96fb012609846d383311bba4c4403980471d6e093487996ab255e115407e92db0342176475d85dd046201147494231892e15b475840458126073c45388a1114a238444a88b109aa13241a0856d09fa13fc54f8b17087e0114383838d0bca170c42a823089ab3b7c60b8e868343168431081a123b90986301843b2df6024c6ee807304c2170459685e31d75098602395ef0066532c2fc843304c21b6c0fe923106a1024e2448e7101261354993881121b6195487182c508b2225422185e1090e446c2448ebb2ed63ae235fc6c12925195632a86bf0126135499384591022225422185e1090e122475c976d1c85199e36086668cab135402d80930c06096c113848908b2124421d84770caa3a4a35fc09309aa446c40444d5890a1352331c26114b10cbe75a832f1d79176672193111d6913562448ddd2896122433180e51d661c0404986bf0d82021c244809308b210ec75e832f0bb23ad4b7d856d0992135235fc701008612241a086be8e03122404987010d5a3aea380c0430682122404984591d76178c1ac84748dcf1e1cae24663a896039433180730da1198e24480930cc6122437396fb0e02153c759470189123a4c04984590b0a125c45191050126122475d81932a2215e2373c6d108764c448ee82550912024c22c8603092210ec2398afd1d691b462448e428cc71b1474945c18d5a1b1475045799d6611d674183b31d690a068f1828102c6131cbda9116855f14241d7419388b215b49d0931682e7056c3314093a86e1c8c38084890126512c37383308127024c38086d10912512c19880410b81024e0c98489055e024c0b98e4281271c04368845b00b610ec24482af0126124475884751d6615e45818aff0d62166c75e40938e02122415781930b2a34740498e428e031a5c2448eb50da2122475897a90ada52bc37ed6691cad0a1686d8285222e21ec0b196a68def141c1ad46d58f8a2c220b9c7211a3a05cc75d46d1891239c40c98489181a122475b84890662064c21d8489055e121c75886d11c863ae46298e830daa3a8c14e86e787b63aea36ac4571c863ad474194150ada07047518897052642ac882815b0a12058c13583a702751b463908eb91a3a171230ac15f0fa6388a209c4130309137667182d723d1072e19f814f0005064e4b98489039610ec1578e7106623aec35a8eb108ae121c75c8615032637749888eb5099215b424b84d5114e228475e88e1116e49942a582c509b9064e22b804103260d0426390971d69185622b86b50876390c629910105963d8441885630b0621b4a6d8ebd0c2a0c5c3cb878708122002367cb971d4513562d08787162a55bc26a85050a611b360ba939a8327064c95894028397122475b86cd0662390c68d81cb01fd1b362448697055e3ac474984871d721afc365c04306821b1c75e86c98a12056c98646bf87b63ad2353c81124b11a5e24483308d0b142495146838d623ffa335d3350aea39aa333c573092d199641882c72f35198ebcc859502e24ff4079934f0abd197e02582fa8cab1b14603463d8d8e524a319c5e306b1189690e95fc8c431e1c5e08c048c3f34dc6028f008c0f0454b3f91ce8c0b5a0c9c945eb8a1a0d6a2f4c6b51d25177635886b520010bae00b804905d607da05cc0050171175e0a6840b2479162e0df9642855f5bec198858b1d62121c75b9769055e175c2ecceb52f4a390a2ebc3e31d710abe75c81cb8c9a0abca1981ca8b17121c2c545c18a06033c2ddc5c11d05162e75c83311d76162cb7d97691ce23adc2dd8e931a3a010c2e08e830b8b3e7442980ce8b830a7475145bb8596440435a883110da544c751458b86625bec738858b1d62124475d85bb1d26179c72145bb88ae1ad4b1d88a91092228445b8895114e21b42c28eb5099210fc2848ea309f6544c72b868702ba57ec93d458b9ce23ac47218eb90766162c2d6c4911d76179c749458b88ae3aec35a963b1146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c721e4cb030daa2c120d2c603034908160ac82048313140c0c442e987920ba2083c6ff020d1da619a87688e77448c3ef450b8fae215205ec72f017904c61b58130863f0c7c39d40a78a16029a130c5cd04c1233e33f8be0820f041c65e468f8d661a3a098c375026123360d7807e89a351ac7084307860e2b12053c0a709a1232e98c90f5049607e2463c6db0dd21e3a462c03322c64624a4183a300ed177632683e70bba3822306cb03160a183458048c1a90657ba43fc17709b215823b9d16308e644ac89393488e6323ac2068859196621ec3e08cb4867b1fcc19e87f11fe21034398877315f22c8421781b103562a04102887e8e631cc484048b1887e41fa43fc7f110fe122476181531cb118960198624915f00cc1ba8363047252f4035929486ab2af41aa8abe90b3103442c48ad891a40ea3b4c769095f12bc37a48ab891a3b2a00ccb0715a62c2457487530f8600623f9d0b521051fc69d8901e867b1fcc19e43418fe22c1a0f5c341034638220c5c3d3191e07ac60483230432062a44ec53101aa54ba446d5ef006648bc97f47e38a0e1414a5c86748d3b221c34e47dfa2c644ac0fc47d5968a312c61e4113822601aca5e90d88617329c624830b181d1f463ea87d10fb21f7c59b47d195ee1f4457c47dd8fc61f7457b457f83223fea2b4d163234a07e2186c30d0ad215fc803430386063522186d00f0ae64012180d78f1a920c041868aca86070c0c553830115951d56446875491232cc459a87bd1665223e5778b1d0f9a2c8a446c7cb166a1f0459947cb8fba1f2c59c47f7963a2c7c3138aa086070c341818a968eab1d5459047ab8fee1eaa441c7a127b122065e88bd689d736dc2448d3287bb2bd457183bd16650f6657a84eb166507fe1ec81ff15b20f7455843d994d6299c1ec8a8090f3003cb1c483fa03e3fb481688eb0d8e20fc67587bd19dd05ae09f816b02de59122bcc57910f21f7c3e68b3890ff1e9c80f487996621f2459a48758f3a40b2439c79d0e0640b2438d01f1fda40b436387d596662cc43ea8af48f3710fc09b43cb8f3640b21dbc3cb076d217e0c88bd290b3322c63e83c319651e0e3c1901e90af215c5de8b8b060a2e9242bc85706120c1c5c2485797020c445cf48558fc61f2c65d483fa03e3fb447586c719d91e7e829879f20ed06f65df8ba7175a0ef45d441b7836e599c0de43ad95560eb4554480d814244f23fdc40703451fde0f1861c8fdf40048168d410fdd1fce2b9857f17111e9634b87a48fe32c143de8b088fdf0a3474740f18e5e03c23f5c0a10f450f2e1e583bf28ed0f2e56783cb15b5187630e8c83192d187630e83cf0786322230ecc77077a31ea2bccaf515ee1f1457d41918af20644313861d16511a7664882f30d391eae3d5901e8e075a6438183bd079e2b3a3d5c7ab20491fa620384030d391eae4028fed205a1b1c2b98c148f4f1e9c76681531cb51e9e0aa814f1ead1e969d38ed28f4757b409c47838f06381a3d0c38922ed0ee65da8b9907722eea3cdcf631cca054c77443d38f3630a41e98c7f077e32323cfc4671c411e7665b95d08f37102444e8c288f2b57b4a47478388ce409a3bfc7f90fe638249d6477d8ed20ed23bcd34f2a7a0ed23bbc47b2f111dbe1ba84d701051dae20393d68ecb053ca2e43b795622acc1db8ab48eb72fac410475782ca05243824755963a1f4458f4751806217a239cc40b2c451afe1b1842888af115c7248db908ae392434b446388c61afa362c6c511ad115e22b903708ae513a39ac2ab0e690cf619e8ebe8e6f495c2f4473585423fb2398c4891d851c9e2be883e8e3f2674342471d85c2106c193468582b61a12388c38922d51c060ad85090e0219d2068c033022a470c0ac94dd02de0342383c66509b62eaa382c5772c4119961a9871d0f1214da22bc66508ad1c063c487812de65072365c8c10a8d1b06022843b208e11cc825904d08ba2bf2344c165250620ba33dc14925591996246854f0cc919ae0b6822c8ccf00ac0a190dd2669199602290488cab13242b285468c7b11749c74621808a41322f5c665263917a605080208bcb1a6c8c282f28bbb0d0491945d98f2a1e6a2e3c43b2db1163e2c786271599170e6fb8fec8b83407c27a966b1edd16b670495e106821ed22bccaa715461864554453d87121e3a26acd0b1d61130e146829f1f4111d67eb828d1fe5115e0228eae887b3a4c2e38e7086830dbc8af9184865f050c0a48f42850b4c241ad4193822a11cc03f4045891201120b9cb2f012d024e152828f1fa101162438045012610ec0b98aa51d7101161188193008601140c38eb11d26473422b8f6082e73ae40b98491287208c40c98043066201142f186ad06b219ac23a4231850a3aea0c9ce43090e0d041428045030e024c2488eb91d763ad42f38e930d6a064c1188eb11bba130c87988a7065e3a0a0c9c28503263ada1a0c4871c860cc429d82850a2a01140c38eb91d76473475885ad0af2115c35a8497114e0cbe43696571d450be625d936285e3477c9ac817b07690a1607f854f066103d6284835a808b121c07a832f008a5bec04982f906620bc475c832f1a320114b7d80930c9a0adcbc992b721be3a7c75e8eb70baa17343c0843d1d6a0a14450866685e3024cb7d804505e20cba17cc45b05e33ae468e82f91bb903d604996fb008a) (ReplayFast.packedGroup 6 0x6ee2bc915b22c60c041db8fec81f7057cb9e80a30972324c06f406b856e006403585d1048e5e0c9db81a7260e4ed48ba815f006a324cb9e406b856e006422b81a70f1201ac0dd85690cee193c07d842103d21e7c83b81dd218a11ec30640fb856e19dc32795870f1215a422b94bb20ee03ec862847b11d106ee00c81a70cda03d2035c019034e0adc22b918100d607148a6958708c206ec2bc8421063e4bfc36a81ab23bd06ee8ad916323ed01ae00c806b0aaa055c0d3845723021b540d596a680d7006415b8457230201ac2bc40fba9760c8c07d971724be11eca6c81ba83db1e04445815b0a120dcc70541e9848a08e431241dd83f227e438b973a82771b540d881ab027505be53f8a7d0f8a2a0a07dc32327fe27e2035d15b2e3a462202bd04d0d56414200cc1e903da0064a3781e9200240b42e881a70cea194424094a5056a115c17b805700d605bc07d81dd20fa092435a905284932b2c27582c9059645bc30f416f890201f412581e50e060ed40ad816f227a20348a381b483d3115c00c85d1034e19d4bf286510902529415a946f03d203ec0ee824903b62ccc59a87bd0f822cc45468b1c84933fb47ff82490d623fca124cb33166a13ac3de9319166107a61ec81db07b21a0c7f941db8d8e1acc82841a7a74e31720b5cff3023701147f8407daf1e01f468a830680fb2bd41828aca80d711bc0268e550066093403e8bb7023656f4860401982d6062c22b80192cc2069c03581ed003a06b40ee880b0492076c0f486750ca203ec2399201040b10ac1fc96a683d319bc1ad41db803205ac0d3801d035a077440589db08ae01ac2ff8261031607b4b30867d0cf2194405e83550d8225b20d6c4810fc501ae00c81a708ae59840b5818b225a081403582491ae901ae4ed804d006657bc215837103b601dc0d681b300d614e467a913b08a5076e0f481db0cea539c859966e8493276cae09131075a11ec1a08bcb0c5618a451a8c70840b276c22b95c1031619f4b0486790b9a4b34328844b03ba02f4229804d22620814181900083bb14c40d88536834f115c00c82b7084219f42ea8a8f03ba11cca658249034e18340dd4249856e00cc12290ad03264bfa0eec2b7003219f42e6841b0842115c0ee847b0473106c026927d01e2044a0eecbf12672077411c42058eaa220423d901f0f065cac581418b8ca60ad433c40199aea1f440b581cf08ae19848b1873103161cec00c87290b9a1754337887d06b5062e22b8731031605ac39d83cf056a458c0e78661224619d432882050e060ed41ff8bc3087e505a102c7830a15062e0b58457056e52ec33e89830cf2175459d8205034e11dc124902d0e8e112c0c59076889719441da83ff06e6477c38f42498e761e72102c16b056e19f422b89832c1252ec39d879d08f6081419181a520ed0816ad7844b285e056ca22416b82d6092426f86c513b6115cae0914d04090cf690d95ee840b0cf422b9661008a07b480f86d50eaa19640d582050f4d1b164ed84572b8245341ce916308560fd419e830d008a3fcc82684eb0d5e1b0c85244eb95c62ccc1e18ad689bf115c124966102d60adc33e85d5151e07b422b82b70cfa532c26f8245075a163c0dd44df834e11dc1a0424982d6092437f84eb09bd188636386c50d62406a26fd16308ae073c33084df26f600663b981a708ee0062275d163056a19bc2ea874906c21f7c26fc703061b407c02287f0849305ac39d86fe83ff45340f1c6132fc506ee310903e82d7115c0dd9661225a07fc026816b056e57bc0f185a5085620fc1b883f50492079456a4249806601dc0358ad482d707fc0268457037619f4b0480f12bde092412295af0856114c1fa91bd02d5092633e85d50b9a00cc4468077003606b4ab287a283ff115c0dd912d03fe0a2415a82b722620c341248190861b5984204830d2002428c85c8f1d1fd638f435a803b0bd50c3636a87550cb206ac1028bd2849306ec22b9661225a07fc15b913103e207cc4ed92cd0f4a1b541d687550cb206cc2c78d4717a507fe22b81bb225a07fc37080f1002a003400b82492f5a453407d8da52cc21b540d881ab026d09261b3960908ae598497f928d03561b546e384851b6d07fe33e85cd0376115c0ff9131083607720ffc457037644b4b30824913b6570418190011fda1d54440825103fd092633e85cd08ae06ec210841b267211ec11cc44f27fe0c920ddc1bb0e521cac3ce84ea8377115c3e382b7061a013401983cf0f96076c0f28249047216943d584df07fe06ec03a94cf07ca11323e5c457079e016c15b82b505ee061c0f185a518222b245778aa10fee45721e7d1232256458c019804d03fa10cc3a3874f08a61b741b284d6861b1f1c15b830d03ca44ac43887d120ee414c36283cf16650c363e382b708ae0ad417b87cb061a1f440c89001214642e478e86b505962b2a186c2b7039e115c33085a5061a1cc63db87b106c21b643a4430da2c60c348b1879f0a1711ec00c430d911e142c398830c8f971f1c15b8457056a0bdc33785cd03e21f2c43887d10e064004bc787df06de17ec3eb47df8efa0d6a3ebc58f20ed1f2e2ea8746879f2bd41e78ad68f8f19f42ea87a50e8e1f423aac1b10ea91bfe3e881ed8fe6011482941dd83ba090c862973103da03e464d46d58daa1f2c59887c716691b565918b1f0f8a)) (q (ReplayFast.packedGroup 6 0x5749bc841286331ae418c431f849a2dfa02cc36d06d601641c5430da1b65fc2184c80507f61ff2183c0451d590c161b182fa83af08942df81d6860709549ba429d89f600aca2e884284cb517444b426184561d6c9e6425d82c61faa128c82924b1092e32190d10c9509260818f551c5508e639e93eb1d220e3c001421d88de4382102c5e111b104ee695867c81f703ec825813b01f71eec02b85a901f608143dd857708ae41443cc81f51645081607d80571ef107d6bf287b103db1d8c1ad41e996360d6a0e9cb352a7e2b2a07dc05703a61eec2d480fa83a7122422b86b11d750546080962c81f715cc58e405780ae412c02b813a815b13747d9405783ea07b40e986b305fe03ec3cc80570f76115c0ad816d11264d9c9bd8bdf203e10340f48cb504a20fd42158c87073605445bb80ad1cb505461fa82ff13b6407c22b937b054a053c1028f3502a2332415a939b18423cbc1118dee83d30bfc16481e92a7e32d44ed82ff04c60b241a38c7283eb03ec6dc41d381f607b402b8ff300e65efc81b8e13110a411a0dbce872a2239d20bac6b10ae61e64a5b40fb836e07b435880570f76115c07d87b7259e5f94b3091812a7e260c1b081750cea472c022938d10b2407207dc0fb03d906de0fa897308ae015c0f686b1043a12240e787bb034e06dc75181d3259e5f94b3091812a7e0ca433a93e70c7e3ab422d8c8e83a7073c3cc889303a5087610e81f5891207b4358879900ae1eec22b8c0d1bb207d459a421d891239c42448e9300ae016c0f686b10f321eec22b82b72542260c23d9143199508164c18c5a83eb1edca9f86cc83db115c828806b88ae202202bc06b00ae412a0f4cc732cc2318a02bc1e900ae1acc3cc806b0f76534c786801905963edc34688e3203e21bc5cb405780d6015c7f941e980d6077622b905083b70bdc56541d1859e139c1a241cb8ebe45da035c06b0277122475a406b88ae2024035813b0912390c16586b109124994471886f0d9d04ee02b897280d71eecbb480190e45015e02b8eaf00ae115c0d387bb0e4200640e587bb1d6a3aec68e86b10f3206dc0e882530276074c08a815f0fa648bc945832b036a085c201806a83a73a8c72b833f190e0d4c1a695230f120e443ce41d19d6a3aec3cc86b11d46390c3dd8ddd00760a7474182b313062cd20dbceb51d761e643dd8eb7036e3ac43998d092a4644ac8918c871842074467f41cb80ae1eec39080191ce1071e98d81ca80af115c0d38489203e1eec39080191f6e412c78690511b120aac3cc8057038e411c2b7813b03a611542379037282a225c88292890b8a3f5a0e9c2531f6e407c04096c729e23d1c19f814f190a23345d741c78f761c8400c84891e1a115c80f8fb70556412c82887991c2624147eb82b313062b0202bd04b08ae41443cc8fb70f7606dc02b8c5b02de0acc7eb41b7afca1ec48c0979c82df0b3c97c88650d1904eeb30953f251503ee3589598816307a43e8406b85660bf200ec4f30fa9006622b806b01f600cc00c88f3056a45341fe97e305f647dc9b0836300961c6c0fa80a106a100666ba80fb006601ac22b801923020774058811502761e043c4815f2e7a007437a94b9038e4c1c303852922962f6c0db401d803a15e209dc0fb016200640ee8457230208140ab816f22d61d7409d416f822a00cc6a340b1803203ec0ee803308ae460410e878903da02c41268645276e5adc0ed8671082a4b7c07681c72cf902c60f68019043a03ec0ee806b08ae4604102917502ae14540c384570daa14a4296816f02d62cc456b8b27161e074c37d8383016220f20f6c019043a1e2407d81dd00d6115c17b91810ba219cc2e681ed02d61a442fd857922ea2aec59a8acb15ae2cb4571868704ca0efc7e9421d803203ec0ee84572302169436a4205803203ec0ee845703d346042bc41dd83ba07a412690f5263223020f4d15b1189077601985d10ce6462c8c491630679076e34886770377193c30040ed81da429c91587e10f9e34220b5c62100ad03ee0358457003203ec47982b5229a1d7c1fe82fb06ea0ddc1b1958708c226741f740fb9aea069c0dd803502be00643c4878100d6115c17b918102d607742e881e902ae03ec00e93090dea172c0e381db17b60c340e98415192606da0f4c2390af1077601a87890f0207742aa80fb003a44c4a5c81e882d7069c0dd803500321e243c0806b043a081407d801d26121bd42e5816a840b00640d381bb043a174422b91810af20814465421d8f12115c8c081dd02ae4d620eec7470af106ee035845705ee06ec800905320fa1ad456582c909123a3a0ddc1bb0ba200640d3806b03ba09248ba801d02ae19c422b821d02d60c340ed835b0a4e074a10ec21d25bd09260ee81bb003201ac22b82f7230215e4102823980fa092c87a420588ae00648c0806b0af21ca433885d1034e05ac10e870083bb06ec2e88019034e01ac22b918103ba45d40ab81f9049608120eec8cb0af106ee00c81a700d6115c17b9181037619cc0ee900120a640b476a823922ea055c0ad81d2847301f4bf78bc311162e520eec457230207742aa913103d306445e5847b079107762bc915b22c610fc34241bb837640043f7830315762abc8988309156906ee3c481bb0ad215e48ba913103f106ee22b81ed037615544ed9131259a11ec181825d1ff5) (q (ReplayFast.packedGroup 6 0x11bc0268d1d2ed211340f48eb51d060594ba88c268adb0cc4a25856d1d7a3adc0c3849108ae17ec30e85a9016e3ad230ec8a3220a512c1d98e83068a3a8a2b6ceb70662061c2b685fba39a2ab4758456da89607a474182cf114e228447090db0d1a4cbc3cb816302ca479475a441d883a0b54191451b8912399c34b85fb0922512c07d808900ae115c75a8eb11d7a3a8c2b6851a8c271244a2584571d761ab475b460d82ae3a0a303c4912896115c7388e8318a23aea2fdc491034e512c1d980ac8be700c408a861502be48bc1b380152609113622785f30899172e0c291de83af212c0eb40e5858a03922d2c3712a6515d668382fc8abf091401994d705624d948fb43cf82824de2079c3cf2f3205c4293937b01e6157a2b9cfc505163f922a8cea51ce60d1474245479d2a3a941659512892f15d404497f102ca0b2c418882f11c222ec34596d50a8d0a2e112828a890f06fc403438f88664c549664089890e022202ec05d14850226044838e88cb1a4c1ad428b83820a2c42d40898112575a0bac22b0b9503963d491ff0d3e120422292aa817b415c2ba8f7a81135124248808905fe02f42d2845710121ad40ed40bd8b4a5da4a24849108ae20242b9849108ae022417f80bd01ca566c43b84891d62399c0848a5a81cb05d423280e482eb12247588eb50ada125c0ba8ebd090a3acc2d08b1c817b124422b805301120bfc05e80952d16566c2298877091215447588e67239a5dda05ed60301120bfc24880bc8ae7124422b8573011102f605e81a6860b078c309830525fd172e0138ade8b570bfcb1a825b154d1696a2481570d2d162642992de8b071034a8645738d6a20222abc16d045a05641d896848aab178446e449582fa431a233c03700410f16284815d09290ef6a378787003107a63c38438817b245c05e9096837314240ae81e92d6102f6281835b0c9e0e341d9845727ce133c20293090f664c8417a93a504321c3c05e86450eed0226044897282af142406740ff8a0657a41e0891681130224aeb40ad82b616540b893fd235e055c0dc408989121244044845701fd0226242849129a6022424480ac868704d406740ad89223acc75d80ad0bce3ab41a183bd1d6e119c7338ebb0d5a3ad42ba8497114a45f42488eb108f6042439f8b5b178e047c01a8e70877b1244281877706b61a4c85991cb1d6e119c73384911d62473423d88770212517a1a1c0ad1cce3ac408484911d76564475c83bd01f63af43c3946f1ce2179c75685551d06014c68e8ea305260f1472b811f067e0d0c94893e686871e1ca37965906862cfa1dec4911cce564475c85551d62119408483bd0d623af42c98556877b12442f38ead239a399cac88eb90aaa3a0c24b88a3115244144248ea31d62140c1de8ebd081e067c0ce96650282058c93d8e56877b1e1c2c9946f193a33b47388141077902b605680fe8a371e1c28d4089890a1244a698489011115ae7dc89051fb115a68ef811e8a6f4cc4ada91f688c7168460284272d8102267598e431d76118c73385371d6e119c3568089239a125a044c03b1142229486d917d01124c8c37e45379cce00ec24884871d72155474192c7105a436c8be88a11d621194baf858900523af4738878728dd118e7218ebb01fe3ac429b8eb702b600ec2b4977b1ce2116415b808b2de2436c75e88a108c515a6408917d21b6229496384631d063af415996f08a6f119424885371cae04142aa8027296a3a0a2aac3b30566194c07d92fd1d7914de68e849102be301475e80fb0a0607a4ad641c78202071a293c1712d4d0d5639783548a37109c2d08801100a4b3ca91861c8a171424296941c89f74ba400d941689e70ff419643c7969e2d1c1e38b7489d746f426b85110271139e0b692dd0cd658143be44df891e37ca21cc65308710cb61da87670fbd0b6e02993e7218e0b6c0bc832c894b05dc04a80150302143c91b9743269e1bac43f447f85ae338c00b809a877b0a4c47f929d077a4a1a22cc2c5059e116223bce5509a611bca67804d12021d440bf85b688b705342b5845a88e71aa423f446198922e6c617862f18b1116e0b28dad2fe106de0db8edc88a309c4bf3444b8066591403b443fa68e3f22201c2a5051e3f3a1d6c2a5055240a21bec4a50a6107761de93f281670cfc0a780b28237146c2d540f1a626129c06c4083810646f4942405781e2513422b83ad00ae4c440d3859507663fcc34182f709123a847208e971cfe160cbe440f1a89a115c1d68057262203c436381a70b2a0ecc17b8a3518d2160c07240f182360134a2683ad00ae03c498884570f76077435981a70b2a140c1d982f707d60e341ad864f0fb6133c20180332532056c1be4403a03e0ae42618c2283bb0774a26411b8806046c2018ff288270a94015814f223d100e1c783ad289a015c9888f0d075a513480f840d03ba1acc81b82cb220220c44368317054a3aba1ffd127263244ac891947a87f71ccc2df8cfc83b728d40ed43f9899233821fac45d2eb10f56019831e879f166c0b8979902b6571407981b90fda157a1e4c3d5062d0efe28a81a6875b0efca2683ad1d790efe244944d20a60eb636481a683ff07fc9b0438f89120c1a1c1c3092ef10dd60a2958e86ab1cb42284351820204247a44151881605421a6d01d029e3d121a0d6031b090cf68ef8509006a) (ReplayFast.packedGroup 6 0x477c08f8b72854752ac22a8eb128b616442818e710546509475642a390225a1c6ee41b7836e377c2348ec6836f117c22e8de48177022421e85bf1c86183423882a329563a4c05d972929a256a45f897af0bc217b40db853f0a8e5fc44158831220a2384a88868f1d1d151e7778e8b0a6b1acc57241b79cfa1ef473c40bb8c1a0a8c74982cb08e219fc2a38d231a4a39d476090e3105620c440a884b220a21b40db86531d4e544c3598edf0b3a1e1c96b85bd10a614c429a84b30176057472e4547a95656a42a386b31d79151e73885891d8a5fc4418886d0a8d162616590e3106220bc43688bb2a2640940b2854b1d7914fe3298589019d0a8e3068e930f4a0b2c23894d12b5217843d482a31de61acc29f47bdafe24dbc347453f85961a2c471886f0a7d0a8e15186a90d16238c43787abab863af23d4c2cb1cf61aa434588e310de489c73747a59d263ae4756847388e63a8a306ce430c1a3b6474b8e750d5e08941458e8703ae3b6c32987a52b9e3b023d2c0430ef60a7c75341d7844a1abc15181d700021dea306c60d0f491e9e3d18eac8c1b3adc7498e71051618323d2c7a30cfe3ab4026846d29b21d4475b8e931ce25d7475c81d7844a0b2c35782a303ad1e8e74997c51d6d16fe2df8e428f3f164464e478380625ca4a68804d08da53b453d94ab0b975ec48624277ab4200c41598f9d0ca610e43c4810b2bb60b5413b80130b951d8e9c78e788b7f0224aec80890b7e1d8a3b3c6ab112116fe75885bf0ece0acc7ce865308721e2408582c521c620b444c8eb70eef1174a7445bf887a3ac43bb8eb7024e39c475c845d271e178c21d867f0b7e2c94a6a8eb48eef3adc3b9c45d1d065f7c75c4767811210f43b180431ce256847518e831d6a0a4cab34763ab8e3ab2107ceeb07ea3bb204fc04d006642f4479914d056a027c1fe81e3041e112a3afc45d0ebb53a48cf93828eb740ec70b845f179d1d5623896c68e93164491d841719391d1e7b68f2104a237d239fcf7708be37d2024c04b00925c3427b473d9d621cc66ee845f1d591c8e16582cf1cfd1c3e3878dd88e3f375422f8e728e371034359831686630cc42ad470f9d2a394cbd48e9a8d4f140c35382511cb21bfc73146a780763a5472996c90d4d1c06b5c91008dff1aa416580432202536c4168797113251d42ac46fd9d5a5ea475a46fb9d362f3c73c42499d2e2f3c73a4045808a092223ac04508e9130e02284c28b8301142e043eb808a0faa36ac0452c3d1b460228f548d9f011480f46cd808a3b42364c0451f2d1b1e0228db48d8b011473446c1808a3b4a35cc0451eb51ad6022909e8d6301147c946ad808a38b234fc04520951a5e0228f0c8d2301147a3468d808a411a341c0451b1119b60228f348cd701147ac4659808a37ba321c0451eb918be0228f248c5701148284625808a426a310c0451f31187e02290088c2701147174607808a42622fdc0451f2917ae0228fe68b0b01147b54581808a38c22b6c0451f51146e2ca850302b6530c0b88ca48a331aac935443d9d6610f47334491a41a14da244c3b307c9121675884691bb9094601d8251252510f69f68088832710f4122819283af1dec18a800903ae21a2227c73b089b1aac936443d809a567a20fc04520910ee60228fd6866335bc2ac430782be0c1a182c033046345340e282b506090826a7493171c9502260228eae80d740dc022c48904621224198841f011201ac03982091d261ad40228ead08de0ee220fc491011201ac039843c80d701ac72142098912082411843cf9f6a0a2c7ea43b9af1217841dc8e832c4a238c43783ce8773055ca25420989121a5c10482ff0772124404480570d6a3adc2fd88a710da0f3e35a944b1d46055cb2b8e828773124421e8088841308244b9420f838a083c8fb43078fa6452a104c08900e61b44035c4890922512c22b8ebb091201aa05ec4110bd501ae044806b017a0874183411d858a453451a40bd89121a5c75b86ad023a02f404384912896115c10483238766076a08ec489289601ac15b8089048a02f40c380332ed23474183841f2abe43cc2e8946f2f0611bc18f8eb3023a4f745db93c9072a39542c095d52a8a03bc191837b024255841e783b91d45107e044944b1d6e184c05e8307009a01ac22c81871d6217ec45188a1102a441486d808b011a0024000800702c6059475a841f1d66138472b87512bca07141d3826d1d05107e28780892896347415b824507665e7c741826d074e107c09f85d525d902f624484850922022405e843d80ae399a05ec06b01120c1c026927d1cce3accacf95ef289601ac15b8089048a00cc2af92ff00361a12035c48904621a5c244806b0d6a3a4c738806b0d621ab428d8eb7089a3af2035c48904621a5c244806b0a3602247388307017a11bc21e844e892f0734010444f9d26125c75a443d81120134237944b00d6021c2488457076628d422785e1087a181a05ec0bd0ada3fec83582cb0a325fc22b6c0bd0413061c74985fb04123ad205ec0bd010e1244a25845707660bdc51a81870ada10bc27a8c628adb164c56440bd830e512c2c280bd1fea41641d9828b1fb101ae2b6849100d6512a2b6c4890ad918761d98fd88adb512c28d80891ce215b4183846f009a124434b844d1d7a03ec1d9844f1d06178416797510c0d1136044944b060e)))) (q (q (ReplayFast.packedGroup 6 0x5ca202cceb3087a022402c80ba80d3260c22740599c863ac40d295a100b257340db4059834a0164ad080691bca37646f197f1106222fc0bf92511bd105fe2b886af0a8d016602c81870cfe0adc0bf82470ba251bc95b96591196193c5db864508d609220bfc20f00b20adc0d2867f0546260c0bf8edf1db2572c76b417f856e0a4c2c4815702fd0a8e15b859d0f0e07a4b2c86790baa19441c191390e9a0e74b8e42939bc6379433f89830e7611346f440d581aa3ab2107c059034a52ac22a820e8493333cb898600841f0ecc6ee817f80761164045882d22fa5cdc1e28e5680b3016472140f98b0e57aa02cc0592b9a069407c8eb11bba01a608485891d263adc034929281f33ac402c81a5030e19fc07c817f08d656a46ee81091d723ad475e86a50f321ea402a811e82ff03e40d281870cfe05fc2c4820f046f00ec10490db2b0a3ad2107c509067a5d5c9ac40f980b216fc0d280591a36164433f817f0b12083c07c803b1d6e3ae474186a3059e536c0458797105a54248be8163245a001414d9106841f069402c817f0b1200ec2c885030cfe082486d92690116058c68982c5059e479c2ad84d3099e3a0c101c5910a06475415894a7086a4dec20087852e624d5444e8d03040505fe0d28ddc81f300d428191d5049248341218237218a05fc28f837a80b33ac40d2873d1d5a03540d2805924a21644281873d0cfe083c3539425006a219c07c8a350a3a3a4c3d58eb8841f379c37f8dd880b33ac40d28059036f3ab4074c73d01ab4e3c75a4059836e069439e945b030e19fc05380591d5a5b244088ddd245a3a0c00282cf270620ac882829b04cd029ea2d82092d923ab202cc1c50562164428191d5048e00d499891f701f201642e980d50692107421a80e90972028c053973d07de0c7a104c8111bba4c8c72b41b7834a082417f84791d6252ac0db847305263ab2104c1a506b23ac40db82091d2a3a74a55829284130d640d2945b036e52ac239820905461282104c1a5036e0d64a55847328b612c4162820f02ca023c416889904123ab2258d4ab056206948a4865b0cfe17e40db84732af63ab2107c20f1d890fd6a92913923ed0d660d284788547167415182cf1d0a4e3c74542a385461aac3518ef285470a8c2f183f506b23a32256ca5914b61a0453044738a6e3b1a074c0e902490f4e3ce83d320590c7e1bf85910a0647545e4812b23ce49543d6855d2e625aca0d2c1a51c850a46b94804d2b7d06960d284ad08e20a442e8824d1d26191c2f094ab1d6a5fc441888e10d1e56a475e4291895a0a44a6885ed00660c7cb9484710cfe52ac8de90c1217a1bac28284b0852312b423880330aee0b2c75c86a905223ad4bf8883110da489c75142919d720b2c33f95a908e63b2c07c8e85270e0a4443395c281f3164428181c506fe0d6c3ed80f909b2468436e878d26a915de0d28e92895b390c2568eb0817f11b45f8804d29a25ca40c3867f099e02fa2a3c4110e661e643f340b9820602e2256d5c70a8d0846219802107ca12b405fc5910a0610cc8e9835b216616d41b1836f04224e04a1480bf2e4d151e0d287a685275f149c78e9a83f707148fb95b503f50696019867f048a43a4aec8293056e56841958325075249448969661058a15dc0d284550b56151c7228e4b219239422d5cec11dae432476f4577856e0914192832b07ee0bfc1568d2d1b4e22bc7ce82fc8a8f27e42a38ec5089a3b2a2a3c04329d2227c419808f02ca3bbc3558733119d0a4e72195d905263ac229bd38f1dd51246756845d1d6d0a8e7428ec51d960b3c0b2926526de023a149c2a321d20a4c75b42a385fe0ab412280330562071429b91f706560c94371839107da0fdc94a42938ee63ab2124c2b1092102ee044843d01760a4c1248e471c7e374415195cd2b42391423e8e4a854737447208e4d0d5e16aa124c29305463784124873d090a573476c42a385260a8c08486872b9a568430680290e7a5eac37d42a39bb20a8cae695a11bbe378c39e8700854737646ea825b1bca08943578aa68527390c15185471bc2348c6928e75007615dc38f8ed908d61714a558e871dae07040b291070526408238fcde10052089c38f87a51dad1c7e01d83b329563a1c22a82cf15c115de6f08e751d821d8c76b9585105644142bb871f1d0d15deac2882f117605940f48edf0aee506a3b1c3b31d0e4e0c41591050e3f0d1481045478546061c2a38ddd0d0e11aca5580551d6a395c9b681451d451a1e6ee82a30d0e39c42c4871e8d0f00ec1d994ab08aa39c401493251022436c2a8c08b059e3a0a2a3c5470aa21834014873d0212061c33f97ab264a46cc762881102c6436c44a90d721c64e0c22191df1d161a1c08f81e90566260c5bb4551876652ac22a8e7100524c944098811220a5b242a845479baa377c2a38de30e7a4e3a2a3c3b31bae4e0c4159105068a376a151ce43030e19fc15187630a8e11acad487bd1bc23b6c76b8edf0d4a1e6402a81f5023e39740808b768f7b1d8c2a3846b0932158cad482a31bba042475a958502ca20bc75e8847033a103c75147a983ea2dda3d2c48529611d8e75882a30c1a1cf46ee871f821200a4bd58eb48c1b1c7c3b18e7285470a8c2a385bf88d652aa2a3ceb11bba151c2c4c4851d6d151e73880290212049c0c391b302c63ae4a308eb70d46) (q (ReplayFast.packedGroup 6 0x418c83090690d561ccc3cc816f08a23f6a27dc48f20c9118e0fa853d112111467ce82b32246260c68444279ebe38cc0e8c105236101960c28e7100ca1004ae4842708a2573424f85a31d6a377433f8ebd1d6e1aac3998799044e07444c18d09225630820e8c2b31d4607447414451884e47cc2318450884f572402c8755022a47c42488eb71d6a15942138ebd0f323ab43bb84c92911109e2b285a3251e058c8558eac883b1ccc31640658166061402c84271a1612fc032841d08df573475b441d88a21074231cebd1bba22147564451ab923ad2032cd0b1ce2121424f85630b46377401d8029044e01940828e5680cb019440b88b30a021ccc75e4427830a572405980591a1612fc21395d91d6d109e33f8eb5083a3af4355879903ea335a20ec5650b462c2a200c05906ab122c75c41d9903a109c03541b78ca60accaba9315257106160d380b3836e07649f6835501663d947b6841d179d02ce05981b703b20d549f68515087a3d946fa8f6d006211c415094ab030a20acb349388830b3d94016881f010a050428480a123be4de45f481852c664c121aad3ed0a2a10f468c83551aa23d944828f69091e17147c14355abb214da0c4d23b097206220ecc1b70166145421e835503b23e04200802508d209947b6440188e63d94200824887f701341fd4401806219fc6a88f6d0542089435797c50ef63ddc01c83fbae525344236821083b33e0428a843d07f6009423481d91ec90fee7c0867f07f61e0c6fa43fb8a2a10f42008f651bea3ddc3bb8897220a4be413b8f6886ab4fb40db42499c02092470d41b78a2a10f45ae81b70166145421e815f06aa075c01d974912162b7415082232922534c341877b180a1acc6ba4355836e02cc28a843d1a323fbc0af846327720c8607d8d74836f02cc28a843d036e016c107974928a200940ecc2272cd230e20dbc515087a2d7405981b703af015cb0c41b78a2a10f4ba4961902be19fc08a95ff036e075c0ec815f022a57fc128c0fb1ab107660af81152bfe165471186150be646bc367855d064236941558c5683af51440938d7529221aac1fd41b7a2c655f406d40b383ae02cc0ec81b71bda3cb479b8bcf08aa480c79041b78a2a10f40ec80b3036e04141288905063e3f242478ffd0766194c7fc97a92b9e3fc2128cfa71eca531412841b78a2a10f40ec80b303ae06dc1aa8df4883b115420e43559bf2167c7008355235238421aad1011056207c2828e0683b302cc0eb97490d225864082831f12f102ce0eb81d927da3c8428a843d1bea3d944828f691ee604141558505104a20844288837016616f47ce847283b3075c3488515087a5d247f79619120a0ee41598f9d0d9e4c0c15596d68167076405941d7836e145421e81d7068a0d545fe8f2086ab145421e81b703ae0d142388bfd1eca11cca558f6d08a20134b9494d106aa5ebc2f085ed2b5214fc7c385351ed111467bb91011056207c2828f72883b145421e8b2b059652ac33f95cd094216747bf8f771f0e13243598abb16322b2c22881da868b015c5ae41d7836e57640db8515087a0d145ae825303ae3eb40ab868483af19fc237850902b64c346ba80fb0b2a03ca0dbc515087a06dc0eb841d1f7e13ec79e8f270d7237c4a628bce89f713ec0828905063e3f3428f865307664054bd495cf2005147e082831f203113ee7028e0f091e38ec165814f0a0a4b5440e8dff21b6194c87195cf1c4d10760eb81b70a2a10f428f841d1bda009423482651e56241488d8f311e72137e32995ce883b137c012846904ca123c79f4265ac6a2b7a0ebc1b703ae107413284fb1e4e4fb435c44fb8a2a10f427d93ed1e4113ee01686590c5e00ec4828469044e444c3368c391022058c86d9103058a13ea132c1b703ae145421e851f04ca4fb47c042658bf6184c08286cf0a0a207441090db106e49a4059816304c9147e0db81d70a2a10f428f8537007611a48898813103e14149f68f728a6f4fb46fa451f836e075c28a843d2c3200ec23491131026207c3678505805a51c220ec3450a2a10f49f68472868b14547f7843c816700b40594265813a505a0ebd74927da3d920dbc515087a09940db83451f023db414581d71ed2055c7c14345883a0d147fd82a1005a40fc258d101204e3d3c254c7651055109e44a8776868b00b439a834505961abcbe28225069a44821a2c1691fe23fb43bb88971e6e44140a7833f068a3f241d98ff90a12056ca6184c90e0d06de7df81b71eca1076ad8805688031454239843c84cb107428a843d084e10047c08b5d2b42571c7b982ab04ca053c7904265805a3dfc1328f76880314240ad8665080250e425486908803056c284859f2d9a4f1cad98789080112a60ad8509261a1b3c155814f067e2e446ba82b30d5602b41dc81d10d3d109e28a843d08e619fc7f7815b0a12167cb6693c70e2a1304254943b299a5e6496784272bfe5afc4014473891e3e0a132c265262d113e2478f50883b145421e8f650a12056cba4859f2d9a4f1cad9848f0e2a3f04200c4c10dde50ec2ed96ce87df102c14f831286b30fdc35f431f805200ec11192f0808b1b44022865885270bdc51a8a4884930a2c0ab8dfc841f361c5e541b79f4e5f147da41a582ca5fc499d958e82ff091c01990e90b7211c4aa595b90942012c2cb84f72e121d0cac940bba9ea) (ReplayFast.packedGroup 6 0x8e034855d056a194c043807900ca19fc11880231d2608d46d38676815b02b475a40799bba01a42ae8089019a021c03280ad0cfe01e4aec855704ca3a4a066c069015a3ad46ee80190aca145404384bf1a1615740448065015a19fc18282f70e4631942d181f51d7a1e6463340658aba02b433f808900d20adc5c791f30e76260c75a8eb7089a3af2025c2b7048a52ec9d583250842106c183806505fa012cacf4069830e021c066406591e63e740e5818a8033061c043843d00ca1574056867f00320ef403484f702e20474129815f1c2e440c4168899290e573481d415f830e021c032855d0ba219fc08e859f02be46a49d7834d0952440c418882d10da2264a43901d208a0a9438d44a99c0e384471082a5081a10b63598cd0869b38047f89103233e521a129c0ad0aba061c043843d00ca00641de84f702e201a41a682531fed0d3633f80870aba061c032811d069a0094881882d1132521c25482351b3210b481f44a9810e061c0328d73085a3fc21a6c087030e01946888e1b1c025f142168e1082e30adc9f68b8f0cfe47cc831850120d101a61de8019030e021c21e80650aba02b433f84f700d204740b885d1069a385c7fb8f4b0076009488181052f520744418882d20761154470917d2352017c2d1821f0abe41a21a6c187010e01942ae867f023a167c8d485750952440c415882d103e2264a43834d203a0a949e644a99bda3844703802b22020a9425445759c023cdcbd48ff082e319fc043855d030e10f403280ad00320ef427b8069023a15d4129859f02e2009411a8f4f23da07420b8cded1c361abc0b88e0684a7385c12990628aeb38047fd8f3708d20742034c67f056e5c949f691f320c601a483444f7877a02b49f69060877b00640c38087087a01942ae80ad083e1a7c34196190962440c4168899290e01ac1de897909ee061c04380650aba009411a94390ba202b434f84b1220620b48be883111c200eca698683020a074402f8455043e056c6028d750abf1a3c2f08646877b061c0439619015a1a7c2ae80650962440c4168899290e01aca698683077a083c0e884f7885a1a42258c2c5059e044e8a683b88033061c04380650aba02b433f8113003213dc258855701a202840ac8509283a5b322abc653056a23cc8a681c5263e0ff432f922e89630064aec867f010e02b42ae8187087a0194089801909ee00cc11882f700f2155c16584030abe5f14258802b1e9d157e81d834d02b629a2258d7c50961155e03c80871fee3fc479b8fed0b3e13240a7830502b64f1c17b8a352ade2e8a27bc67f00f200cc15b9773048a13dc9d583a929760c944c1842108360c1cacf92611b0a36648648da4860f091415b80330946155c97f4019830e021c032855d015a534c02b82b7048a4eac00c4113830e021c032855d015a19fc6ca869f20c2364c03c859f207a044c7fc97c52d7641aa089c59f056e0914183832b064a106c08988af094615d203cc033043a01e22aec55d1d7251349f6950a8abb122c2ae407988da0134b9494d129da172c03c44f7848a43a40198ca308e2552c2dc920100965c2427b455d830e123c21e455784260bf228dc2b5281e5fe20b8c413081a1b9c71040adab9202b40d3817123be146a056c187010e02b22aac48b29210b6e96282da894b125425240b78f7602da040d76f010106debb781b68a8f5e1c2ab4545973a3eca29fd76f0b8914de22b944c87ff00cc1ff411b85fe046a29ac53b01f513b624092bc8393072498a413186c604c2242c511294110765618456871f127c22b437f893a115a05bc67f016d08bea59822e85d70034175425d8eba3f6a056c25d01590b4e83197c52075097617f95c900ad064e0e286530766453415a838d0cd236440f18f0881e741ccbe29040815b097405980ad091a19fc079817f08e2480c7fb40f38cfe015c1a58fee815b097424680b32b92015c20f819301e6013493e855f015903ce20f85950cfe03ca132ceb71d5a3a0c35781d284bb57240444253804a08d6115846915bd074e22e8632830b194c7ce82b3071d02ce03280b3212203360328e6681033e74329837f0cd24642032c18501660194132823504a602042468fbb05420b2c066841d1c2e168c1118d9720d10336830867f194641a4359879903a5020611a8e71010201646ee8eb525260c7c5e78565105e13b422a88bb093215142d184848103016465180cd05963ad475e86b30f3202043cc86b300b23ab42648545117a22fc3f28ea281035ca404094d0846b0b4c11a82d304ba1234102c2cb20c63eec11286af2f8a0a8481d8315040a534212ec059059639c475b8eb50d5e159412e972929a211b426385e12d7a2374242c7991d79097675b86af059619fc756825d0bc6168c674969b18d110767dd91a90eb50996ae48184846b09942469063046a385a132ce711d6e37742428bce84bb124475b8ead1d7a08943bb85e30839094e03280b305a508d6012846904c90206263855480cb06140598d1900ca1234040416f8b464a3a040d5c902de36448308fbb0a3e573481d84c90102385c48297a9290e3f6c7a5889f1f3a20cc2e485cf24d2056412e4081ab9a3eec3aa847104a602047a589b5046a128481188cd25b60cfc5d5451fa74641920b7d5c902dd14064c195ca88a3123427d416f891a13ec8f98fbb0cfe))) (q (ReplayFast.packedGroup 6 0x557c05b406f8046514403780230eea1b3c1dc802301023ec425881e30462013415b808b02920a640dc873b1aea1ccc55e41b98d060adc17f82ad00661e1cb2c867903721944348899d0056008404281bf258108c69b4802283c7008c0408fb10962038205bc0811f6101be0118775004602047d881e91ab20ecc07d4069816e01a403780231a7e008c24680ee83b33e7421b843881df576483140b7846201a6011808b00d202dc07795d9042d03be05b806900de3efc011808b2b423f7c0ec906a816f078c034c0ef046601a401180b70cfe0ecc0f482b3130657647108e191c0e08f63cc82ab158102de01195d922a101a611e86532b9e03bc11e83b303d201bc011808b00d2389c71e8e391c1e010c0b289590ead01a633f82b3076607a44c186532fe610e4011808b0032021c13b8069065e41dcb9680b6847b008c0379426846703bc0378fbf2bb237e2077c06f28721a0c040853f292101be03780ef004608ccae38d3e846701bc118d3a7004501be0778023011601bc0f195c7042f37e46fe802d268e4be414a816310c620948ef8085028637b20f1c0230116057eba483b9005a4d1c97c829502c6218c41291df010a050c348406f80de03bc301867f0ca60acc0f483b302be571cbf9898300c9057e0f480190b52022c34f80b71ae903be037802301de057c22e88ac82bf057c01186030ca60acc7ce84390e26042c16280e11159057e093825d2075049e246802281df01bc09380ef2b42055c011808b02be11740f1415f8046022c0af81e3a07a3f540ecc165268d057e045863d0eba3f72093c15f00de055c093415f88ba3ed2093cf9f0eba3ed2077c6cf0046022c0a49749005a0aac0ec808480ff1b3c36a93ba80df180c011867f00de45440188fef00fe0316026846d29b217a203fc02300fe0204a85407f842e008cad08fee80df008c3018019024e3fbc8a880c5009a11b4b94807f01de471c090806f0746331a03fc6030cfe008c0458fef018a11b4a68807f047a431485986ef0db61304ae7848f1ea2057c83240c5842e022c011844f02063fbc3018127003219fc06281e32e4e17fc25085d911d2165c8954217811602040fbd0410c7a41b20f1c60314ae293c03f86090cc50316011808b1fde113c3018127003219fc062972700ea17fc0f181912d7e49442479065208212d42f18b0c83c7180c0939127032103167f781030c06049c52b80c524a212fc98586d2818b296c35186ab20f5022e01180c5010e02cc045801903c607dc7b492c7059e20ac8828f73053209a424696ad1ef907de68c8d512ff1031604580870166006433f81e3056e03120e8d78328de2e348d440ad848a16c405684712dfd072e01a8245064a0cacb8b83f70395031668c8d511bea09140568325065616941fb82eb05fa112c11994bc8117008c04380b30032078c0458b5d018a3c847c081f7048e5e0ca3791a908d62e32062c0230116078c04380b3003211a40e88f6908d2006416780c483a3453416280c583a23c82045c023010e02cc00c867f0116078c062808701660adc00c867f1bea34640198245064a0cacb8b85a507ee35440909294818b021c0598019018a085c8748df4842f00647bb80870166078c8a682c501c303843bb41f7919200ec02d873f1eee123492c97a91efa2044b648f7e83c7008c0e9c01908e50316011801916b9022e5ae8df500923e02040c48f0047008c0fb810903c600ec00c808700b214542be80811ce20adc22c808b1056205488281d3048e1744bc18f9d243a0cec75183571d0608c40a680c50b16085a0e9c1e31a36008c043805903ee3474084857d010239c415b825300761164045882d113245f4415910500b6162475b932524b2019cab680051cae087c75680a103a63a0c13683a72dd2085a129c5110a2652e49e4421782124db40cb97711d69020601181f703c600ec0148217010216ea118cd0b1cae085400140819a3a346c084805b0ca63e7404085c90b9e3ad4af697ab291e1cc210bc029021200ec02d85891d6e5eac992911b1d6a2044756979f21b6194c2a841f78032399a0f1c0870801074e01a82b1038a47dc2f494eb2d89072e17e8377069e52f203cc3f709465c5c1834049a1d2091401980488047021c33f802300b201e46ee834b06a901e604380230112016403c80191bba346c7338d1d1d6e43a475684910e4e3ad40568e8303a61aac0e540ad806a0ac40e294eb2c561cda011c089004657646ee4023810e022405980231bba3adc0568e832b8e3ab424881d30e4e1aac75a81cba3d63af2056cd1d1a36021c05983552b8e3e7421c8ead09221c4c39385db1d6a1bbc287843480f302b401180891bba006433f8033048a43a403c804988e2552c02495b880f3006428a8e671cae040c8748d0b00f102b600c80230a2a0224056811f097e37d46f6815f896a51e2056c515010e02cc6858e570206571caec80799d5a3adc24887770e4e226c75a88b323d65ccc75e4023810e016200cc019091a008a034d06b0a3241c2032ce1b1c42113470c40238aba021c33f8065011201e403480ad0046033474992931d0620b444c94871d5a3a8c1468b1308dd033601a8653056a23cc8a681c503fe0ff40f185cd0baa0bec0fb837706c6085c1f4876906b5008e00c808700ca145433f8d0b097e008c17b8723158d) (q (ReplayFast.packedGroup 6 0x3af421786b318c50476045806f013e004c33f811d006206dc2468e711d6e1e8c1458ead1d065344b94865308665e7c1f241b7823a022c037809f0afa021c0db848d1ce2314c75690ff105620bc88288bb2a223a0c32981cb06ba3ad20e5c1652b4506de238972917e2131c2468d1b02fe11dc75a417f82ca1b2cbf841698ca6523a08ec0231b81027e037808b0046004c33f80872c32534c3418089023a05a4a1c86af2f8a01ac04f81da82d343cc10e83b900d619ec367411d80620b2cba4802d05421b3c0a4811d010a50e441286af0a2d0476150802d0596102c0a48085104a207443690db0626440410f96b700d501bea26808b0046006433f8127023a00d40b490651c3a367403783fb01e501beb349389105644146ce82cb010e11c4a55806f02fe3f82037c08700dd04760438059023a00c40b48d9b20ca3f04b34934700fe3f820b4c087091e0162093c48b298d04768a88ddc8117004c01180190cfe021c03c80b7024e38046b98ff7006205a4066811d1f9206dc7fd80e1011506de043847129563fe40b2808d105644140bf41698026008c05b808700b2049c70080311fee00647d38d71010e477c03f8163087d049e0098978816f004c30d40798026021c03c816900b1022e1fd8ff080ff477c9ac80a102ba0ec40c4820680f3004c266406f838a477c9ac815d21760cf2011c0190046399c0118013010e01647499293105e01a642385d71d450196ae68eac8047016c0098019010e0094011806500de02cc0e780691eda35446a58d4f08e635343a382cb165608d456f82d1006a46c49e68f81043e03f40a085d111625cf4ad0930703be0cf2037c0650046004c012810900d25eac8d882cb2b423fe2034c6f300cb00644648023004a004c00c80870212019499291b12366204c16282cb07d6058c40f91df00fe123c2b6914d1ff90196084802300b6004c04380190cfe25e410782cb289a4a4c18f882b2e92207c032811f0d2229240a182f726da01e2032c5d1006a07fc201946d0d9d008e00c909100260424011848d23620b2c7fb402388d2117c9d3848d2076573483140138032004c0db811f024e180c0e580b700de01a4011808b010e37b408181d11bfa0b3c2478e1d056e01942c881d91c421cec3998a5c83b3140c15b8ded028600acb2c93a50baa45042ad8163011a20ac40f80850532381a032c2b70cfe0a8c4c1873b00c907460938603016e01bc03480130cfe07444798f9d076607a49bd912300c90746037801322a2008a0dbc0b7002601bc0348023078a343c68897f922a1049e0e580b700de01a40098023011619fc0938e1b036e11542358e111bfa010c9c79383091e38644168e1d0a06164444c82b70ba251bc2209659098e0cc20dbc1cb00de01a40098023036e4542093c01300de01a40118e1b024e45420e5c01300de58620dbc2472f0651bc5db96e70931049e2e88f9c816f008c0098d3f00df01a4011808b003200ec012810900de4b1c167848f105620b441791b1220a45f4423845508be11a4246805f043e049c05b81b72b5252ac83b906b0eae409a0dbc087295605fc0d0d761034105fe19e858b26b102dea1c9491016e1744b9293b52cb20c94b0b9710824f107c832903b03a2418a037c1270032008c0458013021201bc0bf860308d200948d98163036e4c9440888952ada5eac03485091a52123c7ee859123ae54242ad835b1faa3f842678761056e06e6a5c9306836f11ec2b48a4e82ff04240128fdf077205fc99297ab10223f74b6494ab08d63f520bfc3b9010e115422f94ab1faa3f749b6814300aa3cca093c06f22e6008a037c0690046022c084817f08d246c4162927309024534012932510222254ab6827f2366058c093806f038a006433f91df091e52440db90410b2254242ad84d3099e080a0bfc12700de008c045848f02fd049e0458109004601a4093846923620b148a68450824f01bc6de80228103158c8f6406f824e01a403780ad00460714012808b003202040db94ab08aa11ac99297ff208106de043833d034341b42b3936c824f01a40568fef004502b62e881a080df008c034848d1b22146c27d4069824e008c045806f02be01a487880ad120a4b1c7d791f5105502b60128fcf029251b49b68821015a3f72093c02300de01a48b989050af501e61d9869e80df02040378509011601a408480230026006403c80cf024d05fe813907302920ecc9b6906a824f00947e0902902920aac9b6946d20da2084056d4ab22fa11549924079ae921b3ca48814905560acc5238a6702ba047a037c02300d2022c03780ad00f2143c0ec40ad891a4db40a4902280f335b4011406f8102542c011404988be11a4843401380b601a4011808b0032021c33f803300de43a404080ad0a2a052c2be801300f206e4839817f08e2552cadc803901fa4d04836401385fe0ab40248033048a0ac48fb94d7038a43a41d483f5024e41cc32988f32a420cac11f839107da004c3fc91eb036e295426d8ca911f502b6040806f21d20064043867f015a01e40dc95d920e501e617f82ad048a0adc0e5832500f20caa0dcd0410ebe3f82056c2ff055a06e4024c34b015a01220dcc033048a0ac48fb90e90752049c831907311e607a411f832a824f0ac4a6b803307ea09142c7860e816f0adc7d8406f824e008c3ba802300de) (ReplayFast.packedGroup 6 0x124749408d802618aa026c04d0092022e0098eba80ab14240ae80a1075e124a026c05500920134044849d2b8e568422a80d48033132400c404d80aa0124045808d08aa346c0448ddd0e62162402685ef21da4a6c75a8cd5001a5f0c5b3408d8092022404580550092346c6ee8109009a3ad4bd580291ce24fbc1e2404d9a3a1644026408b80923ae4024808900aa022c22a94ab093256a4024808d010e1cc45f88ae71a36377475a858900764d042f790e721da4a6c0a0942f001a13ac5f483f32af1022e02480890092047c0458054811b040c0848dd28117022c756808d013e14241d785912956120c68d8ddd1cae3a0c75b8ea3053600ec08497370412204c40b9119102a22cc05384b329464d549038ebd0d6e296a053c109107603e40058ebd01ca099a04fc2371bb902362358ddd295608da045c43b014e03a203cc45d0e4d016699e911680ab01540248eb880ab4ddc024c48f00923ff2026c10d00a901262478fef08a20124ae395d92b4207dc839404988a2123c7f7804d00b2012470e847902120094bd594ab20d901660268fef08a2123c0098d9b1b3a41e470e90730a1204240128469291e0ebcbd593250cae41b44098591103e01542b3829b279901562848c552f4d0136228848f1fde013470e9041004a5a3c100845f2ffe41b2026cfef091e114402a808708d60fc48768e1d295600e402681a120da3d4414b866680ab004c83c4049809238ec22e8e28809b52ac02a4023928e04fa00cc441113622cc27f4013811a01340438079087a02cc011808b0066016400c8b2b0596004c33f8f7d013e3e0435797c51eee11b4a68972929b217842448f692c4a236c471910510660cdc133409f9e4200ac0198b2b0ba2093423890f3176e3da453c8f7303fa053c0df90e4802700640268079010e02cc046867f002603341e28f7c811b013403c81d30879008e0268023003237d2045c019009a232203cc04d003201be2468e6680b3013400980191ed90136045804d0046004c00c867f010e01e40378059011a0b2c04f80b70206050c0d280bf018a0ecc2c882f72d760384079925102fd03ce0458079010e19fc00c8013004601340378059011a0b2c04f80b70206050c0d280bf018a1644b5d83b32f8a2a1a070c46d29550316043867f0032004c011804d011601e40378059011a0b2c04f80b70206050c0d280bf0056031483586af2f8a40f4a6885e109be3f741479625104e0212062c14302ae3f7496a92ad1f7a0a4481e40bf823e386452483b305ed02de04f808d00f2022c02680231bda02dc7a683b30b223cccb5d8f4f2f8a0a2c7a28f2d006602fa05bc04d011a021c03780590ae20594bf8882f108e1ce47a0409f811a021c037805900f2022c02680230026006433f82151c2e3d2c6c78103034a418404f82d320c60814a68846d0d5e00cc2f0949f032641a47ed84110b0e58940cf884911c5027e7a582cb08e2527c83484110d66104c811408d810e01bc04580790046004c33f8e011fee02347fc83b30b2228d4b5d8ffb01c250347f8408d810e01bc02c8013009a3cdc0a181031fee01e433f81652ab24d0442080430a12436c7f8808d02d228d2037c04d0026006433f8087016e0b2c04f810300dd027e0268dba80f3022c0268023010e01e404f851500b245442278143034a123c83694ab08e211b4079409f810e049c27d805881175644a48804d0d22040c00989790596008cb0c80190cfe021c044814300de107c04594390d5e0694191869e8117050c0158979011601ac88092ad10560ee440f90f3195a0212045c21d2e92057c15083b3010a1a7c186881c80df145425a84bf158e01bc528407f896a051c08193730002040cad2406fae4e0bec1b8836102410136037809f01160b2c009867f010e047402c80fd009a033417b807f05a603140db97c51fbe4ab40a49026836f140c2c891d51b0605fc9d282f906b505fe81f90450822161c3998c5f225a31aa062c08b01fa0314be291010d1241aa062c08b023a01fc043805903b240f203fc67f013e05fc01880fd018901360bf8031011601bc04f811d01fa021c02c8019040a013403f81cb076606dcbe28fbf11863f7a0dbc3cf207d01360bf8031013e03f400c867f29a211b4026972917e208420bfc08b00de047407e80870046004c33f8e171c3609243578df9019a076a07ec087023a016404f806f0116008c009867f02fe03340db847101fa07640e894ab20763f6c33d902283b315c40b297f1105e211c45d87392b4640720e8cfdd204a19ec81e40fd88060b2c026972923520f54adf856301fa3f6c811840b0292067c3a88487108506de6fe95cd1c2219ec703417f813e021c08e805901160b2c00c81b7006211c40bf807f039652aca4f8fbb207641a41508411085901fe043811d00b2027c045801902ca5fc441788bb00fe0744ad18fb483a35fc441788bb02ca4d1cad18fd480ff568c81d8d8300fd072e043903d20c23ef46c9910110564414a88807f1fb905fe238972923522fc4263856302fe072c2c88d8f08ed072e043805520c106de037809f010e047402c808b0046385cae682170766384470c8e070ae205246e2411d813e01bc04580230026006433f8087023a00d406681b7091a37740628264836f19fc04382f7059612346ee84711d46102c22d8eb5293e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4c33992430196068c202807d0fa24002065c64d0193221c0d140b780fe03143268087272a1a6407c9109016e032415a869d0195032622b95c7006e0ae413780c8819703cc03180c508ae193407c910919224e54ae3807f1726021c15a82f3178606442bc8b82816f03cc05b80630a2a461c06280f9272a01fc5c980cb07ee5eb4215836509ae217c06a40cb818a03e4884864d08ae1a6464893950092571c03f808701d200dc12d82b904de0f9406280f31726032c03140e9856a03a207cc0c50c9a02dc34c80bd01e62e4c031848d0a2a12fc6d38d0b16223af2074d19b05e603961b88361024606d205bc0c50c9a115c34c85f5272a571c03f80f31726018c28a84bf010e4f6433a80b7248600dc15c930304e209bc1f280c901aa2f4c1e5873301ca26d468540e59816320464a8cd90786170a06ac515097e29d2064c64d01f2111c1bf40b78c9a19d49ec8c91272a50cc2ea82b505e60d6c1b495ec80ff03140798b9300c6145422b80492b8e01fc05b87590f6a1c7415b80c8816f012406280630a2a03cc5c9807f08ae571c24e864d272a487c34c8445088e02dc88490df063600dc2db80f90197145425f819117a629d205bc7210c9a50cc33980c7017901fe22b95c7093a19349ec86751d3e10e401b95e1260603243bc80b70f6a1e746488699079640b42d9844701f206f2031c0d501e6031422b864d01ca02cc06595d91fee01fc81d8043021a4bec4088eb31f76018c69f40cb81ca03cc06284570c9a012424e811b0cea45e407980c508ae193407280b301aa046c33a9109093a032c22a9395063a03a208dc0c508ae127407ec64d0c6231848c281a281cb03cc03f80d5018a2e4c07280fd04b6418c6fd8ff720d21ccc3618c1e81fb0394079807f01aa031422b864d2b8e16b48848675118e0ae4b8183af10f64f5c20284ed256a082a072c0c501e62e4c03f80d508ae193402480af2b8e418c06480e527ae4e5434c80bd22120c6c0c840f986b604bc01040e58c9a4f6433a95e1016e1ed407240af8c9a03f405740f3818a115c8f9804880ff035406284570c9a012407980f900fe02cc95b85d122120ad47fb903b1fb60b1c965882d11320434a0a84271dc1043622f8e1681d34bac2bc90848197032c0744083871245ac3bc879a80ff03141bf80d5010e012406280f301f2020c5c99063021a461c32684790ede1e8488482b50bca111c03f835b025e079c0c8407f86b60e2403f81912266079c09981b4821b1934a1982b721be1c8406340838c9a4f6433a8e9f031617442ea85cd03e607841bf847906b6144c04140f9818a115c32695d92b8e03e407ec8c72e0634c49eb40f9818a115c32695c72bb207ac33a40f3a3e6115a074c63518c1020ea19835b010617942238021071612ba06ac0c501aa115a073d31905b903963ce906881c3576470b40dd80ae1ab2064d13724b9031606480c52a16513406ad3ed009103368f98ebc81933ae4062d44d00924fb49d14049818a012403740c784a610da062c0c500923df2062c01300923e14284835b0c9a012423980491ccd02feb8188c70ce902f638997ea817718c41bf407980f219d205bc21b063a4e52059c46b2db502be32695210b5a19d203fc21b0d3901e670487b509da0dbc8af404980f2004c057804900fe02cc1d983c4816701fc043815d273201245c38379011b1424067835b05f24f2a03fc01300f201fc024808d01660d742c8808b1c3e3d4cbc6902b00760a648f692668167004c045906f1c3e55c47a940af9ac2022a03fc07900fe004c073407f80f20234ad0801320de004cae3849d08aa4e3c821407980920f8c057807f091a012475a814d26da12346ee84572bb2571c75b80791d5901fe05780490c9a0d6c28483e300fe4184759814926da385a03fc04907c619341ad850920c2012422b95d92b8e01fc83140af9a6a0124326835b0a12408a026c4b520cd0126024801320f2123c0458049809a513402482ff23d6112421780ae80b30bfc02c40af85fe0eac02c40a788d2491a026c0a7009a0154064851e814f029c02481090ae20594ac2882f108e067420597232051029e05b8e1d0166029c832906d018e02ba053c2af016640a402480bb20ca053405780c7014e3bb205dc3c5009902ce814944d009211b405990650afa41b40b2938b108252fa05bd3a301670154026407f8c7a40ea02cc2bf02362ad2026c04d1c4a3d42026c059020612d4059804d097e01fc08f8a5080b30164026906481670164a48407f809a12fc03f804905fe57648f5842f2f6e02cc25a844915d502ce920906880ff013402c906500fe41b2053d2ad1fd101669d1804d809a012417f811f020614241d7851d057e291a026c0a7009a012402c85030b220ebc75c85671fc25034956904080b3029c026810320da159c2b881652ab201644209041116e02ea053d491009b0134ac880a708aa52aa053c04d08aa564405395a900920abc06e804302060bfc28e980502ca4cd4333882f1d7a211cb4f40a7ab52012417f93f12f6e14241d7851d057e11242178c2e809b564405393f1009a02ca053d5910092029c07080dd0a060ebc17f851d00860a04bdb848f1d0602f475e40a7ab22012417f80a7016703749c79804814f11b4ad497b708da14241d7851d186d027e20586ce809b1644b5d4049809a) (ReplayFast.packedGroup 6 0xd6c33781fd07da0304a028129042a2a62021c653016a02ac05a80bd20c63eec8119209058a089418a8869103e50147598f7d0292010a05fc0e1083d02f635780ef034d02d60098f108127004c70b8f1101260eb477282a71d51024e75982a123ba3eec049865311e604d41ad40ab86b6477409a88f28107020c1ad408b820202d2041c7db00fe1562040c22307dd01fe286876106b5018e35996288027004c041404b829a3a8a024c02702024dac25b403b867202a4af68284802701fc0098d8d1b1600ec7a4848d011a4152021c02d2ad100ee0258143009200ac01d816500860404be08081032d010e0558062807702ac0098e150086022c00980bf00fe416482e905700761872021c0492b9a010a01dc04b059e00ea055c0432b8e0122021c0430097012c0098f7a8087004c045905d015602fc0248043002602f4ad09056817b01240098549099502ae00990388077040401d802b220646c4418882d11c245f402f86290c2e1a2a025c013009654aa043d663166a10248c094010fa1012e05f807f0096021c04580ab02c649a4415881f0a2a004c810814f0a0a4f3482e90571f720a940b88ff48157167c05595c5278e505c38a9720810f53cc24f80870026167c05e408f8bfe4322043c013010e022c82e40878cfe11540258013010e194c047905902ea3fd4ae491f327da10e47ce905f2fe61c4c3558462811f021c22a804b011e02b40098ff5179e3ee2047c67f002657245c782b308723e7482b8fb90c7e0c949d59021189a08f482f40878096004c043846b011e2e3c2b5408f80263f647fa9039255a053c8104087809600ecae491f300263f6482c905720be0b3c35594fc8097004c043807f0092018c04580e301d21154238846d20724164a748897113e441441991011fea023c7ec92f91f724fb4025408fab92004c81c80431b1a362c0458653030a3e74159843903921c4c08582c505aa313404790d901ca058c0b740e9893a0122072d05720be40e4864905881c7022c009905c817b123c05e40db8a8e139a06ad5e905be1292068c2a528d9032e082862e8193218cbd040c78d66160a062c2a7063102fe009952c817b123485440bb891e02de22b94908167313c177408b80263ac4045952c815f0adc129408b8a9e004c82d848f0107004c758407f8026123c82d406380263852024c68d0027004c24680630115004e031801320ce018c009804927da18aa031c063018a01241c784570c9a16642d180b32fe5018e062845700925724062838f0092018c0ac8049018a018c04184570b3e168c326835b017a01fc27685f106fe18e43189109015e0e24050943322d61e3c06f80db0dbe00d40d4921905720ec411640af87121934a19925d0e4245ac90c815901b5020e062838f00fe031422b864d0cea0d6c02485a3017613b203fc0c508ae0124ae480c5071e018c0248159018a115c02485a30b3e018c3268083110e06cc03f80af0cea326406540af8c9a221ca1980c72bc25ce410d8c910d3216bc057407f8c9a01fc8848675063a0a1c9ca407f86fe01fc23c81b308ae168c2cf80c7016e578410d40bd8e2a129a041c0c508ae19340248063017a19d42d1859f01aa031422b864d0092018c05e8675017e168c08a808304b603249eb840500fa096c2bf40c98092031403181a9017a012403180c50c9a19d488493952ac608b2041c0c506fe018c024811508f206a422b864d017a19d488480bf0b46167c15a91870ede44cc04140c7806a17546d581f1110502f622b85a30b3e1934a19837f019211e405e81b50fd2031caf0973901c6324434c85f5015d031e22b864d0b3e50cc01a85d52f0a36ac0f880c727b102f61bf80c908f202fc22b85a3021e045c0d480d1017a21ec11640bd8c9a50cc9ca86990bea02f42ed93d90dbe0b9c15c40d183520dfc064847908ae167c3269433006a5e5c2ea97850fd5032622b85a30b3e19348f880d10b5902fe22b85a30b3e193424e807f08f202fc0da80c90cea035638880cb99b6036a064c457093a01fc23c85a3016e038c3b58e9f2bc102fe390864d2866043c08b96f90d360c9c19485f7056e506205bc72108ae168c2cf864d28664e54648869905c248642fa80af22521c64b9c86f5230e3a7a057c60510ba036a03fc4570b46167c8f880ae80c7031422b80492b92031403f806301670dfc32686350c7631848c28a910ce9018e062837f01e602dc02480c500fe03241c781b10092031403180f300fe02dc22b95d90c9a02cc06580bf0cea4f5c8c284050c7201f4246870e8197193407e91790ce9032632680c908ae576432680cb01fa19d2065d3d70ed6039205fc63109da0d6a05bc0c508ae01fcaec80f30c9a02cc0318515097e4e5463085e1016e442433a876d230e032c18e97ad110e10ac3258365073611545af8563017e26d472b86fd1bb9032e062837f018a115c326807f00c603cc05984550af24bac45540bf891a14546858ead0a4222d4a1140b780fe031405d8c6080ff031432680630a2a03cc03f85dd0cea02dc9eb836f230a231c2fe40b7818a018c079807f0c9a14542ee80be80ff03140798b9308ae193403f95c7016e032c33a93d7050e2f0c202819100fa3fea065c0b7018a115cae3807f01e6018c06593d927ae0a1c5e184050602186a065c0b7018a115cae3807f01e6)) (q (ReplayFast.packedGroup 6 0xc2c5fa830f1801009e03980f680470d641a3400b830e000e044800300160ee414c86ce8017000c0149749013e02ba001c1a700925864464805f02864f34410917d020200142598837004e000c005809d26fe208c423882510c600a4ba480f70a121b3c011826b0772018404090c7169502be07b80f328990206095812328990186479944c80470e9c011405f8d221b3c014974911920124b0c80f7029201844bc959129224aec1dc829900be51b2030c8c902920124b0c80d100bf208c423805f274d012629b80291192018434880f72e921a0c08e86cf029203dc0398979054a18ac1dc81a72d5a1a349f98861108e0122030c8c901ee01cc4bc80292e9200cc29b862b000a12cc0a1802b1fde198405b86cf08160a9420980850d5e2094410943910c620dc87985d1049a0ee413380b90d19017e07b91df2d521a340b188350d3d00be085841e805b12e425d920a805302249d380f7005a25e4039961900521b3c00284b311920224155814928da2094410882310c645f4423802f0d221a34100806b00be21340b1819b1aea07a4a26405f8d9e0ee4b5688fe805f0aac0e3946c805b00bc34888c9034e1b3c14f8089029200b40428823108e1a34024c0f723be5aa40b196af0d3d00be4648005096600bc081868c805f1b3c0179619067e05140018837108a03dc023840b2b020652017c33f028a00bc14f82230202012400181d51072002440b805e80930404427885110722064a2c80071c05001604480f7009225e4030869f000a2324040814124710016030869f01ee02ec00287bb274e245c9bd8526800b35d4030869f015e00141dc40af8b3603dc1318cfb269e149c0d34061ab2214eca4880fb091a35d4030841e8137218c88c882510ce0f24042406180c223240ad9614800b51349d3804912f2018446486cf054a0014b0c8025015e0214412886d02b6026a057c0f702aa053c20f88930d21026e02489790d9e0a9403088c908ae18ac00296192c2a048c6ba80c72e9101860248979022a0202024c0f7009223242a293a680930434ac8949101ee0184035804907720a0c1a1884c80930014b0c810d2b22524408a80492e9203dc030806b00a602bc34f8025052a0704042881d104644644238267058a026c0b18112815f0434ac8949101ee05f406a88c90bce01ac42691cb07720b1405781410286476434840af800a586401280af2e920a54ba640d582fa11fc06a410d8a6e18aa057cfef009302044bc80052c3203dc07983b90d9e04346ba80490d3e4e940d3404985324f34410883722fa209443180f7030e115c31585e700d6014c15b868329a602bc0af816301360b1413382690012002c0df83a7027e003c05080490d21057e14c93cd1046211c089c8350d190436002961901ee020407983b90d9e0a649e68823108e25e40c384570c56179c035810d0d3e4df4382410d800a586407b808101e60ee43678299279a208c4238979030e115c31585e700d61a0ca69810d0d224d4c0d382b7071a06e2086c40f021a1a32040c081013f0a943674081800a586401280f7279a2094410886d22fa56440af809f2e921b3c04082c527ce01ac100868c813f02dc04f8312816f02dc31581132921057eac880b70c5652440029619279a209443682232e92027c0af831702270b14164811282bf5644a4880052c32088cba4822b2872174405b862b279a20848be882510c60bfc01286b31aea059433e82b5077243dc004815f0d1905963c381a682bf586407b8201245a134422a820f00a643b4b46401380262de20aec0131a7905660098d3a82af004c77e414d80263bea0a3c0131c8504ce0098ef4825f004c783412780263c6a08dc0131e31045e0098dea821f004c78a40058a6e069c0448fef0236050408b810f0d9e0a94093800507661a3414e857128a9049e08d815d0d21001600283b88237046c0444123856a299a08dc1170d9e046c07b807300ae0014464862b07721a4420581232e92049cc0686af292243cca1c412788260b148a6944c8247046c3678691067e069c367811701ee01cc02b88c908160a9408d86d50d2200ac042882511120f7c1d383e10eda208c42385390ac648140b19626823b0ba47f7411b81ee011c018838b2c8e00143a880a12ec6069c28493790d064d2c1dc411781ee01cc4bc400581ee01cc0028978821b161cb3240058c5604340448d590592022414786b3021e104418b8869103e441487b8005010a04560a486ce821f022407b807306890436a2681a70a12022413180f700e6015c3c393cb0a6254ac36786d50ac62d74147829d0d21042e22b855481fb03f45a18c4509f230ea07ec0fd168213bc61f40fd89ca138c5a440f982d6115c07c86b50d7a187a07cc6c30d6e3ff207bc0130d2d03ce95d89788117005400680d6804f009c04540ef83ea339a074c013091e3c5a072c0131df1038e0098f1281c3004c78740c180263c2a05fc0131e2d010e0218ff70026385c0398f10817b04c4a03915302f2169c12196728157014c73090c7026211aca4680f709ae577c21186dd0dd61d14b2940938992522497b4043a746385c04980bf20ca107c02180b5008e02f417f867f24121aec730965105ea0864a6880ab01822ae483185e30ae5030617f82b881574824109836b06ee011c73091dd0066112c0108abb0266) (q (ReplayFast.packedGroup 6 0xd6c09684ab08a6106433b867506361fd403780bd0096408c0a481911dc5012e0a5804a817b07bc324406f80de3df2051c0b5093a01cc01d803708f2580cb0d925109ba037407e816d02f2058c05f841d0262120485984532f5e46f426b8423070202f405a849d00e611e4b0d8131083a42cc22984c727ce0b1426e81610146034c081810d2045040e037848d020504363818671076d040e7388eb51d063a8c1668861117658da05ec0b501fa02fc24f82b7017903f605a803b006e03de24e8073218e11e2079c0131ab6358c8648d5c807702d416f817b013100de05a80f7012a05e4a038073006e0d9c092872b0e5a025c05f95cd06062e3c26e841d001200ec07980fd1a8a3e8c08484ac81fb02d439486e1017e01cc08180f505e24f8407e831b0cde4eda081c009021e3652079c0b5007603dc04a807302c602fcae6849f0ac60434004403b9b1a00de05a95cd171e03dc04a810302f21374098807306f642fc01b81172a5a3ac201bc0f5011a193c32880f3006e073401080a900764644b2a4117816a03dc04a95cd02c6501c05f849f0ac601cc004810d1ada043e2468f7d2d1e40ea086ceb5295e3ab2081c0b5017e01cc086800881ef02d405f8b8f2b9a01cc004810301ee04366b38d191b06362c23e8d92820702d405f80730012040c6c680b51aa236541a0968f1a39040e05a86e109ba05b49f691f30e521b5c00a80bf093e03743c781370362044c3118d3281ef02d4027801509ba127c098837b217e03dc06e810323e605b4210813f026e12042888513035e464433a916b0f1e1c2c1d24103816a1374027813106f642fc06e80f7002a02fc5c795cd093a115424f80730012169c2118745065256241628091051204fc09b85110a2605048c886450bc2040c087810d279a207c44b8443207504367708e891d8639dc0868ea8821f12347418eb51d463ab4738810dae5e0b32081ceb1091a02d4027813106f642fc82a80f7816a137406e8015017e5734181849f026203d428493bd01e604fc2958091090a0ca41eb967881d34d7482d40e5aa52225a071ca63100903563528a5a8103020405a408f816a143c1ad817d2e9e1584047859726f6583205fc0bf2be602d205fc0b50a1e05f400a813f01320b5c06e40b3983202ca041c0b5030252ac2c8850308d6494404180d509b102d605a815902ba038c04680be81c703a40a340e18ae252ba05cc46d001102d605c80b4817f02e405f80b481830b648ed921e817f02fc07b93ed01c902fe08e80bf028e045c099810300120404071818701ee038408f968f0182142472480cf021a0a4a081c0bf01c603842a781030ae2048c08780f70236571c06084c9262e117444d88b309fa2fbc259812700db16743c3806c8247576407b411d891e051a08bd5a101ed045608494a88227068c3ce410dab9a002408d810d01ca038c070810f0226049c043c7990d56021a089c10f08d207a41518157029a089c9098813103e0314097410d81ee02e4ad080b4818b0a64a3640a78456029c43580c4821739841c2809681571284b0194e3218e52340558cd30dd6022207fc389222903ce32681ba81df0f8cb1e40dd865a05ec1fe8098805f572401740d5a99a0df2017c0f72b92035401780dd00fe015a06ec917034d03568f994d3000a0354a4e95d302ee166cb40842481ab166ca08402f81fe572401740a38dde028c24b409381263ca40a48e64812705140a78e6c804f160400580270c41023e240869500fe158202ac79901a9002670380091c3e586408b80a51bfa024c92893ed1c4237d470a840f00aa538cae68e01085e386c14687330d8632c46178b93057d0156b0c8117093e024c70a93ed1bea002470f92511c421274703808f1c32384402f8303099238743b880551bda047c0a2810316d214b459e40939b82385a047c08f1c3a5864ad0824e811f00241f18e1e80133774004848d008500266ee961927da00247008509011e0aa41478e1d019e37f2047d1510a1200247008df52c323444687808d019e37b46fe814300560214412886d011e1acc710859d01b9023e0048e012cae381a004d6190012127a01cd23726f633ea004c1172c32002407981810cfe165c91b84950a1e05f49bd80990ac20b5c26c86eb0769002608b9619026234446878e19022637d401c8095012e39849618163058a37f4049810b02f2384404784231c2a1274ad1845508f24acc45c90bf0012441499b832a811f044c049810b1c22045c01c8095026205e49618dfd012e0b140b18e190cfe07d4710879909b6023c70a84c90a9603bc45c86a5220a3874552810c811f384433f808f1c35024e24f96188073586424f8ddd0ac6045c0298e1100723864b0c849d08aa1234021859d1c4238543cc8092822758649f68112821737d400581172b9a431c0b193e71c32042c089cdc10085043670382cd1bf1042e70d82c50ac6167471087990d5649d493240f38306581206ecdf5093e002a06ac4c929124c5a063c7990d4a2cd2040c17d246e0d7404c827b09e5015e3d981830101009e01380568177037401386ac817312340a340b7891e3a4a057c6110c4e32ba04fc64d0efd027620281a280bf19341f3924f09da105402f4089a7a61ee4040c405013101867bf8f811f0e3ddc8648f8480bf50b433a404980a65a2c2294029ac6a) (ReplayFast.packedGroup 6 0x67618180b48337004c0eb41999f4a02d209dc0130275065e00987ee81f3004c07c4193802617020c8c01309e901ee009807a830b004c2a0418399f602d20c0c013264105fe00989da82fb004c6a0417b802632620bcccf7016905de0098d7082eb0b9405a41719afa02d20b7c0131fd905b6009900082d7004cbdb40a5814a02d20b2d7bb01690586ba780b481d703ac05a415fa5ce02d20aece61016905669b380b482af523405a415580265a3405a414dacea02d20a5d6410169051e91b80b4828b004cb284143a57e02d209fd61b016904e68e580b4826f57c405a4135a41202d2099d3e7016904c644980b4825f477405a405180a202d2095c0131ff9049e00989788247004c7fa411d80263db208dc0131ae5045e0098ff8821f004c7fb410d80263cda085c0131ffd041600982f48207004c21440fd802610ba07bc013086103ce0098ffa81d3004c15f40e180260b0a06ec0130579036e0098fc881ab004c7f840d380260962065c01304bd031e0098256808f011c05a40c38026096a04cc0990169025604a80b4812f025c05a40c182fa02d205fc179016902f60098e9280a7014c05a40b3816a5a6c40d85fe8157004c05940a3821602d2048c0b500a21a82039cbf717f618645fc406b816a1fec04e809880bb161cbd1404daf5201aa025c0b5291a5e249f390c70956119201dc7b90ec21bda009c0b5002600ec2a281a6808b01140654041a18e02d201dc013000500de538805d14c9004e00980370096416a00bc0dd0169004e05a8013017e013c01b8017009a014c039846b00765ebc8e98452807702d40268053218e4f9c01b804f017e004c00b807308d6010422986930262580c211803b06f6333c374925106b604d404486db0f261ffc1cb87032fa9010605a804f0026580c01b80bf00e6135c22286dd0dde01043ca4073816a4944098948d2f125ebc26b80ab2db901360099251017e00dc8f980b500e600249d180f28097004c92893a2802f02d400980bf009e00ec098807329c60b8c04c82bb02c6005c21192772db1005e05a8073001234646c180e11b25004e05a80bf009e00ec03980090026538c1718303013205b400b835f0dda34646c58d83024a1ed46c98da30212161c22f80da802f02d405f8013009649e400b80c1016a0b8c15d924b013200dc24e849f058255e4318823a809702d4a7180a2808302d402992c523a2114a00cc0410031004e01b8013009601349f680d2809b02d4009804f006e01cc08f91c1024a0e6c194832b009a03d48ef9359012209f4ab180c32d6101360098a9d009702d405f803b093e012c2d3940702da06bc00a8099027204dc16b877c809702d4039804f093e18dc05f803b2be2047c8e0812526b20ca419583a32ac6044a009c0b5009600ec05f87b7009e00dc05e80e9002657c4ae684db009a031c7bf80b500e6002408480d520dd031e05a849d08aa013424f856300e600240638f850212410c06dc041099200645b287c516d5013605a807301e60022009c0b501d202f40098037017e00ec3db804b00e6002402680db0b4e46a4079cf8320da4104b478eb881b702d41b380370842036c25f87912f223282026c0b5017e03a405e801306ce00dc01d87b7009603dc079842101b612fc3c88ca1009a3d4a079c0b500e600242d38f850212161c0798b710f8a1f345b7839d16a103de05a80bf0d4a03dc2d391a9163a296c18184e9163103de05a8367006e108406d84bf0f2232842478d0a81e7061c08485870b4e2db2074c0bd007602fc3db803720b641740639056817b417c05f804b20e200dc05e80d3a74641ea05ec0b52be2573482280b500e600247c3968f1d79004e05a8037017e00ec3db80bd009e04c41bd8da5016a013c0988037017e00ec3db80bd06f61ca437286d722b2034c00993ed280e05b43c584bd01d2005404c879d16be0b5c0d896de80271cbc6af8d570026356c6b186a507f1034e069804f816a013c0bc809481a702d401b80bf00761edc05e813106f6363405a80bf006e01cc00481091b2a02d43978d9d0682368435284c916c902f605a807300120db41af87211a32362c6cf81251b36364c6d181092441012e05a804b01ed028e03996d8809702d40bc80a3016a127407a80bf006e04c4039847900964b148e840a3816a05b405f80878b4e127a025c0b501ea5b648599600806f02d407e816d02f202fc01d8037093e137420e8131009607d42d380f52166021c68c80bd01460adcb98873b06565a4443c850b1f023e143b38f86814702d4079841d007600dc05f80fd02da012c0fa8131093e169c07a90b3010e02f403984dd078a047c0bc800901463c8c7c88f8d1eea3e2c7c78f6701a60cfc355879918ea321a051c0b500a602d405f803b006e107422991bd0145034e7918f891f1a3d9c08280d281e702d401d803700e6171a069c227148902f60798d64810f02d403980fd02da137424f80bf0096169c1e2811f007600dc098841d01ea42cc28480dd02f2058c24e856300125b64b0d960308a65ebc8de83810a16050405182b72e620cac20483510332210c40f80bd204e40ac8128087205902f633e83c7017a3af46d386ab1d7502f69e6829914b229143088fde814702d403982db08cd012e05a80fd02da00ec01b849d093e1074098807324a211e4b0d93e70146)))) (q (q (ReplayFast.packedGroup 6 0x14b429780ed0072065c01e8131008a07e48da801c807b00a40098041012d007600e905e8023004c01480410f0e4424ac386770f121e0401e803f012e04c40a28010807f07d401c803f0b51004602d804503f2497c97697ed0022070c08280d92e7a0dcc1174045841a031a020c051008e4fd490e8393018d00f69f681030d9e00f41e897ed072604c490e80968053561c3c4802927da040c367835302b60f4401ed561029a00540af40298f0e44240fa9587002600f402080ed007205b481680292c6a01142978049093e043a024c07302d24162022c787205a561c9e486770a6601141e883332a3e3f0c1b382f8808b1e1c816816d2ac20f1404988568083004c3c391092b0e19dc3c485a90a5a00fe24e8017027e05cc1bb83ba807b01dc023819a807303b424f80268027004c24e803880771d4c5ea403988ae00e43c3803d00061684184803b0ff900f622b8041070d00e6367845700260c840178387076603f40c9864f033e055455a866f0495008e12886c08027004c0318457004600e401783208073115430180f9032603f400c8af315ea1c9401c86cd0d661b0201cc19301fa2bdc57a86cf0032043415293cd14de2084411917d106e211c0228aef00721f7483880c10d8e18842b8810104724c8c033819511da00f401f822902ce203a022c0190ac614b43e880c102a21882011c063020603942d0868d01f2032c0228147021a290c03180e50b261684292835b019e19443c3845700921ffc0118133012e182c02340e58f0e018c22b83090ffa00ec1d980ee80c749442358013093e018c2968523019e10dc322809103460054a0e406382ee0bb42c881f527da03f4085879d00c6033c6d281a480c716449f680fd03ea1e74838902d033a158c00b83dd00c606447c3406395e62bec57686810a8642c4a57908a802706a4009817708d60bb40724013835218c422b806325ae194c0bf8445002505fe22b80e5a19a069c300406388ae06a431c845501ca1804031836f0f660e343db40e5888a0c8422b83b30025018e22b80190e5a1784866860106d605fc072879d01da1e043c4852d0dea215c031810d01520532031c6cf00321034366808100c63ad2072c6cf0d820304013817d01c906a6318872d0bc2115437786f10c9e17b498392d7051206a436781af0d82030401380e581ca41120d7c64f070e1cb437881a901f503960a780e5088506a60d2835a811b05e40464177893e275c9f686ed0dbe0dac1b4835f066a0ccc2c8859d0f6a1d2c07b8177008e0e2c01985092eca068c29680e107a505de4eb93ed0b3a0da42c886ed0f6a0d7c1b6805b06d203dc36f874b02ee362c6a68da3021210445ab8b530f8a2d520d0c091018d003600680968233494407e40a3808e046405140c387260794061419b812205ca0c4d44318621efc61940e384e603a2062c0b902ad02fe0238095017e031426d406d8b2200bc1d9806d0f0e008c071407b80f604d20b7c1091ccd05a65fd84f117e5041613c8104828f002c36241358736016a098c36306c20412092c047012d047e15780e8809702e4025405b80b60492065c05b023d031e02d80ca8187016c063407780b6030a004c07700110446088800882330464004407580ea0022038c071001104be2388008806300c4004403380660022023c0470011017e02f838e82271eec08940a7814e0062073c63b01cd04ae130801880af015c0fa4127a42a0062091c0b72a0904760c48102803f007c0b7411baa2a006208bc1310031043e2618018821b040c36a4077808e01da085d5d9001102ee01780ba81f3066c00140f38f7603e206dc1030d210356081866a8183040c32140bd820618ba05bc22b0031014e0298452811b0e6407b40458206016c022408380163e0a03fc0490cba07b202bc07f00ad01562a6855307820262020c0c10342051c13d80988033010406a81270352043c046811d00325764ad080090246045cb4780bc803303cc09381a9021e49440b6808d023a010406a812308ba1ccc02a80090212006202ac0f3024e06a4087808324a205b409187330082035402a816b008e04bcad0814b04aa045c14d84c919ca310c1ff80dc8033023408e81270352043c928816d0246161c02080d5003202da041c041024e042c06d96d90352043c093810b00aa020c02a812b024e06a4087925102da1a94091804101aa045c0ce806b07f1036e02a812b008203540d4810f024e04d424e8471058a048c0798c03016f568408b408d824e06a49f6810e80ab048c0d781170082035409381a9021e49440ce816d00d6015408e859f071e023202ac1af022e015405e408d8992337c0854055808203540d4810f024e5a3c2b880092bb24944079816d00aa153c0854041808202dc0d4810f023605dc0464041824e0104062d5c7001101060d4810f026e04740d78117024604340208163017a14240b78375091e210c095881f02d2031406d41af824e06a4ad0810e8353123405e40b7816e04aa0d3c051012d06962408853093e105433a41a386b60f9c329817282632cac3624103800604c40d340b5805e3ad40179454811305e41ce81028093022405a40138026012405a41a1802658f405a4039807202d202bc057016902de00980b68047004c0114173802605cc05a419f802611d202fc05f016903be00980ef0169) (q (ReplayFast.packedGroup 6 0x1e3c3858578801f001400987bb001200643ce849d07b2131400783110fb22aaa00ac49f0009004e00180050f76021a008c00300dd003e00287bb15f21efc0048afa801b54d43b5809880171eec07e400980ae015424f4005877e107c001c00d1d62005c004800d00160504001800500223ae40c8810901023a8c75e8eb5014e017475b8841112a521c032400d802e002400c800b0282000c0028025091e416c08d93cd1042208c8be88470402048c08a904120e65bb483d400b826e00240028019001603ac09a805b073e003c006829b1aa60162006c1370012002c0658003014203ac02d839506ce05dc07a9359005a09ec00680de801f001400a80e8801700140078013002e006c00580a501d1006e1a880088017004c00480170212003c0018177026e001400580e901c205d408e81c5006a01fc050802101b2035c06183490036126c01b859d0a5229b40a480fd10e9006e0018137000a04fc92880e720be03f420b879c802f04dc7338137000a11ca00ac0050a1203d413a80e3027a005404b40138006001400b83890026292c38b92510f19004e5218003026e004c1e681191499004e00981371ee5005e009800314be1e7c928813700d6298400b80fd1499005e09b87c31f0d004e09b80110025003e002800f0236291a009c0fd03222932007c009026e0064002800b075a003c5588a67002203f455a83cd2ff900469288002801f000c9288009026e000c00c800500160eb4533800f01fa1d2498c8ab500d62af456087c91f0d003e0048019000604dc0c6818f156a2adc0bc859d011a03dc54a839d072202dc1118abd020e2ac2005c16f1d61000e09b8002801300249f680f880130014007810b0012011c0ae8095024a002c24e95a1093e49440388075013a449c0c285790022006c1e29251224e127c0758121072a005c2858872802305b42f4802102522a64049902c8013011c0ae8125000a002c24f859d00220604004801300660372008c49f0b3a002c0088013800a0a6c0b58aba8023001408f400b8016127c002800f828e123c041400b8022002c07c859d008e052c02b8125000a142407a827304f6004c0078033027a02ac07e81910a5a0622009c0f9008e052c008812501ea09cc13d849d025e4d640ba80130a1248343008279009e1644005815d012a16740bb8021015204a400e8009098a0234058401d8ac60014aa8970d2e7e0e7cb7e8395022607ec07f83d10eda27e40558eab03220cbc814801f08c1004e2c880bf0189004607c859d000a3b3a005c0f9021603e42ce80470296015c02580b30b220182002c005001600440bb801d0b220e1c28183db071a52ac9aa91d500720be4009813f011e06640c1806d2f650076011800524a206440c380fd003a004433085150e9e00a4838849d027e01ac04b815d004e02e40ce805f2d3600ac54d80910302062c069402b95ea02bc576905909924222013c1a115ee2bd457d8af915361be401d935a804700741b1849d027e14240d1401d8216004c3018005030e0044330849d24a201ac04480190c7618d43208191263204ec54d8af515f62b445788af3039e0884384868111a500160088005003a008c01393ed2b42494403580fd20e2448c3ce4027800a02d436784570032008c00e800500221b1408b80bd0d621b242fd802b070e0ecc357866f0b0a3164164841301360772011c005002219f469393cf0512008c00293ed2b423dfa00ec0050022004c00e8675004e4fb47bf803982ee1ca42c8935505f2298c0b040278022007433e8289279e349c00280238d9e008c07786b08047006401780bb1d6a035431285eb004a053c04288250192056200ec013000a18ec24e80b511910016008801d02ee009c0098729000a2ffc1ad4005803a009c08580050b3a05dc176801300464fb400884810ca600e416281310e965bbc2e781410cfa0a2400c82411cce3e143598085104e499201cc01d004e0064002859d00264fb407e849d0c8201f2013c023003a4fb4002859d01fa14ec00880268053044c3ce8407080a07d43d781390c9a01e41f34027893a01ac09f879d012e2e4c3a797f30ca604c2011c005003a16749f68f86803b001429d80fb11921684011400580220074009849f0206001431d86352bf2298c029860b01f1001608180db000a03e4531868d02ae013200ec49f0a6a14ec22b80110d1a009c00e80290db217541c196710e82593a014c457020600a401c97dd070500e637585072f0100a65e0845702062014400874d06be0d840d687b92d8614c200ec457027657841c1870d0e9a0d841ce92d280231e1c01c80190d9e1a34008954501fa004c01780270a6a3ad406a80bb0c0e0a9400e4027804e1b3a008c03908ae1b3c00887870f0200a4009931921ea00f409883b3015a008c22b80190a6a103431280d51f7a1acca4a403d8f0e00e422b8781002200a400990f5074201f400c40298d1a1b3caa0803d004f009c360817d005100f600c840d01e603b46538cb10f62161c399802f0bf500e624f80118f0e148c2968081007240b401193ed06b6033c21b80fd0ce20044b7390f527660f4201cc523019e0204291852d0f121e1c01c93ed06b610dc07e867100221ca487a8361065a0eea01cc08101f500a683b86c1018200760a7812a80231e243c380132212561c0fa80290022) (ReplayFast.packedGroup 4 0x240068eb10212061c01a80251d6a067475684c9003a01ec52940058096001201cc10b0009000e0018042806f000c0784035a3d6001200ec01d15d900ce0018ee6805f000c833402d80063b82015c00320c100a60019054804f000c81d402380063b0a004c0091d79008600480050006008c246801920d2415481d91f31efa0094831802102450096ae680048047000c0048005004647cc5ee4023891a000c7be800320aa000c00c802504020086409881f01a2408a00fc0310222028a00ec003001e00642058d38803711a475b401780063aca009c0032a150046001800917b9003e0018009001a2f7400291f3002100360048011019a0012005c49d000900260028009001600340d8849e801b000c00684bf001e135453980031cae3acc0a98ea2801f000c004802f001a003c25f800b091a41548308f4b0ade26d43dd817902f6004c1cd94728027000c017800520c205e40bb87bb028605940b881f520ce06aca05400f80061632006c00b00121eec0bc817b002a05e40d881ab030a022c04a400b8016002401787bb00d61e74004802f0f760014035800b00321274262800d07b22aac1888af8801b1eec017806b07b21f643df8afa8017000c3dd800b0e1614f2005c0090f7600bc00685788013000c00287bb0016004c004800f0712))) (q (ReplayFast.packedGroup 2 0x3c0058455000a347475a8eb71d5a195495985df117200040038ebb102a13841f38e5700620284096801f006d007600680090072001401a819d002a12340018029004e00bc015801187ce132404f801c80130044004401b82c6006604a8047001b008400b800d1d620064012801b1d6e049c0348816804b) (q (ReplayFast.packedGroup 1 0xc0008012800700041aa8016800300240068039002a00d4002819d003a3ac40008003005a008c00880328003002400d8019001a00e401a801d1d62) (ReplayFast.packedGroup 0 0x3091e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36515 : (runProg 6 (evenMask 217) (s36515,get4 s36515 0) p36515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h77 h94 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s36515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3314 u120 120),(R (R Z7651 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z935,Z4592,Z935,Z935⟩,⟨(R u91 Z1592 91),Z5366,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R (R Z6819 u34 34) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R Z193 u72 72),Z3591,Z7770,(R Z193 u72 72)⟩,⟨(R Z1091 u69 69),(R (R Z4766 u8 8) u72 72),(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u101 Z1901 101),Z5622,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2811,(R (R Z6960 u70 70) u94 94),Z2811,Z2811⟩⟩,⟨⟨Z576,Z3874,Z576,Z576⟩,⟨Z1202,(R (R Z4863 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2249,Z5860,Z2249,Z2249⟩,⟨(R u57 Z2951 57),Z7106,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z768,Z4280,Z768,Z768⟩,⟨(R u27 Z1397 27),Z5074,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2450,(R Z6512 u94 94),Z2450,Z2450⟩,⟨Z3192,(R (R Z7449 u34 34) u98 98),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R (R (R Z7690 u34 34) u94 94) u98 98) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z995,Z4668,Z995,Z995⟩,⟨Z1649,(R Z5414 u120 120),Z1649,Z1649⟩,⟨Z2662,(R (R Z6847 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3689,Z7813,(R u77 (R u65 Z437 65) 77)⟩,⟨Z1107,(R (R Z4792 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),(R Z5721 u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,⟨(R Z2858 u103 103),(R Z6980 u70 70),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z3992 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1238,(R (R Z4887 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2352 u45 45),(R Z6070 u70 70),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7192 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z804,Z4348,Z804,Z804⟩,⟨(R u91 Z1429 91),Z5105,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2477,(R (R Z6564 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3236,Z7493,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3469,(R (R Z7738 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1025,Z4732,Z1025,Z1025⟩,⟨(R (R Z1787 u33 33) u39 39),Z5481,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2693,(R Z6889 u70 70),Z2693,Z2693⟩⟩,⟨⟨Z488,Z3757,Z488,Z488⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4812 u8 8) u72 72),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5776,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2876,(R (R Z7002 u70 70) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z671,Z4060,Z671,Z671⟩,⟨Z1328,Z4957,Z1328,Z1328⟩,⟨Z2392,Z6160,Z2392,Z2392⟩,⟨Z3091,(R (R (R Z7238 u34 34) u94 94) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z836 1),Z4424,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1506,Z5152,Z1506,Z1506⟩,⟨(R Z2562 u34 34),Z6660,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3267,(R (R Z7528 u34 34) u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3522,(R (R Z7754 u34 34) u98 98),(R Z163 u8 8)⟩,⟨Z1041,(R (R Z4750 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨Z2753,(R Z6913 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z511,Z3824,Z511,Z511⟩,⟨Z1183,(R (R Z4844 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2225,(R Z5828 u120 120),Z2225,Z2225⟩,⟨(R u121 Z2935 121),(R Z7022 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4156,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u91 Z1379 91),Z5026,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2434 u103 103),Z6340,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u121 Z3142 121),Z7279,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z916,Z4508,Z916,Z916⟩,⟨Z1526,Z5190,Z1526,Z1526⟩,⟨Z2594,(R (R Z6724 u70 70) u108 108),Z2594,Z2594⟩,⟨Z3283,(R (R Z7594 u34 34) u98 98),Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3326,Z7663,(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨Z2650,(R Z6830 u94 94),Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3603,Z7793,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1095,(R (R Z4777 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u38 (R u37 Z1909 37) 38),Z5656,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R (R Z2827 u39 39) u53 53),(R Z6965 u70 70),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z583,Z3879,Z583,Z583⟩,⟨Z1210,(R (R Z4867 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z5870 u120 120),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u57 Z2955 57),(R Z7122 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z780,Z4296,Z780,Z780⟩,⟨(R u27 Z1401 27),Z5083,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2455,(R (R Z6540 u34 34) u98 98),Z2455,Z2455⟩,⟨Z3201,(R Z7454 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R (R (R Z7694 u34 34) u94 94) u98 98),(R u1 Z38 1)⟩,⟨Z1006,Z4684,Z1006,Z1006⟩,⟨(R Z1653 u94 94),Z5441,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2666,Z6853,Z2666,Z2666⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3696,(R Z7820 u108 108),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1111,(R (R Z4796 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u121 Z2100 121),Z5735,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2863,(R (R Z6986 u70 70) u94 94),Z2863,Z2863⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4008 u8 8) u72 72),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z4891 u8 8) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2367,(R Z6082 u70 70),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7201,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z810,Z4364,Z810,Z810⟩,⟨Z1449,Z5116,Z1449,Z1449⟩,⟨(R Z2486 u108 108),Z6588,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3245,Z7504,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3475,(R (R Z7742 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z1029,(R (R Z4737 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1811,(R Z5490 u120 120),Z1811,Z1811⟩,⟨(R Z2698 u120 120),(R Z6895 u70 70),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z497,Z3775,Z497,Z497⟩,⟨Z1152,(R (R Z4819 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2175,(R Z5784 u120 120),Z2175,Z2175⟩,⟨Z2880,(R Z7006 u70 70),Z2880,Z2880⟩⟩,⟨⟨Z685,Z4088,Z685,Z685⟩,⟨Z1347,Z4963,Z1347,Z1347⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6308 u94 94),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3100,(R (R (R Z7250 u34 34) u98 98) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z868 65),Z4448,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1510,Z5165,Z1510,Z1510⟩,⟨Z2568,Z6684,Z2568,Z2568⟩,⟨Z3271,(R (R Z7568 u34 34) u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3546,(R (R Z7758 u34 34) u98 98),(R Z167 u8 8)⟩,⟨(R (R Z1066 u5 5) u53 53),(R (R Z4754 u8 8) u72 72),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1838,(R Z5568 u120 120),Z1838,Z1838⟩,⟨(R u38 Z2770 38),(R Z6938 u70 70),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3830,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1188,(R (R Z4849 u8 8) u72 72),Z1188,Z1188⟩,⟨Z2230,(R Z5843 u120 120),Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R Z7026 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z742,(R Z4176 u120 120),Z742,Z742⟩,⟨(R u91 Z1383 91),Z5034,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R (R Z6364 u34 34) u98 98),Z2438,Z2438⟩,⟨(R u121 Z3150 121),(R (R Z7413 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z922,Z4524,Z922,Z922⟩,⟨(R u27 Z1560 27),Z5214,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,(R Z6730 u70 70),Z2616,Z2616⟩,⟨Z3291,Z7624,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z7674,(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4632,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1626,Z5403,Z1626,Z1626⟩,⟨Z2654,(R (R Z6839 u34 34) u98 98),Z2654,Z2654⟩⟩,⟨⟨Z343,Z3619,(R Z7802 u108 108),Z343⟩,⟨Z1099,(R (R Z4782 u8 8) u72 72),Z1099,Z1099⟩,⟨Z2011,Z5674,Z2011,Z2011⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z6971 u70 70) u94 94),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z593,Z3883,Z593,Z593⟩,⟨Z1219,(R (R Z4873 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z5992 u34 34) u98 98),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z2976 121),(R (R Z7131 u34 34) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z793,Z4312,Z793,Z793⟩,⟨(R u91 Z1421 91),Z5089,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2463,(R (R Z6548 u34 34) u98 98),Z2463,Z2463⟩,⟨(R Z3208 u94 94),Z7460,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R (R Z7712 u94 94) u108 108),(R u65 Z63 65)⟩,⟨Z1013,Z4700,Z1013,Z1013⟩,⟨Z1657,Z5462,Z1657,Z1657⟩,⟨Z2676,Z6862,Z2676,Z2676⟩⟩,⟨⟨Z478,Z3727,(R Z7832 u108 108),Z478⟩,⟨Z1122,(R (R Z4800 u8 8) u72 72),Z1122,Z1122⟩,⟨Z2112,(R Z5747 u120 120),Z2112,Z2112⟩,⟨Z2867,(R (R (R (R Z6994 u34 34) u70 70) u98 98) u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u77 Z656 77),(R (R Z4024 u8 8) u72 72),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2376 u102 102),(R Z6096 u70 70),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3052,Z7215,Z3052,Z3052⟩⟩,⟨⟨Z819,Z4384,Z819,Z819⟩,⟨(R u77 Z1487 77),Z5127,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2519 121),Z6618,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3258,(R Z7519 u94 94),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R (R Z7746 u34 34) u98 98),(R u65 Z126 65)⟩,⟨Z1033,(R (R Z4742 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1815,(R Z5495 u120 120),Z1815,Z1815⟩,⟨(R u101 Z2734 101),(R Z6900 u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,⟨Z1167,(R (R Z4827 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2209,Z5799,Z2209,Z2209⟩,⟨(R u57 Z2915 57),(R Z7014 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z689,(R Z4108 u120 120),Z689,Z689⟩,⟨(R Z1356 u94 94),Z5005,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2415,(R (R Z6312 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3105,(R (R Z7254 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z898,Z4464,Z898,Z898⟩,⟨Z1514,Z5177,Z1514,Z1514⟩,⟨Z2580,(R Z6713 u70 70),Z2580,Z2580⟩,⟨Z3275,(R Z7582 u94 94),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z182,Z3564,(R (R Z7762 u34 34) u98 98),Z182⟩,⟨Z1070,(R (R Z4758 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1863,(R Z5581 u120 120),Z1863,Z1863⟩,⟨Z2788,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1194,(R (R Z4853 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2235,Z5851,Z2235,Z2235⟩,⟨(R u121 Z2943 121),(R Z7033 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u77 Z754 77),Z4196,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u91 Z1388 91),Z5041,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2442,(R (R Z6454 u34 34) u98 98),Z2442,Z2442⟩,⟨Z3173,Z7428,Z3173,Z3173⟩⟩,⟨⟨Z927,(R Z4540 u120 120),Z927,Z927⟩,⟨(R u27 Z1570 27),Z5292,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2627,Z6760,Z2627,Z2627⟩,⟨Z3297,(R (R Z7643 u34 34) u98 98),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,Z7682,(R u65 Z27 65)⟩,⟨(R u91 Z980 91),Z4648,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1632,Z5409,Z1632,Z1632⟩,⟨Z2658,(R (R Z6843 u34 34) u98 98),Z2658,Z2658⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3645,Z7808,(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1103,(R (R Z4787 u8 8) u72 72),Z1103,Z1103⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z5693,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6976 u70 70),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z605,(R (R Z3976 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1227 u8 8),(R (R (R Z4879 u8 8) u72 72) u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2342,(R (R Z6060 u70 70) u94 94),Z2342,Z2342⟩,⟨(R u121 Z2980 121),(R (R Z7135 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z800,Z4328,Z800,Z800⟩,⟨(R u91 Z1425 91),Z5095,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2470,(R (R Z6556 u34 34) u98 98),Z2470,Z2470⟩,⟨Z3219,Z7467,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R (R (R Z7734 u34 34) u98 98) u108 108),Z88⟩,⟨Z1018,(R Z4716 u120 120),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5470,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,Z6874,Z2683,Z2683⟩⟩,⟨⟨Z483,Z3752,Z7851,Z483⟩,⟨(R (R Z1142 u70 70) u94 94),(R (R Z4808 u8 8) u72 72),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2150,Z5751,Z2150,Z2150⟩,⟨Z2872,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),(R (R Z4040 u8 8) u72 72),(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4902 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2381 u102 102),(R Z6128 u94 94),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3075,Z7229,Z3075,Z3075⟩⟩,⟨⟨(R Z827 u72 72),(R Z4408 u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨(R u121 Z2532 121),(R Z6632 u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3263,(R (R (R Z7524 u34 34) u98 98) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z139,Z3512,(R (R (R Z7750 u34 34) u98 98) u108 108),Z139⟩,⟨Z1037,(R (R Z4746 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1824,(R Z5504 u120 120),Z1824,Z1824⟩,⟨(R u101 Z2742 101),(R Z6908 u70 70),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z507,Z3818,Z507,Z507⟩,⟨Z1178,(R (R Z4836 u8 8) u72 72),Z1178,Z1178⟩,⟨(R Z2220 u108 108),Z5814,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),(R (R Z7018 u70 70) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 Z698 77),Z4132,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1371 27),Z5014,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2429 u103 103),Z6328,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u121 Z3132 121),Z7267,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z908,Z4488,Z908,Z908⟩,⟨Z1518,Z5184,Z1518,Z1518⟩,⟨(R Z2590 u98 98),(R Z6719 u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3279,(R (R (R Z7590 u34 34) u98 98) u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3570,(R (R Z7766 u34 34) u98 98),(R Z189 u72 72)⟩,⟨Z1081,(R (R Z4762 u8 8) u72 72),Z1081,Z1081⟩,⟨(R (R Z1868 u98 98) u108 108),Z5596,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6954 u70 70),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1198,(R (R Z4857 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2239,Z5855,Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R (R Z7072 u34 34) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z761 77),Z4260,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u91 Z1392 91),Z5065,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2446,(R (R (R Z6494 u34 34) u94 94) u98 98),Z2446,Z2446⟩,⟨Z3180,(R (R Z7445 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z931,Z4556,Z931,Z931⟩,⟨(R u91 Z1585 91),(R Z5323 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2641,(R (R Z6796 u34 34) u98 98),Z2641,Z2641⟩,⟨Z3306,(R (R Z7647 u34 34) u98 98),Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u120 120),Z7656,(R u1 Z5 1)⟩,⟨Z936,Z4596,Z936,Z936⟩,⟨(R u91 Z1596 91),Z5376,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,Z6823,Z2647,Z2647⟩⟩,⟨⟨(R u38 Z267 38),Z3593,Z7775,(R u38 Z267 38)⟩,⟨(R Z1092 u69 69),(R (R Z4767 u8 8) u72 72),(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5636,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨Z2813,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z578,Z3875,Z578,Z578⟩,⟨Z1205,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1205,Z1205⟩,⟨(R u101 Z2304 101),(R Z5863 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2952 57),(R (R Z7108 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z770,Z4284,Z770,Z770⟩,⟨(R u27 Z1398 27),Z5076,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2452,(R (R Z6534 u34 34) u98 98),Z2452,Z2452⟩,⟨Z3195,(R (R Z7450 u34 34) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z35,Z3376,(R (R (R Z7691 u34 34) u94 94) u98 98),Z35⟩,⟨Z1001,Z4672,Z1001,Z1001⟩,⟨Z1650,(R Z5427 u120 120),Z1650,Z1650⟩,⟨Z2663,Z6848,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z441 65),Z3690,Z7814,(R u65 Z441 65)⟩,⟨Z1108,(R (R Z4793 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u57 Z2067 57),Z5723,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2860,(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3996 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1249 u120 120),(R (R Z4888 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2358,(R (R Z6074 u70 70) u108 108),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7193,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z806,Z4352,Z806,Z806⟩,⟨(R u91 Z1430 91),Z5107,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2481,(R (R Z6566 u34 34) u98 98),Z2481,Z2481⟩,⟨Z3239,Z7499,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3470,(R (R Z7739 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1026,(R (R Z4733 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5484 u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2694 u120 120),(R (R (R Z6891 u34 34) u70 70) u98 98),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z489,Z3760,Z489,Z489⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R Z4814 u8 8) u72 72),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R Z2168 u98 98),(R Z5779 u120 120),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2877,(R Z7003 u70 70),Z2877,Z2877⟩⟩,⟨⟨Z682,Z4068,Z682,Z682⟩,⟨Z1329,Z4958,Z1329,Z1329⟩,⟨Z2401,(R (R Z6194 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3093,(R Z7244 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z859 65),Z4428,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1507,(R Z5153 u120 120),Z1507,Z1507⟩,⟨Z2563,Z6663,Z2563,Z2563⟩,⟨Z3268,(R (R Z7529 u34 34) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3524,(R (R Z7755 u34 34) u98 98),(R Z164 u8 8)⟩,⟨Z1042,(R (R Z4751 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1835,(R Z5538 u120 120),Z1835,Z1835⟩,⟨Z2764,(R Z6914 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u27 Z518 27),Z3825,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1184,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1184,Z1184⟩,⟨Z2226,Z5829,Z2226,Z2226⟩,⟨(R u121 Z2936 121),(R Z7023 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨(R u91 Z1380 91),Z5029,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,Z6344,Z2435,Z2435⟩,⟨(R u121 Z3143 121),Z7282,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,Z4512,Z918,Z918⟩,⟨(R u27 Z1554 27),Z5192,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,(R Z6726 u70 70),Z2600,Z2600⟩,⟨Z3284,(R (R Z7595 u34 34) u98 98),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,Z7665,(R u1 Z15 1)⟩,⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1620,Z5387,Z1620,Z1620⟩,⟨Z2651,(R (R Z6832 u94 94) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3613,Z7796,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1096,(R (R Z4778 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u38 (R u37 Z1913 37) 38),(R Z5659 u120 120),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z6966 u70 70),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z588,Z3880,Z588,Z588⟩,⟨Z1212,(R (R Z4869 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z2313 101),(R Z5871 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2973 121),(R (R Z7128 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z787,(R Z4300 u120 120),Z787,Z787⟩,⟨(R u27 Z1402 27),(R Z5084 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2456,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2456,Z2456⟩,⟨Z3205,Z7456,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R (R (R Z7695 u34 34) u94 94) u98 98),(R u1 Z40 1)⟩,⟨Z1008,Z4688,Z1008,Z1008⟩,⟨(R Z1654 u94 94),Z5443,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2667,(R Z6856 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3713,(R Z7822 u108 108),Z459⟩,⟨Z1112,(R (R Z4797 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u121 Z2102 121),Z5736,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2864,(R (R Z6988 u70 70) u94 94),Z2864,Z2864⟩⟩,⟨⟨(R u77 Z647 77),(R (R Z4012 u8 8) u72 72),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4892 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2368,(R Z6084 u70 70),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7203,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z813,Z4368,Z813,Z813⟩,⟨Z1469,Z5119,Z1469,Z1469⟩,⟨(R Z2487 u108 108),(R Z6602 u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3246,Z7506,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R (R Z7743 u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1030,(R (R Z4738 u8 8) u72 72),Z1030,Z1030⟩,⟨(R Z1812 u103 103),Z5491,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2699 u120 120),(R Z6896 u70 70),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z498,Z3776,Z498,Z498⟩,⟨Z1158,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨Z2179,(R Z5785 u120 120),Z2179,Z2179⟩,⟨Z2881,(R Z7008 u70 70),Z2881,Z2881⟩⟩,⟨⟨Z686,Z4092,Z686,Z686⟩,⟨Z1353,Z4983,Z1353,Z1353⟩,⟨(R Z2407 u39 39),(R (R Z6309 u34 34) u98 98),(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨(R Z3101 u108 108),(R (R Z7251 u34 34) u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u65 Z875 65),Z4452,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1511,Z5171,Z1511,Z1511⟩,⟨Z2571,Z6694,Z2571,Z2571⟩,⟨Z3272,Z7570,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z175,Z3547,(R (R Z7759 u34 34) u98 98),Z175⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z4755 u8 8) u72 72),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1850,Z5569,Z1850,Z1850⟩,⟨Z2771,(R Z6942 u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1189,(R (R Z4850 u8 8) u72 72),Z1189,Z1189⟩,⟨Z2231,(R Z5847 u120 120),Z2231,Z2231⟩,⟨(R u121 Z2940 121),(R Z7027 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z751 77),Z4180,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1384 91),Z5035,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,(R Z6406 u94 94),Z2439,Z2439⟩,⟨Z3155,Z7415,Z3155,Z3155⟩⟩,⟨⟨Z924,Z4528,Z924,Z924⟩,⟨(R u27 Z1564 27),Z5215,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2621,(R (R Z6738 u34 34) u98 98),Z2621,Z2621⟩,⟨Z3293,Z7629,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z7676,(R u65 Z23 65)⟩,⟨(R u91 Z973 91),(R Z4636 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1628,(R Z5404 u120 120),Z1628,Z1628⟩,⟨Z2655,(R (R Z6840 u34 34) u98 98),Z2655,Z2655⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3620,Z7803,(R (R Z347 u69 69) u72 72)⟩,⟨Z1100,(R (R Z4783 u8 8) u72 72),Z1100,Z1100⟩,⟨(R u38 Z2025 38),Z5675,(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨Z2845,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2845,Z2845⟩⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,⟨(R Z1222 u8 8),(R (R Z4874 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z6030 u70 70),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z2977 121),(R (R Z7132 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z796,Z4316,Z796,Z796⟩,⟨(R u91 Z1422 91),Z5090,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2464,(R (R Z6550 u34 34) u98 98),Z2464,Z2464⟩,⟨(R Z3209 u94 94),Z7463,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,(R Z7721 u94 94),(R u65 Z64 65)⟩,⟨Z1014,Z4704,Z1014,Z1014⟩,⟨(R Z1658 u94 94),Z5463,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2677,Z6869,Z2677,Z2677⟩⟩,⟨⟨Z480,Z3729,Z7836,Z480⟩,⟨Z1125,(R (R Z4801 u8 8) u72 72),Z1125,Z1125⟩,⟨Z2117,(R Z5748 u120 120),Z2117,Z2117⟩,⟨Z2868,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u77 Z657 77),(R (R Z4028 u8 8) u72 72),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2377 u102 102),(R Z6100 u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3069,(R (R Z7217 u34 34) u98 98),Z3069,Z3069⟩⟩,⟨⟨Z822,Z4388,Z822,Z822⟩,⟨(R u77 Z1493 77),Z5128,(R u77 Z1493 77),(R u77 Z1493 77)⟩,⟨(R u121 Z2523 121),Z6622,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3259,(R Z7520 u94 94),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R (R Z7747 u34 34) u98 98),(R u65 Z127 65)⟩,⟨Z1034,(R (R Z4743 u8 8) u72 72),Z1034,Z1034⟩,⟨(R Z1817 u103 103),Z5496,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2736 101),(R Z6905 u70 70),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨Z502,Z3786,Z502,Z502⟩,⟨Z1175,(R (R Z4828 u8 8) u72 72),Z1175,Z1175⟩,⟨Z2214,(R Z5803 u120 120),Z2214,Z2214⟩,⟨(R u57 Z2916 57),(R Z7015 u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z690,Z4112,Z690,Z690⟩,⟨(R Z1358 u94 94),(R Z5008 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2418,Z6316,Z2418,Z2418⟩,⟨(R u57 Z3106 57),(R (R Z7255 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z901,Z4468,Z901,Z901⟩,⟨Z1515,Z5178,Z1515,Z1515⟩,⟨Z2582,(R Z6714 u70 70),Z2582,Z2582⟩,⟨Z3276,(R Z7586 u94 94),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z183,Z3566,(R (R Z7763 u34 34) u98 98),Z183⟩,⟨Z1072,(R (R Z4759 u8 8) u72 72),Z1072,Z1072⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5583 u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2797,(R Z6950 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z554 91),Z3861,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1195,(R (R Z4854 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2236,Z5852,Z2236,Z2236⟩,⟨(R u121 Z2944 121),(R Z7035 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z755,Z4212,Z755,Z755⟩,⟨(R u91 Z1389 91),(R Z5043 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,(R (R Z6456 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3174,(R (R (R Z7434 u34 34) u94 94) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z928,Z4544,Z928,Z928⟩,⟨(R u27 Z1571 27),Z5318,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2630,Z6761,Z2630,Z2630⟩,⟨Z3300,(R (R Z7644 u34 34) u98 98),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,Z7683,(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4652,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,Z5410,Z1640,Z1640⟩,⟨Z2659,(R (R Z6844 u34 34) u98 98),Z2659,Z2659⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3647,Z7810,(R (R Z352 u69 69) u103 103)⟩,⟨Z1104,(R (R Z4788 u8 8) u72 72),Z1104,Z1104⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5695,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6977 u70 70),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z608,(R (R Z3980 u8 8) u72 72),Z608,Z608⟩,⟨Z1228,(R (R Z4882 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2345,(R (R (R Z6062 u34 34) u70 70) u98 98),Z2345,Z2345⟩,⟨(R u121 Z2981 121),(R (R Z7136 u34 34) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4332,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1426 91),(R Z5098 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,(R (R Z6558 u34 34) u98 98),Z2471,Z2471⟩,⟨Z3232,(R Z7468 u108 108),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R (R Z7735 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z1019,(R Z4720 u120 120),Z1019,Z1019⟩,⟨Z1765,Z5473,Z1765,Z1765⟩,⟨Z2687,Z6878,Z2687,Z2687⟩⟩,⟨⟨Z484,Z3754,Z484,Z484⟩,⟨(R Z1143 u94 94),(R (R (R Z4809 u8 8) u72 72) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2162,Z5752,Z2162,Z2162⟩,⟨Z2873,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2873,Z2873⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z4044 u8 8) u72 72),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1307,(R (R Z4903 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2382,(R (R Z6130 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3076,Z7232,Z3076,Z3076⟩⟩,⟨⟨(R Z828 u72 72),Z4412,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1503,Z5141,Z1503,Z1503⟩,⟨Z2537,(R Z6636 u108 108),Z2537,Z2537⟩,⟨Z3264,(R (R Z7525 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3517,(R (R (R Z7751 u34 34) u98 98) u108 108),Z141⟩,⟨Z1038,(R (R (R Z4747 u8 8) u72 72) u120 120),Z1038,Z1038⟩,⟨Z1825,(R Z5505 u120 120),Z1825,Z1825⟩,⟨(R u101 Z2745 101),(R Z6909 u70 70),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z508,Z3820,Z508,Z508⟩,⟨Z1180,(R (R Z4838 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z2221 u108 108),Z5816,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),(R (R Z7019 u70 70) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 Z701 77),Z4140,(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u27 Z1374 27),(R Z5017 u120 120),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2430 u103 103),Z6332,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u121 Z3136 121),Z7268,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z910,Z4496,Z910,Z910⟩,⟨Z1519,(R Z5187 u120 120),Z1519,Z1519⟩,⟨(R Z2591 u98 98),(R (R Z6720 u70 70) u94 94),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3280,(R (R Z7591 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3572,(R (R Z7767 u34 34) u98 98),(R Z190 u72 72)⟩,⟨Z1083,(R (R Z4763 u8 8) u72 72),Z1083,Z1083⟩,⟨(R (R Z1870 u98 98) u108 108),Z5601,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2804 u102 102),(R Z6956 u70 70),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1199,(R (R Z4858 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨(R u57 Z2948 57),(R (R Z7085 u34 34) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z764 77),Z4264,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u91 Z1393 91),Z5066,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2447,(R (R (R Z6496 u34 34) u94 94) u98 98),Z2447,Z2447⟩,⟨Z3181,(R (R (R Z7446 u34 34) u98 98) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z932,(R Z4576 u120 120),Z932,Z932⟩,⟨(R u91 Z1586 91),Z5324,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2642,Z6800,Z2642,Z2642⟩,⟨Z3309,(R (R Z7648 u34 34) u98 98),Z3309,Z3309⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3316 u120 120),Z7661,(R u1 Z6 1)⟩,⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z5377,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2648,Z6825,Z2648,Z2648⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3596,Z7786,(R (R Z268 u5 5) u8 8)⟩,⟨(R Z1093 u69 69),(R (R Z4774 u8 8) u72 72),(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5637,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2815,(R Z6962 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z580,Z3876,Z580,Z580⟩,⟨Z1206,(R (R Z4865 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 Z2307 101),(R Z5865 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2953 57),Z7110,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z775,Z4288,Z775,Z775⟩,⟨(R u27 Z1399 27),Z5077,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2453,(R (R Z6536 u34 34) u98 98),Z2453,Z2453⟩,⟨Z3196,(R (R Z7451 u34 34) u98 98),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R (R (R Z7692 u34 34) u94 94) u98 98),(R u1 Z36 1)⟩,⟨Z1002,Z4676,Z1002,Z1002⟩,⟨Z1651,Z5431,Z1651,Z1651⟩,⟨Z2664,(R Z6849 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3691,Z7817,(R u77 (R u65 Z443 65) 77)⟩,⟨Z1109,(R (R Z4794 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u121 Z2093 121),Z5724,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2861,(R (R Z6983 u70 70) u94 94),Z2861,Z2861⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4000 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4889 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2359,(R (R Z6076 u70 70) u108 108),Z2359,Z2359⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7194,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z807,(R Z4356 u120 120),Z807,Z807⟩,⟨Z1446,(R Z5111 u120 120),Z1446,Z1446⟩,⟨(R Z2482 u108 108),(R (R Z6568 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3240,(R Z7501 u94 94),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3471,(R (R Z7740 u34 34) u98 98),(R u1 Z104 1)⟩,⟨Z1027,(R (R Z4735 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1799,Z5485,Z1799,Z1799⟩,⟨(R Z2695 u120 120),(R Z6892 u70 70),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z491,Z3762,Z491,Z491⟩,⟨Z1148,(R (R Z4815 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2169 u98 98) u108 108),Z5780,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2878,(R Z7004 u70 70),Z2878,Z2878⟩⟩,⟨⟨Z683,Z4080,Z683,Z683⟩,⟨Z1330,Z4959,Z1330,Z1330⟩,⟨(R (R Z2403 u39 39) u45 45),Z6296,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3096,(R (R Z7248 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z862 65),Z4436,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1508,Z5154,Z1508,Z1508⟩,⟨(R Z2564 u34 34),Z6664,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3269,Z7533,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z165,Z3525,(R (R Z7756 u34 34) u98 98),Z165⟩,⟨Z1044,(R (R Z4752 u8 8) u72 72),Z1044,Z1044⟩,⟨Z1836,Z5552,Z1836,Z1836⟩,⟨Z2766,(R Z6916 u70 70),Z2766,Z2766⟩⟩,⟨⟨(R u27 Z522 27),Z3828,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1186,(R (R Z4846 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2227,(R Z5832 u120 120),Z2227,Z2227⟩,⟨(R u121 Z2937 121),(R Z7024 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z733,Z4168,Z733,Z733⟩,⟨(R u91 Z1381 91),(R Z5032 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2436,Z6348,Z2436,Z2436⟩,⟨(R u121 Z3144 121),(R (R Z7401 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z920,Z4516,Z920,Z920⟩,⟨(R u27 Z1558 27),Z5199,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2606,(R Z6727 u70 70),Z2606,Z2606⟩,⟨Z3288,Z7599,Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3339,(R Z7667 u108 108),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1621,Z5392,Z1621,Z1621⟩,⟨Z2652,(R Z6833 u94 94),Z2652,Z2652⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3614,(R Z7797 u108 108),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1097,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1097,Z1097⟩,⟨(R u38 (R u37 Z1914 37) 38),Z5661,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z6968 u70 70),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z589,Z3881,Z589,Z589⟩,⟨Z1214,(R (R Z4871 u8 8) u72 72),Z1214,Z1214⟩,⟨(R u101 Z2316 101),(R Z5988 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2974 121),(R (R Z7129 u34 34) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z789,Z4304,Z789,Z789⟩,⟨(R u27 Z1403 27),Z5085,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2458,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2458,Z2458⟩,⟨(R Z3206 u94 94),Z7457,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R (R (R Z7696 u34 34) u94 94) u98 98),(R u1 Z41 1)⟩,⟨Z1011,Z4692,Z1011,Z1011⟩,⟨(R Z1655 u94 94),Z5452,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2672,Z6858,Z2672,Z2672⟩⟩,⟨⟨Z471,Z3715,(R Z7826 u108 108),Z471⟩,⟨Z1114,(R (R Z4798 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u121 Z2106 121),Z5737,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2865,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2865,Z2865⟩⟩,⟨⟨(R u77 Z648 77),(R (R Z4016 u8 8) u72 72),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,(R Z6088 u70 70),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7205 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z815,Z4372,Z815,Z815⟩,⟨(R Z1470 u13 13),Z5125,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u57 Z2490 57),Z6610,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,Z7509,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R (R Z7744 u34 34) u98 98),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z4740 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5493,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2729 101),(R Z6897 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z499,Z3780,Z499,Z499⟩,⟨Z1163,(R (R Z4823 u8 8) u72 72),Z1163,Z1163⟩,⟨Z2193,Z5789,Z2193,Z2193⟩,⟨Z2884,(R Z7010 u70 70),Z2884,Z2884⟩⟩,⟨⟨Z687,Z4096,Z687,Z687⟩,⟨(R Z1354 u94 94),Z4988,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2411,(R (R Z6310 u34 34) u98 98),Z2411,Z2411⟩,⟨(R Z3102 u108 108),(R (R Z7252 u34 34) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z878,(R Z4456 u120 120),Z878,Z878⟩,⟨Z1512,(R Z5174 u120 120),Z1512,Z1512⟩,⟨Z2574,Z6696,Z2574,Z2574⟩,⟨Z3273,Z7574,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z176,Z3550,(R (R Z7760 u34 34) u98 98),Z176⟩,⟨(R (R Z1068 u5 5) u53 53),(R (R Z4756 u8 8) u72 72),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z1851,Z5578,Z1851,Z1851⟩,⟨Z2784,(R Z6945 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1190,(R (R Z4851 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2232,(R Z5848 u120 120),Z2232,Z2232⟩,⟨(R u121 Z2941 121),(R Z7028 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 Z752 77),Z4184,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1385 91),(R Z5038 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2440,(R (R Z6410 u34 34) u98 98),Z2440,Z2440⟩,⟨Z3158,(R (R Z7424 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z925,Z4532,Z925,Z925⟩,⟨(R u27 Z1565 27),Z5221,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2623,(R (R Z6754 u34 34) u98 98),Z2623,Z2623⟩,⟨Z3294,(R (R (R Z7633 u34 34) u94 94) u98 98),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,Z7678,(R u65 Z25 65)⟩,⟨(R u91 Z977 91),Z4640,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1630,Z5405,Z1630,Z1630⟩,⟨Z2656,(R (R (R Z6841 u34 34) u98 98) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3642,Z7804,(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨Z1101,(R (R Z4784 u8 8) u72 72),Z1101,Z1101⟩,⟨Z2028,Z5677,Z2028,Z2028⟩,⟨Z2847,(R Z6973 u70 70),Z2847,Z2847⟩⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,⟨(R Z1224 u8 8),(R (R Z4876 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2329,(R Z6032 u70 70),Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R (R Z7133 u34 34) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4320,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1423 91),Z5091,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2465,(R (R Z6552 u34 34) u98 98),Z2465,Z2465⟩,⟨(R Z3210 u94 94),Z7464,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3413,(R Z7728 u94 94),(R u65 Z69 65)⟩,⟨Z1015,Z4708,Z1015,Z1015⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5467,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2681,Z6870,Z2681,Z2681⟩⟩,⟨⟨Z481,Z3745,Z7840,Z481⟩,⟨Z1128,(R (R Z4802 u8 8) u72 72),Z1128,Z1128⟩,⟨Z2130,(R Z5749 u120 120),Z2130,Z2130⟩,⟨Z2869,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u77 Z660 77),(R (R Z4032 u8 8) u72 72),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2379 u102 102),Z6112,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3073,Z7219,Z3073,Z3073⟩⟩,⟨⟨(R Z824 u72 72),Z4392,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1495 u94 94),Z5131,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2525 121),Z6625,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3260,(R (R Z7522 u34 34) u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R (R (R Z7748 u34 34) u98 98) u108 108),(R u65 Z129 65)⟩,⟨Z1035,(R (R Z4744 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1818,Z5500,Z1818,Z1818⟩,⟨(R u101 Z2738 101),(R (R Z6906 u70 70) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z504,Z3787,Z504,Z504⟩,⟨Z1176,(R (R Z4831 u8 8) u72 72),Z1176,Z1176⟩,⟨(R Z2217 u108 108),(R Z5812 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2923 57),(R (R Z7016 u70 70) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z691,Z4116,Z691,Z691⟩,⟨(R u27 Z1363 27),Z5009,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2421,Z6318,Z2421,Z2421⟩,⟨(R u57 Z3112 57),(R Z7265 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z904,Z4472,Z904,Z904⟩,⟨Z1516,Z5180,Z1516,Z1516⟩,⟨Z2585,(R Z6717 u70 70),Z2585,Z2585⟩,⟨Z3277,(R (R Z7588 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z187,Z3568,(R (R Z7764 u34 34) u98 98),Z187⟩,⟨Z1077,(R (R Z4760 u8 8) u72 72),Z1077,Z1077⟩,⟨(R (R Z1866 u98 98) u108 108),Z5587,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6952 u70 70) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1196,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1196,Z1196⟩,⟨Z2237,(R Z5853 u120 120),Z2237,Z2237⟩,⟨(R u121 Z2945 121),(R (R Z7043 u34 34) u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,Z4228,Z758,Z758⟩,⟨(R u91 Z1390 91),(R Z5052 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2444,Z6472,Z2444,Z2444⟩,⟨Z3178,(R Z7435 u94 94),Z3178,Z3178⟩⟩,⟨⟨Z929,Z4548,Z929,Z929⟩,⟨(R u91 Z1580 91),Z5320,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2632,(R (R Z6783 u34 34) u98 98),Z2632,Z2632⟩,⟨Z3302,(R (R (R Z7645 u34 34) u98 98) u108 108),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R (R (R Z7688 u34 34) u94 94) u98 98),(R u65 Z32 65)⟩,⟨Z985,(R Z4660 u120 120),Z985,Z985⟩,⟨Z1641,Z5411,Z1641,Z1641⟩,⟨Z2660,(R (R Z6845 u34 34) u98 98),Z2660,Z2660⟩⟩,⟨⟨Z406,Z3649,Z7811,Z406⟩,⟨Z1105,(R (R Z4789 u8 8) u72 72),Z1105,Z1105⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5700,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6978 u70 70),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z612,(R (R Z3984 u8 8) u72 72),Z612,Z612⟩,⟨Z1229,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1229,Z1229⟩,⟨(R u38 Z2347 38),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u38 Z2347 38),(R u38 Z2347 38)⟩,⟨(R u121 Z2982 121),Z7169,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4336,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1427 91),Z5100,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2475,(R (R Z6560 u34 34) u98 98),Z2475,Z2475⟩,⟨Z3233,Z7475,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R (R Z7736 u34 34) u98 98),(R u1 Z90 1)⟩,⟨Z1021,Z4724,Z1021,Z1021⟩,⟨Z1773,Z5474,Z1773,Z1773⟩,⟨Z2688,Z6880,Z2688,Z2688⟩⟩,⟨⟨Z485,Z3755,Z485,Z485⟩,⟨(R Z1144 u70 70),(R (R Z4810 u8 8) u72 72),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5774,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2874,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R (R Z4048 u8 8) u72 72),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1321,Z4913,Z1321,Z1321⟩,⟨Z2388,(R (R Z6132 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3077,Z7234,Z3077,Z3077⟩⟩,⟨⟨(R Z829 u72 72),Z4416,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1504,(R Z5144 u120 120),Z1504,Z1504⟩,⟨Z2541,(R Z6640 u108 108),Z2541,Z2541⟩,⟨Z3265,(R (R Z7526 u34 34) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z161,Z3519,(R (R (R Z7752 u34 34) u98 98) u108 108),Z161⟩,⟨Z1039,(R (R Z4748 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1826,Z5507,Z1826,Z1826⟩,⟨(R u101 Z2746 101),(R (R Z6910 u70 70) u108 108),(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z509,Z3822,Z509,Z509⟩,⟨Z1181,(R (R Z4840 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2222,Z5820,Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R (R Z7020 u70 70) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 Z704 77),Z4148,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u27 Z1377 27),Z5021,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2432 u103 103),Z6336,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨(R u121 Z3137 121),Z7271,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z913,(R Z4500 u120 120),Z913,Z913⟩,⟨Z1520,(R Z5188 u120 120),Z1520,Z1520⟩,⟨(R Z2592 u98 98),(R (R (R Z6721 u34 34) u70 70) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3281,(R (R Z7592 u34 34) u98 98),Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z191,Z3579,(R (R Z7768 u34 34) u98 98),Z191⟩,⟨Z1086,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1086,Z1086⟩,⟨(R u101 Z1898 101),(R Z5604 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6958 u70 70),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨Z1200,(R (R Z4860 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2245,(R Z5857 u120 120),Z2245,Z2245⟩,⟨(R u57 Z2949 57),(R (R Z7097 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z765 77),Z4268,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1394,Z5071,Z1394,Z1394⟩,⟨Z2448,(R Z6500 u94 94),Z2448,Z2448⟩,⟨Z3186,(R (R Z7447 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z933,Z4584,Z933,Z933⟩,⟨(R u91 Z1590 91),Z5354,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2644,(R (R Z6808 u34 34) u98 98),Z2644,Z2644⟩,⟨(R Z3311 u120 120),(R (R Z7649 u34 34) u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z7662,(R u1 Z9 1)⟩,⟨(R u27 Z945 27),(R Z4608 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),(R Z5378 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2649,Z2649⟩⟩,⟨⟨Z300,Z3598,Z7791,Z300⟩,⟨(R Z1094 u69 69),(R (R Z4776 u8 8) u72 72),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z5649 u120 120),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2824,(R (R Z6964 u70 70) u108 108),Z2824,Z2824⟩⟩,⟨⟨Z582,Z3877,Z582,Z582⟩,⟨Z1208,(R (R Z4866 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u101 Z2310 101),(R Z5869 u120 120),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2954 57),(R (R (R Z7118 u34 34) u94 94) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z777,Z4292,Z777,Z777⟩,⟨(R u27 Z1400 27),Z5078,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2454,(R (R Z6538 u34 34) u98 98),Z2454,Z2454⟩,⟨Z3198,(R (R Z7452 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R (R (R Z7693 u34 34) u94 94) u98 98),(R u1 Z37 1)⟩,⟨Z1005,(R Z4680 u120 120),Z1005,Z1005⟩,⟨Z1652,Z5432,Z1652,Z1652⟩,⟨Z2665,Z6852,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z447 65),Z3694,(R Z7818 u108 108),(R u65 Z447 65)⟩,⟨Z1110,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1110,Z1110⟩,⟨(R u121 Z2096 121),(R Z5734 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2862,(R (R (R Z6985 u70 70) u94 94) u108 108),Z2862,Z2862⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4004 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R (R Z4890 u8 8) u72 72) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2365,(R Z6080 u70 70),Z2365,Z2365⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7198,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z809,Z4360,Z809,Z809⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨(R Z2484 u108 108),Z6582,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3241,(R (R Z7502 u34 34) u98 98),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3472,(R (R (R Z7741 u34 34) u98 98) u108 108),(R u65 Z115 65)⟩,⟨Z1028,(R (R Z4736 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1801,Z5487,Z1801,Z1801⟩,⟨(R Z2696 u120 120),(R (R Z6894 u70 70) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z496,Z3763,Z496,Z496⟩,⟨Z1151,(R (R Z4817 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2170,(R Z5783 u120 120),Z2170,Z2170⟩,⟨Z2879,(R Z7005 u70 70),Z2879,Z2879⟩⟩,⟨⟨Z684,Z4084,Z684,Z684⟩,⟨Z1331,(R Z4962 u120 120),Z1331,Z1331⟩,⟨(R (R Z2404 u39 39) u45 45),Z6300,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨(R Z3099 u108 108),(R (R Z7249 u34 34) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4444,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1509,Z5155,Z1509,Z1509⟩,⟨(R Z2567 u34 34),Z6672,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3270,(R Z7567 u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3545,(R (R Z7757 u34 34) u98 98),(R Z166 u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),(R (R Z4753 u8 8) u72 72),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1837,Z5558,Z1837,Z1837⟩,⟨Z2768,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u27 Z531 27),Z3829,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1187,(R (R Z4847 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2229,(R Z5834 u120 120),Z2229,Z2229⟩,⟨(R u121 Z2938 121),(R Z7025 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z734,Z4172,Z734,Z734⟩,⟨(R u91 Z1382 91),Z5033,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2437,(R (R Z6362 u34 34) u98 98),Z2437,Z2437⟩,⟨(R u121 Z3149 121),Z7402,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z921,Z4520,Z921,Z921⟩,⟨(R u27 Z1559 27),Z5201,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2613,(R Z6728 u70 70),Z2613,Z2613⟩,⟨Z3289,Z7607,Z3289,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,Z7673,(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4624,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1622,(R Z5399 u120 120),Z1622,Z1622⟩,⟨Z2653,(R Z6835 u94 94),Z2653,Z2653⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3616,(R Z7798 u108 108),(R (R Z326 u5 5) u39 39)⟩,⟨Z1098,(R (R Z4781 u8 8) u72 72),Z1098,Z1098⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z5668 u120 120),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R Z2831 u39 39),(R Z6970 u70 70),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z592,Z3882,Z592,Z592⟩,⟨Z1216,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1216,Z1216⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R Z5990 u34 34) u98 98),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z2975 121),(R (R (R Z7130 u34 34) u98 98) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z790,Z4308,Z790,Z790⟩,⟨(R u27 Z1404 27),Z5086,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2461,(R (R Z6546 u34 34) u98 98),Z2461,Z2461⟩,⟨(R Z3207 u94 94),Z7459,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3386,(R Z7699 u94 94),(R u1 Z43 1)⟩,⟨Z1012,(R Z4696 u120 120),Z1012,Z1012⟩,⟨(R Z1656 u94 94),(R Z5460 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2675,Z6859,Z2675,Z2675⟩⟩,⟨⟨Z475,Z3716,(R Z7827 u108 108),Z475⟩,⟨Z1115,(R (R Z4799 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u121 Z2109 121),Z5744,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2866,(R (R (R Z6993 u34 34) u70 70) u98 98),Z2866,Z2866⟩⟩,⟨⟨(R u77 Z651 77),(R (R Z4020 u8 8) u72 72),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4895 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,(R Z6092 u70 70),Z2374,Z2374⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7207,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z816,Z4380,Z816,Z816⟩,⟨(R Z1473 u13 13),Z5126,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u121 Z2516 121),Z6612,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3252,(R (R (R Z7512 u34 34) u94 94) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R (R Z7745 u34 34) u98 98),(R u65 Z125 65)⟩,⟨Z1032,(R (R Z4741 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1814 u103 103),Z5494,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2732 101),(R Z6898 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z500,Z3783,Z500,Z500⟩,⟨Z1164,(R (R Z4826 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2207,Z5793,Z2207,Z2207⟩,⟨Z2885,(R Z7012 u70 70),Z2885,Z2885⟩⟩,⟨⟨Z688,Z4104,Z688,Z688⟩,⟨(R Z1355 u94 94),(R Z4998 u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2414,(R (R Z6311 u34 34) u98 98),Z2414,Z2414⟩,⟨(R Z3103 u108 108),(R (R Z7253 u34 34) u98 98),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z883,Z4460,Z883,Z883⟩,⟨Z1513,Z5176,Z1513,Z1513⟩,⟨Z2578,Z6704,Z2578,Z2578⟩,⟨Z3274,(R (R (R Z7578 u34 34) u94 94) u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z181,Z3551,(R (R Z7761 u34 34) u98 98),Z181⟩,⟨Z1069,(R (R Z4757 u8 8) u72 72),Z1069,Z1069⟩,⟨Z1854,Z5580,Z1854,Z1854⟩,⟨Z2786,(R (R Z6948 u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z548 91),Z3859,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1193,(R (R Z4852 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2233,(R Z5849 u120 120),Z2233,Z2233⟩,⟨(R u121 Z2942 121),(R Z7030 u70 70),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z753 77),Z4188,(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1387 91),Z5039,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2441,(R (R Z6412 u34 34) u98 98),Z2441,Z2441⟩,⟨Z3172,Z7426,Z3172,Z3172⟩⟩,⟨⟨Z926,Z4536,Z926,Z926⟩,⟨(R u27 Z1566 27),Z5282,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2626,Z6756,Z2626,Z2626⟩,⟨Z3296,(R Z7640 u94 94),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3355,Z7680,(R u65 Z26 65)⟩,⟨(R u91 Z979 91),Z4644,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1631,(R Z5408 u120 120),Z1631,Z1631⟩,⟨Z2657,(R (R Z6842 u34 34) u98 98),Z2657,Z2657⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3644,Z7807,(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1102,(R (R Z4785 u8 8) u72 72),Z1102,Z1102⟩,⟨(R (R Z2036 u8 8) u39 39),Z5691,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2850,(R (R Z6975 u70 70) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z603,Z3891,Z603,Z603⟩,⟨(R Z1225 u8 8),(R (R Z4877 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2341,(R Z6044 u70 70),Z2341,Z2341⟩,⟨(R u121 Z2979 121),(R (R Z7134 u34 34) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4324,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1424 91),Z5092,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2469,(R (R Z6554 u34 34) u98 98),Z2469,Z2469⟩,⟨Z3211,Z7466,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3415,(R (R Z7733 u34 34) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1016,(R Z4712 u120 120),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5469 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2682,Z6871,Z2682,Z2682⟩⟩,⟨⟨Z482,Z3750,Z7843,Z482⟩,⟨Z1134,(R (R Z4806 u8 8) u72 72),Z1134,Z1134⟩,⟨(R Z2138 u34 34),Z5750,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2870,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4901 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2380 u102 102),Z6120,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3074,(R (R Z7228 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R Z825 u72 72),Z4400,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z6628,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3262,(R (R Z7523 u34 34) u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3510,(R (R (R Z7749 u34 34) u98 98) u108 108),(R u65 Z130 65)⟩,⟨Z1036,(R (R Z4745 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1823,(R Z5503 u120 120),Z1823,Z1823⟩,⟨(R u101 Z2740 101),(R (R (R Z6907 u34 34) u70 70) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z506,Z3799,Z506,Z506⟩,⟨Z1177,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1177,Z1177⟩,⟨(R Z2219 u108 108),(R Z5813 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),(R (R Z7017 u70 70) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z694 u13 13),Z4128,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u27 Z1364 27),Z5011,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2427,(R Z6324 u108 108),Z2427,Z2427⟩,⟨(R u57 Z3118 57),Z7266,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z906,Z4480,Z906,Z906⟩,⟨Z1517,(R Z5183 u120 120),Z1517,Z1517⟩,⟨(R Z2588 u98 98),(R Z6718 u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3278,(R (R Z7589 u34 34) u98 98),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3569,(R (R Z7765 u34 34) u98 98),(R Z188 u72 72)⟩,⟨Z1079,(R (R Z4761 u8 8) u72 72),Z1079,Z1079⟩,⟨(R Z1867 u98 98),Z5591,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6953 u70 70),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3863,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1197,(R (R Z4856 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2238,Z5854,Z2238,Z2238⟩,⟨Z2946,Z7047,Z2946,Z2946⟩⟩,⟨⟨Z759,(R Z4240 u120 120),Z759,Z759⟩,⟨(R u91 Z1391 91),(R Z5053 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2445,Z6488,Z2445,Z2445⟩,⟨Z3179,(R (R Z7444 u34 34) u98 98),Z3179,Z3179⟩⟩,⟨⟨Z930,Z4552,Z930,Z930⟩,⟨(R u91 Z1584 91),Z5321,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2639,(R Z6795 u94 94),Z2639,Z2639⟩,⟨Z3303,(R (R Z7646 u34 34) u98 98),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R (R (R Z7689 u34 34) u94 94) u98 98),(R u65 Z33 65)⟩,⟨Z989,Z4664,Z989,Z989⟩,⟨Z1642,(R Z5412 u120 120),Z1642,Z1642⟩,⟨Z2661,(R (R Z6846 u34 34) u98 98),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z434 65),Z3651,Z7812,(R u65 Z434 65)⟩,⟨Z1106,(R (R Z4791 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R Z5713 u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6979 u70 70),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z3988 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1232,(R (R Z4886 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2348,(R Z6068 u70 70),Z2348,Z2348⟩,⟨Z2998,(R Z7191 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R Z803 u8 8),Z4344,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1428 91),Z5104,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2476,(R (R Z6562 u34 34) u98 98),Z2476,Z2476⟩,⟨Z3234,(R (R Z7491 u34 34) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R (R Z7737 u34 34) u98 98),(R u1 Z91 1)⟩,⟨Z1022,Z4728,Z1022,Z1022⟩,⟨(R (R Z1786 u33 33) u39 39),Z5478,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2689,(R Z6887 u70 70),Z2689,Z2689⟩⟩,⟨⟨Z486,Z3756,Z486,Z486⟩,⟨(R (R Z1145 u70 70) u94 94),(R (R Z4811 u8 8) u72 72),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5775 u120 120),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2875,(R Z7001 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4052,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1324,Z4953,Z1324,Z1324⟩,⟨Z2389,Z6148,Z2389,Z2389⟩,⟨Z3089,Z7235,Z3089,Z3089⟩⟩,⟨⟨Z830,Z4420,Z830,Z830⟩,⟨Z1505,Z5146,Z1505,Z1505⟩,⟨Z2554,Z6656,Z2554,Z2554⟩,⟨Z3266,(R (R Z7527 u34 34) u98 98),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3521,(R (R (R Z7753 u34 34) u98 98) u108 108),(R Z162 u8 8)⟩,⟨Z1040,(R (R Z4749 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1827,Z5535,Z1827,Z1827⟩,⟨Z2748,(R Z6911 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z510,Z3823,Z510,Z510⟩,⟨Z1182,(R (R Z4842 u8 8) u72 72),Z1182,Z1182⟩,⟨Z2224,Z5822,Z2224,Z2224⟩,⟨(R u121 Z2934 121),(R (R Z7021 u70 70) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z710,Z4152,Z710,Z710⟩,⟨(R u91 Z1378 91),Z5022,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2433 u103 103),Z6338,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u121 Z3138 121),Z7278,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z914,Z4504,Z914,Z914⟩,⟨Z1521,(R Z5189 u120 120),Z1521,Z1521⟩,⟨(R Z2593 u98 98),(R Z6722 u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3282,(R (R Z7593 u34 34) u98 98),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3589,(R Z7769 u108 108),(R Z192 u72 72)⟩,⟨(R Z1089 u69 69),(R (R Z4765 u8 8) u72 72),(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R u101 Z1899 101),Z5606,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R Z6959 u70 70),Z2806,Z2806⟩⟩,⟨⟨Z570,Z3873,Z570,Z570⟩,⟨Z1201,(R (R Z4861 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2248,(R Z5859 u120 120),Z2248,Z2248⟩,⟨(R u57 Z2950 57),Z7099,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 Z766 77),Z4272,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u27 Z1395 27),Z5072,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2449,(R (R Z6508 u94 94) u108 108),Z2449,Z2449⟩,⟨Z3187,(R (R Z7448 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z934,Z4588,Z934,Z934⟩,⟨(R u91 Z1591 91),Z5361,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2645,Z6814,Z2645,Z2645⟩,⟨(R Z3312 u120 120),(R (R Z7650 u34 34) u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36515 ok36515)
