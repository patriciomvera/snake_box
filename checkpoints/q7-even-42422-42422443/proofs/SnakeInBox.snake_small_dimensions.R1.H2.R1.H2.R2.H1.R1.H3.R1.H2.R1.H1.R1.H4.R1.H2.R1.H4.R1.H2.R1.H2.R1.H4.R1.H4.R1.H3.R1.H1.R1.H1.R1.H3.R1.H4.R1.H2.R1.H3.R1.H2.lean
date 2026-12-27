import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s26505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 15772115117) (lf 8412499018511429255212) (lf 15772115117) (lf 15772115117)) (node (lf 1925339) (lf 127555362619424) (lf 1925339) (lf 1925339)) (node (lf 17248952559) (lf 6493992582353198022670) (lf 17248952559) (lf 17248952559))) (node (node (lf 10134659219) (lf 1116999922052169780) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 9150666026733141884986) (lf 62125695688749) (lf 62125695688749)) (node (lf 696345) (lf 127558113525811) (lf 696345) (lf 696345)) (node (lf 1121531563521933496) (lf 1044956069761875988) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812111373) (lf 131952670539816) (lf 1812111373) (lf 1812111373)) (node (lf 2023575) (lf 135802302988339) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 846764700003172384) (lf 6510338081) (lf 6510338081)) (node (lf 70927023841377) (lf 8781641058972081029152) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (node (lf 1135012671898730668) (lf 738668407637180430) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1117024664621449384) (lf 1044919785340747788) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178801) (lf 1153049062720667740) (lf 3178801) (lf 3178801)))) (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (node (lf 59927477723173) (lf 9150539918246993887276) (lf 59927477723173) (lf 59927477723173)) (node (lf 14966972559) (lf 990890335318802468) (lf 14966972559) (lf 14966972559)) (node (lf 2023669) (lf 129751902421006) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813074) (lf 1035944475614822484) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 132503030849705) (lf 9298239982621621616704) (lf 132503030849705) (lf 132503030849705)) (node (lf 14967070931) (lf 666609719791747084) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 96767358402586) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239933460) (lf 116559910174766) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12953526425) (lf 98418102960176) (lf 12953526425) (lf 12953526425)) (node (lf 7181492323) (lf 1062946278210371632) (lf 7181492323) (lf 7181492323)) (node (lf 70926084087873) (lf 122056797306916) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 6641602578041397330052) (lf 8264898036627138740254) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 806241100255068180) (lf 12819325103) (lf 12819325103)) (node (lf 68726792429613) (lf 8191093036038052151308) (lf 68726792429613) (lf 68726792429613)) (lf 3522875))) (node (node (node (lf 747680011046158471) (lf 15302418532) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 103915728511117) (lf 7084387489496965791790) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043744303020015894674) (lf 1112518862144634928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 1144039662764933220) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 9298185950421209350228) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 846754804398522382) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067049149) (lf 1044956070164529178) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365609119) (lf 116561118134336) (lf 122608365609119) (lf 122608365609119)) (node (lf 16845856923) (lf 15570722952) (lf 16845856923) (lf 16845856923)) (node (lf 130307766132901) (lf 1071977666720940124) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956250817) (lf 15570698288) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11745419399) (lf 8855446048566051340318) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 738675009270349850) (lf 106115691421857) (lf 106115691421857)) (node (lf 9298226494919463764140) (lf 122055186694156) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244363))) (node (node (node (lf 112161729912964) (lf 1116999920575774750) (lf 112161729912964) (lf 112161729912964)) (node (lf 11879702671) (lf 9298023803242437673012) (lf 11879702671) (lf 11879702671)) (node (lf 135254360342678) (lf 16577691740) (lf 135254360342678) (lf 135254360342678)) (node (lf 16443547829) (lf 8117306064141126238228) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278472) (lf 94568603549726) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857885867424759956) (lf 9298276029010826690656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195679) (lf 127553282048020) (lf 123710025195679) (lf 123710025195679)) (node (lf 2089087) (lf 8191147090228696973344) (lf 2089087) (lf 2089087))) (node (node (lf 6509830169) (lf 123159664394326) (lf 6509830169) (lf 6509830169)) (node (lf 4094074925) (lf 1112492471449255948) (lf 4094074925) (lf 4094074925)) (node (lf 1108013067185963174) (lf 6051198665889813790732) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3162383) (lf 8781641074365243818044) (lf 3162383) (lf 3162383))) (node (node (lf 97318121808009) (lf 7822257249148155150376) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 738678303241830432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762366017742) (lf 9445804899425009385484) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 128654538801314) (lf 7084387488397454164012) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679501) (lf 1153009474127421472) (lf 1679501) (lf 1679501)) (node (lf 132507057856689) (lf 8707601871202370748430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 1144021520219095098) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 9372062984415078187066) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967193) (lf 1112518865097424988) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 8781650059574266019860) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241345549) (lf 102266124582956) (lf 6241345549) (lf 6241345549)) (node (lf 3825639449) (lf 78074452795406) (lf 3825639449) (lf 3825639449)) (node (lf 8657838113) (lf 792723703497883684) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808577) (lf 9445795903220870905888) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894341157) (lf 7896161310237346398232) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592303) (lf 9529876494) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 6051252709085342334988) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 1071986469256413292) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3277185) (lf 11074084997) (lf 11074084997)) (node (lf 12685025453) (lf 9371909854331165917228) (lf 12685025453) (lf 12685025453)) (node (lf 131956429406412) (lf 1062947929356861476) (lf 131956429406412) (lf 131956429406412)) (node (lf 2007219) (lf 8707854072781503954958) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1144030866671910996) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 9372081002112122585152) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846119067) (lf 792710509358350348) (lf 16846119067) (lf 16846119067)) (node (lf 70926889361469) (lf 103364428267546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52228882915343) (lf 136351119769646) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711622809) (lf 1466504) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 999902480496836668) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002305) (lf 140748495257636) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113556504708) (lf 8264916051025648255006) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 1112492471986126868) (lf 17114325167) (lf 17114325167)) (node (lf 13429788191944845590572) (lf 6936768482219049484300) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193))) (node (node (node (lf 83572078723204) (lf 16913031292) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304812884133) (lf 9298023799943902789678) (lf 130304812884133) (lf 130304812884133)) (node (lf 696341) (lf 16577429564) (lf 696341) (lf 696341)) (node (lf 8121131061) (lf 9445426601454356086804) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428900450345598996) (lf 1135039060579942512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568025198314593337380) (lf 9298194957620464107604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763703500) (lf 127552879394830) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224653501) (lf 8781650062872800903194) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592731) (lf 131954281152576) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738222026797) (lf 135805524836460) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041039229092) (lf 1071978766232567902) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9482770506746634698944) (lf 1044956071640924208) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1384489) (lf 9298239963929923944478) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 846761396367941658) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826572574767) (lf 140746884644876) (lf 69826572574767) (lf 69826572574767)) (lf 3195229))) (node (node (node (lf 9961448981879698046982) (lf 1135014319756378152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458762415) (lf 9298185932829023305780) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120885333) (lf 2023656) (lf 8120885333) (lf 8120885333)) (node (lf 974951) (lf 8117360107336654782484) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897410068490) (lf 105563719991326) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 9298276031209849946212) (lf 1564857) (lf 1564857)) (node (lf 122610245099679) (lf 720660611901685786) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 8117414157129253093408) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 1112510063635562508) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803303) (lf 8117234002149041668108) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326223) (lf 130856648556636) (lf 3326223) (lf 3326223))) (node (node (lf 128104447385737) (lf 9298023796645367906344) (lf 128104447385737) (lf 128104447385737)) (node (lf 178127595274244) (lf 1112485875721568288) (lf 178127595274244) (lf 178127595274244)) (node (lf 9372026984762097385646) (lf 6051225688587089690638) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3260781)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 806241101328810020) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 8707655914397899292686) (lf 17248952553) (lf 17248952553))) (node (node (lf 5704458261) (lf 1035935129564659776) (lf 5704458261) (lf 5704458261)) (node (lf 11216124826914795126824) (lf 9371909865326282195008) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6241869851) (lf 1071978769118249054) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 87971265249306) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241394709) (lf 123156845821996) (lf 6241394709) (lf 6241394709)) (node (lf 8120705081) (lf 84671523119130) (lf 8120705081) (lf 8120705081)) (node (lf 17248821471) (lf 999889286357303332) (lf 17248821471) (lf 17248821471)) (node (lf 70926889590897) (lf 8117360116132747804708) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 99517145063587) (lf 9298113859841822457880) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 135805256450062) (lf 4228341791) (lf 4228341791)) (node (lf 16040943843) (lf 8117288045344570212364) (lf 16040943843) (lf 16040943843)) (lf 3359031))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 9371972904725949218860) (lf 11611185293) (lf 11611185293)) (node (lf 16107962574) (lf 846775148047990832) (lf 16107962574) (lf 16107962574)) (node (lf 2023603) (lf 8707863079980758712334) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 1135024766928781398) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880044) (lf 9150548947436481200212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6510321749) (lf 999876092217769996) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 8781496940485470027802) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88521357615255) (lf 105565599039546) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665754) (lf 120958292656220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 14899282014) (lf 7852630117) (lf 7852630117)) (node (lf 141304358772929) (lf 8781641061171104284708) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6912548903) (lf 7896161313535881281566) (lf 6912548903) (lf 6912548903)) (node (lf 35738221944865) (lf 990873288056397844) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127639725) (lf 8707655913298387664908) (lf 139104127639725) (lf 139104127639725)) (lf 3178821))) (node (node (node (lf 92369178402948) (lf 954870333587488792) (lf 92369178402948) (lf 92369178402948)) (node (lf 1433647) (lf 8855446057362144362542) (lf 1433647) (lf 1433647)) (node (lf 134155184283858) (lf 999902477677985843) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980582645) (lf 87970862596116) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 1144052856904466556) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973625493) (lf 9298276022413756923988) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 693635715602530324) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664395965) (lf 9445804907121590779930) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191075032088930599054) (lf 117661971955796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860085) (lf 806229005090111500) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099008067021611172) (lf 140753058726016) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3514795) (lf 9445795912016963928112) (lf 3514795) (lf 3514795))) (node (node (lf 1333096278779019300) (lf 7084333443002902364200) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 141300197728417) (lf 990876586591281178) (lf 141300197728417) (lf 141300197728417)) (node (lf 110621361578709332567638062) (lf 8781641047976964751372) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3211615))) (node (node (node (lf 81605370723245044522893318) (lf 878307492130979886) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819226767) (lf 7896161328929044070458) (lf 12819226767) (lf 12819226767)) (node (lf 6510272537) (lf 15973376110) (lf 6510272537) (lf 6510272537)) (node (lf 2023655) (lf 1044938477575569428) (lf 2023655) (lf 2023655))) (node (node (lf 119857371898002) (lf 125354929586206) (lf 119857371898002) (lf 119857371898002)) (node (lf 1564851) (lf 9298276037806919712880) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161194654) (lf 10335879194) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106334) (lf 120957017227296) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123158188531870) (lf 131956697071716) (lf 123158188531870) (lf 123158188531870)) (node (lf 139100906021037) (lf 1062947927746248716) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506789388457) (lf 9445399575458545303564) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522845) (lf 15839592556) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160329) (lf 8486457129393218813992) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679555) (lf 1112492472791433248) (lf 1679555) (lf 1679555)) (node (lf 62129856946225) (lf 8707556835206096961550) (lf 62129856946225) (lf 62129856946225)) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3473789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 33538393350157) (lf 7896161321232462676012) (lf 33538393350157) (lf 33538393350157)) (node (lf 1827023) (lf 11006271524) (lf 1827023) (lf 1827023)) (node (lf 9445818464107210014896) (lf 1044938477172916238) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516071190661) (lf 1144021520621748288) (lf 99516071190661) (lf 99516071190661)) (node (lf 97318524526761) (lf 9371954901322555981888) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967087323) (lf 130857454428270) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 6493992588950267789338) (lf 17114816699) (lf 17114816699))) (node (node (lf 4093812749) (lf 138550008840236) (lf 4093812749) (lf 4093812749)) (node (lf 12416622761) (lf 87970058002464) (lf 12416622761) (lf 12416622761)) (node (lf 141302345474209) (lf 11812274224) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889394241) (lf 8117414159328276348964) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125906229469349) (lf 9150548914451132366872) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575611) (lf 806232304161914900) (lf 12953575611) (lf 12953575611)) (node (lf 2056427) (lf 6493992581253686394892) (lf 2056427) (lf 2056427)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 13087801408) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 6862999539014284247086) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 990888681219186736) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 9445804900524521013262) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 1135030264486920288) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9150593983432754987092) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 1152998479548645388) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224768221) (lf 129752707727386) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357582479) (lf 131953878499386) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685107355) (lf 122057804283998) (lf 12685107355) (lf 12685107355)) (node (lf 130307766132963) (lf 17180983424) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224686305) (lf 103365904662576) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11342766215) (lf 9150539910550412492830) (lf 11342766215) (lf 11342766215)) (node (lf 96716463925156082222497824) (lf 720660606197432346) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9298240007368016167116) (lf 1044938477038698508) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293509))) (node (node (node (lf 1155085) (lf 1135014318682636312) (lf 1155085) (lf 1155085)) (node (lf 11142112670088899641358) (lf 9298276001523035996206) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1098999269653364884) (lf 1071960077420576828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 8781370836397368541204) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702859460757) (lf 9371954913417183887446) (lf 134702859460757) (lf 134702859460757)) (node (lf 105784551419033653416149022) (lf 846758102933405716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345000124) (lf 8117306070738196004896) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 131955623329876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 806234502648332300) (lf 4362575925) (lf 4362575925)) (node (lf 131407277777123) (lf 78074720927756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244301) (lf 130854501072956) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402149) (lf 6862999535715749363752) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595545776) (lf 127553684004890) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140203907735759) (lf 1062977064804384780) (lf 140203907735759) (lf 140203907735759)) (lf 3457381))) (node (node (node (lf 113261375774854) (lf 1144021519413788718) (lf 113261375774854) (lf 113261375774854)) (node (lf 131404458745999) (lf 9371900854828492554298) (lf 131404458745999) (lf 131404458745999)) (node (lf 794709) (lf 17180917879) (lf 794709) (lf 794709)) (node (lf 141303956185273) (lf 15570468884) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214813717) (lf 139648580960286) (lf 2214813717) (lf 2214813717)) (node (lf 1564823) (lf 135799215906830) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 1062934183582466074) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 130852622024736) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351843) (lf 138553901154406) (lf 1351843) (lf 1351843)) (node (lf 139100905971885) (lf 1153057303689166860) (lf 139100905971885) (lf 139100905971885)) (node (lf 9150666052579048063144) (lf 6936669403027247153164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375401) (lf 140753327095916) (lf 3375401) (lf 3375401))) (node (node (lf 11745468579) (lf 9371900844932887904296) (lf 11745468579) (lf 11745468579)) (node (lf 1794255) (lf 990879885126164512) (lf 1794255) (lf 1794255)) (node (lf 16175194349) (lf 8117288046444081840142) (lf 16175194349) (lf 16175194349)) (lf 3457393))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3408249) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12550791331) (lf 6862999537914772619308) (lf 12550791331) (lf 12550791331)) (node (lf 1053962173398220994) (lf 1062947929088426016) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175194289) (lf 90169483231246) (lf 16175194289) (lf 16175194289))) (node (node (lf 10403094675) (lf 1144021519816441908) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 9298239979323086733370) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120868889) (lf 127558114238556) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315186360) (lf 8707854076080038838292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4093861909) (lf 138549740404776) (lf 4093861909) (lf 4093861909)) (node (lf 9076653869361316282518) (lf 2023475) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 10738532384) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 1044957170078826528) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 1135011022429913260) (lf 792711603165724686) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1925227) (lf 8707556834106585333772) (lf 1925227) (lf 1925227)) (node (lf 3211569) (lf 9445795936206219739228) (lf 3211569) (lf 3211569)))) (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (node (lf 59926403915789) (lf 9298113870836938735660) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 1112510065246175268) (lf 16040714383) (lf 16040714383)) (node (lf 2056437) (lf 130851414065166) (lf 2056437) (lf 2056437))) (node (node (lf 7822230218758660702340) (lf 1080980471888609364) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607919) (lf 9372026958916594040896) (lf 132504104607919) (lf 132504104607919)) (node (lf 16846151899) (lf 693631317556019212) (lf 16846151899) (lf 16846151899)) (node (lf 70926889558109) (lf 8117360110635189665818) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1302559) (lf 123156980039726) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 103366106611772) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 1071953477465129008) (lf 15504023779) (lf 15504023779)) (node (lf 116061638510497148122693696) (lf 15570599972) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8412526040113757855906) (lf 9150341752166807830558) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819325087) (lf 1112485874916261908) (lf 12819325087) (lf 12819325087)) (node (lf 13429788193594314408036) (lf 1044925282898968588) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309885))) (node (node (node (lf 92919001325703) (lf 15436636262) (lf 92919001325703) (lf 92919001325703)) (node (lf 130304812916909) (lf 9150422825756193669166) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 1071955129416925232) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 8117261028144852451348) (lf 8389599349) (lf 8389599349))) (node (node (lf 7895918115861830975622) (lf 1117019164512288870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 9371972926716181774420) (lf 1532083) (lf 1532083)) (node (lf 1008927827197329612) (lf 9530572814) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 141304224719085) (lf 8707854079378573721626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 87421577519247) (lf 117660629778496) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150620029082) (lf 15570370679) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644005) (lf 1153042460013756508) (lf 134705812644005) (lf 134705812644005)) (node (lf 141303956119745) (lf 129754184122416) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15503581351) (lf 9150611968144450551838) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744829) (lf 792718200235491354) (lf 141300197744829) (lf 141300197744829)) (node (lf 9298240007367613317292) (lf 15570403340) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260747))) (node (node (node (lf 13691617421) (lf 878307491728326696) (lf 13691617421) (lf 13691617421)) (node (lf 16040468655) (lf 9371810779537410097204) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145686) (lf 1900595) (lf 135254830145686) (lf 135254830145686)) (node (lf 16443416757) (lf 8707601874500905631764) (lf 16443416757) (lf 16443416757))) (node (node (lf 828750302635262088) (lf 95668115193886) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002839869819446395028) (lf 9372063005305799114848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 1062930885047582740) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023824991) (lf 1044931881311010848) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 6510092321) (lf 125358687682646) (lf 6510092321) (lf 6510092321)) (node (lf 8389107757) (lf 12013633548) (lf 8389107757) (lf 8389107757)) (node (lf 1108016365720846502) (lf 6493920523659648335884) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 122060555403356) (lf 3211535) (lf 3211535))) (node (node (lf 128104984289445) (lf 9150422822457658785832) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728707) (lf 806234503990509600) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017710) (lf 5682263785514463297550) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 128655344124076) (lf 7822257251347178405932) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906611405) (lf 1153019921635999776) (lf 15906611405) (lf 15906611405)) (node (lf 17248952557) (lf 96766553096206) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 954870336271843392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 9372080998813587701818) (lf 62125695672361) (lf 62125695672361)) (node (lf 991257) (lf 1071977669606621276) (lf 991257) (lf 991257)) (node (lf 8523833403) (lf 1153049057888829460) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241624091) (lf 105564659515436) (lf 6241624091) (lf 6241624091)) (node (lf 8120639541) (lf 98415821258766) (lf 8120639541) (lf 8120639541)) (node (lf 15101321437) (lf 846766899026427940) (lf 15101321437) (lf 15101321437)) (node (lf 70927023743073) (lf 9445804910420125663264) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88253503491431971867082756) (lf 8265096191712208519192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 16577052686) (lf 4362592287) (lf 4362592287)) (node (lf 15906726115) (lf 6493974566855176880140) (lf 15906726115) (lf 15906726115)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 13087473688) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 9371954890327439704108) (lf 11879686285) (lf 11879686285)) (node (lf 15034073292) (lf 1153019921904435236) (lf 15034073292) (lf 15034073292)) (node (lf 2056439) (lf 8781641049076476379150) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 1026938375871692886) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607913) (lf 8265105231896812109908) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 846753704886894604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 8117414153830718210074) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882882575) (lf 138550143057966) (lf 52228882882575) (lf 52228882882575)) (node (lf 1531963) (lf 1114231) (lf 1531963) (lf 1531963)) (node (lf 8634112179769926238370) (lf 127555966402620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358969585) (lf 8191345250811324891172) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8412526040113757855876) (lf 9371720695450234617886) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325151) (lf 9932529684) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314358828) (lf 96766418878476) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440961))) (node (node (node (lf 92368171745412) (lf 17047249022) (lf 92368171745412) (lf 92368171745412)) (node (lf 130303739076749) (lf 8265096203806836424750) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820693) (lf 990895278289027123) (lf 6241820693) (lf 6241820693)) (node (lf 8389566565) (lf 6051252713483388846100) (lf 8389566565) (lf 8389566565))) (node (node (lf 88520954929301) (lf 1144046259834699888) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337364) (lf 9150666041026793046100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1135030266232471756) (lf 1062927586512699406) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224522429) (lf 1062977065743908890) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 136352327729216) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575931) (lf 130853897306222) (lf 4362575931) (lf 4362575931)) (node (lf 1062977070778040484) (lf 1153043559525384286) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 9482770504547611443392) (lf 8781641067768174051376) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 26940786663461) (lf 9372080983420424912926) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557171361) (lf 846775146571595802) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438291503) (lf 8191345237617185357836) (lf 69826438291503) (lf 69826438291503)) (lf 3244381))) (node (node (node (lf 9961593097067773902854) (lf 1144021519011135528) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131403519221903) (lf 9150449853951027707962) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167513) (lf 15839158380) (lf 5839167513) (lf 5839167513)) (node (lf 974935) (lf 8191147083631627206676) (lf 974935) (lf 974935))) (node (node (lf 102815008776339) (lf 116558836432926) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 9298240003512342544486) (lf 1515687) (lf 1515687)) (node (lf 140202699612319) (lf 738675010411200538) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 1044938478380875808) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472891) (lf 999897532962947084) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506789404841) (lf 1044916486805815308) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490073) (lf 140752253354076) (lf 3490073) (lf 3490073))) (node (node (lf 101716705222793) (lf 9371810772940340330536) (lf 101716705222793) (lf 101716705222793)) (node (lf 876635) (lf 846764694902824992) (lf 876635) (lf 876635)) (node (lf 9372022478413690945710) (lf 6493947546356924235790) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 8855301941074556616748) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 846766893926080548) (lf 7449862223) (lf 7449862223)) (node (lf 141303419314353) (lf 8781442890692871716878) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5704687637) (lf 1080971125838446656) (lf 5704687637) (lf 5704687637)) (node (lf 11216124835161333678124) (lf 8855446067257749012544) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6376087635) (lf 1112519964743286878) (lf 6376087635) (lf 6376087635)) (node (lf 16980598971) (lf 8117288053041151606810) (lf 16980598971) (lf 16980598971))) (node (node (lf 4093911053) (lf 125355869110316) (lf 4093911053) (lf 4093911053)) (node (lf 8120639529) (lf 135800021909530) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 1062939681140604964) (lf 15101321377) (lf 15101321377)) (node (lf 70926889590881) (lf 8191147092427720228900) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229436579) (lf 9371900836136794882072) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 1112518859862933518) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 1044923083875680268) (lf 16846282987) (lf 16846282987)) (lf 3424567))) (node (node (node (lf 1543626759) (lf 13087653934) (lf 1543626759) (lf 1543626759)) (node (lf 15906218149) (lf 9298239971626505338924) (lf 15906218149) (lf 15906218149)) (node (lf 16107962572) (lf 11811577904) (lf 16107962572) (lf 16107962572)) (node (lf 2056419) (lf 1062977064938602510) (lf 2056419) (lf 2056419))) (node (node (lf 10671562903) (lf 1144031966183538774) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880040) (lf 9298122900026426048596) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8389402717) (lf 127552745177100) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 120956614574106) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357615247) (lf 116560715481146) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819341499) (lf 120955406835804) (lf 12819341499) (lf 12819341499)) (node (lf 7315693605) (lf 1900680) (lf 7315693605) (lf 7315693605)) (node (lf 141304224751857) (lf 9445723847825856102436) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6912598055) (lf 8265096195010743402526) (lf 6912598055) (lf 6912598055)) (node (lf 70922862567473) (lf 1071955127537877012) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 8781442889593360089100) (lf 139104396091621) (lf 139104396091621)) (lf 3195205))) (node (node (node (lf 106507) (lf 1026927927625547800) (lf 106507) (lf 106507)) (node (lf 26941189316623) (lf 9150620984139798331438) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960574963860) (lf 127555965780019) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712114405) (lf 8117288049742616723476) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349909) (lf 86871619387416) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702591025317) (lf 9372062998708729348180) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701855) (lf 720657313366802452) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104127525053) (lf 6493992592248802672672) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094124077) (lf 1112473779751305228) (lf 4094124077) (lf 4094124077)) (node (lf 1892455) (lf 1071986462813962348) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 120958896275516) (lf 3383707) (lf 3383707))) (node (node (lf 1333096279248805926) (lf 7822203205952626606120) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115288670369) (lf 1112510064575086618) (lf 106115288670369) (lf 106115288670369)) (node (lf 110621361578709332299202606) (lf 9445723834631716569100) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3318163))) (node (node (node (lf 113811198828687) (lf 954870335063883822) (lf 113811198828687) (lf 113811198828687)) (node (lf 16040583343) (lf 8855392020763685584954) (lf 16040583343) (lf 16040583343)) (node (lf 991319) (lf 16577839214) (lf 991319) (lf 991319)) (node (lf 2023639) (lf 8781496937186935144468) (lf 2023639) (lf 2023639))) (node (node (lf 119859250970779) (lf 131951999451166) (lf 119859250970779) (lf 119859250970779)) (node (lf 1466535) (lf 9372063014101892137072) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161129118) (lf 990876589544407066) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106302) (lf 122056528871456) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453079192) (lf 136354743648356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557138605) (lf 1112518859728715788) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835899561) (lf 5903651734897633214476) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 15973810286) (lf 3359007) (lf 3359007))) (node (node (lf 6789194545579406164104) (lf 8855392010868080934952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1794253) (lf 10737836064) (lf 1794253) (lf 1794253)) (node (lf 70926084202545) (lf 8781343811501069385742) (lf 70926084202545) (lf 70926084202545)) (lf 3285391)))) (node (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 59927477755949) (lf 8265096202707324796972) (lf 59927477755949) (lf 59927477755949)) (node (lf 1958095) (lf 12013830180) (lf 1958095) (lf 1958095)) (node (lf 1007733) (lf 120955809267726) (lf 1007733) (lf 1007733))) (node (node (lf 117110136316053) (lf 963886881576763476) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 9298185939426093072448) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832853203) (lf 135805659840622) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 6936714446720102334490) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241296397) (lf 139649520484396) (lf 6241296397) (lf 6241296397)) (node (lf 12416622745) (lf 90169080700964) (lf 12416622745) (lf 12416622745)) (node (lf 17248821409) (lf 990888684172312624) (lf 17248821409) (lf 17248821409)) (node (lf 70926621089889) (lf 1044938478649311268) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 99517413499013) (lf 9150593950447406153752) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 738671706172063764) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 6936714439023520940044) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 7084360467899201519662) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698602707) (lf 1112510066051481648) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 5903651739295679725588) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1080989267981631588) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 9371954912317672259668) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 666610819303374862) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768189) (lf 130852219371546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326807) (lf 136351925076026) (lf 122606352326807) (lf 122606352326807)) (node (lf 16845873339) (lf 122054918463582) (lf 16845873339) (lf 16845873339)) (node (lf 128108474425509) (lf 999920072682881116) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224686273) (lf 8707709976285125509168) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503532199) (lf 9298113863140357341214) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 806232304564568090) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9298240007368016167084) (lf 8707709956493916209164) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342661))) (node (node (node (lf 1206988890263601156) (lf 1144021517937393688) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142328850567662002214) (lf 9372080992216517935150) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134155184283796) (lf 14764703795) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549845) (lf 9445453623052120358932) (lf 16980549845) (lf 16980549845))) (node (node (lf 720660063086346376) (lf 123155503644696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 134702322458773) (lf 9150666042126304673878) (lf 134702322458773) (lf 134702322458773)) (node (lf 105785658228184424664121374) (lf 9933226004) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513899808129212) (lf 8707601881097975398432) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 1112479277309526028) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777063) (lf 8117206980551277395980) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260685) (lf 140750105870396) (lf 3260685) (lf 3260685))) (node (node (lf 97318121824393) (lf 7084360464600666636328) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545760) (lf 135805256548378) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140203907735727) (lf 1071984264059142156) (lf 140203907735727) (lf 140203907735727)) (lf 3359079))) (node (node (node (lf 113261375897743) (lf 954870335466537012) (lf 113261375897743) (lf 113261375897743)) (node (lf 8781505959783715618958) (lf 9298185936127558189114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8120967253) (lf 17181892736) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284712) (lf 129752305074196) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214813709) (lf 95668786282536) (lf 2214813709) (lf 2214813709)) (node (lf 2023615) (lf 135800021213210) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 1071941382837223450) (lf 6510338141) (lf 6510338141)) (node (lf 2105473) (lf 140748226822176) (lf 2105473) (lf 2105473))) (node (node (lf 15235063971) (lf 136355548954736) (lf 15235063971) (lf 15235063971)) (node (lf 864795044787683500) (lf 666610813599121422) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1080992019110461608) (lf 84671790792716) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457321) (lf 140753461313646) (lf 3457321) (lf 3457321))) (node (node (lf 12550791341) (lf 9298239969427482083368) (lf 12550791341) (lf 12550791341)) (node (lf 1925327) (lf 990890335050367008) (lf 1925327) (lf 1925327)) (node (lf 141303419363561) (lf 1044923084009897998) (lf 141303419363561) (lf 141303419363561)) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 15772115119) (lf 7084360466799689891884) (lf 15772115119) (lf 15772115119)) (node (lf 1810637) (lf 1112518861070893088) (lf 1810637) (lf 1810637)) (node (lf 141303419347177) (lf 8117306060842591354894) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 1116999922454822970) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 9372026955618059157562) (lf 62125695688745) (lf 62125695688745)) (node (lf 991329) (lf 135805257089116) (lf 991329) (lf 991329)) (node (lf 2056315) (lf 8781641052375011262484) (lf 2056315) (lf 2056315))) (node (node (lf 6241345557) (lf 95669054717996) (lf 6241345557) (lf 6241345557)) (node (lf 4362543157) (lf 98415687041036) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 990879888079290400) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808625) (lf 1062977066146562080) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135012671898681516) (lf 846754799298174990) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7449976939) (lf 8781343810401557757964) (lf 7449976939) (lf 7449976939)) (node (lf 3309873) (lf 9445804943405474496604) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 9371900847131911159852) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079631) (lf 999889283538378788) (lf 16175079631) (lf 16175079631)) (node (lf 2007267) (lf 140747018862606) (lf 2007267) (lf 2007267))) (node (node (lf 954862087049461892) (lf 1117009268907638868) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106114751766697) (lf 9298276011418640646208) (lf 106114751766697) (lf 106114751766697)) (node (lf 14967070875) (lf 720652915320291340) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 1044931880908357658) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022454287) (lf 125356003328046) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 135802303610940) (lf 12416524441) (lf 12416524441)) (node (lf 15772459235) (lf 12617580604) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002361) (lf 129753378816036) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412490009117514285188) (lf 7084324430306089467934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 846758097833058324) (lf 17114325179) (lf 17114325179)) (node (lf 13429734148749317144620) (lf 8707601870102859120652) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 16107724912) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 9297996778346138517550) (lf 130304007577741) (lf 130304007577741)) (node (lf 761941) (lf 1112519961656279088) (lf 761941) (lf 761941)) (node (lf 8121131109) (lf 1044919785877618708) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 1135033563021803622) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 8855473099850629562452) (lf 1466531) (lf 1466531)) (node (lf 1135030266232520916) (lf 990869992474640398) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719037) (lf 1044957169676173338) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014032031887) (lf 123158187999296) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 16577790088) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 127558248104030) (lf 134706081079461) (lf 134706081079461)) (node (lf 141303419248833) (lf 130853695766576) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503515783) (lf 9298194927933650157598) (lf 15503515783) (lf 15503515783)) (node (lf 106115691323553) (lf 806241100657721370) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999)) (lf 3293515))) (node (node (node (lf 112161729912964) (lf 954870334661230632) (lf 112161729912964) (lf 112161729912964)) (node (lf 97318524477583) (lf 7896161325630509187124) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510272597) (lf 1900723) (lf 6510272597) (lf 6510272597)) (node (lf 991351) (lf 9445471637450629873684) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 98966650126366) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123072213014) (lf 9372081019704308629600) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 1071938084302340116) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726687) (lf 8707655924293503942688) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 106113677910169) (lf 139652339056726) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919687724) (lf 16577036300) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 136904835916005) (lf 6936642381429482881036) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244303) (lf 15571058780) (lf 3244303) (lf 3244303))) (node (node (lf 101716168319113) (lf 9297996775047603634216) (lf 101716168319113) (lf 101716168319113)) (node (lf 1859779) (lf 1112479278651703328) (lf 1859779) (lf 1859779)) (node (lf 8855513644349823500462) (lf 81373390077966) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 128655344107682) (lf 9297996777246626889772) (lf 128655344107682) (lf 128655344107682)) (node (lf 14832738445) (lf 1153057305031344160) (lf 14832738445) (lf 14832738445)) (node (lf 141303419347121) (lf 8117360104038119899150) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220629) (lf 963877535526600768) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 8265096213702441074752) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 1112519964609069148) (lf 1794139) (lf 1794139)) (node (lf 17114833147) (lf 6051252716781923729434) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214764557) (lf 116559775957036) (lf 2214764557) (lf 2214764557)) (node (lf 4362543145) (lf 135799216603150) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490653) (lf 11006967844) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023743041) (lf 6936768495413189017636) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88255274414894044026257412) (lf 8855392002071987912728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 990869989521514510) (lf 8523358271) (lf 8523358271)) (node (lf 16846266603) (lf 6936696424625011425292) (lf 16846266603) (lf 16846266603)) (lf 3473717))) (node (node (node (lf 11074117765) (lf 13087522846) (lf 11074117765) (lf 11074117765)) (node (lf 15906250925) (lf 8486529189186280128556) (lf 15906250925) (lf 15906250925)) (node (lf 16107815116) (lf 1153057305299779620) (lf 16107815116) (lf 16107815116)) (node (lf 2023651) (lf 9445723835731228196878) (lf 2023651) (lf 2023651))) (node (node (lf 5838675991) (lf 1080981571400237142) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 8412679184486756958292) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1810525) (lf 9396355084) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 1044938477978222618) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550798358) (lf 105565196386356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11584834534455804051482) (lf 2023560) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1876069) (lf 1071960074534895676) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 1044956070835617828) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 12013699092) (lf 1581121) (lf 1581121)) (node (lf 139104396091627) (lf 8117360102938608271372) (lf 139104396091627) (lf 139104396091627)) (lf 3522881))) (node (node (node (lf 756688309476966532) (lf 878300893584719896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 8855392014166615818286) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330785941) (lf 990895284127760444) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 6493974571253223391252) (lf 8389566549) (lf 8389566549))) (node (node (lf 84122774184073) (lf 1135043458626453624) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447589) (lf 9298239993616737894484) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826911) (lf 1071934785767456782) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8781713113267584204826) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592719) (lf 138551351017536) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311931) (lf 135805659054190) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099005867797004452) (lf 129757942448236) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162371) (lf 8781650074967428808752) (lf 3162371) (lf 3162371))) (node (node (lf 31339370061861) (lf 7822194198753371848744) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557105825) (lf 1112492472388780058) (lf 106115557105825) (lf 106115557105825)) (node (lf 110621361578709332567834702) (lf 1044956069225005068) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3277149))) (node (node (node (lf 9961593105863866925062) (lf 878307491996762156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11745419407) (lf 9298023806540972556346) (lf 11745419407) (lf 11745419407)) (node (lf 794711) (lf 16577822828) (lf 794711) (lf 794711)) (node (lf 2040055) (lf 8707655917696434176020) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 117658348077086) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 9298276032309361573990) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194702) (lf 792718205939744794) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 8707709967489032486944) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105563922088088) (lf 139653010145376) (lf 105563922088088) (lf 105563922088088)) (node (lf 103916399665325) (lf 127555362455564) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835915945) (lf 8707529812508821061644) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195163) (lf 15571075166) (lf 3195163) (lf 3195163))) (node (node (lf 128105521225897) (lf 7896161319033439420456) (lf 128105521225897) (lf 128105521225897)) (node (lf 1486246157188972554) (lf 846775146974248992) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 1974385) (lf 84671925010446) (lf 1974385) (lf 1974385)) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9150449846254446313516) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 846775147242684452) (lf 6375989263) (lf 6375989263)) (node (lf 16175145137) (lf 103363622961166) (lf 16175145137) (lf 16175145137))) (node (node (lf 99516071190675) (lf 1116999922857476160) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333678120) (lf 9150593972437638709312) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8255168603) (lf 1153057309192093790) (lf 8255168603) (lf 8255168603)) (node (lf 17114816747) (lf 1044923084815204378) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241394701) (lf 131952938975276) (lf 6241394701) (lf 6241394701)) (node (lf 8120639513) (lf 87970057445408) (lf 8120639513) (lf 8120639513)) (node (lf 17248821469) (lf 1071946880395362340) (lf 17248821469) (lf 17248821469)) (node (lf 70926889590849) (lf 8707655926492527198244) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 99517413531813) (lf 8265105198911463276568) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 1152999578522771470) (lf 8523341871) (lf 8523341871)) (node (lf 1958123) (lf 8707583855704349605900) (lf 1958123) (lf 1958123)) (lf 3473719))) (node (node (node (lf 2617368583) (lf 13087703092) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 9372026947921477763116) (lf 12684992653) (lf 12684992653)) (node (lf 14430150867) (lf 12013928496) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 1071984264193359886) (lf 2056403) (lf 2056403))) (node (node (lf 10268893319) (lf 1080987068958376032) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564863656) (lf 9371909876321398472788) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8389369941) (lf 1062926487001071628) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 122056126218266) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 105014166282395) (lf 123157785346106) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 135804451094620) (lf 105016045559963) (lf 105016045559963)) (node (lf 7852564517) (lf 15838806124) (lf 7852564517) (lf 7852564517)) (node (lf 141304224751841) (lf 9445732855025110859812) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11342766243) (lf 8412670147600688250910) (lf 11342766243) (lf 11342766243)) (node (lf 70922862567457) (lf 1112519959777230868) (lf 70922862567457) (lf 70922862567457)) (node (lf 132507057823917) (lf 103363488743436) (lf 132507057823917) (lf 132507057823917)) (lf 3227973))) (node (node (node (lf 122891) (lf 1080971123154092056) (lf 122891) (lf 122891)) (node (lf 61026184060967) (lf 9298194936729743179822) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269653364884) (lf 127555966754876) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114389) (lf 1044923084412551188) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715094446217) (lf 95667712540696) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996881045) (lf 9372081013107238862932) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451359) (lf 738671711876317204) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445872513900345131228) (lf 6936714450018637217824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843104910) (lf 125358553464916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107771) (lf 806232303625043980) (lf 8389107771) (lf 8389107771)) (node (lf 13208400242012121219110) (lf 1153051256106778732) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178765) (lf 122058407919676) (lf 3178765) (lf 3178765))) (node (node (lf 97318121824421) (lf 9150368779262130241576) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197630113) (lf 999897533902471194) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203907735787) (lf 8781650055176219508748) (lf 140203907735787) (lf 140203907735787)) (lf 3342687))) (node (node (node (lf 95668115988614) (lf 1116999921649516590) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040452239) (lf 9150539925943575281722) (lf 16040452239) (lf 16040452239)) (node (lf 712729) (lf 17180917811) (lf 712729) (lf 712729)) (node (lf 13872528070710259515448) (lf 120956211920916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 119859250946194) (lf 136350046027806) (lf 119859250946194) (lf 119859250946194)) (node (lf 1466519) (lf 9372081028500401651824) (lf 1466519) (lf 1466519)) (node (lf 9371954918370892693662) (lf 999883788799164442) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099733975230) (lf 15570567200) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123158188531864) (lf 138553766936676) (lf 123158188531864) (lf 123158188531864)) (node (lf 139101174472885) (lf 1071955127001006092) (lf 139101174472885) (lf 139101174472885)) (node (lf 136905372803241) (lf 6051225687487578062860) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 17181769856) (lf 3490079) (lf 3490079))) (node (node (lf 8560118009301034123428) (lf 9150539916047970631720) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925325) (lf 10738393120) (lf 1925325) (lf 1925325)) (node (lf 70926084186161) (lf 6936696425724523053070) (lf 70926084186161) (lf 70926084186161)) (lf 3309935)))) (node (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 8486457131592242069548) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695887) (lf 11006828580) (lf 1695887) (lf 1695887)) (node (lf 1007715) (lf 122055320911886) (lf 1007715) (lf 1007715))) (node (node (lf 810731505810817156) (lf 1008922877850550356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849709) (lf 9371981922920320254016) (lf 132503030849709) (lf 132503030849709)) (node (lf 16846135515) (lf 140753059078272) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 90170288537626) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241624085) (lf 102266258800686) (lf 6241624085) (lf 6241624085)) (node (lf 16711622837) (lf 98417297653796) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 999895883427070000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926621089857) (lf 8707709969688055742500) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 125906229502117) (lf 9150666008041444212760) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 738671710735466516) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478821) (lf 90169349013516) (lf 68726792478821) (lf 68726792478821)) (lf 3440955))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 9150395804158429397038) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 127555362750512) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6493947549655459119124) (lf 1728691) (lf 1728691))) (node (node (lf 10671546503) (lf 1117018065000661092) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 8855464092651374805076) (lf 417827) (lf 417827)) (node (lf 139103322218709) (lf 693632417067646990) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067180253) (lf 140747824168986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282383) (lf 138550948364346) (lf 105014166282383) (lf 105014166282383)) (node (lf 138001394393243) (lf 135804585312350) (lf 138001394393243) (lf 138001394393243)) (node (lf 130307497681061) (lf 127558113886300) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224555201) (lf 120958090969136) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11745419427) (lf 8855401012569777553438) (lf 11745419427) (lf 11745419427)) (node (lf 96718788228421268288241696) (lf 738675004706947098) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8855504637150434525356) (lf 8781496932788888633356) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162443))) (node (node (node (lf 11543879812) (lf 878300893987373086) (lf 11543879812) (lf 11543879812)) (node (lf 11879702695) (lf 7084387492795500675124) (lf 11879702695) (lf 11879702695)) (node (lf 135254830145746) (lf 14765416540) (lf 135254830145746) (lf 135254830145746)) (node (lf 16980549813) (lf 6493992585651732906004) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635278484) (lf 125354526933016) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 6936804533563976614036) (lf 9372081014206750490710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 105785658228184424395685918) (lf 990873291009523732) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9335178535360133824700) (lf 96767761055776) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346527) (lf 138552693194836) (lf 4362346527) (lf 4362346527)) (node (lf 4362575917) (lf 806241099718197260) (lf 4362575917) (lf 4362575917)) (node (lf 1108016365787996386) (lf 5682263784414951669772) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3293453) (lf 1044956072446230588) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289447) (lf 9297969753449839362088) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 1071955127940530202) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 140203773485231) (lf 1153049057351958540) (lf 140203773485231) (lf 140203773485231)) (lf 3408231))) (node (node (node (lf 927837191354310790) (lf 963877534721294388) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1450033) (lf 9150620990736868098106) (lf 1450033) (lf 1450033)) (node (lf 6510256153) (lf 999920075568562268) (lf 6510256153) (lf 6510256153)) (node (lf 9445854497302812360888) (lf 130851816718356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4093911067) (lf 102265856147496) (lf 4093911067) (lf 4093911067)) (node (lf 1368215) (lf 135800423866400) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 738678308946083872) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841401) (lf 1044956070567182368) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697964) (lf 693632411363393550) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1117020816129425576) (lf 8117261023746805940236) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522857) (lf 1062977070173093980) (lf 3522857) (lf 3522857))) (node (node (lf 15772016813) (lf 9298275998224501112872) (lf 15772016813) (lf 15772016813)) (node (lf 1794243) (lf 1112510064977739808) (lf 1794243) (lf 1794243)) (node (lf 16175194345) (lf 8707583856803861233678) (lf 16175194345) (lf 16175194345)) (lf 3473779))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 102266259734690) (lf 9297969755648862617644) (lf 102266259734690) (lf 102266259734690)) (node (lf 1941709) (lf 1071955128343183392) (lf 1941709) (lf 1941709)) (node (lf 16175177961) (lf 8191093037137563779086) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403111059) (lf 1135014320964337722) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 9298276008120105762874) (lf 62126769446959) (lf 62126769446959)) (node (lf 794649) (lf 1062970470351863900) (lf 794649) (lf 794649)) (node (lf 8523849851) (lf 9445723839029763080212) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093861901) (lf 98967589650476) (lf 4093861901) (lf 4093861901)) (node (lf 3825639465) (lf 135799082385420) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 1062937482117349408) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808609) (lf 1153049058694135840) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528894308389) (lf 8855148807692109463576) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 846775145766289422) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 9445426597056309575692) (lf 8255299691) (lf 8255299691)) (node (lf 3326257) (lf 8781713150650979549278) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000343173) (lf 3211649) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 8265105209906579554348) (lf 11879686309) (lf 11879686309)) (node (lf 16175079629) (lf 999889285216452644) (lf 16175079629) (lf 16175079629)) (node (lf 2007251) (lf 1044956069359222798) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250813060) (lf 1135023667417153620) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 132503030833321) (lf 9372062987713613070400) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569883) (lf 738667313829806092) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492541) (lf 8781442897289941483546) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52229017165839) (lf 131953073193006) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622825) (lf 1114163) (lf 16711622825) (lf 16711622825)) (node (lf 15369789603) (lf 990895281242079292) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002337) (lf 130852890460196) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526037914533249156) (lf 7895981169550786134046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 846775146168942612) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314407980) (lf 9445471633052583362572) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375425))) (node (node (node (lf 756688309476966532) (lf 16644595832) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915460010125) (lf 8486367060699206123566) (lf 103915460010125) (lf 103915460010125)) (node (lf 6241820693) (lf 12616958003) (lf 6241820693) (lf 6241820693)) (node (lf 8121131093) (lf 8781343814799604269076) (lf 8121131093) (lf 8121131093))) (node (node (lf 2214797333) (lf 1117024662070427760) (lf 2214797333) (lf 2214797333)) (node (lf 1466515) (lf 9150621005030519259220) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520908) (lf 999877191729397774) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224653533) (lf 8707863086577828479002) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 126456722931776) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738222026805) (lf 129754385678444) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611234) (lf 1062971566977810526) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 9482770506747171700960) (lf 140749300564016) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8486285992611741450374) (lf 9150666011339979096094) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 1112485875318915098) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826572574823) (lf 130851279847436) (lf 69826572574823) (lf 69826572574823)) (lf 3342667))) (node (node (node (lf 1171471) (lf 1116999921246863400) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 8265096207105371308084) (lf 131403519221927) (lf 131403519221927)) (node (lf 712789) (lf 1900663) (lf 712789) (lf 712789)) (node (lf 1040503) (lf 96766955749396) (lf 1040503) (lf 1040503))) (node (node (lf 3959676955) (lf 102265185058846) (lf 3959676955) (lf 3959676955)) (node (lf 1515699) (lf 9298240002412830916708) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 1153002877595156500) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023595583) (lf 103364830920736) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 123705863954585) (lf 125359358771296) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 990890333708189708) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608659625) (lf 81373255860236) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293455) (lf 129757136912476) (lf 3293455) (lf 3293455))) (node (node (lf 128105521160357) (lf 9150449844055423057960) (lf 128105521160357) (lf 128105521160357)) (node (lf 827477) (lf 792721498770374688) (lf 827477) (lf 827477)) (node (lf 9372026984762365821102) (lf 8781316789903305113614) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 128655344124066) (lf 7822284272944942678060) (lf 128655344124066) (lf 128655344124066)) (node (lf 15906480269) (lf 792723697793630244) (lf 15906480269) (lf 15906480269)) (node (lf 16175177905) (lf 8191147080333092323342) (lf 16175177905) (lf 16175177905))) (node (node (lf 3556974613) (lf 1026927930309902400) (lf 3556974613) (lf 3556974613)) (node (lf 62126769446953) (lf 9150539929242110165056) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376104027) (lf 1153057309057876060) (lf 6376104027) (lf 6376104027)) (node (lf 16980599019) (lf 6936696432321592819738) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093911061) (lf 117659287601196) (lf 4093911061) (lf 4093911061)) (node (lf 4362543129) (lf 84671522562074) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 990882087102545956) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023611969) (lf 96768029491236) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 95119098552483) (lf 9150539907251877609496) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341807) (lf 127552878698510) (lf 4228341807) (lf 4228341807)) (node (lf 1941739) (lf 87970325725196) (lf 1941739) (lf 1941739)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (node (lf 12684992677) (lf 9150611975841031946284) (lf 12684992677) (lf 12684992677)) (node (lf 131956429406412) (lf 846773490995847216) (lf 131956429406412) (lf 131956429406412)) (node (lf 2023635) (lf 1044957168870866958) (lf 2023635) (lf 2023635))) (node (node (lf 5838725143) (lf 1117010368419266646) (lf 5838725143) (lf 5838725143)) (node (lf 1080961229026328744) (lf 8855401042256591503444) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8389369947) (lf 990868892963012620) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658288700) (lf 8707709964190497603610) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86441664369572614550765582) (lf 116560312827956) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11585104751533025091634) (lf 120955406614579) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7315693667) (lf 14765064284) (lf 7315693667) (lf 7315693667)) (node (lf 141304358904001) (lf 8707854084876131860516) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3154452519) (lf 8855301933377975222302) (lf 3154452519) (lf 3154452519)) (node (lf 70922862583857) (lf 9933086740) (lf 70922862583857) (lf 70922862583857)) (node (lf 139104127639781) (lf 8191147079233580695564) (lf 139104127639781) (lf 139104127639781)) (lf 3547567))) (node (node (node (lf 92369178402950) (lf 878307490654584856) (lf 92369178402950) (lf 92369178402950)) (node (lf 8707709976289488437388) (lf 9150539919346505515054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134705007206549) (lf 1112510066856788028) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 6936696429023057936404) (lf 8389566517) (lf 8389566517))) (node (node (lf 88520954929289) (lf 1144050657881211000) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916265447573) (lf 9372026969911710318676) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701911) (lf 1152999579060273166) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527037) (lf 9445795899922336022554) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 139650862661696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094124085) (lf 140749501956224) (lf 4094124085) (lf 4094124085)) (node (lf 1099008066820260004) (lf 130857454076014) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227907) (lf 1071984266475061296) (lf 3227907) (lf 3227907))) (node (node (lf 10920724719606218145828) (lf 6641611585233067819048) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197728433) (lf 10335182874) (lf 141300197728433) (lf 141300197728433)) (node (lf 110620845065368920025317422) (lf 8707854071681992327180) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162463))) (node (node (node (lf 9961593105864873598986) (lf 1144021519279570988) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16040452263) (lf 9371810782835944980538) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 15972810803) (lf 8120967255) (lf 8120967255)) (node (lf 2089207) (lf 8117414150532183326740) (lf 2089207) (lf 2089207))) (node (node (lf 102265185853586) (lf 123155906297886) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023609) (lf 9372081023002843512934) (lf 2023609) (lf 2023609)) (node (lf 8265145767599913156766) (lf 846761401468289050) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 8781496943784004911136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123156108132504) (lf 126459138850916) (lf 123156108132504) (lf 123156108132504)) (node (lf 139100906021045) (lf 135805256433676) (lf 139100906021045) (lf 139100906021045)) (node (lf 136905372803301) (lf 8781316788803793485836) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 129757271130206) (lf 3490077) (lf 3490077))) (node (node (lf 128104984289417) (lf 8265096200508301541416) (lf 128104984289417) (lf 128104984289417)) (node (lf 1695949) (lf 846764698862321696) (lf 1695949) (lf 1695949)) (node (lf 70926084202605) (lf 1044919785474965518) (lf 70926084202605) (lf 70926084202605)) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 9298023798844391161900) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 846766897885577252) (lf 7449731087) (lf 7449731087)) (node (lf 17248952497) (lf 8117414147233648443406) (lf 17248952497) (lf 17248952497))) (node (node (lf 117110136283283) (lf 1135014321366990912) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124835161333661736) (lf 9298167925027583557696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6376087579) (lf 129757942800492) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 8707583863400931000346) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241624097) (lf 136350985551916) (lf 6241624097) (lf 6241624097)) (node (lf 12953526453) (lf 98417029218336) (lf 12953526453) (lf 12953526453)) (node (lf 15101304993) (lf 1153011673688178724) (lf 15101304993) (lf 15101304993)) (node (lf 70926889525313) (lf 103365099356196) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 95119098552453) (lf 8855401009271242670104) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 693635709898276884) (lf 8523341855) (lf 8523341855)) (node (lf 1925347) (lf 9445453618654073847820) (lf 1925347) (lf 1925347)) (lf 3522871))) (node (node (node (lf 9597689991) (lf 13087752250) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 9372062976718496792620) (lf 15906349229) (lf 15906349229)) (node (lf 14698586323) (lf 16577331248) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 8781713106670514438158) (lf 2056371) (lf 2056371))) (node (node (lf 14429659287) (lf 1117015865977405536) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 8412724220483030745172) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 1071933686255829004) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768237) (lf 15570518042) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606352326811) (lf 125356808634426) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001528627387) (lf 122054918258739) (lf 138001528627387) (lf 138001528627387)) (node (lf 13134604257418382426148) (lf 15973023854) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304224751809) (lf 1071984265669754916) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745435815) (lf 8855392005370522796062) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 1153057304226037780) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104396091565) (lf 8117414146134136815628) (lf 139104396091565) (lf 139104396091565)) (lf 3260741))) (node (node (node (lf 221195) (lf 1116999920173121560) (lf 221195) (lf 221195)) (node (lf 61026184060943) (lf 9298239972726016966702) (lf 61026184060943) (lf 61026184060943)) (node (lf 134154714497172) (lf 1071960072789655603) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114357) (lf 8707583860102396117012) (lf 16712114357) (lf 16712114357))) (node (node (lf 101715631349897) (lf 105563317338136) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460773) (lf 9150593984532266614870) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825364418591) (lf 792714907404861460) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131196) (lf 90170691190816) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843072142) (lf 126458065109076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 1112477078286237708) (lf 35738221977645) (lf 35738221977645)) (node (lf 1612353544697692198) (lf 1153052355618406510) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3195149) (lf 129754989428796) (lf 3195149) (lf 3195149))) (node (node (lf 92919941079177) (lf 9297942731852075089960) (lf 92919941079177) (lf 92919941079177)) (node (lf 7121298999747529801888) (lf 1112511164086730778) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735783) (lf 9445732841830971326476) (lf 140203907735783) (lf 140203907735783)) (lf 3514795))) (node (node (node (lf 113260302033030) (lf 1135014320159031342) (lf 113260302033030) (lf 113260302033030)) (node (lf 131403384938639) (lf 9298113878533520130106) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120885273) (lf 17181335680) (lf 8120885273) (lf 8120885273)) (node (lf 136905641238713) (lf 122055723565076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 981886983952621714) (lf 138549069316126) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 9372081032898448162936) (lf 1564839) (lf 1564839)) (node (lf 9371950412022486253726) (lf 127553684701210) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881518900173848766) (lf 129753110380576) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11208532131) (lf 139653278580836) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 1153019920293822476) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117024664621465828) (lf 6493947545257412608012) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309861) (lf 130857722298476) (lf 3309861) (lf 3309861))) (node (node (lf 8560118009301034123400) (lf 9298113868637915480104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695939) (lf 16577200160) (lf 1695939) (lf 1695939)) (node (lf 13577380161132323242032) (lf 87970459942926) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3342703)))) (node (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 8855392013067104190508) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 990882084149420068) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 15570419726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954846693886673028) (lf 1026937276360065108) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106114751783081) (lf 9150666030031676768320) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832853147) (lf 1153052358504087662) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 8707601877799440515098) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241624077) (lf 105564793733166) (lf 6241624077) (lf 6241624077)) (node (lf 12953526441) (lf 90169081258020) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 127555161096240) (lf 6913040483) (lf 6913040483)) (node (lf 70926620958785) (lf 120957285662756) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125906229436549) (lf 7822176178857304195102) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 792714901700608020) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930605) (lf 8117306059743079727116) (lf 68727060930605) (lf 68727060930605)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 9297969756748374245422) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 1062947930162167856) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 6936669407425293664276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429708439) (lf 1135032463510175844) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 9150611997831264501844) (lf 417811) (lf 417811)) (node (lf 139103322218701) (lf 738668413341433870) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180221) (lf 8191345245313766752282) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606352326799) (lf 139650460008506) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325083) (lf 15570370611) (lf 12819325083) (lf 12819325083)) (node (lf 134706081112293) (lf 1062970467466182748) (lf 134706081112293) (lf 134706081112293)) (node (lf 141303956250849) (lf 122057602613296) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15503515811) (lf 8412724190796216795166) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421873) (lf 806234503587856410) (lf 106115691421873) (lf 106115691421873)) (node (lf 9298240007368015970476) (lf 120955675049996) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195211))) (node (node (node (lf 13691363460) (lf 954870333990141982) (lf 13691363460) (lf 13691363460)) (node (lf 12819243183) (lf 9150449850652492824628) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 14764925020) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 6936714443421567451156) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 92369580261406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759972) (lf 9372026976508780085344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862875) (lf 999880490264281108) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872510601273245884) (lf 8117360113933724549152) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346521) (lf 139652204838996) (lf 4362346521) (lf 4362346521)) (node (lf 8389140541) (lf 846775145632071692) (lf 8389140541) (lf 8389140541)) (node (lf 9076870068535266394278) (lf 5903624713299868942348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326221) (lf 8707854098070271393852) (lf 3326221) (lf 3326221))) (node (node (lf 128104447402121) (lf 7084387486198430908456) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933327044768) (lf 1153019921233346586) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140203773255855) (lf 8781713105571002810380) (lf 140203773255855) (lf 140203773255855)) (lf 3457383))) (node (node (node (lf 1204243) (lf 1080971125033140276) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 9298194943326812946490) (lf 26941189365801) (lf 26941189365801)) (node (lf 991317) (lf 1112511168515915868) (lf 991317) (lf 991317)) (node (lf 1153058410315284664) (lf 140747421515796) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241394715) (lf 105564391079976) (lf 6241394715) (lf 6241394715)) (node (lf 2023591) (lf 135801497608240) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 792721504474628128) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841393) (lf 8707854082677108604960) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15235080355) (lf 139654083887216) (lf 15235080355) (lf 15235080355)) (node (lf 1135012671898730676) (lf 720654009127665678) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1117024664621465768) (lf 8191048000041778364428) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359023) (lf 1071984269427851356) (lf 3359023) (lf 3359023))) (node (node (lf 12550774947) (lf 9372062974519473537064) (lf 12550774947) (lf 12550774947)) (node (lf 1925315) (lf 127554086658080) (lf 1925315) (lf 1925315)) (node (lf 132507192074417) (lf 8781370833098833657870) (lf 132507192074417) (lf 132507192074417)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p26505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb943d78796a1531d24854874a8edb203c3b650b58b2e42d2881c5810afe148c2b150c3805207a486150f7894a051c87b4e8f9d1e36346bc80ff1b6d3a3e74780fb022a3aaa747cee902123a3a3abc80f0ead44066268c4f060543fe204842ca1fb1a944a650fb8a1610aa7c7c2c31f1d1f363e687f30f6d43e624c84c2a1ef03c475fc00d00ed372e75f8dcb021635fa75fc107023e3afa87ac6970de943ce35585a6a1e3146c21850ef9fa20a4a876c271060543ae2898430a1d300dc873c027008d433626384c30d26196c866434385860e8c1a14d739ae6044c07e81171af935ce873811f021635ca873cd91020e3a4a82cc51120b1439631985930ac217aa871c94f128a1c1c4a550e185860d0a86fc27521bb16541044e2d8d4e1aac71644618ce6118285dc63f21760f9420150db87620a4a86cc5990c7d435e1008402a1ab08c4869c17904191e1e3d28786a1a305c40b7832107b1418e0f29062a19f003c0d250b984ea165485c47758fae1dd2866c44d2197430431f506181664182864c14720fd431e17c83d69fd702cc7f550c58bfa10a2861c179034d43061f28597080542fe2cc85970c7d42f63088428a11b09d484650538932414a81fc673207d42ee2c985910c7d42e6107800f00f942de127890aa0fb04dc83e50b58302083a859c6ef09e542c601480d703ca0142857c51b0c0210c2856c4050a2e10aa855c6ed0bcd42a632886dca12300b484850a787ca18fa852c179040d42860bc81a093cb428402f49dd93ca0d1c4ee50a386420f5a850c3f301e1427e28d9058a13b144c215509b800e03d284cc401041d425e1188feea12b00dc7c9475f8f4a1d7a849c00f00f142461188064a11f1654838c20f20e2082a3e4c80f0f9142362ca85e6a117165420150898b2a3f6a843c65b0dad421604186daa10700dc03b50818b2a083a83fc08320fb1294078507b87e60fbc83cc6730cde13b283bc1790031157e179863b0abd41d60f2804ca0e70ce4079507182f2093a837c179041d1b1609f84f28d771aec362863ea0db08bc0bc81a4a0d70874833d06700b541a616382c50031419e7cb85a6a0cb09d403c47858fa61e12831c0d500993f262058fc8a0c3012c024832501b9417e09c813d06051fae3e987ea89eb0c9407044f189ea0fe427845d987f6100427745d58bb2175420147918cde0e943c846f58cde1bd282ec3710d261b5a82dc6870cce1bfc2e486e8a0b3180421750579b16042476f505585da0ba40ac50538a1e131a3e3c7c707d941461cf83d8a03f0dcc04e481da03e2072827c7630fcb203c3f24fb58cda3ed2826c3291f69412e1cf872f07bd412608a8ea286630aec0738330a08f0aec19850458f4e410e40f881ca0830be41ef503da07a016a3d9c80f0f6540fe21a8460a07b1d7c3d287baa0770bf40a747ad8f5a1ebc40d4799903e1e6281cc56b206d33a60848ce8a06f06ec2b050358a7218fa819c155059540263368327201140c633685730cf940be32c85b30da940b633683270ca215d433e502b87521792814c31f073e0aac1ec50278cba0b8a812c11d1af90b2e15c82caa04719bc34686f0a0430b041ba83170cba0b8280fc81f1001406680c81d28ef71fec3bd45b78b6e154280ec7ab100b201c402501b8cb21b6280cc77b0ff6202280bc2c1062e0b820aac78b100505460a882f902a940560828d729c7f38fc0848e6ea027197436c50119d82373407d8efc8fbf1fec3ef500f8cda194c80582eb0cf940363368657063a19f2805c5230ac11e2e40a878a8f231a6437a47538ea61e4417247db903e1f6a804c6510cf91fe63fd87f89c77045471d50078c6e0c0a802c66105c5400e33783a90dea1bdc31b900184ce0c0a3b5c10901f6394a3a8c7510ed53ffe161866f0d3218fa7fec6690a3e155a16fc2c105bd0b8e16082e29ff70e3c7fcc689065f0aec1974ff78d1a1bca7f0c58f1fb705e410446df886a115a36dc49f01e10b7616082dc8aa31b7c31186da8a9719b43298fe087c319b47ed40e38a9618942a840db81c60bb406d43dd87c20ba41ee4a9f953e2bc43818af29feb04dc7f9c08301e13fc6398839f0de93fbe0168f949fdb1a0c06f4feb86420594070424b8496103c01680609fd31f9c3dac7ff0f693f9e20686838056017a22dc66d064e1a0a229c4530c4e116a7f2c6230c6a11427f1c23d00c13f8619386809317262c4c7899908ca266a7efc09b08ad3f7619486829fb70ca4340498b9fb22654234898a9fb311bc23d89889faf194c33d4fd5803a085402d8fd385223f463ab880f0f053f3e13185e49f9b1fcc3e64fcb837e06f42f24fc98b1e100a7e3c0d101393f16307842e9f8706343dc87778fa61dda7e0c335026a03ba7dfc25700d93ef620e842c9f7712942014fb9883617f4216405b80a6016a7dbc6070b793ed6328867e80db01540364fb384563e527d8c26100f13ebe00780091f5b07bc0254fab809601247d4c32503e93e9e2f885a49f4b0b943c4881f0f213e8e0f0804a9f4307a40254f9f880e17e47cec41b08593e6e3aa8761901a1d827ccc0cf06053e5e3f587d30eb93e5620480609f27107403c443387ea0fec215443188620fbc2194f918ce206ec1814f8f874a1a641a14f8d8386158a7c5c0b708bd07760f681dd0605065e28f8554831f0ffc0c781970031) (q (ReplayFast.packedGroup 6 0x170a906c68d09c63fc2905c4e31fe218d47c54691803241a40de83028d1f1a3c348840284f30e54374413d84f204f403d52098b2a44ba903c4050a2e10ba902c68b208d480e1cc90e0a403193425a86aea3ff1a1c37451fd8cba1a4c87082e907423f8416f43bd8e060e341de51fb8c46189c271845f05f21bd22ebc5d70ded17562ea86f2a3f318843178456a3ef181c8fac407085147ce24c841f080547c600e822300b5162e220858aa3df1e4c3f185a69fc700b47f145d987f6176427683ab0de547b63bd878ca36346c47f94fdf8bfe3f7a8f5c4010b7947a624f84c2a3cf100426151e58cea40741dd51e3805601928a8c41f22a10fb61f691e19f9a12da8efc66d0af147763638519098e10042dc51db87aa0ad28ecc7e50b49475e7cb805aa3ab006c02d51d3a2fe18fa8e8c15d0525473e3b08780a39b12940ab51cb8b12179a8dec66123791f462ca87d0a393020418151c7842e16148e091aaa38b052c03b51c3801e08228d6c4a3235947063f58794a37f008c29983e8a37b067416f51bb84ae01ba7dfc4171f7d46e61858674a36f14cc8a351b5898e130c32d868f0c7d46ce34c83a5874a1bca8d8c3a301e946be3b187e51f4d46b62cc8402a0c3418402451ab8a663e9a8d4c40b0b79469e18180d521d1469605f84629f4f16147d34fb1806e3ec2882c1df2209468e209879284cb01dc1328078a3430c6c170488f87ce223a8b5c17922d543b613690ec84cb0e9c132443d887a11828cfc08301e9467624c84c08327064c00c519b85d2054a884c03d007e0c0a0a2c1452211466606a9114a32f003c0d351958ea61de40e95193882a049c035512b82f244aa8c8c31b01c13eee2ca8fbaa31f082410681b7074209ea8c6c4fd096d458e2079162848b103c1228062a317085402d452b830214aa88dc6572235462618f81f4a30f09741045185882a04a40375183810602748c0c191003145fe04e8663013d45f609f8421210541962119064a2f7146426351798ec61d5c02d458b8b1a162c31f5177813a027c8bac66305bd45ce0c0854ca2e306840d2854505c145be36385be8fa309d410747bd8f7a1f428b6c22d0b79446e18e867e814f446c17040a1814e001c050516b846606928b4c49d093e43828b3c4a70c7d3f7e7ef826b04ee04f409c905f03ba0f4c159516582663fca8b1c23900c145860f58046a2bf102c36385b88df30e9434c86f8a06b14fc81a515d87de0fec2de42e58fbe0b928adc077007a0c0a8acc43508bd3e6606b8f98a2af18242a085bca2ab0e8487051538cb61b6211ec02d047a01728a8c6ed09d9453e01185332265453634e8342a2970c0c8a4c0b9017a00628a3c6a50bea16aa8a2c00d00913eee20f8fbaa287022c00c51418d4a17d42d3513fa22a011a89ec263056515660bd8558a27707bc89cc0d1009d44de31a8460a26b097c1815133888a0fa2896c1ef0565447601b9126904b1e8441250f7888a12da873c44b07d1439606781eaa19b00bc89650b9891e1ef2859c02903c2011a84fc3c52239423606890e6a0b7087440a50598196034c18145598a7615642954fdf84d6108c03d47ad8f5a1aba7ecc083013d20a62ad81c6903f1d8c3ab8815803e016a409c58504ae1742407c04f03d7076c0f58302901b11241f447dd8fba1f3c3574807884642e23ffc2c321991ff631590e48ff7106c84f47f3883e41623f7c41f21651dae080876a8fb3198c7ef47d789123f620cbc669032d155e33485568aab19a42aa432d85760cb233ac6650ce91bae33386ea8dd3199c37440e980ae03a2037c05500dd0b2615c82c880d30154034407180aa01c2035c05500d51ebe211908c8f4b108487b47a18f5e1e823bec7af0ef91dc63d787708e9f201c3a747698f4a1da23dec80f0f791dbe3eb876e8fa71fec3ec47cf902a204a3cdc8150f351dfe40f877e8ee7207c3b947a38fa61e8a3e2c7f31051000e3ff80028f2720343c9474d901a1d323e1c80d0fdd1f0640687ce8c3f1ff430f43ed8f860fb23dfc7c107d91ef63df83ec8f2b1f141f647938f7a0fb2172c79505c91d3e3c982e480071d3c001474d8e9a000a826c66d209940e61ca905aa06f19c481b50318ce240e27fbc66f1fed403e19390308acb1594807500b8ce2402a814c72f20513fc63378ff09fbb19b47ee4fd78cda3f5a378c66f0de11be633786f88de719bc379444187c61102340c66d0d0119f6336867c8cf719b433d46f78cde1bda045c2c7011519fe336867e85c30b0417045618ce215827c6c6711f19158e33885628abb19c42ae452b87ca14aa7c5c6731f151176339845c88bf19cc22f44638ce6118a13bc42304ed157e318855ea2631074841502d8e6640b27f0c2331fc1152e2b9854a83ff004c0ff80f49f4700a47d1512f844e3f6a896c30301a60b4404e512b844e069280bc1a10cc2405a883c49d220d44a60149076a24f03440138048a24b149c00c512387de0fe4261426584ca0c0a3fac7d30fe9448637285d0a23f097c88a511d87a6445288dc02f03494466349820ca22b00e488a5117878a09a4159511580760c0a889c40d2223009402f405183de013e027800500a1443e2ca8263041144362028515085d06ae0f38302834706ac00481a284ef00fc13b8078a21710dc255510982860c0a883c49b0c7d44160f883028f2f) (ReplayFast.packedGroup 6 0x4cee15b8b0317562f3c6238bf3224e009c0418fc12436445299cc6610a8d4cde13182b0a50f009c89380d1101e427c9434fd9804e03447ec502ba0561782974c02925d14b8e028861503de4b8c218533580520122999c083254d143e24c850f09854a0e0179282831b0af415c801d03194cc630585bea65f0af415c801d03154cb639a904ca357085c8d550e5893e1322407c80f00924394025480f807600e47cc880ea65708a4199825f040d4ca62c7833304154c9e12680608fff101420c850b0ffd4c96203860f08594c8e22491bea6431014216531f805207a40bc854103494c7612b8fd4a63719fc312c6250ca64c662b1857aa62f0ca433f47b38f661fc298ac23925114c4e07883f900ed3f162038fc4a623025400c530f8976100a8d4c58f23514c36203823f0b1e455a985c403214f0f8c85350c58836431286bc49f081210749198063000e002c86b80f48cf7195433d4fcf8b2a17fc7e753098c063e72983c4e70de93fd62528ff4a60b163c104514d81da4532115c4090456018a981c419085d10a62858428a60318542184435886a1172978c1670091468e24791a28bd30e4c345832f104a1ba22f1c5e907f6178a0aad2f102aa46e297fc08301dd177e08d81191a4d17762ee85df0805482613192088d5f1a243574e8f820204146e74d739ae63a3a97ec6630136468297dc64525f30c4c33a4ff98f323fe28f2c30d0c921c748f252f78c8619d297ac1af039d0b2e32782caa5e715d422d52f18c920b22977c31725db197416f52eb8e6e0c8c7da52e983c20692973c6510cf54b9682191fea5c705ac15a52e18d12411a96fc3a90ded1bae38186870dd54b7635792db8f9e200a92ac01f24a94b6634586eaa5af0c64330819905c54b4e32b92d2806b00cc01a874ea5ab0c7417052d3863a1a02968c31d0cae0b7a967c603240d4b3612882b2a5971b242df52c98a2e130a963c6d30b7d1efe3da87bea58b0f8c6dd5051907e0062396c3230e5a4142918c13313ca017c00683ef00ed41861d38049009648c483080d5036e0c0a961c3f308554b0632a83e0a57f070c13d52bd88a6254a95dcfdd08b6013a3eac7690fa9473e03791cf05254ae61d986a90e454ade01482cd03ca068295ac291061a0a4a959c23506c14ac610990daa55f00748c55211893e4842956c6d10c7d4a9624c8419254941ce24f9072a5570c0c8768333040d4aa67c784f0a54f0ce407752a58a1613ca84ec41921394a8e8e78290a54308d40314247805a091a94fc40d005608d4032529d88121a0a2f5c3ff0bd5091e123806485bb0c6c16e529b8b2a17aa94cc33f040d4a5e1fa820ca52b0ffc00c529381063fcc25386db252345fc228809ea19f0014867528f805244aa946c0251f654a2e103801301e94a260128f94a50f04d40b65285810e04c4078528385aa0682940c22f1fb549fe0eb8177034149f60f082b4a4f709242c79260a4f3151429e863ea3d70fcc8f552778636026c06f527583623ff2866c02f05aa069c00982c502ee4332939c339041549c6303926f880e10b2936c4070da6145c2e084c70a8a14f4883526b8466434a934c1a5034605ec16b863ea4cf103c1268062a4cb0094931c2351f2949860bc83390419497e20584010b5a132292ec21d00b5496e88384c08f9b1f3425b52598f721fac2d151338f6a44ca92bc0bf08bd4956111903d237d44462049110a4a7266c0ab4a8d951a11fc23c8a94951b2a342428a8ea4a318542c0524182f206a28cbc32107b536ee05b846094bb00148cb4a09a32e011a502c6290c42417c898496792a60f9c4b34a03881a018a332c4e708e30eac37b4361881a019218ac665062a02ac3a7435d88be11c21acc17707fa00a401d801886a70d741b0835314b90d2e1ac834b069e28121acca0306b2282250bd2411b7528366ec8db0940f494450b8a07068e2832928d25114120d445025251869a0d6c501524f9f1e179a926c0b302b136a604d8da8a49708d41c252499c3e04a475b5247816a02c400c5245a22a0062921c26f04e60c0a920c21d1bb144a61fe9128a47f14e48834f3b8176006278ec45d13293c561628181220d36a633182e28faf1f5c6d44f0d844a088c7864dd99bb23cec10f8f149bb3086410a8f1c9b7748f46dd8da5842636926d1cda30a6637624cdc3a7074642024ccc68723fe1abc3e78820932b266c91f8995090a266291fc48b090e2b5a4cdc46d08e611d44cd523d843a085c10d8d9aa37319248dc523b8f32204291cc40107f248de338866f0bc1262e20083f300ca002410647d784423662241c02f013911f6040809c88e3262c23b846b88fa11c42358ab888fb2ac423e8ad688ef120c3eb84771555472601780a1013e0b048e45235843a17c42d344cb841a08241d0826f0605131626283f3099548ce204805e80d30a4c3c187810eae1d8402d800100d148c605e80b300913ea6024804b036e3ea2917c41d085548b637284daa45709040315229800e017a913d1150095489611c92238b1e0832910c0d307a605d28b0c0d1004e0f141e683d322ee44540409160a43f04cc03b521d826644c290dc0d5059f0b3c04e406b8eba1d9c02d800100d548661fa83f30672485e07a921580260832909c08324230ce407a520f834206942b7900c8b871bdc37882e90c4619fa2ddc5bb07ea))) (q (q (ReplayFast.packedGroup 6 0x2e0c44c8b8504322be415b801f0b1e016c3ae87590f461ed41b285c10a5a462c1f48b810886151429e925a86cb0aec15c86a10d8e0d941d98b9495fb06340018899023e2e1244cc907171206340018b8315f20adc15e82b9003e22645c6840b0da6145c26384c50802110c93685c1170214b410a8fc307d122660c68003120e2e245c182bf057a007c029810902362df45bd889900b61d543a68031224e2c22483c18d00062dfc48380fb16f9241e0c6800316fe2e245c18113170a241c5c686d326f24dea483c18d000604545bf4899842a49ec5c04341893e484a0c5c17922a9000e20e8341215a22641a0841d1712241c0c5852d2316000c5ec4afb95fa4e0462540038a5a462c15f82b7057a007c029813300ee003401880030eb2016c07880ef0432129c34e8b0124f2304a0c5cb89083a0d0444c890715f601dc099818b15fb042408f8bc895f7226415f82bd003e014c002800f006200f4001875900b608649c14907985e047c61c4899868210748568341083a2e2444c89070a5a462c57d8bd8920f2e2420e83411132241c57d8afd23ca2e5c5e8810117612bf660f810917792bee9bf8340920f0aec15c821526f6241c1b7890891330adc57f937d173e04cc04180771f820014007803f26de41641e5816c86832bec57e8b03113214b48c5935506822f842a08bfe868314b48c58407083a0adc089810d1602163c6098bc9174a151424f8083080603d41a090a691332e2457d8afd2352182c1ee8b03083a4d5444c8bb917d6302424f8219076621b47e4489995f64d545c48afd2352182c1ee85f91606101c20e8113021a2f245d2858f1eb6315c24f90c90b820edc2018c5120461b9444c4b0395f62e24617811317cd2bf657d8bf9023e4da45f54afb883a2e246409385178614b48c59379270e14f42a282b715f603ec57e910724d63f2419d83e324f12bee29e8545056e2bec883926b1f920cec1f18b02a70f2f8407d8bbca6f314b48c5849f24f62f84086921317352f0e5f3937901f62f0a9bcc49f24264de29c2cc810a5a2e249c3918b17b232042968b89270e462c9c25387a70e2f9a640cc810da64dea9c5c083005e0b540524c81990204549c4d36317fd32069b18c80a6f7101c9bd5387822a30e29aec4a922cd2f665ec810926b92f665de854117b14e1693d8c1f022a2f828aac20d22aa08229c1cb01056e4abc6098fe10352069418c90ec8317312c0c59381820e2f420c5cc4b031604645d8418b803e014c15e82bf1896086402d87550e9a00c40c59165010600bc1fe9076972f042408d8b96a6ff04cc99ec58f26792e7e5cf811b1871062e15f82bd0572007c0298c1f042a4abc3ae87550eee1d340c58031165e0724846537d9786042461c537b8b1e17029bccb9f021a2f9a9bbc3f3248310042e04bf99896044c5fc51e5805e0b549204b89a3ca06345c48b08a6eb108409f807aa6e7020c07b537187de0fec2e0536f8606417c01e808107ee00629b6c66105bd456e31186330a99417e82f915aa6d719cc05f8302a3bf19c48ef51e5a3ca2e2459f51e58b1e0984104800f04160adc304807500f20abc158839d07de07b48f285bf0d26480c099814307b607743638afd26d3044c08a8c4aa6cf163c106926b22e544862099120a6cb1b9451a5363883a49c29b0c0cd21d12e260c68b8926bf10747d8535d983e150464052f7816603728f2c58f04c216fc105836b0561460e017918286a70a3c8f2434b86a60d2a8eec40b23b9204e2f8881282ab0c2c0aa4f0d8e224bda23bc21d1e1903160628476a437009c90d51578c2e4432873c23f22ad008601090e6a63f08cc98f5329846e4ca2993c40f264d49fe014927e8dd70e3437552d987264b62930c22f24c148ae206922aa6b3102403151fd86de47f2902c393240904f6211813ca68b10348f1533b881a091a977c37525dd49ae2c7926a8a57165c2954da9863636a22c8c0b7207d15662c88558a01f194c80752c787f616fa581c2b7177a2bec93c418d98c6063411b858f1606102c36986070b7d462e00f918a988f183c2df4c339306253c38a8984981f097412f8f98979f102c9634765879a0ad20c6cc63031a2c9a053c0a7034506362c78b030eca311c00f8bcf042208cc02d875d0eee1e8c0898211186630645f9818d0a5a181c20582bb057216e48ee8c0e979f4c7c2c78b0308161d94623801f179e016c3ae87770f462f3c15d82b9186630640c6852d0b7a17043028c0f8d4231d41d98364979f086410f8c0e96074cec62d4765a6ba2cfc1169359003e4d140f080291fc205e49048251034a31bc20b87650062163c9358179056e2f3c581834124f20f8c04480188ecb015415f82bd00061d940365345a6be30642c7840b188e4d14296860f0b794d7e9ae933b19014d761168c4726ba4d7c20586090b1e455c2de852d268a30629afd33b165d4d76116935ca68b007c10f934500b54d76203860903de013c93882af056a10c497183fb0736465c39e85bea6b702cc0ab5359820e311a7e2c4191f894d5e20c85131f894d5607d810717d54d4e24f84c6a6a31a84264534f826a41ca9a6c3b705254d2e1cd827aa6930c5c1ef53478be2173a8c5d18b042a4d163ae877703194d0e2c785bea68307a4027533b964e0454084811b023e4cea99fc6a507d94cf619c921501dd) (ReplayFast.packedGroup 6 0x4e0a1e9c5ed03aa07b41e98f2d0a663dfc2c28ae9a3ae16921e9c3d321592b9e2c28f7287a70fe49ce86a123ae16ac62b82b18a663cda0f6c1ed24121854218851726fa07b40f193730a264dbc9c88c0f221d07b630a84310a26145c9be859b03da106c984900107ea48dc69786a51a1a14cc9c3855104c63f3c2f3855b0f224204009800f058a0ac41e283d302d605a47f883030c6a117406142b1a27a159c2b68ae715361c7457441ed8c2a10c4289851726de07b41588c0f25c6014489d81ef02d6059c15981fb01e6047c08d8e3e981f303c08f8d2c981f047c78d8d28856307b430a84310a26145c9b7937d221e01440b586150862145c1588585191a322c6a08051181e44b2158c6150862144c28b936f03aa4df48878051227644b406780d708a6094412f825d20064cac1588c8d19163e62995cc7f18fa3e62887c59b0aa2350469d8d270bde1b943538119020e2bd466e8cf30cca3fca158c5ef0dca448456787f107ce47620f6c3cd0c2a10c4289851726de07549be822903da4b8c158825f0dee443c995810926ca0ce490993798702409c1bd536599f64e0467a532b9a8234ec2f79364a21f33346638cc51e37104c9bc4d158d4a315a688c229221d17fe2a7857c85af003c68841d5844a088c10881d505ae17fa688c009009117fe9048f2285af0b5c97192091a150b5e1e685fe83ab0894111821103aa0b5c78d81791a5600a40f08b45009e0684068866123410b5e112937d1eb6084430a92e30862145c2898d2d1982349c9c08d2883ab0f346888d1504220f342cd817903aa4cac16b8d329a2b088c7914d11844608449be861525c610c415a85170a26078c6878d11197e345468b9381882a4de6352858500a613f424791a307da1f8c1f385a2a51f18d436a436f86de0832859c1e317912d160f0928e85af00a40f092e903420b0416b9381005207849bc4b41968a2d0418141d583aa0974156509fa13e42ca2d1c5850bde168a9cec517080a131a967c41b259d4e6e009800901494e66352897ca72f0b04161837aa6df0fe41f9842ca003106c30a81ef0862013c98480cf01ae05ac1fa912d246e4004314867f26dd4e562228f6aa727089c1575391844e4b8a9c7c48f1a514e362228e74a713089c1065387879a08a42ff53378f6e0fac8f045ff8bfe4cda9c2c6a720cd4e0e00f906698af17bc62b5373879a4dca9c0c62d0a8d4de695b9378a3af007c8eb537fa6fe05d2800d11720014dfe0598170a6fb185c87847498dc21d22257c0530f721ec43f58793095e16a29aed35d01ed4dee0688174a6f33e6489f537384760ad29b7c5810afe148c2a753698a6616a29aac4451a854d362228e52a65f199c33485cca627009c8304b8385aa2e0a830c037212a418489850bd880a145485e50d9841e42d486c519d880a142c8ce52c78a5a07a4836529b806e3e82936c52d1771497e08380fb1dd905ee1f2817b0031161e2fa934c892b161c24a8792903b20743744fd39fa6497292dc2151e4948c62cc8208a31704cc8c551ef862e0c0a7d0c0291f41479607d81011cad45b68b69230a38b0214228518ba4c20ce420080f2a2db00140038133262543ce03b800d013a0c5c0b650e985a2028286dc46109ed432635d837ea13719cc33784f0a0eb09d49ba4807a20a3e6402747d382660ce440345378fa614da831c7291fed3f0e1c281fb06fd3bbe97e82e10cba1312774c02901ae41d275fc1b703e93a4e1cd83d89d1b0cec31f4b9584361aac5ca4e3b929225fc640c39f0ded315e2c285a68b3b167425b42cd82f208bc16681a898a7108c337867104ea4a6a5fcc0d517f131461ad81549897021c00c4c3985820b140d34c2f85820b14314863b183f151c0d34c09804e0334040809e97870bdc0a94ba583ca075c181414b82962f0c5d24bff81660c0a5fcc2d109052f9e10d90da979305e45e44be187460dfa5ecc019010243b25e8c0cd0102030a03ac07907ee0fec2108019041e01d4075c0b901d52f261179282974b4d840a9414b805200dc0a58ba4978700a401b906302892e2601481e517112ee611791e497630b540504ba5a0c60c0a5cfc21b21e52e5e21081471d7e03da5cac5850be247ba5c7c6ab07d92e3605980870db507660be8828835707640d54b8985a206824c5c235067248644c5909b00c92e163f2878295471b945514b838106120a5c0c4a526e52dfe2a1863e96fb14cc10b85a496f746d420140eb874603ac0a947c38f861f8a584c49f233d2c0e01b802920d11dae3b58b03021a046c7494b038ed638ec7214193833e064a580c03d23892bfe1f984010b7d099601f826495fb102c2dd925f0b812bee57d811f0236393a57dcee90232394a57cceef023e3c02483c491091e33d20f6c3d303da0ad244cc0d121d11e8e2c7916c8eef3bf408d8e548e9b0fbc96342bd858e0b0c07a42b7817202cc241418d9db204247464003831a0adc00182bd04662e0215ec0030422007c02d875d0eee0adc0c6858f080e0af48c5932f0a5a2e3c58481c90c0e16042dc8431265a013a15ec2b7000606341168b82856f107415e90ad056d0afe2c785b8857b10740018211057e0af400f805300b61d543a68031056e01dc099823715f50ade15b938902264d8c62943658c0e16e215bc2370007241c001818d15fa2e3428b84071712)) (q (ReplayFast.packedGroup 6 0x165c2a44b9f8b0a17c45cf50fb883243ea9f2c1370db54e662fa9398a64f00949934b85970a161a9f1c5f9085d14a60df85290ac12f660bc8bd8a7c30c8c32987430cfd314638a8c50a7bf0b248f681d0a0ef15bc7eb41a788a6020c5fc8d0527ba3f94014911520ee026c0668303174a05dc0d380190cbe429a83bc453010634149ee8fe522fe429c83b4d058c4234129eec63d0c5211425e6c10917994f6e084834b27b6040473740b5816602d403b53db86964f666db8d65020a35e29ebc6fd12994f560f6896ca7a70bf417580de9d0301e41d380768eef3a043bb8d929d034f4c6e6810d1d014f4e08881151ad54f4601481a506322e9488a8c4aa60710249814901883a10ba47fc6550cfd23ee48088ff050e23ea9e7c6d506f93f1e0138fc6a79b0b0c163813301dd3f1e16082c71f8d4f2e314863d05820b1c22880a4a793009c7e350ab883e42aa9e3c589081647ca626c2c5058e2f2e022804300312efe9db8bbe974f0b0c08a810d01f631345d38b0917954f161089222a78708dc911c2c50586488a9e0c3b110714efe225890c90db0ec443650d580c20fd486a493185e60bc416282c3040e08342ca827a925b0b0c160892d12620d444a65225858a0b0c9124263858a0b0c13151cd85e20bd416182c701de473415e53bd858a0b0c1169222a777089c5fd53af84a242025fdc1e1275d2eee08d810117f64edc5dd4b97894a2e5a9dcc0e101394ede24f82bca76b027c18d80a4a76703ec759538fa71e349a19ec083067a03d2135c22504d54ec60459076a5174564264523f84524a2a169c2d30a86068a3e2c53f247d1c8e353826b0e461f143f44eef86363bba9c9c40b2725424e19c9273040e0fec84945a38d4a168a0e7c313039d4a2e24f928a96a718d436b40b7816e118a580c42116012d465a98b5106054ebe0148d56a75b11146b453ab9b7203f46c953a982023aaa922c11524894e9e08a818ca74b02cc8bb5087a10e448c31a862308ad14661ea851902e938fe71f8107023e390a9b0c6e512d9469e9b091a6a747300c6028302a74340141be534d88924d329cfc0b302a54e4e3699352a55b1b2c9a946c18d824ab292fc66d0ce2188431685fea00f18ac803508787f20fbc8919087098d3f1619080dc9bf314447e24df59bea37e40898e169d5f1134042809e99d333a408a80fb19e53a5e92f8eaf02263a5a94cd1cd01e9405e0f0802902f2405c5a24f5f84be4a62776ceed0226047c77f4eed9dda04547af513da43245542de460985fa0bac06e45398c120abc89e874d0a724cb47c6857ea723022407a52cf8d220704181528b86724a2a8aac58f259d446688c9154a70f41349758174a70708b42df5381804e302405282c706054dd60f7860904861d929b2c51708611e8e30787a29beb045408f8df4a6ab0f340ba47a3880e1e8a99bc50b1f892b6627f86e515b14cae20084c8a13f034484f9160a63710c479b84050a2a3ee498d91029fbf48dc7ef52cf867216fc3679366a1f3142c87c524581f63b0a916c083013947be77f81091d2d474e0c080b323a547ae2529212a3af033489f5035a3d6129c81a519988161e8a8aec6d308161702682c62f08a133a66748d04a27b18248ae512d882e125c094922c95fb1b4c57e510f844e07840148d57168a05e40d08b890cc2151c31683e50c6614948aa82090106097c92250cf804e012c8cc804ea0070ca406e5001a23619fc32981a69fe3089c12f82ae9fbf0c0c13382b31a970e7c2f3426784ce352a7e7c51108613ec6314867e9e6f19c4336857e9e5b0c0417780dc9aaf0b0416281a09a9f097c1df82ac9a9709a41814ccf821a044c66c4c5784c24e4a5efc115021a33725c7c113022a349a3d8c2290f612ba67da867f0caa1322573c115021a3982214c4050851203e16091ee84c7098c84047b1a426100493942b18dfa05520f6c6e121c61c24387896883ab0754158909503da4df469c461385860b1410743d383c6184c15a41ed83aa10747d881ed1a650ac613081d484d71a9c62b41ed8df607541358615056207b421885131a623c6c69b41ed8c2a10740f6426b83aa107430a82b1240e34ba0f6c1ed07ea3ee20f6c26b26ea04f491b81ed0bcd0ac630a913100a208ee0b3843083db3f7c31b86f483ab07b40ea937d1ee907b60ea937d0b361854218936f0a2e07b420d930907ea48dc7b58d39200207847d180510052445c0068167101e03c40848bde83db185421885130a2e13e40ea937d00a607b411d81e327224dcc6ab8ccf26aa352c7ad8585082e123c5c7423ba6fa075430a84310a2607b428b823b25c6047c1148f5a8477014c6ab93551a96345c2c291bf23461ec20f6c6150862145c0ea937d1ed5075611d92090476180c21884f903da075469482b10d4a3c8c22291d7237e4cdc2d442b183da08ec9678f64847707b4158823b1eca0f4c0f0804f01a216ae08d8e7887a7353c08d810919c23fd467b423b8a2e08ec2f684308477075428b8d33005207847d190b1009e034411d852d003e3dcc73c8585089216947f483e88477003c0d390cf04763bba158c1ed056217bc7b942b183da0f4c21881d50a2e2b9c3528c0f0b0a0ac48eb85aa95cf3cb47bf85330b0a17bc57443d383da07542f68ae707a5353e6a78f1b1a892b9e5738c0e9a5314cc7914c0f8d4a) (ReplayFast.packedGroup 6 0x2ac48d2845d01ee189c31a8a130daa1bd456886ff15a526264c6898f08e626248d2845d01ee189c31a8a130daa1c444c849938f220ce45098a07091626343828992940f2b2c56986ff140e0dac568416d836e05b41cd827b246e490c62e811b175905b60db816d074e287a022c1b7019e035c0b581670086011450f83a101e6285451ac22f21a528561d092a303f2006404586270c6a1b54171837e941f114c1f9804f1432033c06b816b02ce03c45078a15265a446c7e14a1588a628540e1857f01c63774137938d25be28d250ac45307ea0fbc50a8a1f05f609cc9c6910301c6377451acf711a522af45038ac2943f401c13d923724860b0416186290daa0dfa507c04f01ae033c9fc80292002012c01d8a13141e28561d490070de9284e75e81011cfd283e9c6816b12be2564503c7050e1a2a3a37bc453140e013c9fc8a1901ae05ac0b380b701e21bdc507802920022a7a507c24f08ee283c2248e3e941f287c5128a0f0e1a2ad237bc0d7019e19bc1d486f70dea18dc9214a07836e281c33783a90f221bd431b8f9905ae28d41068039266a093a503ca15140e00e4067804905ae00a4550824f08ee15445098ab4940f28542a88463156e004c007800905ae035c0b380f1153e19b47ee911b0d2207a41d0824f08ee281c9ed8ea8956f118c50a8aa1153f154454f8ab4954306dc95d856d03d217841279378953f2a8454f4ab59cfe2ace08d8f6a953f2a7c548caa708e62a4251ac66f07521e4437a820d0c6e2e9412747cb8e66109c289851b080e10142048ab3146a13e49d68dc31b9237046df8dc51ace1a9424784b70f961ed499180211b3a14b401490b103d24fe4800858095671ccc213851b080e10142048aab08a64eb455a8ab312b12ad69718dc2955710140689127004e013c00693c906322aac04f4ab39b563724556c5f51b892aae16080d11a0a44541cd83a702d928d620280d1224e009c9e58a35009e003404f83a7013a341418c9114946b1ccc28d80d1224e009c0b68a35001a407a546d131006e4bc2533c3e712192996068816c8fdf446c04e4733853a10c21f0c01d00b50d2e11482b4853b31249f883f1053a313415081b700860d2c01480cf01a23e6431783e10c0209ec90e93b087c34fc4068829d05420fc462681b71f321014229866d0ce60e143f7862f019e035c021834b00521ccc53283e107ea0fc40bc9261228529961a283b31d262a323f7c44917451cce2248bb687c311245d4429d87c20d2c014840527e2034422980d7019e101c1f98c2f27f2012c01b803b053a4fcc30092bb0fde445439986210c5a468460f47ef874e1fbc4f7c4630b860e12399c029185e4454310862d0a8e41b214ec34b0052012c9fc83e1080e30bc9f880d7053a4ba40d086610a8e18b488f45c388f2119c23f8ad687c30d2c7d08615253617f401d93f286974fc406b840707e60fbc1a585c307c218442fe89ef0cfe1ccc7c685fe8e6718e4319873293df189c31187339b7626cc27643e18b864fc406780d1080e1014071845307c211147b243e18e66118431383e113de286e6948f7093df2afc2428ab69367176c1d486f28e670fcc1f784ed070a1cac7ee45c3a7e2101406884530812170c9d68dc30c2217f496f8dc11b92371c372895e8b87101c2e18733136307547b84733a7e20344202938d080e170c9f880cf08c61014068845301ae10241f983850cda3f7496983e10e6618a44d989ef21da49344d892491ed927b618393de9367093c23b89ed1435170e9f880cf08c60d2c20280d108a6101c1f986110c2a17f492f938d25be0e142b4856f223641344d985c2870b0e14236848515612866003800d009527be19c80f302ca0dfa4d9c0cf08c6035c2be8fb101ae26cc4d88135222a012c00380f503f60ce44b3847713db11b450c447788ee37622e1c6110bfa170c9f8904d223615bc1a5840724be033c231840501a2114c9fb938d249a26c44d9c9b3156e2aec4f78a671556061c26b8f20936711b455689ed156a299455984d3030e1c0479a49b1936611b44d8524d874e49329c6c44927194fe6007800900954fde06b867f0c52033c876434ba7e2035c1f88043036e0a840228c4d1d7e18442fe834b27e709ec624c39b074e05c255cc215043a3cba1c2caab08e62ae21a5c0d7019e0344203840507e20fbc90e91311d02281482f8165200e0b8c36a862f011600640fc8203070a0d2c62453f1809e06dc15093f127e615d42fe827b22fa44c409c93f588c626529f9c04f27e24fcc9fa93f6a75b11249d653f78ce6013c75f8029009200e488a863d08c14fce02793f30c024bcc4ca53f5863e05d29f9d3f1009e0a840db827b22fa44c401b813908c601240148ebf064e26529f8c39b074e05ca9bcc27b1d170e841064a9f9d164de454f53ef954230ca9bcce8b26f12a869f78a9f1d162a829f7c7050e1a1bfc55253798e2e2bda745c71d0e123a2a550c7050dfa2a82745c71515e937767c08e8b0236377254bc6fd0e0e2a5a51bc2f50c7a117a51ac04f02da28ce14f8a15863e3a4a509ca13142a289423f8a36942b1c143868a149427284c519870314694a8e17483c107424de2036d2a300d93afe1508ebea7db009c94953eb883a42b282cc07700f600140e0905921e6417a19ec4a9067945ee363917aa7d300ac8b153e78b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x16fc57f858a98ff0e7463f444188821a7c31f4fe38cde0e7c4074d79873619c40e1880e98ff14ac0a74c57873a0f1497f8d7297fb0c6c06e49e59b0603f46ca410393ca040c6ae810b1ad1040e081902493cb046471f49a785c2189c04546dd8dfa3d6a295d29901dd076e0df852a83370e640cd82dd06360b7c310880f0c4605f4901809501324bbc9b681db07ae0f640b280d113ca3fcc1fe83f30802453c0e08209049e16e43028d3283b70e6418d819b05be1884407862324060b74968936d05821b747fa80e103b6433a397c4b50966227236ec80f02fa097404a809905821b740b291611fe60ff4200914f21aa08240e282a90af234ca36ec31b0582038488a935f229e055c1fe8ff28a5707148a7407582fa00fc03a4261896a12cc4a9419b86360e640cd83d702f2089c130900704ba48c2130c31b0732066c1eb8179044e456416d852b232e1cbc0cc86dd04c21d144d38c5702ad269e1cc819b232e1b74130831b07ae143411e83628dbb0c6c1cc819b07ae05e4113915905b614ac16090a7229e44547f542618732066c18d83d702f2089c8ac82db0e5e09842a08c6884c34bf41cc819b06360f5c295914d04c219bc3368179044e456416d91970dba1d1c07082a326be44bc0ab83fb20f10986891901d20f244bc13081568e5f0f5c11380a7168a13d234dcb4501b114ae34d831b0732066c1eb8179044e09748ac92310a56480a34dc31b0732066c1eb880f200e188490182e1210a3fcc1f98fe306c70d8c5ab8b69022e2d821b1c363189e044c5fe4363822a047c5f8419b86c605940cd80d1012a026418d83990d36203c803920313ca2c1a34dc36325fa05ac0b2819b234203441cc81790a56480c34d8693212e269c918825d21a236fc815872e934f425c1198dbf0e5f1cbc6c191931af11cbe0858caa8a570bfc16d82c11fe60ff434e84a7134e453c31f819d038a14aa1b1d2fd02d605940cd91a101a205e402c91b106c61cbc63f811f020e372c7f983fd134e43748a74c7f9fea31fc89b920298ff3fd495449a787fa10048a781c11fb51cbe1cc880f2136047c63f4363a3624bf40b581650336468416d80d1073205e426691790e5e047c1b18b35101d0d8e083811f05b645ec0e091a521ba269c1b1896b11ee134c4c250dd85b60b040ce90dca2f7453c1fe8ff31d65437617f81c521ba1a747f98cf2a1bb480c7f9852b22cd1cbe1cc82c10cde1e447c786990e5e437440790a703f608048bd914ea2f3066c0b29178a363066c0688d24a34b1a4c7f086dca343421426286932405119604a809925fa453c828883b258a119441e51938d5612c64ae84b112d545ee00681c501e20fe425285e50df10d661fc842a83370c6c170862105820e641ac819b032a489c06f435987320c6c17086230c42480c330817905820d6400a93d101bd0d660b2831b05c20e64310880f0c46480c078835901bd45e622f863508763fcc901515986360b8406c866125d143761cc8317058219bc37c880f02fa490c86e419383264db28a7c099262143560dc90d4a28b13fc9b0514381a24fb2899c41d240d447e00f9179232501860128060a1f7049c3e54319832a0c6286ac1b5003119163228674a1a708c486a50838d2a1bc2819c2d524fd40ae2039330a03f06dc13d501d87ea479a574c32315d13f0e2c7820a9f1b00ac7d94bbb97763d6a79ac6390c6612aa786c6230c66153a4d6c9c9135a17244e54ea98166377627381528adb15b481b4dd98b8a3e325ddc511260516b617b82e903e5128635e85ad0d9a4c2a217c4190a2604fc580807b085e2eec25084609a9f04cc8414c4d8cb61b7a624c40921392e062038b808317163c0c54c1f802603da5e8c439086e03d2126c40f049a478a250c635094226cc2794bbb89de13c425189b294571a2435686b5a476411a18cc31925d91ac6358861b0d6928a616083190605289e3249033237126ae1dd901d2371269e4d38a271352135c51549a79452269c26789aa945313442698a28975304540868e6e952f1c2454b4ba7881645ea5c0c41b27c509be1148d4e83b309bc0ec446b846e4cf2062c0c508d5204e20b881295af10249844ac3810646c255fc113174d2af60868bba9577101487d42d383ce0b4a214c41908512ade0bc9388956b00e45e8473386263c3221ec0bf0e6502ee05d843c8fff12643ff4ab1987249a2555c40123692a8634a8402953f199496f807a951f020c8d881a6943f105402a8792931b14447aa414982920cfc5c044238846263250ac58523823e9a509c5e1205643d2011c023235614cc89987e6941f08c49444a07876e3d6a502c5852469264e3ac87b5229d264620d90ac931f106c2fe9206931b41942ca8275001e0044201807b229a42023e5c41723751cce272915882db184487841398d4a1aac7ad4045880a101c3e58aab008a07544c44045880a2aac22987cb0e66109c289851b080e10241f78045243a44c401b8e810272059c02781b702da284c9c6898d131e3d0461a8c372209263e2fa8988931b26342458aca931339ec08d8f668def087492d416d864e281433f404588a60fd41f983f107de1bdc507804502da0ba41938989000e45120b6c1b708a605b417c803904f60124003802903ea263c4c4d38d1311263e2b6867f0bc2188c37a49899326262424584751596) (ReplayFast.packedGroup 6 0xdcc2dd831b05ee06541e443d78582433c06e41dd85ee0bfc0ee43c9a6e2101c21542dd8a0a13ec6eb42db87e20ffc2e041dd8d2201e20cdd3711c7e4904279419582d61d141ef40658336077418d806505ee0f5c0b582db036e0f240ca82dc879306d40dc846485b70c6c0ee806503364bf416d92ed2042026404a82f707ae05940bb83d90e6e1ca40b583c90962135c27884610876106427944d7a5fe4a746e5901d041d12c626680b709a10f2617b82ff03824144348883b05c311ec42342db8636077403282f707ae05940b583d903364bf426284d70cae4b44396874105c24bfc1e484b105b609842f142db82ee0bfc0e082da8bc7178c1aa8eab01ce238c46f828511e5178e47e8939050a2472258c31b03ba019417b83d702ee05ac97e84c505fe066c79c835505b6313c0e285e304c224fc49c891d0b923d2a1e4c31b03ba019417b83d7033605940b592fd098a24f42f584b1079117ae18d81dd00ca0bdc26b865705c24b440bb83d90e8217ac48143c98792039c47b45eb812a026403282ff109225f400c8285189e24aa26bc5eb09ae066c49d831b03ba019417b83d702d6066c23d893489af17ac18d81dd00ca0bdc1eb816b07b21bec0b286b5096a19341aa86890d06205c408881b100a1e643b884d705c2198419886dd08f6268497d89be8dbb077418d806505ee0f5c0b288f486630e4419844d782b6023409080e709ae23ba35ac31b03ba019417b83d702d625ac74b85ea87933a8c97f80ef01e60f2400383f300bd17ae97e895d0636077403282f707ae05ac97e84c512a60c6c0ee806505ee0f6437d83d702ca066c97e84b30bd626e453a839101ce0d5434490471d561e8497f881b05c2190434145eb89660c6c0ee806505ee0f6437d83d702ca066c97e86430bd61bec259864325f2200c3e789330d070d5435745eb933e27841c880e706aa1a2435a86ae87df0fdc2f542798b9209e216fc73d07b9074618981af03a106560c88195040d0366009820e80cb2d441ce8c7f0336019497f80f305ba1004837406585be07740b583dd0e7a1d1463f819b25fa0c6c4d386dd0d060ffc1fa83ef00ca001400480d88d07066c63f820b07df0c6c97e819b03ba31fc16f816b07ba1d1439e86dd0a2a23ac16e90ff07de1a0a475c31b237a077416f816b07ba1d143a1819511d51b766b9829b20e2457c8de840b0b7d0b7e5a8839d18fe066c97e831b05be1b7497f88ed1ae6131480e896493cb27947ab42db85b6025404c82c1229e05ec1fe83ff258a1102476c2df0636444407048eb8b023bf236ecbfd05bf2d441ce8c7f03360b7c36e80ef01e6004c84c46dd9dde0b74081802d21a5098613084b087933ce473481191b590b7e0cd8fe318fe2d441ce83c91b72446c97f92fd11da13c416f88eb0dba3b0489b90129d83257474bc47b13011b7636e8355126611ec49d46dd89663d6c755871301ce24ea16fc4f1223624d44b4896d05be13cc251901312d60d5436e42df86360fec6dd862720de0b7a71fc3ef07e613ca476d2ff11da4a746e548ed89a23e2c31386350db223b449a895311de25ac07384b506aa3aaa476c8eb09a6260c23d895e91d723ac26bc47b11e9134626b84d111f2133c4764dcb9b963d526dcd2fd203a0c6c2628965a0de4bb2268c4d109a625925a8cc7f03ba066c97e831b07ae203c0b581650c420b7c170809925fe05e4869820f203a2d4263fc1dd03364bf418d839b07ae203c0b581650c420b8404c839b101e188417092ff05be0f5c74990d316a21314891873b240d036618d914f00320b7401480d898af05941ce8152989f0e6c0e0880e934f0c6c04a89a697b7059463f410b9b0236e40858dcc979b05ac06e4b6f82ee06925a8cb5116c22f346274b61823e041c5e94b5185fe0bec5b48b5102162d824f2ce9713c9040e0818b6f1c7e046c9d44b6f82064f624b0c47f08e62542132c107023e3b020eec31b04ca066c0ee82a90546429416f42afa7f2081a132c1dd0c420abc4b080990552017404a819b06360b0462b880f16de4bfc07a816504ca31fa5b7c1dd055e25840cd809905520a8c02e8d7302d610cc105496185460aa40cd90a505b90abe97e865d03ba0a8c154819b04160a6e1fa932a83bb066c97e831b0536197432b8661055e0b740ee8b091fce13140b590070b0207bc07041dd83ba10c2152c69b01c1077614d8661055e0b7404c86570c42066c16089610b020a940ee805d18ad258615782dd01323ecc157816b05ba02540cd831b01c24d7c63f92ff200d1a6e0f590ce855f0a6c330831b05b610c40b5869a85370c6c16f819b24d60c6c16f8feb05c20f5488d82af0336059497f823d078a025404c896120560a6c14f90dd101e32145ed810916dd43760bb81c1034a05ec2a3502b86360b7c0cd90d092c30c6c16f8feb033605ac97e902a855f078c2c0857f033a35e415744d792da258426b88eea1a3089c852502ba03a2ada812c67f25d61d0c2625007a00e4eac6c05007a00e3ab40898e94a00f041c07d8eea9fe319b433787469fd7401c7f84efd9dfa3bac75680ff1eb93bf67f58e9502163bf27f8c31b204a465c7f882dea04b465c1cd819b06360b7c15290a4a00f0c6c16f900703c20382803d0071e6e31a2803c31b05820f1c17090cf23213fae08b80fd1d8109961fc82648b17)) (q (ReplayFast.packedGroup 6 0x1436345879920860cc490292d90a1a26ea2d0c1b90e621d1437d816b0bc6206c0328367068a168453a8a7314f2190c399868725b916860dc81eb0e621d1437d816b0bc6206c03283450d1216845658ad30b3e1ac4408879920860cc490292d90a1a26e22d0c0650df60d1432186af102e201497c41b983721cc43a286fb02d6178c40d806506ce0dd41a285a113ea27e44f989e113ee0e4c32189990b8e17244f88d7913a506e60f5806507860f3c02e837306ce0c6c0cc92d7013202540bf81b9251207cc4078c23187608545b445a180ca0d141ba8367103618bc2d0847f13c518be23f89fc8b431cc437d864d0d121abc408879920860cc423f89ff1346162e90292d90a1b03942668c5685c74b6c35841eb82d60c6c0f580dc82ff019416a87310e8a0f0c0b585e300ba19841b9837506360a6c28680e1179e05fc316854e82ff01941ba829b012a026402e866106360b040bf910705c507ae032809501321cc43a2816b0bc6206c1b9836706ea0d1418d81eb1062245c48681dd08d219cc48744d1a58a066a23dc24d0a9d115677883cda76636fa1e4c39f0de907761cd8c4f0d21066e1f283f10b16153a0cac76b0b4235f46b480f91b21017602e927700ca0dcc02e8da90136198c0cd831b0582065406e83c11f3218bc22a41958052134202ec47b013201941b9805d079a0b541e4819506ea1a0c0ee88df02d6098246fcd950a6636220eec31b00ca0d9c1b98195079211ec16a8099079a017434188df058202540ee80ff1b0614cc6ba48df96e614cc5ad4683879a15de2228954879b11ec04c8065012a0f240cd819506e60d9c18d82c10d0601745b483cd1b2207746be881b01c241845ed8d5b024a26d423f89c283bb4bfc8cf8bdb028a0fe41fe81dc879b02641b9805d05aa05ac1e683d11b5a446c36e85768d0711ec04c806505aa0f240cd819506e63e546e785331b3d11ee18d847b01b916862d090151abd168608880ff1ab911ee032837502d6098423d44f7820a35da23dc065079a05ac1e4819b032a0dcc1b384f708f636b436e8433146913de032837311bd11ee02e847b00c5110692291ee87930c6c1e4816b01c201941ba83730b421a0c1e4816b032a13dc220872d822a046c726821d1cad1106032837506e6168434183c902d6206c0cd819506ce0c6c1608099012a0b542208bdb25fe04549d3822323dd1a0e48c84b5121913de0b5819b00ca0d9c16083cf077e4d7c5fe80950d362f6c28e86730cde106427b936f0c2a31a2220d35f006e012c34183c30e8a11047d481f500f20fdc86a4683a6be0f7c17d90608b43206c2d0897308fe25522d0c81b0b420f9c4ad45a180ca0dd41b9881b11c61a0c2d0872c8d0701941e4816b03360654475868307863e0a475c3c902d601941ba872d07ce1a0c37e839f12bd238e48b847f12190f2640d806506e615dc032837504c20f2223dc009252d0f2640d819b032a01941ba89670e5a0f240b2839d0d06168423d89728d07066c0ca806506e60d9c6448eff101e043474185bb813216ea1e4c37306ce0d1434185a1079203cc077840124290f2602c83671d86238c07d83c905aa3bfc38986dd079a0f447a8468392e624dc47887130c861a24198923b0d05238e7418e8f1d85237e53389129037195c336806506360b04969867f07a20f0c06e80e1101e077c86747a183e6203a2ddc09503e511ee23d895483e716ec0be81c1040d06e60f981b90b751dc67f18465101d1b7655c8dcf042e367a2f5d19f067a459a2ddc17d252a08322bbc911122e11ec48643d780ca0b6404a809906ce0dd41608671101e06fc1eb92950d3e429c0ed43d787fa00620cdc06506360b042dd816b0bc6066c2f582d9204a0f5c3a283c3088316047c8857687af0c6c2dd816b0bc61b742f5806505b2409404a83d707fa066c1b9837505360d9c22081ef17960f7c17d8f148e5b25741f389748bd70c6c5e685ba888315f46bc820a87af01941ba85bb02d6178c20284c885c7019416c809501320d9c1ba831b058205fc05b844083d707ac482838f1211066e03283730b7605ac2f1837505360d9c90a85bb00ca0dd40cd850b080a3e2c21d928a83d7241448a8919122e246c2e486430dfe26620cdcc690b7605ac0cd839f0dba0c6c39883df058207ac18d83d6833701942dd816b0636066c16c80dc833701941ba85bb02d6178c36e829b06e60d9c18d82c10bd6066c171809902fe18ce1cd820a82ff0f94160880f222a05fc00c419b8c660f9431c802903362ac236ec5bb0d6b05ac8c845eba20e11022ddc06506ea13146d4837506ce16ec26383f5146916ee2008a3489a3075c5b74465a13611920cdc029008646020cac06506e60d9c1ba82c1032a3f8c268819b0b76178c57e45bb85820c6c032837506ce0dcc0ca8fe309a2066c9bb85bb01ba09348cf860709af404426b8d81022a3a522f1c31b0136037226bc4d72021066e9bb816b02ca0f047cc83d101e6066c23244d1832a3f8c032837506e64ddc1b3919102d605941e083d101e6066c40784658cda19cc2688bd7192a11941e444f187be0e6c994419580ca0dd41b981950b760d9c1518fc289af03fc0848d9283bb00fc0ee44b1896204240828d708963374c0808e8688cb1194073893d0e2624d2232c8ef0e2623da1e4c93b01ce23d20cac06506ea) (ReplayFast.packedGroup 6 0x59402e804306e60d9c1ba831b01be026404a92ff03e61dc2072cd1b1952046c66b405d80ca017402180e507a2034418d9005033e4b5c1e0816506ce0dd4160804b143200ec88a80ef1fc61192072c065063605fc03280e507860f3c021881b00ba19841b9836706ea0c6c16081c50372003c01d8037222a3f8c31687470a9a17ec13d8206838b0f941ff854d0a9e18140e941b980ba0c6c80280950132006429386610a9a017418d9005012a026400c804300ca039440d837306ce0dd40dc874703e63f8a0dcc57127f1066e00f903d07d1039618d806501ca05fe16a80dc81cb03949fc831b00ca0d9c0bf8373029e081a0ccc69f214d05fe0328367063601741ba83730cc2206c02180e51b5205fc1df90050582066417f869a833319841b9836706ea066c407417f87be05fc9f3863282ff15fc291854f0e9a47d2072c05d063606640dc843100870174330806506e60d9c1ba831b02d6178c072817f03324b5c04c8095037207140ed86b5008607741fa863307e200641ef85271f5e15220eec4c90a3a106421641db838a01740bf92d7012a02640cc866100ca0ff486a854f0c5a149c4078bcb077e16b20e2c40700ca0dd41b9816b06360174072817f03324d0c0dcc2ab0ae20f7c17b81f482ff0c6c0b580e502fe053c032837306ce0abc35a417f863605ac06e806505aa03940b585e300ba19841b9836706ea0c6c0cd817f07be0e6c0dc85230a9e017418d80e502d601941ba836706e619842f182d5033605fc278419b8c5a3cdc23d81c50a9105fe032809505820c6c0b5837506e6017433085e305aa0efc0bf8099101e066c0ee81db037105fe339817e83a70fc42df854e837305ac2f1881b00ba01941b9836706ea0c6c2bf80dd0cc20b540dc81c5216a15220e2caff233e135c14d8bce83730934071417f854a03720a7c39b05460f7a072c16b0bc6206c032837306ce1bec1e787450e62053c072817f096a06e40e2867103a627345128a211416287439983930b8e4b9440041d3896a0dcc1b38375068a167c0f58be9188209640888aff178e467c5d141c58372053c0bf84b501ca1cc403283c3079e1bec0b585e310360dcc1b38345101e06b40e9859f03d609640e289e114ea1ccc1899018838b096c3218ad3038a4814563879b1af2208481c8a4e84b71a243568a2b102e0e4c4028ad30e6627e212cc0ff021204146c58ee5049a39320f5c28b050227e44f089d31af217a42e389f083a727345128a2114161ccc18986870c860e4c40088091006410c3bd87cf0dd2074c2f886ac837305ac18d80e1063601941e182c11f22053c0bf84b502d6178c4ab806506e6017496b8095013206641e182c1029e05fc07287310e8a1bec0b585e3103619841b38375068a06e440784d121a906e694484b50ce606e44af81c514e211cc53a41c58726171c902882523fd06e607f810916ad05fe072873100ca0f0c37d816b0bc60d9c1ba834506360b040bf8a7715aa06e44fb8f911592171c2f441b980ca0d141ba816b0bc61bec0bf836714ee1cc456a850d0ef2206c5688373144603941e1828b0626074c0d681b1101e19c4564417f80ca0dd41b3817f103611fc543417f8e6201941e1816b10360dd40bf8af70372203c339846915b906e618d80dd00ca0dcc1b385ba82ff0394398874500ca0f0c37d834502fe20042f4881b00ca0dd42e485c7037218bc52c8d7915d906e60328375063625e41608d791f22275a0bfc79920861e82072c14f0e621d1437d816b0bc6206c032836706ea0d140dc817f10021e6482180e5096a2bd43d08a8281cb2b3c539868b240a4b6419880e5099a315c4db41b995e212d4565417f829e1cc43a2806507861bec0b585e306ce0dd41a2831b058205fc0dc81c5096a27cc0db880f0ce611cc55741c58e8a11fc56641b9838a12d44fd8a5715ea2a0c7c881b915d507164f98a4d159e29cc7c88ac50373172c2f4417f80ca0dd40b585e30e8a096432386431599053e0f5806507860f3c37d837306ce0d140dc85a1029e19340bf86890d5e205c40888050f32410c198825b05161a0c0e2425b8e621d1437d881b00ca0d1412c89c70b162bca12cc6fb25f107160b58bfc82ff16840a781b903d61cc43a2806507861bec0b5881b06ce0d1418d817f0ce2203c0e283d701b905fe326817f15122a1497c859f05c505fe32686872402205c40c88050ff24be453e8a810b8e0a2c2cf85f6829f16840dc81eb0e621d1403286fb10360d9c1ba814f15062a1c545828b062618bc40088090efe1dec0bf8a451af229fc0d881d282ff0a2c2e481af072a096a0a7c5a1037207ac398874500ca0f0c37d816b10360dd41a286b10f32410c3bf87a115ee2bd4317828b10121dec0bf8a5b035e0e3c12c832d00ce0394073814f139505fe40d806506ea1cc457b874515ea07ac14588d1079e017418d8d7915de06c40e78183200a026404a817f187607723d0c06506ea0d141c9868b0662481496c86e901ca133462b89ad139235e42e389c48d6316840dc81eb0e8a019437d816b10360dd418d88010c5e2bc414580dd00ca0dcc1e183cf06ce1a0e04c809502fe30ec3d0462f8c8e4be22d0c1b903d61cc43a2806507860f3c37d816b0bc6206c1b38375068a0c6c2d08acd14ee2b54568828b062614343bc80dd02fe30ec0e981ad101d))) (q (q (ReplayFast.packedGroup 6 0x254016804104220b141618099042e2d6410683f501c30104108806281330254020821126b22dc204ac02d0082087410a93c5185100b6020821124460254020802d043a2d1a016c0950132010410882c5058203842b8802d0351038604a804104220b1416081a1005b00b4582409980ba010410882f305ce07dc0c14095808208440148d5703d2037c64b821d16da010410892890129017602086150c1e038402e8b6d0446325a02ec6150c1e010410882c5058601740c78c2880bb0104108809900ba0b1416182c1040e0a8c1bd40998c1e18540208211058a0b0c04c818f83a2060e31d86290582151c0d1409981c2010410882c505860b0404c837d0546081a070c615047a3c8c07086170c1e185402082110c6e18a416282c30582088462a820724560a8c9e740e18c2a183c64b40998132088c1128c1481332d641108b5e80bb18dc314860f0c2e1b5a020c0e10082017431d86370c520bc417381830c2a183c30b855f0de619f404c8bfb0a92325c64e8d29145a28c451785cb0e1228041518a108133010430a860f192e010431486170c1e18dc04c82290dad02660208615013208a462a40998082183c30a86290c76063c2a482a90c2e0b0c1608c9d1e461a9c299809883a30a84103418f844e01020c1c0410c2a0252070c05d0082185464c40418082037e3038c64808331ac020861118c9010606f804100ba17b417882e70c3203840c183df031e327c60581db0eba04540e841db8b0a1fac5a7929b16fa30aa0c7c2e705e20f7c31b86f30c760bcc0ed83b7022a253c0e8875d0f0a161c12890950ac6063c5a541db85e20bcc17386310582301c0ed87b9162e4a6c5f191bf08862af49c08b9883b7161417382f107be0b0c16087eb140a09ac3508bed06fa08bc5be8be283a303ec1f08abf272e08bc5df8c20838b416c7cb8b7c8307060c63b419f883a425414e842a83070104070805d01be060c27c85130a2e317417982f105ce18c416086a5033e28143f48fcd0236071425b844316524e045d641c58922123c59c921d17a9067e5a58037224e046c5d9418383060104070805d05e218dc379841d0c52067c91783f3080a1b1436a8c8b19221a9427e896a833f094402082f10c6e017437980df083a17b42c2819f0fe2448420e842b215a0fcc3628c0f18f9067e2c287e5228210ac85680451661038602e82f10c6e1bcc07080df008210742f68b7516ee16140cf8251038a07440ed8b6b22421fc43f29141215a2d9a0edc13f1c7e48ba0e8c5850a26145c5b58b6722421f0c68a41c581c20bc431b805d0de62ddc5ba80df0c520b9c1ef8b55076e071455d867f16d628dc3728a90838b2ddc1db86370c522d9c36a90fc833f038402090951609063e2e5894681c310249509111168e037c8888b230c520b9c31b82f105860b0404a86110dae0f645a783b301c1037e02e863b0c52067c0c78b5d08122c840309225046208d461f8c3d1822153c61886110a66037c7a3419f988616140cf418f808217b40c78b21038a16940cf41c5803e0bcc17882e70c620b043f387b507d2110c9c08ba102022af490e8bc4831f063c0cfcc3f0c0e30f20c7c041187a2c8494d819e8083010461a417fa3b21fc2020c04105e6017431d856280830bcc17882e705ea01040bf8611168105fe178804105e60b9c17a8b4100ba2c2c0bf8257169505fe16182c505e60bc402e827b041e160c49886070bda2d2c5a78b4702fe08d41178b05163a007483383e10eba1e143fa82930e06204a0bfcb47169e18dc31482f105ce2c8c1ec86d7031d0106020817f18ca181c308863b0c5217fc0dcc62905ce19fa0c1c4330c2505fe020805d005206e46ab85b5038a30bc0c182f305e209ec31b862905ce0b0c16086110ade0f6436b817f03a2274451d8a41148e2924183864f03b5074616182c103a20c340f58a3f148a296452a83470c92074a0f5c30d05860b040f58a53148628f40d8834d0c9e4f7a0f5c2c305821c546288f5b069a28e20e8c9cf13aa31444eb417f83a20a0c0bf8c5904ae2e1a0e8c2f10c6e1bcc16182c103a22a9c5318aa914de2a744f583130c86076e1a881d383624f7a0e8c1d3129a06bc16182c103a2297c53583070c9e0d449ef41d18c86074437e877d10164be20e9c2c30582276c4ef89e713d20d4415841c5808200a41178d5680830104632418f87661a9c524406d84ae105c036404180ba07142b886110c0e074c0f482f305e209ec17a8041058a0b0c1638931031e083a0e9c2f305e218dc379827b18e2074c63585331835074e4b789250b9625da0e2c56b0abd06e60148c38833f14cc608417f85860b044ee82c305820d341ad89d881c31a9c536834f14c101762fe80950bfa01743018c3c80bb17f407085f90c024a2411a86290c6e1b5c13e82e705e20f6464e805d18a903be384884681c317f43018c3d0bda17f42fc860101c2325c07782c505862db482d875d0f0a327460093af0b0d03be20d8c9702fe07240778c9d16da416c3ae87eb215a320c8db8f2282ff325c5b6817f0eba416a0bfc2c505861e149d7829081df00a461740e18bfa025206fc6370c520bc417382c305820d1435383d90dae026654d8a69068e29ea04ac2f305e20b9c17a8b4080bb0ecc496404380ba0c6c02180e080cb25a44b586fd12d9010e03283d10782) (ReplayFast.packedGroup 6 0x34404e837526f512c636b802d020e3d6c02c800b002a1b1425886d31f822acc7ba8bb7031d1b5e1f883f708591b4e00d8e488d8b002c1f1801501a24a42361c3fd07c6114c22b865b27391afe1fe83f12591041e08f8f6b002a0ff40838ebd01ea0af41f8939d0a2e1a4c261865b18f6429a32bc2c10cae3a340c944618072118235ec2ed20811ade3138b528d6b163c19c8237183e0832358c13308d51abe19c8237242d1ab62a08dc28d4f101c11f8c468d3702848e2809c8c77101c305851b120116f631d85bd0226045c0878d688d07174c80585e08cfb3d6c10c8f468caf0f9489240d99efa46ac7bf406d81b203d2000c5f1043a01b412b80011fa51666192859889ef006c27b8dac8c9b0c7c155904a8c930eb42f6828f11f518f60bc822f256d18ee57d85bd1abe04746c8463790ee1c5443a46339712004c5fc463183ca00a402793f9063606822dec631175216f46db463195f6363221bc03918950b2621b845084ff0e741cd807a830b193c0c282c923da09fa317c7bd09b518a67fc880086330c9497b418986f20c620aac18902a909fe13f92f48c2712642634121a5c204843b7879e8bab2a842ea45ff9c86006c6be412d81ce04b203ed10900f9074e0c381d28bf70c2416545f7896a390a2f5c093012221322f4c8052371178e18b837307b1174e2f081c30bcd16f608881171ac916ee00e821f00b515868d690ca8a5314a42b083e5003116b6226844f217516861fc92c28b3f11140cd4599836e096a2cbc5330335162e30784308ad7127434784c88abf0cec93c4549974e18143e291dc81c3110c070401b8236006c0808eb2833f067c21843598b0a1e4a00dc359080a04340808e910a2e04642a4816d1f72427421890ad0c2a0fe49ce93872046006c7688eb11d923a9c27f821d12220ddc9ea401b8d4210c430a85ed003616148358ea08a93040475b4359821a040474881190a923b2c1ac86d31d590d6628b840506b24e722a4c10d02023a44202851702da3ee484e842b08620fe4303939d1d9e3b3476390232289149e30384308a4708bc844450d8b1e08dc5e744fda20e2dea27ac1d51ead13c62a084d089d349747cd8fbe89af2b8c5728715153113462038fb6897f0bb4174815688cb0e641cd908085b7119412482da86170c2c51344b38cb6114223dc6b70d86429a232c6bf0d9e429a1f5c48f0d4a46321f0c17d04da4c121ebc4e924ad073e0d78285039d04b61c89047025a1dd43cf43c3873a055a1dfc3b304260a4a1cac48f08260fb21c9c48f143d04e609c8ac0871f08747d387e30fda1d843af8fbf00024972103c49f210a2b0c0ab41f7a23216fa0c6c689066102c610a821d043206347ab8edb01620e4c014906d03d23c12058c395043a063410c8f57042a3b6c19d81791806301413e82110162197c853863f0a76149451a92611fb60ccc74891e5005e2f240fb8b891a0d07de0db8c03180a0a049d181f701822ad2058c211043a063410c8f57042a3b6c1ca833b1806301413e80b11d2249849c592190b2e1cb431f8eff0cb24392058c17923ca00bc16a8bb1014a02c4199820707360dea058cbc90162300c602838f09e90e5610e818d042a3b6c10c8f570c4e18e42a3839303d22f2472b811b1dfe126c8f28e9106724e421c9c21d031a341a1c7cbc901022e9219dc599067628d21bec085005e0b5422680a483af00dc894418d8422063410c821504fa3b5c7cf8d030b1e3f6c93583a10a8a05e491180291dce2fdc19d92b720c2429c88a827b0032075c50c418d8422163c1c98395042a084410c837d071e1b3c76c8be52446163c08d8e4b031a0ce410681810bd50e56108821504320df41c78bb924f61daa1c7c58f1daa0e3c1c9c4070b810e3e2038179071e06a40148d00871f163c2de926b0d26404c3028eea86fb102c2c792230b82457435e86cd1daa2fc4853817924d6446419f8d0100524f440d441bd837a09ea1a8c41504ae1b942e9434f9d02054a196c60522dd0c1e24791470d4a13f48f087e885c710247dc42c5a48e0372158c02f17b10abe25f930e82cb059497b42a582ce178a151c3230e8623fa150c39f21e90a760b184b30f5a0ef2140c3a72295096e1d38bfe84b3193c1ad82c8849b195498b41eb8cae4b52060c0c11e75076e923804283a30fac27d90f6831f063c01d8039100d063e024804b03be3e620c1c21101c314b40cd40df897a114204cc05d165102562c284170f8d01766328095186a4ef402e4095a77630d202ec63b0c52153c61a805d0b8a00b431d82f303de4c6202ec09500ba30d420c932518d5025602e802d21d600b402e8c35085218f4314845105ce0bd416082c7012a0784014804f014a037204acc3500ba18ec314859b0a9e026404a802d08522db4641811518010266016862905ce07bc21892510a2219fa04ac02d00ba106487f405d986a01746389309008a025202ecc3500ba2d8c56b8c7080bb017461a82f526be0bc40ab802d05860b1c9b780f704c603ec5ee4095a6120fd420d802d086218ec31b82f10bca179c37a8731056607bc81b405d986a098c60340418dda42a2016c04100ba00b406f8c3f012a30441118b5d0812038204ac05d005a30f40208211058202540d181e91641025602e802d187a010410882c5058215c40d08029164100b602082112446)) (q (ReplayFast.packedGroup 6 0x32405681070dfa211a0c6c31707320d9c1ed415f87fe0ff417d8399033105761f187d8825f002c008815c815b04bc45380c9015a23320aec04b1a6504be064847f11990326083815d0192057c090818d032e4f840974197820e03240af81210dfe05749f083a4831b229c37f88a282bf057c37f87011169057e464870b1171032604d80c9117e057419183e711fe229a064c09b02be048444f80c9258a1f3a064c09b024203220afc1070e02057419183e702be23fc44e415f82ba0c8c37080170016048488d887b02be05ac7ee814f25e640042b483ef10e6219445085cb030e3c9a0afc121064621ec00b800b00224bcc8008865009a061c686415d8126041c44b86ff0242224c445809b111d024e08380930dc21c0c3bf82db0242026c453812f87ce22fa056c48b025e2162049c0ad01262334245847310b24b14458412f8b2211cc45840ad8126234408383e507c604bc80786530aca026c4348fff118a1c84464830d051e06c4443866909c64c5c15d8387116221640569194825f024c45f812107ce229a090c00b07c60054126865511fe0c743e140af91820f9c454409b813602ba064c89f0902214a057d00f0ade1b12054c83b07ce210204dc5b50a8d024e0838715075a002c00a835f012602340cb82a706f21dfc3b7809b013a215c8bf809f05b2057c4428387015e21841d584e70bae02a2057c3e301ce048425684508137041c0cb83790efe1dbc1d682a7011a0d7c38a80c910c205740d7838b01361644440818d115e0ae418282cb110a19ac05787890f161a643c887530ee61ea44d984cd025e0ee41298636835f0574046835f0016005405288a505b212d4442838701ce04820cbc00b002a065c126911b0149065e00580150fdd02a633e80a90cd2041c1bc877f0ede0eb4153808d06be1c541f283e3095a113c7ff888505760e1c0c6809b10ae0c3c0af812101ce21843bc843d0bb622bc31b80ad03661d3c3ce8ffa831b02341af800b002a220404e830505961e243cc818d10c203261d581671d5102a633481070efe0de41d682a70e2a0f8c2288fe50cc647ec4d98881115e18dc15c830505960e240d987890ea602bc43083ab260d024e083871507fa0fc404981d30152132422c88a48153041c38a84530152065c44040a9820e0de43bf876f075a0a9c1af871507ca0f8c15c830505961e2406487470b2222bc22b866b0c46197c4d988bd0c6e0e240d786c320620c9433e80a903661d4a064c35f060a0b2c3c78751020e1c541bc877f07c6057c22b91fb115e02b406441d38126074c12c911b0fd2114c1af81070e2e0eb42af85690aea15bc32086a50d4612d443d88a110ca227c18282cb0a3e061c29b878c8c8339bc9258d688abf228c22cc4b51ce90e9645d83e7114509660e980931ad6444467041d381261fa422981d30e5e12d408488a90ede39020e9c7e91ce9024e049911b020e1c540cb81d3089222920e9c3e30cc611620cbc3fd07e20f8c2af409386be041c38a83ad07fa0fc41f283e3012612b426384c90fd20a9c3bf88810ede0ae4182864f011e1d1c2c888af08ae19ac311865f136622f431b8389035e1b0c81883250cfa06cc05487530f2e1e2440887e104b214cc35981970d1217141d28884815302a405780dd02ce21820d7c3890cd60c1415c8187035e0a0c12c87890f161d4c3d480a9015e0ee4430815b07563772049c35f020e1c5c04984530fe217ac98b8fdd0c82194c97985690892227c43d886511420c140e940938e2a22040498453114917ae2f5887b011e21423f8c8a3012621fa3f4c3fd07e20f8c264865508ad1c863f488c90e4222e23f4c7170e3222d216cc3e507c63e3c16c8ffe8edf0ff400a80f50ede03c23bfc77f0e2a1c24468455f8abe13223f3c66f0d1a00b485347e387c611422a3c3e50ca615bc2a347cf88ce22aa271c3e309c51f1e330854e8f8b194434686d48f87027422b47ad8cb6115a3d0c3ff002e1dc23cfc3ff07ee0e6e1cd8d4a8edf139c3c843798ede233438f88b886df0de41b7479b9146037e32d80de8eff233c38188cc8efb0eac7fb4779820e1dbc38a87030cca233a3bac3d90ee30dac1bb820c8edf1c5438c88b68e8f215c38a884e841f0ffc00b8e9307b20e6410744e389c61172399c66f0d1a429a12cc30504b11cc6519902907dd18de31b88708d871b0c43446c587ca005c005920f0ca6153233ec67d11891b0e431871510cd19f6461871511210a9e15388c9118e1c5444942db85b61c3438b88d085b7232c38188c8854f0a9c44b871111290a9e38e87171199041e69c82a70d8a37243618f47020e3ca410a8830820f041c77d86c51b921b0c33e8c7b18ee0f8c39882db1ef11cc67ba82a70d8a37240838efb0d863d1c00f925d0eb21ed433e8017001607a494181a51cfe14b440646c3801600447d68f748cfb19f47a382a7020e3d6c1ee886c89130f8c423848908de20ac6dd883c854f1b146e486c3054e0ff408680fb1cfe484c75e42a79eb6041c77d87310016004436b8615054e012c6a8473187ba4f047a345638376158a396c8430b8e212a362d1111a711b0e0838efa8d7f20d41a388368abf198c22b42db8abe0b6a083cd39020e002c9198dc8896319642a3437587e20fdc21542e185c24142083c3fd001600540838f5b09624e7428b86bf0d86) (ReplayFast.packedGroup 6 0x20c4161869303f618fc4198659030e073a049c05f031219c400a837500861c9c39c86fb07fe0f941f183f70126159c2f380990d76083c41a884110620d5c0aa420f802a07ec14c86bf1e71062600a837500861c9c39c86fb00160a3c00b8093011a212c41a85c5070e0b2a0afc28f0312005a02fc37500861c9c00a86710cba0f941f182c10c7e1a4c02f86850df6057c4009043109609e43748dd91065057e02186710cba0f941f182c10c7e1ae400a83110df619d43238fe5107502b61ba80430e4e1ce40af884281230b6c420408d906e21140fd82871065017e1c683871111005e418828d10890056005883880231f9c425400b8122010c046883b0cb6017c0058017002200543f184bd20a2096405682e9041d096600b8015001600441448042815b0244021808d1076196c02f810707b20b9c1918733108e1c1c42540918f42010a02fc3f10016017c046804307fe0ff41f2801707c600441fb801504fa096439d87290e7a0f541e780991076414442588450cb6024414e863f0ce248dc83c80ac853b0ff400a86930d7203d46b9425984fa010c04c82590cb61ccc425829f0086041c383829c853f0a7c41f40df80860f8c06f429f80860f8c06f825885170f8c3cd4259811a20ea0afc3e5060a1572046c08d00860f9400b800b07c6004400a815f020e0964337868d073e0a7c82882a5108a0a2c38d863f0ca2211a152c0430d1a19bc1f283e3005a18fc3288488853f010c12c815f0886483441e82a5108a026c14f42a580860964906883d073e057c346866f011a0f941f1828b0c7e194414fc469108d0a2e02182e7013209f414583d906ee20c212cc15f020e010c4258259108a1c1414ed2eb108d0966221815f013609620afc043002e002c00880150e7a1cdc17040ad8e5a324a048c2bb061102362218043002e002c0088015105e02440af884b011a211405682898e7a1cdc15240ad8086041c3828847201215cc054408d80860aac39d808d01510246417804307fe0f9400b809120621cec3b88730812320bc22183ff07ee02442f080ad04b311fc42340918f3e024418f804307fe005c394877481230ffc1f283f705560a7c2f290370ace02a2046c5710b661862021c09104b2010c36b808d002e002c00880150df620bc424831310660a9c39f872b0e82151c828884b10722104144830d0c9620c4185868705390a9e046882f00861b5c424831310660aa441c8289106207ec4238643054d0c2e1a6830a85530aa436b4313802e002c0088015050620e43a2874105490c3e6a68d2b0d5634f212cc6d70c160242021c6d704b2212402186111e810aee26684cf057620f216dc19d05b50c2e0fd8836830f20bc41a818710810c26269882c860b0ffc005801107ee00542e985290bc10a3e4178845051e20e216dc3e50f8d0a9e02186fb054e20e216ccf5708ee3694506408d811a1b5a165c68b02bb20748dc409387ca158a046c84901260f8c02183750a2a144422e80430e7e0b2c42380430e8a010c37d847308fe223444d815d08a621f4046835b06150b2e0058011009234ca15dc3e324ad0ae61d0926a812715d4049809105531d1400b800b0022005415240938c22024a153c847106e0c4433a8387069a18a2152c48920a10966424804307e20fdc30b842c83a710042ec41b39f8e427a0cfc19f20c106be2c786ae80eb09b403a419f951a067a0d6c40d2541066605982a482cb0c840b24185883a487a0b5c40521f105a621d83d682bf0e7c83140438d42010a0a5c8990295053e11b9154825f034c879412d87ea2aaa090cf372205039e11390168193104c24a40c3a23a4c4a057cfc7250d02b61f2856c81232124021c1070186010c00b800b00220054423871320a1010e02180c3108d010e0498107015a030c02180910e2202bc9058473115902be083871109162152048c8cf0e22232a021c0c30126024405683fd07c60fdc021831f0556193435e83df119e0e7486d845f02d1010e06180930122010c07383212096185409740438186024c04880ad119e010c43c812d029d010e05680af018621ac0218883119e0c4c01680930122048419080c907be0f6c1548345030a21ba064c15f0cbe11fc4544043815a030c467802d012602441ff83fd031a198434f90a70602010c09040af818602b406488cf015e122c42d859102d311cc459412d86420486245885a8193024c04880c301920c84073c847091620aa064d04b01520e7c3018c810de62aec7f240c382421b5c04dc09b015102ae0948e908123024c06483fd07e20c8c1ba8121099204b40558fb1012102ae056884a81230f041a28015024205ac0b483230cda004427180c3060606b4055883722360242055c3ff002e0da426591b281230054005809f07fa03c4055885d109a21ec07380910bed02ae15d80150016027c1f8805f07fa03c42f581af096a214442f889b061202ac2fd8391033106be2ff80e7105906663358fa4825b0054005816b013e0fc402f83fd02d2040e07881028127024c41c40c9812620e408388470e2602b400b800b0022005482881070e22056c1fe801502d205ac0788845105a212c415812d019220da096c0ab073e041c388884505761a241aa8391066204b43ce84cd062a32042eb85db1086065e0d9883281933e3c1ff80170d320da44d98208815b))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae226ac52121f50d661ac881309aa1f2a2a4c2eb04f514de09a833501e5122e239899c85cb12fc97b42cb932e122c56d41b1889e11341654033843a17c42c28257082e0e3c0008fbf10261f2c95a85cf036249d4019839705c914863b48094850b14841428d6e8a43006c6e881051b090efe84186f10d2e083a1d7c0fb1d750d463e48826839716ec7e883be8257086429b400384ae17cc20986e500060854957931d0eba1d540e681cb0f0a1fd43b0829306a217443e583af0cd214842ab812b05c9151e349901a8a6f43bc40a452995be32045494129846e163c0e7913c80e3105c094912d0faa01c228fc7d52259073e0e781ae892b12548118390850b3a140848e46850723ec141864905090a0e4a48283124d13f62c782330b7d138e7f084d38572407a265c4cb09a6006c73a41f787f207da26bc3f91425103e10f840e8543100415043d78bbe0f5a1bac23306e9026e24c809a8127016404943a5874a2be2260c2c309810cb6205832c80171984005414b874e052a1acc05506b1128601684a086a317cc1a8409580aa0252142c285123d134e265810900363902267c029009618c488a44cb9b7e359c0828d7a8993245c48c86fd1235130634e843f0c7d12f618b81a2892b125425e87170e3a260225ec94b0e2225320f6d0e303da4f5438f8982896b1b4c6c34391872212d438e870d130512d64bd870912fd12564be897b0e2a2522244c0431f89037e61980df27ae252a1d5c3ab0151120e26b8a9715c21c0c54a43919292252c382894e84cb00bc1c8410b8216099475681091eb906460c8801888fb0eac1d385e688f7020c0178a8f0149119608b811d19a5117e78982191ea90d3e1a7807688b3099c181443b804e0f6221bc031223d107e1ee89a4881f397410c8e5e87ff087c78882191e31087e10f83fe880744541ec43ff842a3ce21fec02f05aa032c23e41bd81a200a424f8083250a2b0c5fc81bc834f00a40688fd9252604d40d34267804e475a0e7c4a92069018e207823900c5033e0f78faf00a2445c79b80cf01ae3e6413381ce87ef0f7447442e7858e0b0417a82e72771057e205823922c600240af40ab824e02aa150c3f90542179a070c40b0b72038426043f18182118a1f7c13325fd0f9688290ce87c7020c8bb43dba2b63cd425586270a990f660418018811710fc0454061881e01821ebccd9023e3372112c225043a3ce2158c10919e101f6158807c866f1b0431f8303066e0e0a1e9c10d022639c21e7c2d509050eee08a810d1d050ed608983b4877304540868e84876b043473943a5822a044c7b04399806200a41c8c08302f200621c6c17905750e2e651918b19550e2611991a8870f163c11b927286f3338c9098f56861300ec13d415f8b1e2f3c0af4041861201021bac17902bd0d9e2248cdc86bf1b1c7f8854886b743a48e4435783c22f24887435586722e5a1a9c49f035d0d3629683498b1e08dc8ae4347893e0a72145c41f093241e4206828b0b2616b480e43338b2a0a2a198c2f702410c961868f47076a3ce218ec4990842083a18accbd13163302189c98b1a150c46279936b09d90c361d88a0686171b2430285be8613107c143426984d21194159400b8016195a182c00b086d0b86005856a85b7002c2b042cb801613f2162c00b0ba90abe00582ae8577002c8a4428180160a02158c00b259d076e00581da8183002c06042ab80160b12154c00b229d064e0058192854f002c15842a580162c0a14fc00b0bb90a76005908a8533002c7dd428f801641a2146c00b0d1d0a2e00591f28513002c3484287801646b213cc00b230509660058fc8841f002c201401980160062105c1091d2107fe1998271041507de27580a8839f445441441c780164f1a0decba5227d06761d3903b04f5065e10683a703790626302915e830f08d4211415f8b1e07da0aec1bb0ace402a0aac0b11029041e9a2849f020d04b608b8f38820f002c041802b01e22b0c0ab81ff229103be22284491cd1037e3818709130102b625f93a502ad02a600590f515421bd204dc00b080a10642858403218241e40964093812603ec8244093a0ae3a42048c03b038d02361048fdb22e5017e7be8f490be23dfa021c2ed218d005e3088d32802b44142c04011a37e3fa45be400b80161b5c00a809b0022005606f8374802302a400a800b020e03bc36b80430cb20042005c3750016010c1ff83e507c60fdc37d87390e6a1c9c00a805f0aa617840498311002e0b0432e808d108a212c396838d015a0eec1a2815508f618fc34286930dd220dc4118349100a20c4322809082ab0bbc6228c9b25da078c1e9819d0af102b63d390430f56201400a838d01260c4402f804306ea1ce437d86750c36191c37485c70515023600b801500860dd439c800b02bd005e1ba80430e4e212c049805f0aa600541ba80430e4e1ce437d838d015a005c046868b108a20d4396815c815b024c37d80ad106a05542f4882282ab00541c680930622017c2a9837500861c9c39c86fb108a1cb441b86e9237226ac30e880106ae1f6c418855503f6065a056c015071a024c37d883506220d1c4d5409386ea010c39a884680bf0dd40218735108e017c02183750e72211202fc0ad108619c402f8093002a0dd402187270df60f941f1884b106a20bc1c691b906a620241ab86bf0ef6) (q (ReplayFast.packedGroup 6 0x244a16dc32d05b60d4c256817113623bd216dc32d07aa3bd4205849f0a2e183c9ce91e90d9a0b6c22b43d5895a05c41ea8e5502323baa1eac5c5093e145c202939d23d2196c22b843917a21adc9f286f907aa185c28c92c10e950cb619682ad095a05c44d8801b1ca90cb62568171200e145c2c589b085b718e42a6919882bf1934060864b02b644440af849f05b6041c8cf84190a1641e43ff42db84560b6c32b898b081a197c66c83b104260cb409181270db6337c044850b02d61eb4309432d84ae105c2da91cf19c617cc196465f821e349232bccd71316043c79c42db99aa262c0878d0a82bf192c888815f0056195c32f92b302b600ac173840d0cc22c4c334812719ea126420c82da8cd316d49f48cf88cc304942da80fd27d23d5a32fcf8d1a31195e01592b30cad057e115865f1a32198466881250b6a057c671466181f211240088cf902bf181c0af465f99aa03e4675432d8b1e08e41968ce68caf342c07e8cea8bbf18540f180291f5e3eb49a084310076144409090010cee4c5a0cec4a50bbd03066df864d01820672324c60b2219188e09192a481830304656454ba5a6152c85040c19ab2370c98f8dc30052101431182571b8a16142f880c11b8243ec3b387850fea2f9c8908dc91b6a135428a86cb092e4d4c6bd462d8a2a4ab2060c5c5083242f42858419093210140bc8287041e074c060903f02d5188e6d586230d5a1e8a311c5c50c46078401486151f5a4d0401d84588c4709f402e81e100522d1411385d58baa18b42928ab7225e0e8426745619b8a37246bd86491b810676656864d0ac235646e186571b56181c214819d217a47dc27c86230be63722311cd9d04ae37046e490fb0a3e1d9c6bd878506a6188a0cec60708520fe40ce85f31b92101428a86c7098d067612b8607082e17140ce8dc11b920edc3728e3a833b0fec303815b0a2a0cb41088dc1024e14044e091cf14a206741d893931b69195e6d58dc30cae106485e8d9d1b8a095c10b8dc9170a46aa32bcd9d1b8a085c6e08533235e43ea31bc49f0aa9158632b80271b8618540f78fad009e00ec06a931a811b0ab40464209893e1582101c50b0c25023699b860f004e101411687a30b1e08248ad86cd011a4d9c12f820321c20c1431b46578c9a056c2e28dc30c2a07bc027860908b30484194931a855b183c286425d82f2089c5c482ad04be097422c42ad82f2089c156464d82e219348888d2e8c9b36fc0b8c1710c9900462f880108c9b19346c742db85b605aa32ac16b0c26196c36f86448c9b444468145c399fa341c0088cfe8aa718547c6802503de3eb402783cb807600e4801812082e319340b8840d2226145c94e8c492466280c85685a10862001c891939d0c22181c32d905d210e03d41bb865482e3193428b85270c9a32b428b8431005a10cc8568abb02da154c6ce81e900523e849a090b127f200ec01c80d1016e400484385c3070a47e41e5817104b64a022a9cdc50b0a145c21886151b5617b42d084050aa6130a32ac17102ea4dfc82a8fec8c8b1914277464d9eca370c325d1131a65192620b84ff0bd1191e0b5844d013512862028499083210a425090528c8b1df427646438c162e9c1fc92068a1f126420c82588277142c202841909324a94276813b207e143a320c179055242820d9c1b326f50f16068935f26f605bc1e281588c1b18348ed437d842a484474f433785aa0df419b463782ae42122f4c4970bd118a6014817904da18f4140454f8c4218b42a791de804314cc0104361a47a1f5a118c02504620d82311cdab1b6a095c95844419dda110490983ba8c3b0fac7a645eb9676331c59b855d19bd0d66084811b0bd633c2166c76106b101d60bc8075045e0b349554349894a083a053c1790466163c20583490b821b3405345498a9245c230dcbe71a4d04ae1d8812a8c0b04cc97f9165067e0fe482c412f80ee001409745ff81f633c22fdd26b1fc209641d091688bef03fc65145eb9fea336a2f4c0550b0a1ef489642ada462434490182ac89eb32c40ea8d46889f13d465542db889a113c16d45df8b1e083a2ecc40b0bb1177619d8bb906fa2dfa2ecc6c70c1a08222ead12b267242822e9c2fd178517465738ed88b9f41cc908825f0172055a2e5c4ad17be046c669446588ca34040888cd88413163c9c14181830208222ddd2610802484a185c2370b1e0c2a0bed3c3046e163c1c38339041a004c0be818104f64d2c17d82e9074e1ad49ae83f30d9e4e842e045b5a356413c3e5447b85aa11ea2d9c5f1173e095c3f6878717cd15962b28e1a8b5b3d5c2aec55f0ab9164e0148ba5008d12be25791be8b23086410e8f568af308740cd45739c5a385a2b2cf6724ba1d543b0875d0fea1e1462d85651ecd15c610e855f00b5027e8bf82c9013d147e28f91848abf1d742af87548adf14cc1c7456d876604aa245c58f046e463a22dcfdd2236116c7eb8a0885970b2c23a848a8a47490c2914021a4b200822b5c49f20e6048c19c806f04a201b22b3c551067a1b5215cc2b9257d159662f856487970f2c1e083028acb00cc7b442bf8a5a0afa2b1c595249e423a271c4e322d5158622185548abf1e143fa87610065155e24f85568abb08748ea4557a10a2b0c9ad8b828023161400842678602099a2aacff3158630240ab455388860042290ce7b034e) (ReplayFast.packedGroup 6 0x34ca0c5c58f050e0d240c540f78b0a4d1a038c15b00ce01c407b8051003e0b6a07bc15b00ce01c4289805101ee4c0468c430b8bba14ec5dc405180ce056c6248050827334a409c42cd882e0b320e7c237039d05f693d817c85bb0ff48664171a77a05c2133c02f0c81087e9e68604841700a422d41fb843e117a0d7c2f504cd062e119818a833b09f450b41898802135a0a5c41b2395050620d853882770a940a540f79a3e07549ab8d4c80a301c400e802900a2095c289841901ee07a40b690b108564fe480080451252121449140f784fa106412b85c5025204ec256844507d2114c7fa80f71ee104ee0948f650a1e3dc2094c01f18c6319c2b840f7880e05e407b4051803a1714094813b095a014209dc5c50832177c8568f3c825301c41e28f4080e300740388cad04ae030425680290a2610646e181e902da4d049fc90b1085640040688045275a114c5258485149d03de7f08233050e134c941818a80e301c465983e3195101c606084ad003a17146e1805183d2144c2ef816d009e3d1c22280d10a0a4af200ec13b0006014403880e51de23b5c00e840701ee047c76e8ee7061615ba07bc0031a0601c400e860703de3cdc07b401d81ca04ec001801c81ef000c09d805100e21854218851d03de013c50c936f04fa02640728ef10b8a04a486783c705660e9c1d080f7041504a630481210e860ad411485bc8233105c02a858503110146001813b01ca0074778840708320424028401d9dae105c778801d1ded03960018d8e80e3000c77a4051833a3a4200ec44506f1000e09d805500a203940a0834d00e2000c222801d1a1a0854957801103361d543ad852d0ec23f343e581231a62123c27d811b234612dc2c1811f05621a8408c840706c9046667193331ead0076001844504ae17140b6801d042a4abc008819b0eaa1d6c29a87611f9a3efc3e58031224e114c490890d25be07ec4af8933072e046424784fb02121b9425b811f145504667b782371cee04647aa401d803e042400e860726de3a740d7811f1e2d007660e8f25183215c2001cf1f02da3d8c00e85c50aca000c7b540718282367465680c102da0b7422280111b82123c0b6825716c62d946e28dc90c0e17cc37280711af604a46da86a925720d4425b4071820a01c46b38031224d0d3609d805101ca02641a643798b0a088c29984ae869b05046d58f3d02da3d1c79f811f1e7230dc78d8f430c0e04240948ea0828334cc7a08dc31eca3c8c95787550ec23efc01891270b550396028813b0a2610641bc80e5028210e400f91f7069910e60608445194e00448fb8cb48283095c20c8513085601144918479090e248446a80d108a503961bc8051027602640a08ca91a3603940b9cff50561050620c851302da10ac7a3907b1e7a111428292bd004e03440c781411c7e0e7c0b9437986f2370c791801d18ce318c2b88f71084b101c84e43e99242011484e437980a23d02121c425041d02be68d8d3f16662cbc2b840518276014405786150872115c00f81d5088a10c49b784f908b20de420393251a620fec08f848f1a4a090c26885bf0a5a1a843e683e886f3075408f811b06f20ac222cd13b02ce262222bc0af03aa3d9c697913b26ea39d408c8f52887302bc1f1c61521d502be1ea8f651a6631a405781091d6d0f562d58f64878b4d5c4d8405180a232b489d8dc280a332b40288dc302cf08b49714051827603040288cb30c2a4c049be90eb196a13e49d6841700aa16146588cb9091e4cfa028d3ad08a60f1430a816d03de43ac218936f00a228640b380f10ac10f160718da312a906ce4c991f083131efc8df41718b1e08b49829187226904ee0c4813b078a06cc25681711dae0f5476e81550eaa1d843e58123210a02ac2878ef287ab146476e43c58b8a0d7c0d98d0286bf18540138fad03de00ec22c804e836712b40b883d5057e145c0d98607078a0f8c594850f06be153469843e3857e34621e2cd09163a095c1af8d170a1a17cc2b68d0a83670afc0d9801d069b346416dcd3516562c9c2b842bf8a2e101401380d126f605b40248eaf0b422ba4230899482773bd40c484ad02e204ec16d8d330a2e009c0688eaf0c860afc78e85170932106483c84a085b73c8c00e82db1a3e2d0c59f85711a990b6e28b80d102de048c7a08215103e1f2a0d9c01f069904ee69985172442009c06881b326aa0f8c180866f02760f1215fd00d0cf602820c4c2bf19b612b40b88439057e0b6c00f8d0d1a32115c69a82150892066c296850f0b1e34c40c4854d800634e222bd25d0eba1d543fa8761082e204c16687cb0dc2188c2f54439857e0b6c1ea8d02857f0b6c25681710a9a0afc72885170862181c00f84391cce085440a8bab175e157c73d44399cba398c5ce8b9b0ae10afe256817105b6153420284391dae115c30384291dba02c4224856f03361b1c15f456f9de6000c77d445788ae14662b78ef688af146477244398a2e10c430385a1080a10ac0b69087273a448c36884570872484400d454d85b617141a9c1ef0c2a0d4a28cc2230892165a1eac51726010d4e027843108b2145c304434d9a12344c58f8b1b0ae10cb628b858a85b712b40b882db1e463bd428b84051e8208541968c6718c639e440a84490abe066c1a68f70865b0854196909d08623db430580031ee90cb612780e31436))) (q (q (ReplayFast.packedGroup 6 0x50608a8d2e81e302540538115012a029c0018f650c2a07bc027843126de05042204051812a029c08a808d00a202542c280a7082e015468791f10eaa1d643da93230f26337424680fb19e6484c5c74051812a029c00184170b8a045413e805d0b363c7c8f887550ec23d9430a81ef0a9e10c49b7804f143203c48678051066103c63b580f102460594966806e811b064c04685c503420254053819b055a07060898d24833717140d08615012a029c20b8d35085216148f882230a6634c43ae87550336140409387eb0ec21f04233806f0b4a172426e408d83820ab404a80a70006019c699808d07a507060c981c10129073e304804e83833dc40718d290446066c55d848108ce237405b8962832717140c941a186be0d4a0c9cf2303260d7c686419386a63432072d35b013d029e04a805900ce007400180a7080e163c8738ef4814f025402c8067003a029c13e80990006340c04bc1e1012e0d5a053c09500b2019c00e80030b8a340c0198ef4812b025411e8cad012a08f4053931f1b85029e053809503c209f404c80e5012f185479b809681cb029c1ab8094814f025411e80030b8a370c019c1e1005200ca04ac0030b8a039430a80950aa6029c0c982451a1a34d422284ad237e04643dc87eb01ce045c0d0824126b106865dd938e8327171400185531a05039e29985a2814f000c04a85c501ca154c033815f1a5d02560728067003a030422280e7012a329c0538cb5032632ac583861504fa02640e785f68327019c00e81170181029e08c80ff091a328c08b80a6812b185413e80990b8a07bc01384311e6e025402540e781ca32b430a81ef0862013c0738141a64a08b40a040e780ce0304222801d01ce37140f78a19009e18549b784310a6646fc08c80ff0f72123c3f585a3022e053c0c980f102ca0d2a0c9cd7f0a22361a0a7c98d1eb5039e03380c1003a04446b040e59b864a3469940a7a42632aa04bc1e1005e089c0bc8bc904ba3d7c5c48402812b00ec0908051a19e2864013805104be4b4415982a30149014613790ce806718547d683cb2681000e053809702b6019c02c8003006601442e28085014e025407284fb02b6019c02c84ad08a6111404b80030066014408d85c524d61be44a9823f12be146c3728ce681cb056c03380a700b202542568453088a025c001803300a217147f082b924d61be44af89570b8e2564303823f1a89025e019815b00ce029c02c8003012a12b4072930d26fa183c20384ad0f4609240a782b0810b00bc203858f046649ac7f0817909c60e84269853d0a8215142a5827b1792068417e82ff05d60704154819307b2021404b84c106ea090c1ae40a7814e00cc12580a7195a019c01980e70b8a08fe119828681cf02542568033014e08f49868cb301cb08fc30781e10c1a1d9412440a78066056c033806301c9025605380951a5d029e28b80e702b6019c3268059000600cc2e280a7005e163c119926b1fc205e48c783a11792428413d85fb05a20bf417f81c12246025c14440a782b6019c3268059000600cc05386070a820e22053c51701ce02540ad80670c9a0164001803300a2171405340e7812a019c0ad864d00b2000c019930d01cd0926307840724d61e8c2a384fc81cf0cb469e409580ce056c3268059000600cc2e280e7059a1714019815b00ce193402c800301ce00a4124809481cf08fc30781e10eca49f489c80e6814f163c119926b1fc205e48c783a104f60bf417593d3014e151434093f4859b163c119926b1fc205e48c783a106124232124c249050f163c911926b1fc205e48c783a104f60bfc26741e3805202562c7823324d63f840bc918f07421522019c033012a34d2019c09500ce056c01980590c9a11140f1848f0232425c686413981c612b409c41e380a234c404ad111006700cc69a803302b6019c0018095095a078c08d81090a41078e0198dc4812b0254019815b00ce000c2e2864d003e078c7a182571ee205b47bc8fa1216215946358c6d0be615b427f851f222a3d5c9a78eb883c701447b740958066056c03380030b8a0a1c4d88dc48067014402a8585006602540f182cd003e0b6c8d1875524ba346216dc01f05b63472166c033012a078c222858500a2105c02a8cb1091e13ec3ca83ed0fea1a8435286ab197232ac6598ca90a3618441e887491025078e0ad80670c9a007c16681e31a310b36033815b0c9a007c02882cd05b72cec59b8570859b014468e41e3a4ba1d743aa87f505990256019858502b6019c001805503aa193422280950c2a078c9b982db09f60e54355844e85b700cc02884f4812b075465980338b0a056c033800300a2105c02a802905b60d442568445069a05b40f493411f4242c49fc80d1016e00c48008453070a13e41b2848f23460e543ca80950f021a943fa87691b923d1c63a8c7900650d966e0801f09d23cfa1a6c34d1b850d4616d815b00ce000c0148051082e1714326801f06a205b40f48fa121624fe4018803b200204842f6802d09d23d1c79f84ff0bd20d9479e8c371d424d3c88a43658b0a08949c28f3886a3019c0ad864d05b60d360948f4085b7056c03380030b8a07546e1828783c200a40b68fad1f5e1854858803b20020482028cc4900a104e62a8813880e3095c2c285f11026169c95a8293077a4114375405180a21064289807123ee) (ReplayFast.packedGroup 6 0x404b808d00661714033823902fa4a2466e810f1a4d029e04b808d00ce030407d810d1c82029c04b806701820434046800100661714033858f02fa101c04a812b0ec61d5c40a8ccf03c6103a095d0fb1ced046604b806701820004056c24b02bd029e04b8067014e030400082390b1e00cc9448d1b031613c40af40a78066023405380fb021a38f2053c033011a000403385c502fa066a04bc08d000200cc00185c500ce025c12b80ff0232029c11c9289015a3342053c0010232023401980030b8a019c0be82392512119204bc08d000200cc0538239012e4a2466b810519d9025e0008033011a1714033817d0259023600093e900ce046406080fb0002023404b8eb30256143204bc08d012e019c08c80c101f6000401985c5010a063487d87630eae4abc0898e9a831b03ec75a850f1d65023600080330b8a019c0c680010b1e019c08c80c1012e00cc00185c5080e021404a8193004e065c87d87630eae205455f808d07fd065e0fd88150eaa1d843e58123210a3d8a0c9c001032643ec3b18757255e044c68541938b1e101c04a8d308233045407f8d7b0002046401985c500ce06362c7823706720e1c0cb846a8257181c75b4119822a03de08b8db4812f00040198067012e029c0608119025600cc00080f70a1a181c07d8ea48257009c041921b010630d411b83410672484c1c3846b187607cc12d809e8233019c05380c10066066a07bc0fb1d4503c60848ea0814f0454114409780663462000c0a7000212b402c8067012d0006053800101e203dc88880a681ef029c00080ff19f2262c00081171ead029e0008067014e12b406080f7021a39ea07bc11900ce029c25680c1000203dc095817181f63ae2095d08502461f2c3b18757102a16ec2c840f78232019c05384ad018203ec0008eb9210a020c09187cb0ec61d5c40a837d0b21029e0008067014e03dc1dd80c081ef000c0198119014e114c00082570b8a019c07b81151ad9029e053811900ce030400f85c50ac902be08a8dc4814f03fc0008eb90002029c08b8f57088a141c08c82570006019c8e68083004e484c19c84a5094e027c97f80cd0786055c17d83a71246248485a851d03324322053c001196a045469f40018002019c05384ad00b2025a053c11904ae00cc00185c500ce029c05784531cea03de0638449031902be05380010232102488885f104ae02bc2da87cb1a1e1d9c12387850c3502be0918125024e33cc83f8d3a814f000408c844501fe004405340ad818e064a053c5b322221024848831319d5000608c85f10b0a095c20b8067014e12b4060801f20b60e3c10e80010256419c056875d0a6203dc409878524ea1a1c2c387dc814f04642e28067015e029c229811904ae00cc00185c500ce11140b881c1040224840b293411b85080608c81c1088a00446ce41c1823217c42c28257082e007c10e80ad02364cbc5d5857082e305c4053c1190b8a019c05380af8182007c2b240a7814e0464001844501fe00440578d73038208045e481e91b010806936838e838335d45de8bc1038102be08c80af088a00440538201044e11ec25281151b81089e8f58da1184e30940e042018232111400885b3040236d400f839909d108066098d9b182e0702057c48f09a9029e0198067014e030400f80ae814f046407f80a719462c3c58881c0814f04640538445002216ec08a8ca68383007c2b8411980663d0c0e0805900ce0804256815f0462070408c8201006612b402c806702be4cec79c810f19ad08060198f3d0382046401981112222335a08cc1c100b2019c11381c12222070408c8419081200ac0198d1b01fe33b404184a51f2a03d4100820e823301640338227006610248888d1d1a36123c222811702323ce41238d08844f12b404b41c180ce089c25680c1038200cc0868e66838307040198f428383089c0198c350c8e019c11384ad018216140e08027080a00cc001841700aa03ec0898f39047e08f4299822323e249543ae875508861fac3c985a9091a4d4211fc033186a000c0338557178e0c2c752423d986a019c07d808d1d3108b608a8f3c844f00cc1138daa845300cc6d54227822a00cc79e41c1806632a408a8d1b01f633b40e0810d19ad07061a0819b82263ce20c9c4ad088e114c0c6c92102ca23620c5c64b1a3505c608a811119410596304827b05f20ba406e40f1a22234fa056c7f70fea1e1c8e8806a814f16cc08a8caa812f1034848815e810b101c2c78233010a05e48c784192506062a04ac419069102361a090851612020c19f8647015901463088fce8067019c0018095014e00cc046827d0132014407d8ccf012e33c2028c03300a202540538d3321660702046c003012a00cc674806700060254053803317be2e3c1148339242610048e6820d0012023204bd211012e0316044809a812f173c91f408d8452020c90987b1067a0ce420084a704be14ac97f820d0602474a019c051014e000c2e2808d012e12b4283827d00ba00cc01481e1044e42845a281790a963dc42c7860f24d61a9c15a91fd031a0c5c0ed83050e7a37e40b888db08c634140624097811a000c2e2827d00ba03c4019d31f012e00ca078c02903c2089c8508f651ee2183c93585d9031a0ad2046c0030b8a166c13e805d03c200a41138b45012e00cc2ea4051811a0254053805101e2)) (q (ReplayFast.packedGroup 6 0x23a42728942808701a404f8043080a2e3c6564043813e0fd41f9801500d2106c038803104fa009c05f83dd00861804376851122a242ac1cd85e1017640fc6bc90a3014502fe04f840500d235cc0188069002a027c03880bf061a09f40a48171033a42da0b8c02702f20c140b8894b0cda082c0dc83e482e311cc23f8943207e250205fc40507e61804376851122a238fc85480bf226d03de3f983dc813f03dc00a8069013d03de1998014815f14242838d42813f0a646b94015802a4444034807100ce349408b80fd1a5e041c6784015802a01a404f80af022a044c7a940af81ee36fa04fc03104fa01a4127819d00ce000c0a8809f1eaa044c6e0409f84fa140409389a90a2a0c3420f4015a12e00540348171015e027c7ab417180d2000c4f2409f8226373a00ad09700d2005404f8115029f045c655409f806201a400a816b00e200bc0bc814f013e0f320b5c27d044a086c655414f80060f6465784371a75005600a816b095a01c4033814e82d712b40348d72829f05e4017830524a63fcc1f9814e802b01a40338015239a2afc6bd80fd16bd0056038802f00ce00541e6808317f23d942fe81e91e6e05e421d830524a6445419f92fe802b01c4033800302a200bc0b58ab5080a01a420d803104fa401c2fe8559053a126c24e92390ac618fc13992430cee150c00a406980e201a4072c02b24c501a6034811501ca32b20afd39b04190396034811500d2039407f8d7a81cb01c48f58dc30bfa01c4033802700d212b420d833901ca4bfa0a7c41b02be10aa034c0691a5e000c04fc405195a3ee407d8cf680d301a47b38dc5000605c2034c06908aa01a403891eb0106486c03391cd004e106c7b285fd029e4bfc7f98335080248e404f9115019a10ec7e58302829f019c01380e581061654909847d01c901a60a7803100e2019c001802702a205ac55a80690422087410b8dc30bfa367416a81e90ab240cc3198f370346355c2a1833680d301c4013803102d6019c0018151080a106c0c185fd217a01a409280fb1b9217d44de847508ce11cc4c389b7049a271a034c06702a235ec75e83b70bea05f403489af137a094423982a115d2271a0c1c18300063ada0c1c0fb1b8505f60938eb482d7117405b8eae82cb242c48882df1231057e28e86011f3904ae202816b189a080a056d0c509720a72038c0ad00e20b8c73c40ad889202b406d812b08a6031c46c412b815a01c409580f919e104ae20d812a815b4444038c071015a359c08a8e74815b043403881111b7d01c60a7803100ce106c202800302a201c486285fd217a02b46b380fb1c8102b6224829d097202b40868dc0815b049c4db810d01f22ab425a407180e235ac07d8e4480e3043407c8d7a806300c403880ac825710341a34071806204ac01880711b5500c6018815f000234dc00085531ee500c60af803100e2000465b80a71bb5057e018841b0c064c820a7c405066500c601880ad00e200c46d5812b85c63d02018c071025600c49468dbe825701c4018928d00e204ac096c0011b8d04ae0388099025600c400e8dc2825701c4094c1111acd00c60188caf15ae00046a04031995a000456b8f8d0222339200ec0310039030635586a5029d01c60388f4300e2000406084051a6a029c9848f88818301c408a8f66814f10147dc81a080e303ec0538071045a00047a7841b080a0d1c7524071814e08b403880c10bfa10a40338ea1021a044c73385571e71030605380ad80023d12038c071014e08b403380011e8a17f42148f0f1d42043492a82091ccd029e0388001014e101498481a11ee5029e0388099011a029c08a8f64814f3ebc0f7804f014e00a47d1803105564e3418d863103062972053c01d271a495408a8f1e811b000408a8f6880e303ec03840858bfa10a2038c05500e233c4001c41b000501c603881151a3501c602a920900b334bc0d98d0c80ab000469b4033818e3392018c60303c2106c7d093411f7200ec01c80d507ea3f7a00ec60303de3ebc92f8269219d000e20283468003019c2e280030066000402a864d00b200740428071011a029c01481550eaa1d847df80310b1e08cc7f08179231e059402640858002019c02a864d00b2007401985c5010a01c6000806700aa1934001808d02aa3bdc5fa8bf30abd01560388055014f00040018d0280ab499402a80030002025e728811d1dcd01c60008067003a015401980030b8a05e4038858f04663f84745918f1262059413d82ff05d6025c03385c5000600cc0008055003a01c47f08165014e12b41198453194a334c05893be814f3f840bc82330b1e3a2c13d82eb05fe24c48c78cff012f00a489f40718006000477b800300aa0004033801d011a01c405380971b1e00a409492c7071d029e02a84ad00060d142de40979c9e36345f78beb0b5901c66528b151632341c2ae8cd280ab0154015916300aa444422280550812023400080330006341c2f890910b8501560008067003a00cc2e280850002019c00e808d0006105c02a80711d2212440848d95194a2e546c68bc903d2364a038c179005e16ec1ec80311b1e12b420b805501623efc3b187670fca1e143fa811f1dda01c42c290b8811b000c00080331db9000606080a7012e02340008239015a4a2408cccdd01f233ca056c0a700b2025c00080670159030605380590232) (ReplayFast.packedGroup 6 0xe60098015195900ce0e88392802b106c0058015006600747b8816d0bfa3ee4017936f07ea01142f387911ece04244c4919f1d7100ce00a801f0016106c01c816d0bfa3ee44c7802f26de0fd402285e50bce1e44019925d0eb63f3402a806707ce14cc78f8f2107d63ca2033c9710af217d49ca40559e1a05741e482828067002c0ea8f3d0066467c078403980160754694801d1e823d9410e859e802b37140058039002a002c20d8d9d1b8637048568dbf0a66085c0b68445060e372201cc02f1b85005600580991b56370c30180ce8027004c69a8013002a002c02a803906b234ba02ac01f00aa49743aa875b1f9a01ac69880671a5d01ae6998069931e002a033c44509f6123c1c9859d0af1015600581d51a3100e60058513080a43146994013802a004c00e800b131203449a08f708027005400e800b0072034400981a72682042a01cc00b2412114c01c90eb0bfa0f5201cd38d02f200a400583f1006608742bc895112c22434296847508da256c11788d912a607ac28d90c31fb900ce733811b1e7900be2fe90ea803b26440054015995a05e400580291b862d8c2fe81e91f42263c79b818f21624d049b78a190072266c29180d10205004e068802f07fa0b541e793cb01421a6c0068d050cb6164c1e08be114c9002e00580011df23e7c01991110016019c22280150026015492a8ed6802b002c77b40138052002c009801d00ce1114034801503d2363c2bc852d20da047c773406980163b72033c01300163bc200ecef104c63bd400e8faf1a22025a009c00100163be4005801305c63bd2009c00100163be400980338016340a018c49f041d004e001841b00ce004c99291f7010a13e402a800b1d223b740188ef28027019c0018013038e00cc0058e9117023c0c77184f9006302ac24b815500621d52019c4050836455c019829c80cf000c202841b002a17f40538085217a431402a84f900ce05440058e911dba3bcc77b8efb02aa105405584970bea1d543e0829d09b212e423389b680ab002c6c7401580163bd2009cd930017004c00a800100164c5469b400b802a002c0968001075d01062038fb88067127420d84070bf2162401985b909762e02019c6830dea062417b900a8017005402a8013262a005402a80150082005400581130259002e24f801500260004033803307f601a40418b09210a009c56184190aaa081c25f935b089a0c0405e809d00163d641b6915c80d304b40008043821a39f2019c49f04b2004a018c4150bf21d843e0806f09b60944370814a802b3e7c009c069002a004c0198001022e3502009c01300660054034800101fa33ea009c03300260054000803100e201ac0214071a76e191a018c033006200540008067020e01a4035c10f19c901a60008033002a004c6964033a22200c60198015002600c40898043800234b2019c031002a010a018c031002600540008033022603ec75840338002361407e8dbc8063004c00a800100d200c403380330026000400a8031076a2dd4323806a8063004c00a8001006201a61d280691ba100c6018801300ce01c40138083210a081c31b809d097e02f48ba8279009901c6009801500020ed40098015000201ae6b7810f1b7900c60188013002a000408a8069822e36f2018c013002a00040338031019a01a41d28dd080d3081c019d1cd0c8d00c600985bd00260054018800100662aec280827d09123d547c383b10436242c1278179005202dc1558943065211bc4a540339576004c00a80310002019c1728033024e3a240878f54806709f44778515061a0fda009c03301ca004a021c001196d004e009801500830234096403580023da2019c015000239f400980c7006a004c019804124ca036a020c01500020a12019c98b006500d6229844911b100ce0008015002600cc1dc81111ba100ce0008e85022a35ba009c013253e101400a8033083212640214033806a004c88880db00020054019806702a2021c46940359316004e00a803100ce004c55d815100d201c464083ad0002021c1a28c6f11f201043338dc701f608747648ed111c2105437385f50dc60dcc1bb836900d6473c47288f711ce1e14129864f065e0a5c4f6879d039a00d488f407180ce00540098abb0002021c0a884050d96145426383f90a2a23bc85e85011d8a03ec6ea406980260054018800100ce05440438069076e026c07d816300e23b4204dcdd51bc21404038c51511dd01a60a888e88083377c07d8ecc80270d0400a80010026027c00080150082004e0098015006209f4034809b00d2127c202807081371af403383c320e5004e00980150002026c04fce4701f635ba04dc013002a00040204087824a049c7644041821a03e46c24013802a00c4000801300820edc034810d1bc101c620c850b0ca901a6202862c8027127c9db8067176a41cc19c92110026021c044809b02ae0e9c85a806d21b21b0414d866306fd010606380408087142c10186cb02561912020d3b700ce235c5c680dd20e6484406284be802b0054034803104fa010c20480f70086027c00a806900e213340188041061a3f9c2a8894d015e251418785fd1292028c2fa8f570d5234fa051cd550182350a020c02b08121804288804105ce0a2a04fc409083610ac00a8069006209f420487f307ba0c34171829925763adc4a5812508e6)))) (q (q (q (ReplayFast.packedGroup 6 0x30dc202922f0a2a3d1c20e842d0bda425412890ad157601740cf80c3004a00a400e806100be3b84769805b1dc901867368e6b1ac639742c28039044614cc0bf405f880a48bc28a8f47212a094455d810d1b5e36646d8805b80721ecc991401da6c63d0200dc01b1a5e00740008e0d187601740cf80c3004a39a46d6810d09ee487476f401d800234bc9af8e1a803734bc00e85f10036017c02d929b141e373402d805f00de00a48988179057642541368037083a3a0415280611dd2353c82f8b61220101be84a9131054a31843144061805244c40bc82bb212a09b45078037083a3a0415283630b7a2e9409d405f8002016c01485f10b0a283c6ad809b03d2007c40a90670eba1fac7d3852d20da15cc0b68df480b717c402f911100de00dc20e9131212a3a04128826d00fe308c6108d9f003e016c3ae87eb0f0a3e9c14882930a5a07240278f9904b63b6403083b71e6501fe2f8858500222df43f6875f20b62d9c5b480c3275901be00085f10b0a38140e28d5a80bf00042cd85c51c4e32146418f2301b21fb43af819f20b600946e6401d9a5e017c00d80991efa026c2e293150b1e022c9e1823703fe0f8420e9131212a101c037820f03ee0074935807f0c520dac33684c9191d0076203841d041e44c404f917d1a9e05a41ed890f0b820074973890d08d2245a04fc777006e09f40138faa8117163c04d809f011649aa04fc09b262a00dc02f841d212a3a04128826d013e32146418dcd1eba3f540e581c91f02469c31d85bc813f367c78c88150eba1e1414983b307623ccc31d8ed8813700047134099805634bc02f9131212a4d8c94d8251190e3224061819f1e5e00946e78fd50392013c05990ed01ae026a02fc00100be026498a8e28813317b404b405f8be609f42e2802b0132373c02f8c8719123e0c0b680c301370eec77f40998bda10749374097883a43fa048c1f90031018630886790b01006e00d8061012234fc04b8d0f042a084c65792671a4d025e00080911a7e331420e8b31166a08447f78caf0432025c69383e10b1e01bc0ff8d43076e02c482f81e71a790186108802b00c200ac9b18f64811710748988407229a083a03fc63d067649ec014803702f200647f0926b0b1e0a9420e9131080e01bc10782812366323c21f84ab09c219b40f6402b8002386a00dc0010056386c108801b00c34a2489890950dba0a940308591043a3224314406184224a2436e82a5212a44c46e78b69043618a46db401b80c2085401b821104fa1074898840700fe006c0148047016a163c0bc926b04ce083c00c80ed0115006e01b841d1d0208449e28c2307fe0f848d38e6100361ac42e8407fa12a094401b841d1d02101c898936300c20854108827d039206dc14a858f24461e0c107876d00fe0ffc0fa918900de0c9c0fb8f33129e07b437284e11e5501fe20e84070b1e083c2469095036e44c4091802903ca05e493581d705020cac076807f01d22f4a030c21100c24d8c6e64097812234fc10c82151a4e343c93d8bc900363372015c001012234fc2038cc5083a2cc459a8211005632bc10c82151a4e343c19d927b00de0f842c78cf3041e07fc07d80b1003610bc82f8cdd2216034c1ad402b9a7a3e54303802b08a60d9c4ac40918422087410b8caf1fde343a046c20f03a613b4042c4a30d2a083a037c4070c1601ba038c5f3154501be2c78237259500e62c2803880cf4704033406ba17e060431f406784424da202ad22920f900e62f79120806b00047194033822a34f2009c36105b1002e2ad80908003004c0008d3700aa00d401c8027001600cc00980011ee649c46388c73031e0fe408f81091eb214dc75d405580724a7402a4039806a01ac01c8013000201c201cc013000239f4019801300020154993811d1eb100d600980011ed2002c28b8033002600042938f72806700d401980130002444494e80451a82339408e8d2c806b00cc889806a806700d402a806f00ce1a8404280010016004c01c8d531a82348c82d87550eb63f3401981731a910216000801319ca046c6a04067802600047bb80010016004c02a806700de023402a808500df01ac0058055006a004c0008067012e01bc04c8f7680df145c037409980aa0004005801300ce145c7b990ad086605b47a28e7d0822416c08087551d761d842b59086812f4d94005406fa6f60afc39d8618806b004c0008f7700aa00d4009800b0002075403780851a6e02367b980871e8a3da437b8f27088a165a043c0d12681021600980011ed201c608d8e7c80df002c0098001080a4d4c0358f73057e3aec0808e7c80d700040098d3680d306ac16e4035801601a428b85130a360154009800b0002019c30c8d370002002c0098067006a3ddc222801f0026002c000806b237e3c9c9a0811b01a239f2034c00b0a36145c02a80690026000401a8f77002600047a293991ef501ae00980010f6e1eec7e6875f24ba18747a34035802600d2034c00b00260004033c1d51eed0156009812c807307546a9401d8cb60b22009cf9f002600e400e80551eae4a748888059823a338a01cc01308123ee400e84ad0026102400587fb00aa4a742298039088a04e200ec013081200747dc8f6480ab004c022c409254100e684b8012802b189c94740138026005469a803900260054022806900b1011600980151a65) (ReplayFast.packedGroup 6 0x9d4847841d04ee01ec09985631f1e0d0c2fe87fc80b300040c58d2d023e32da02ad3eb00d601a4019806700420004681806d09f214540c7832507ba022402a8cb5195232dc65c8cab02d617c4372872280ab14540448055022634b202ac0670336019c19280590042164440a875d0fd6026c02a8d5481373e9c1f38940811300cc0008cb102263d52036c40500b21684261406b80d21014211406980d6145c6818069080a016403690e501f901b6368806b0a2e01a4202809b19e248440448b2d00d9026e0cb8d0280d701a4202841d00b2000480e803127d606346814069880a107402c82e100d6145c89984c5203a130c0168b2d09361b4478a836f0142034c065806880d7026c0114069a1da01a41b8806a8137340c1a085fe80d3126c78a90ed21b1016602c8023013a340c0108d35013634dc2c280331a62104c10e85f1025a10745958b2700a601a4221905b0af21d743aa85310a5e1e143fa80c90f2634cc24990bd0c3e34e43ef86e50b0e173412a8ffc813b04b49f58068812f0fbc10f8339164900360c581151a060ac404e83d7030a04cc00692a680d3026c0c5800100d232dc08a8d0303022d340008cb70316046c04b82b080d3026c0c58021000201a465a8183169202cc229406988860164008809b031600cc00080ad00d232c40628b3d01670454158821f1a0502b604d818b000202740568ca719420444082811d0716340a056c18b013a046c15885cb07ae462c66a409d800204ec08d80b680d3104c04d818b091e01642218011000202b4083809d0276040c029821d023e04541588a150216340c041852d07fa3f0403480b2815b008c20e809b031604541588d0307de061409993cd007e00f403d812f07423414181409b8136340c01181411a66101420d80ac813742bc096813d006634cc2fe898f1fca1bd43d7408d874603b40a94033800232b404d8033043a01660338d18806700cc02880171a06023455d8058811b005c681808d022a1014697408d8066005c68180f30bfa17b4033808d1a46038440a850b013616143ae87eb0b4e1a84309408d8066005c68185fd005a17b404d8419022a062c2858499063a0234067858301c61d743f585a70d4240fc8ce40f3802e340c08a84291a5d00ce55d80170066340a071d05b0135038608a818a819f0bb417c82fd058a0c4204dc0211a69019e01080671a69025e10f8ce480cf019c01181d50282340a033c067025a10147de40678c2a34ca02cc11502490156372894e808b16340174021832600842038fbd016500be20e820e804700046564021a6c604b2000c001004208ac0318d208043008401780e6804300041158d1b0046348c2c280e7083a10242cd842d0bda425c6848533253a335c01086a5008a3d1a011c0e70812008a000d0971a1a039c000802fa7d60664681400188120004092818b004709d48328595030e470a000c001021e046404b4001800200bc0118d02808b184422980e30aed008e4c580ff19e100060008409008a108c0118d2c808b00bc08b8d02800300bc68180cf005e340c1a280ff000100be204802f00aa0114950810a808b45b494e804519b204146774055805e10249508d26805f10241a2802f024a108c0c5402fa53a018c02c801701ce45b44838345253a1024355811d19be3344211805719ca16142098066802f109400b80e100b600bc00b80c0805f005c0a88055005e04ea02ac40900a900be0a88ff50136005c079802f023603da079c5c502da144c2528419026e03cc27941518136005c0d0810102ae11140a5802f1892058c09d80110236054404381708343026c00b8c49021204ea079d1b301e50386289841908560f8c9ab8017081204ec0ea803481372aec00b809b002e006c01780e0827f006c07040179602144c00b9075027e108421783f31c7e13bc89b814c802f45f400b90f0833f194436a419d883a01820ccc0e70332435c67841999fce065e07c8cda8327166c08ccd330c0e34d2087c063030503f60c680fd19a204440878cf3035a33ba07ec18d01fe03e407e8119035a33620c6c5ff194603e4650414d8de605340c6418f883a2a7a054c3a9015106361d4807a8317006c6a040cf822e042a04fc0cf0022027a073d111025901ce7f480e680db4edc24f833920e642fc0368073006100060008314831300045c941838002332a0c0c001199905fe0008e2082fb00047084173800237f20b8c0011bc505a60008e2282c700046f9415d800237aa0abc001197905560008dec82a300046f4414b800237ba0a4c001172104ee0008d58827300046f2412d8002330a095c0011715049e0008e00824b0004662410b80023302083c0011619040e0008cbe820300046f840f78002379a078c0011c2503a60008e3881cb00046ff40e1800238aa06ec0011c29036e0008e1881b3000470e40cf8002383a063c0011c5d03160008cc68187000471840c18002387a05fc0011bed02ee0008e36816f000465d40b5800238d2059c001199102be0008dfa8157000470440a38002380a04fc0011c0d02760008b0a813325044a584691285022e0068005013901fe00787d080df17141db86e50a0614a202fc01b003a17b402f843080bb1b1c02e40618002389202fc5f300021454712401d8036007402d405d87f60fe43a6821101c1016e0008e0a803b)) (q (ReplayFast.packedGroup 6 0x11e0238000809f013c00040d781ae000206ac0d5000103b60f2800081d307c400040e783d20002068c0d1000100960128000804f009c00040298052000201bc037000102560ad8d72810b02141df405980b20252069c05901a500362d7800c81cb1c943e240e380b213b2070c0550859012601b8048809700dc0254047806e011a02dc05b1b2a085c6c440dd873e036e18f8070810b0214069409589be139c14f806880bf017c04a40ad88e24b7c034405f80be0164056820500d10366203858f005d003629284b08007003400140d3829a000a067c355000500be017800280ff01fc001407580ea000a009c01302c903360098f4081970d3c00140c980260c92049c0130125031e00986bc818b004c2f140c384fe000a060c185000502fe0098f46817b240400140bb802603ba05bce81000502d615380028167424c00140afa0ca000a056cb97000502ae0a2800281534d8c00140a7a45e000a051d2ab000501e603c8002813f004c30c409d80262fa201fc03f0005026e0098db0812f004c7a54089802636b2043c0131dbd02060098e4c80fb09b4001407b84ea000a03bc01307b901c600983de80df09c4001406d802607d201bc037000501ae0098d9880d301ec001406380ee000a030cf930005017e0a3800280bb004c6d9405b8026362a02cc4210005015620e800280a743b4001400b8026002a026c003075602a403d404586020bec0a94041a1be000a01ec483007a1c4c383871f155100f601e870f0e322bda01ecaa50e022a9a01dc01307024d241c14035a7d6000a019cc53000500ae176919a8047000c01e814300ed008600184070952011200bc0012222005c00fc195003b1e94001401380064d7c000400b88ee004a001c0030182010400180630276002c01580330182000c005802b00020164031813b02ce034403e804f05ae122a005c00300c604ec06086070016145402e86488017000c031813b0042016c00580bf0182181c0b4805900c217cc1db850f0a1a036403783dd01f601c4332908502a9002e00180c10a2e149a001c0030102000406080a700b5000e13e808100b200040018517057e034402a937b029200ec036918925de022c84640038102002c035800302aa03ec05f400b81120004040806b003e007401a800b0176039407480690bea025a005c035003a007c035827d0046017c04b800b02e603ec080400b803e007401a827d0046017c04b806b080a0164043800b00a6446c02681f111fe3ed49b781dc809b009c312931701160132029c12103d210b420880d900a6028c8e3849702a9025e02c90850c6e081c25f843d11fe0334165408780b202bc07d811302960d0406d4035803e10c200ec01d003f01ac043801f00a610142f680970a2a184401a80c7016a416c2c284130eaa419c3c986a1091a131a04bc27d0c3200b440a875d0fd604ac02c817f00c205a413591ab01ba0c2c051408995760202043c27d00b2084410e8591011224c40c4830b00690206011802a80db016428b937b01a205bc1ce8fc7002e009c0de905502b206bc88a808103220ada01dc0590a2e4dec068816f073a3f1c00b8027080a13149a9939d20aa05641fc81af0602020405e81b102f64622011c03b004600cc0ea817e8067045405f4023822a05fc0438001017e01b401980a300b6111402c80d1004e12b429991bf0f72047c01187eb2796020c8a18fd9245a451c09a81311a0a203c514913f02ea0b3c28d8f5a810f045405f80590002021c060406d80b20874112806d0b7604240ae408982fa0854055407d823e0372036c21d0446049a034c0fb02c5016601d8139023600ac02c806d017e03040b485170b421014215816d15764e748119123270e10d406c816d0a2e01a4030406d80b201b44c780be80db2644057406b8276444c0004067a222000202cc139021a00ee073813a803b1454218400b80160bac0ef801d0c0e15ec2bf853f0cfe42f428a805c803b077c256803b00b200740ec80f080b305fc0ef803300160bac82d875d0fd601642bc92550a5a028c2bd857d005205dc308900080b308741f38fa702d2000c07d8154806700cc05f80558042015428b803b215a04e4060805b083611242938fa102d205fc00880a280ab145c00b803b05ee0bf4068908d02de06d421d8158806700cc01d8055087606d484680be80ab015401540338056008e0848154801703040058033007606ec011813b017e449c02ac11b0271002e01981bf038606ec005813f00aa01640df81c30376002c09f80330ad202fc17e80170a2e27ba02cc1bf038606ec005813f014e00cc01d82f705fa110c81f80590c0e18442b480bf002e42b428b85d71f4205a400b819d00ce01a627f86e515b211cc5714067813e030a02cc1bf038606ec005813f006601569b280be806706ec0ad82f705e60bfc17e83e5039d008e012804a8043000405380c080030004096400d810601dc03d92ff000a00f416183a1276a01f2000c02300aa34bc0008115056200343e98d02801b0154006818a8003015402c8d2f0066019c010800100d232d45838cb1195232ac2478413172a045c02b8d031946047410f8ca080d3015402c8d2f0b8a003608a82b1023e003404b8d0280b3015402c80010042019c0348d0300aa01ac0a78cae80d7008402a800100ce01a45c78d0280d3) (ReplayFast.packedGroup 6 0x37c001c015003e084400980610df6000c0038179007e3fbc002805516ae00dc03c80e70052018c00c80250502003406a801701d5000e37d8005003e084401f801302f2000c00382f905f60ba403780a3260a1542006c00702f249ac10685510122003403a4003800e007c10880131fde018437d801d0042000c2a84021800e0154011803f003e0844007801300c2001437d927b0676033c048819f0daa0c0c32c865d05a6068c04f804a803b001c00f8211001e1bec7fb80131fde018404a8195000e004c19d806100aa1bec5e48bb9014a40bc80783908007001c02a926b01b2008493d914d22a616f41b18002802b007c1088015003a003c020401d803e018400a801d076e015401b8063002600a40738079000a1bec9738049000e19cc0178d050131007600380b1010d005602a803700c6004c0148079003e01840028115016202740244013803e08449ac8007003e08440078013002a01740358089088a007404d8073237d00560098015003b02a46e14015800e004c00f821100c21bec00580150122016c36e802d003a001c08880ff1ac235d42b3921306721974200815e803b00fc00f800500aa085c01b8063022203fc6b68d83004e020c9da80aa8027007c108800f006a001c37d8015005a018400f801d0026045436e401d800e1bec0498041003a1114282851d12a500d600f8211001e018400f803501520332020c0070036025a01ac007042a02c408a801b1e6100c602a8068803f001c01c801e805b001c259401f800e010402a86fb00ca007c11a8409009a00d401685b7051a1b643288390805b001c02680170df6102401a803100aa00dc045802d00c500c611a86fb006101360038409046a015437d851d009a00c603e807e803f001c03280410df6007c018851d00fa001c37d851d00e2023c045803c80fb001c2db8551080e02f2018c007003a35ca00fc0650082007c018800500aa01f433780ee80fb022c02a803700c601f401e802da7de1384016408b800a015433680ee805b01e4213802c80fb015401b80630df6022c270807d000a01540778091800e188431586d48117001402a80ef20f6029a018c01f0062001c37d851d00aa07b403f8651209a446c7da837105da028404580cb17a21142018c0550df600c2038c07100f1007e04880550df6007c018c0ad0f2200c2048c0070df6023c04880170a39024600386fb012202ec9a683b703da2514826816111ad0246003845312be25043878952811f001c37d801f0a3a01fe03f894f129a1c044a2407f80fe261438c896c80ff1c0c387896a803f001c00f40658082015437d80c300ee030405280c506ee0c8c190807f0122036c00384530df6147403282610a124d340478e528123001c00b86fb00aa021605280c10642036a03fc00700aa0304190807706d2030c062807f002e001c0508fe50062034a03fc00700aa03041908323018e14741e486351fca0d72038c00700aa1bec28e80ad0bb610c202cc007008a03bc0ca404180b2246c020890b0e1a1c0c3878709122a24644888917205a4cb4027404180c2015437d80c1014a010202cc0550df60164034c0350099016603080550df601a402c890a80d3001c0348915084e2444203871f0e3201c2034c007080e01a4485871d0e2e01c648b80e5123101a603080550df6016606e80c100830c84027403580aa021402c86ef017a0b142ed84eb00d1003e020800f015d00c603f80ae805f0bbc17d8070805b07f40174007806a001c20280a6804b00a41c640138162016a003c03700aa142c03c8063000e032c05c8013004a02447ca40138a2a142c02a8037000e032c0638063016e4e7c05780e9080a021403c80d101c2013c04f8575002607f415780de802700dc02a80b70a16018c003939f01d202bc065802b0a2a031c000802901a21014070809f009e15d41808057005a021403c80df09f2034435082af204e08141bd800b0192004a003c40500aa01e40188205000d012e0528494800f2c2402a849f006e018c07a800700020c6402540e9805a145403c850b080a0154074803103fa08145018b091cfe04346e440e9806e0154065830100ae3af407c8e7e805b145477d803700aa018c057807901da03c42008205005a2c2407a80070096000407492f6805b015428584f901a200b474840f1880a038402a803700c602dc28a80850a160abc01880cb273e031c027857501bd00b677b8ef3005a3be2076c40501a2145401b80af013e038206dc027008d034601a803701a2143c07680550c0e01e403180b701b503b624f80d881b74e7c0158001009e00a475f40d188160382060c0c300e1029606180da80c300d401cc06700c200e42654061806e030202bc00500aa03ba01cc02701a20002016c5850dca104c02b84970f2a18bc3fa812301e200e2002c02d000a101405e802d000a4d9417a80550a1600dc9db80ca800b4f7401682c100aa018405293cb0142001411d8062814b00dc147806101820094265408f925e023c46c406185ea0b1c16093dd00c20bc402a803700c6029415e801702a50296016936e80fb101c2d8802e80c3009c052403f807e01f403040d78052035c07640f184a201a206ac0d501db03b402340e78052039c025407980aa00dc03c40ef806e009c03180790093012c2cc800180920002025c04b0001))) (q (q (ReplayFast.packedGroup 4 0x15405b4049800a014a023c0031b2d01060018f08807f001c6e8403d8006001c7c2403b800e323201cc0070006323a01ac0031cb500c60018f0a805f000c783402d8006369a011c0031cc900860018c2c803f000c606401d80aa018a00dc00316f100660018c7a802f001c0018dd3022235c200ac0070035003e003801b1e010036203860b01c1002e013803701aa02d2004c0050091000e00f821126b2001c00680090016000c00f8211080e163c2e080d90b7e181c1ed86fb0062018402a803700c641dc270803d010a0652005c015003e0844007801f0012002c00180610422015437d8037016e00ec04580852366037a00ac007001a132a009c007002d003600f8009001a002c19c8211016601bc37d800300c200ea006c055006e018c05b8003003e0844203858f0b7e181c2e0805f0df600c406c80550046018404693670076194c03b800c8013018400a801f0422000c02a86fb00320074004801301be030405284bc803b006400a801f0422000c02a86fb02f2004c0d280a501bd006600a801f04221bec0148179223606a200ac029003e084400c90a1002a1bec0bc80132236003200cc0150df6007c10881790026000c80780de802b001c02a86fb0052005401c80a4802b007c10881792142076c0234013801e00c48d99296801b) (ReplayFast.packedGroup 3 0x31a403c801d004a0014024801301ae00aa005c067001a018400581291b1d00365b28056801700dc00a80af007d0026006800380f2002400180190009000e00480030042015a004c0790036000c03d800b0012046c011400980f2006c03d800b0052045403c801d00c2007c004401b80f200740018067005a006c00bc0290011000e03c807b00c2019c01c80270006005c02340038072009c001800b802a00f2001c00300c2045401880350896004402080a9001500e603c801d00c2002400f801b022a00e2017c0370095007601b801c801701840174005800a002a026c00500aa0162003c0072699000e00180be8097)) (q (ReplayFast.packedGroup 2 0x18403c80050236045400380811c96395c008807b1cb1001601b8061002a001400680af001d003601b800b015e010a002c01500ae00cc01d400380060074033800502da0144026400580c200740178005001a00ac2e9939f00da013a006c00d00ae004a006c01d000619cc3378061008a14442d080e2800b) (ReplayFast.packedGroup 1 0x3c801d0002005c002400180c2001401480031e5a0002001c03700060994002c00b00c2001408a800717ee015a003c00b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26505 : (runProg 6 (evenMask 217) (s26505,get4 s26505 0) p26505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h72 h85 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1077 85),Z5425,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1901 101),(R Z6334 u52 52),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2893 104),Z7083,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u65 Z434 65),Z4460,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1205,Z5702,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6657 u52 52),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R Z3102 u108 108),(R Z7279 u52 52),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4795 u8 8) u72 72),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1392 91),Z5910,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),(R Z6782 u4 4),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3267,Z7477,Z3267,Z3267⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4901 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1550 u78 78),Z6113,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2699 u100 100),(R Z6928 u52 52),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3545,(R Z7839 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3882,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1113,Z5478,Z1113,Z1113⟩,⟨(R u101 Z1999 101),Z6378,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2930 121),(R (R Z7142 u35 35) u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z508 u78 78),Z4604,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1234,Z5748,Z1234,Z1234⟩,⟨(R u101 Z2313 101),(R Z6714 u4 4),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,(R (R Z7334 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z694 14),(R (R Z4817 u8 8) u72 72),(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u91 Z1426 91),(R Z5982 u4 4),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2499 57),(R Z6826 u4 4),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3284,(R (R Z7534 u35 35) u99 99),Z3284,Z3284⟩⟩,⟨⟨Z930,Z5201,Z930,Z930⟩,⟨(R u91 Z1590 91),Z6186,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2771,Z6954,Z2771,Z2771⟩,Z3596⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z4028 u8 8) u72 72),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1135,Z5521,Z1135,Z1135⟩,⟨Z2112,Z6484,Z2112,Z2112⟩,⟨Z2946,(R (R Z7179 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z558 91),Z4692,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5805,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,(R Z6737 u4 4),Z2376,Z2376⟩,⟨Z3194,(R Z7384 u52 52),Z3194,Z3194⟩⟩,⟨⟨Z760,(R (R Z4850 u8 8) u72 72),Z760,Z760⟩,⟨(R u85 Z1493 85),(R (R Z6014 u4 4) u52 52),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2580,(R Z6872 u4 4),Z2580,Z2580⟩,⟨Z3308,(R (R (R Z7656 u35 35) u52 52) u99 99),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z979 91),Z5294,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1635,Z6239,Z1635,Z1635⟩,⟨Z2804,(R (R Z7004 u35 35) u99 99),Z2804,Z2804⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4244,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),Z5606,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z6580 u35 35) u99 99),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u121 Z2981 121),Z7209,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4769 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1356,Z5850,Z1356,Z1356⟩,⟨Z2412,(R (R Z6760 u4 4) u52 52),Z2412,Z2412⟩,⟨Z3211,Z7429,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z790 14),(R (R Z4876 u8 8) u72 72),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u14 Z1517 14),Z6060,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R Z2644 u99 99),Z6903,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3382,Z7721,Z3382,Z3382⟩⟩,⟨⟨Z1027,Z5354,Z1027,Z1027⟩,⟨Z1658,Z6293,Z1658,Z1658⟩,⟨Z2853,Z7036,Z2853,Z2853⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5443,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6345,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2898,Z7092,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1212,Z5706,Z1212,Z1212⟩,⟨(R u44 Z2242 44),Z6664,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3112 57),Z7285,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u14 Z680 14),(R (R Z4801 u8 8) u72 72),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u27 Z1397 27),(R Z5957 u4 4),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2454 44),(R Z6794 u4 4),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3271,Z7487,Z3271,Z3271⟩⟩,⟨⟨Z901,Z5021,Z901,Z901⟩,⟨(R u27 Z1558 27),(R (R Z6133 u35 35) u99 99),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2729 101),Z6932,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3563,(R Z7849 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3890,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1123 85),Z5487,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 (R Z2058 u100 100) 104),Z6390,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u121 Z2934 121),Z7160,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨Z1242,Z5752,Z1242,Z1242⟩,⟨(R u101 Z2322 101),(R Z6719 u4 4),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3174,(R (R Z7344 u35 35) u99 99),Z3174,Z3174⟩⟩,⟨⟨Z739,(R (R Z4823 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1430 91),(R (R (R Z5994 u4 4) u35 35) u99 99),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2529 121),(R Z6834 u4 4),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3294,(R (R Z7538 u35 35) u99 99),Z3294,Z3294⟩⟩,⟨⟨Z934,Z5215,Z934,Z934⟩,⟨(R u91 Z1597 91),Z6192,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2778 u38 38),Z6971,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4044 u8 8) u72 72),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1139,Z5540,Z1139,Z1139⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z6500 u35 35) u99 99),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u57 Z2950 57),Z7187,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z586 u4 4),Z4716,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1329,Z5809,Z1329,Z1329⟩,⟨(R Z2380 u78 78),(R (R Z6744 u4 4) u52 52),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3199,Z7390,Z3199,Z3199⟩⟩,⟨⟨Z766,(R (R Z4855 u8 8) u72 72),Z766,Z766⟩,⟨Z1502,(R Z6020 u4 4),Z1502,Z1502⟩,⟨Z2589,(R Z6876 u4 4),Z2589,Z2589⟩,⟨Z3314,(R Z7674 u52 52),Z3314,Z3314⟩⟩,⟨⟨Z989,Z5308,Z989,Z989⟩,⟨Z1642,Z6249,Z1642,Z1642⟩,⟨Z2815,(R (R Z7008 u35 35) u99 99),Z2815,Z2815⟩,Z3743⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4308,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1183,Z5641,Z1183,Z1183⟩,⟨(R u44 Z2226 44),(R (R (R Z6588 u35 35) u52 52) u99 99),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7232,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z644,(R (R Z4773 u8 8) u72 72),Z644,Z644⟩,⟨(R u91 Z1379 91),Z5860,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2421,(R Z6764 u4 4),Z2421,Z2421⟩,⟨Z3233,Z7438,Z3233,Z3233⟩⟩,⟨⟨Z813,(R (R Z4886 u8 8) u72 72),Z813,Z813⟩,⟨Z1528,Z6080,Z1528,Z1528⟩,⟨Z2678,Z6911,Z2678,Z2678⟩,⟨Z3390,(R (R Z7785 u35 35) u99 99),Z3390,Z3390⟩⟩,⟨⟨Z1031,Z5371,Z1031,Z1031⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6304,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2857,Z7054,Z2857,Z2857⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5458,Z1095,Z1095⟩,⟨Z1958,Z6354,Z1958,Z1958⟩,⟨(R u104 Z2902 104),Z7115,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u14 Z472 14),Z4536,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1224 u8 8),Z5731,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z2285 37),Z6682,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),(R (R Z7298 u35 35) u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u14 Z684 14),(R (R Z4806 u8 8) u72 72),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u27 Z1401 27),(R Z5967 u4 4),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2469 104),(R Z6801 u4 4),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3275,Z7506,Z3275,Z3275⟩⟩,⟨⟨Z911,Z5027,Z911,Z911⟩,⟨(R u27 Z1565 27),(R Z6156 u52 52),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2738 101),Z6940,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3572⟩⟩,⟨⟨⟨Z88,(R (R Z3992 u8 8) u72 72),Z88,Z88⟩,⟨(R u85 Z1127 85),Z5498,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R (R Z2062 u72 72) u100 100) 104),Z6450,(R u104 (R (R Z2062 u72 72) u100 100) 104),(R u104 (R (R Z2062 u72 72) u100 100) 104)⟩,⟨(R u121 Z2938 121),Z7164,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4644,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1251 u72 72),Z5793,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u14 Z2342 14),(R Z6726 u4 4),(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3182,Z7351,Z3182,Z3182⟩⟩,⟨⟨Z751,(R (R Z4838 u8 8) u72 72),Z751,Z751⟩,⟨Z1470,(R Z6006 u4 4),Z1470,Z1470⟩,⟨(R u34 Z2558 34),(R (R (R Z6851 u4 4) u35 35) u99 99),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3300,Z7555,Z3300,Z3300⟩⟩,⟨⟨(R u27 Z945 27),Z5277,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1620,Z6209,Z1620,Z1620⟩,⟨Z2788,Z6979,Z2788,Z2788⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4088,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1148,Z5568,Z1148,Z1148⟩,⟨(R (R Z2164 u98 98) u108 108),Z6513,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R (R Z7193 u35 35) u99 99),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨Z1347,Z5814,Z1347,Z1347⟩,⟨Z2389,(R Z6748 u4 4),Z2389,Z2389⟩,⟨Z3203,Z7397,Z3203,Z3203⟩⟩,⟨⟨Z772,(R (R Z4868 u8 8) u72 72),Z772,Z772⟩,⟨Z1507,Z6038,Z1507,Z1507⟩,⟨(R Z2593 u98 98),(R (R Z6880 u4 4) u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3337,Z7686,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z5329,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1648,Z6269,Z1648,Z1648⟩,⟨Z2830,Z7025,Z2830,Z2830⟩,Z3752⟩⟩,⟨⟨⟨Z326,Z4380,Z326,Z326⟩,⟨(R u85 Z1188 85),Z5672,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2230 44),(R (R Z6594 u35 35) u99 99),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7244 u52 52),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R (R Z4778 u8 8) u72 72),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1383 91),Z5869,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2431,(R (R (R Z6770 u4 4) u35 35) u99 99),Z2431,Z2431⟩,⟨Z3258,(R (R Z7455 u35 35) u99 99),Z3258,Z3258⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4890 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1535,Z6090,Z1535,Z1535⟩,⟨Z2686,Z6916,Z2686,Z2686⟩,⟨Z3458,(R (R (R Z7791 u35 35) u52 52) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z1035,Z5385,Z1035,Z1035⟩,⟨(R u101 Z1890 101),Z6308,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2863,Z7065,Z2863,Z2863⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3877,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1109,Z5473,Z1109,Z1109⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6365 u35 35) u99 99),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2907,(R Z7124 u52 52),Z2907,Z2907⟩⟩,⟨⟨Z499,Z4552,Z499,Z499⟩,⟨Z1228,Z5737,Z1228,Z1228⟩,⟨(R u101 Z2304 101),(R Z6694 u52 52),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z7308,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u14 Z688 14),(R (R Z4811 u8 8) u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u91 Z1422 91),(R Z5971 u4 4),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2477,(R (R (R Z6820 u4 4) u35 35) u99 99),Z2477,Z2477⟩,⟨Z3280,Z7516,Z3280,Z3280⟩⟩,⟨⟨Z924,Z5033,Z924,Z924⟩,⟨(R u91 Z1580 91),Z6174,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6947,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4008 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1131 85),Z5509,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2100 121),Z6469,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),Z7172,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4668,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5799,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,(R Z6730 u4 4),Z2356,Z2356⟩,⟨Z3187,(R (R Z7367 u35 35) u99 99),Z3187,Z3187⟩⟩,⟨⟨Z755,(R (R Z4845 u8 8) u72 72),Z755,Z755⟩,⟨(R u85 Z1481 85),(R Z6010 u4 4),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2568,(R (R (R Z6855 u4 4) u35 35) u99 99),Z2568,Z2568⟩,⟨Z3304,(R (R Z7634 u35 35) u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z970 91),Z5282,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1627,Z6233,Z1627,Z1627⟩,⟨Z2800,(R Z6988 u52 52),Z2800,Z2800⟩,Z3639⟩⟩,⟨⟨⟨Z247,Z4116,Z247,Z247⟩,⟨(R Z1169 u21 21),Z5584,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z2168 u98 98),Z6526,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2977 121),Z7200,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z612,(R (R Z4742 u8 8) u72 72),Z612,Z612⟩,⟨Z1352,Z5822,Z1352,Z1352⟩,⟨Z2404,(R Z6753 u4 4),Z2404,Z2404⟩,⟨Z3207,Z7405,Z3207,Z3207⟩⟩,⟨⟨Z776,(R (R Z4872 u8 8) u72 72),Z776,Z776⟩,⟨(R u14 Z1512 14),Z6046,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨Z2621,(R (R Z6892 u35 35) u99 99),Z2621,Z2621⟩,⟨Z3375,(R (R Z7703 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z1019,Z5340,Z1019,Z1019⟩,⟨Z1654,(R Z6277 u52 52),Z1654,Z1654⟩,⟨Z2840,(R Z7031 u52 52),Z2840,Z2840⟩,Z3780⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4420,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1194,Z5679,Z1194,Z1194⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z6599 u35 35) u99 99),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨Z3096,(R (R (R Z7261 u35 35) u52 52) u99 99),Z3096,Z3096⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4783 u8 8) u72 72),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u91 Z1388 91),Z5882,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z6776 u4 4),Z2435,Z2435⟩,⟨Z3263,(R (R Z7459 u35 35) u99 99),Z3263,Z3263⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4896 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1544,Z6100,Z1544,Z1544⟩,⟨Z2695,Z6921,Z2695,Z2695⟩,⟨Z3508,(R (R Z7795 u35 35) u99 99),Z3508,Z3508⟩⟩,⟨⟨(R u85 Z1069 85),Z5389,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1895 101),Z6325,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u104 Z2888 104),Z7076,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3859,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u85 Z1079 85),Z5431,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6338,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u104 Z2895 104),(R (R Z7086 u35 35) u99 99),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u65 Z437 65),Z4468,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1206,Z5703,Z1206,Z1206⟩,⟨(R u44 Z2239 44),(R Z6658 u52 52),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z3103 u108 108),Z7280,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4797 u8 8) u72 72),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u91 Z1393 91),(R (R Z5918 u35 35) u99 99),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,(R (R (R Z6784 u4 4) u35 35) u99 99),Z2445,Z2445⟩,⟨Z3268,(R Z7479 u52 52),Z3268,Z3268⟩⟩,⟨⟨Z883,(R (R Z4902 u8 8) u72 72),Z883,Z883⟩,⟨(R Z1551 u78 78),Z6121,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2700,Z6929,Z2700,Z2700⟩,⟨Z3546,Z7841,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3883,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1114,Z5479,Z1114,Z1114⟩,⟨(R u101 Z2000 101),Z6380,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2931 121),(R (R Z7143 u35 35) u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z509,Z4608,Z509,Z509⟩,⟨Z1236,Z5749,Z1236,Z1236⟩,⟨(R u101 Z2316 101),(R Z6715 u4 4),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3170,Z7337,Z3170,Z3170⟩⟩,⟨⟨Z724,(R (R Z4819 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1427 91),(R Z5986 u4 4),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),(R Z6827 u4 4),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3288,(R (R (R Z7535 u35 35) u52 52) u99 99),Z3288,Z3288⟩⟩,⟨⟨Z931,Z5205,Z931,Z931⟩,⟨(R u91 Z1591 91),Z6188,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2774 u38 38),(R Z6955 u52 52),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3603⟩⟩,⟨⟨⟨Z175,(R (R Z4032 u8 8) u72 72),Z175,Z175⟩,⟨Z1136,Z5529,Z1136,Z1136⟩,⟨Z2117,Z6486,Z2117,Z2117⟩,⟨(R u57 Z2947 57),Z7182,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z560,Z4700,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5806,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2377 u78 78),(R (R (R Z6739 u4 4) u35 35) u99 99),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3195,Z7385,Z3195,Z3195⟩⟩,⟨⟨Z761,(R (R Z4851 u8 8) u72 72),Z761,Z761⟩,⟨Z1496,(R (R Z6015 u4 4) u52 52),Z1496,Z1496⟩,⟨Z2582,(R Z6873 u4 4),Z2582,Z2582⟩,⟨Z3309,(R (R Z7657 u35 35) u99 99),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z980 91),Z5300,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1636,Z6245,Z1636,Z1636⟩,⟨Z2805,(R (R (R Z7005 u35 35) u52 52) u99 99),Z2805,Z2805⟩,Z3666⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z4272,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R u85 Z1178 85),Z5607,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z2221 u99 99) u108 108),(R (R (R Z6585 u35 35) u52 52) u99 99),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u121 Z2982 121),Z7212,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4770 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1357,Z5851,Z1357,Z1357⟩,⟨Z2414,(R Z6761 u4 4),Z2414,Z2414⟩,⟨Z3214,(R Z7430 u52 52),Z3214,Z3214⟩⟩,⟨⟨(R u14 Z793 14),(R (R Z4877 u8 8) u72 72),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u14 Z1520 14),(R (R Z6066 u35 35) u99 99),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2646 u99 99),Z6905,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3384,(R (R Z7782 u35 35) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z1028,Z5360,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6294,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2854,Z7037,Z2854,Z2854⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5445,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1939 101),Z6346,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u104 Z2899 104),(R (R Z7109 u35 35) u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z455,Z4520,Z455,Z455⟩,⟨Z1214,Z5707,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6666,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z3118 57),(R Z7289 u52 52),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u14 Z681 14),(R (R Z4802 u8 8) u72 72),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u27 Z1398 27),(R Z5958 u4 4),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2463 104),(R Z6795 u4 4),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3272,Z7488,Z3272,Z3272⟩⟩,⟨⟨Z904,Z5022,Z904,Z904⟩,⟨(R u27 Z1559 27),(R (R Z6136 u35 35) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2732 101),Z6934,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3976 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1124 85),Z5493,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u100 100) 104),Z6398,(R u104 (R (R Z2059 u72 72) u100 100) 104),(R u104 (R (R Z2059 u72 72) u100 100) 104)⟩,⟨(R u121 Z2935 121),Z7161,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4628,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1245,Z5789,Z1245,Z1245⟩,⟨Z2325,(R Z6720 u4 4),Z2325,Z2325⟩,⟨Z3178,Z7347,Z3178,Z3178⟩⟩,⟨⟨Z742,(R (R Z4824 u8 8) u72 72),Z742,Z742⟩,⟨Z1447,(R (R (R Z5995 u4 4) u35 35) u99 99),Z1447,Z1447⟩,⟨Z2537,(R (R Z6835 u4 4) u52 52),Z2537,Z2537⟩,⟨Z3295,Z7552,Z3295,Z3295⟩⟩,⟨⟨Z935,Z5221,Z935,Z935⟩,⟨(R u91 Z1598 91),(R (R Z6197 u35 35) u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2779 u38 38),(R (R Z6973 u35 35) u99 99),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4048 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1140,Z5552,Z1140,Z1140⟩,⟨(R u34 Z2135 34),Z6509,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2951 57),Z7188,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z592,Z4720,Z592,Z592⟩,⟨Z1330,Z5811,Z1330,Z1330⟩,⟨(R Z2381 u78 78),(R Z6745 u4 4),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3200,(R Z7392 u52 52),Z3200,Z3200⟩⟩,⟨⟨Z768,(R (R Z4856 u8 8) u72 72),Z768,Z768⟩,⟨(R u14 Z1503 14),(R Z6022 u4 4),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2590 u98 98),(R Z6877 u4 4),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3315,Z7676,Z3315,Z3315⟩⟩,⟨⟨Z990,Z5312,Z990,Z990⟩,⟨Z1644,Z6250,Z1644,Z1644⟩,⟨Z2824,Z7022,Z2824,Z2824⟩,Z3745⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4312,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1184,Z5660,Z1184,Z1184⟩,⟨(R u44 Z2227 44),(R (R Z6590 u35 35) u99 99),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7233,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z656,(R (R Z4775 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1380 91),Z5864,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2424,(R Z6765 u4 4),Z2424,Z2424⟩,⟨Z3234,(R Z7440 u52 52),Z3234,Z3234⟩⟩,⟨⟨Z822,(R (R Z4887 u8 8) u72 72),Z822,Z822⟩,⟨Z1530,Z6082,Z1530,Z1530⟩,⟨Z2680,(R Z6913 u52 52),Z2680,Z2680⟩,⟨Z3437,(R (R Z7786 u35 35) u99 99),Z3437,Z3437⟩⟩,⟨⟨Z1032,Z5372,Z1032,Z1032⟩,⟨(R u37 Z1885 37),Z6305,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2858,Z7056,Z2858,Z2858⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5460,Z1106,Z1106⟩,⟨(R u37 Z1972 37),Z6357,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2903,Z7116,Z2903,Z2903⟩⟩,⟨⟨(R u14 Z478 14),Z4540,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1225 u8 8),Z5734,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z2287 37),Z6684,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3138 121),Z7301,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u14 Z685 14),(R (R Z4807 u8 8) u72 72),(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u27 Z1403 27),(R Z5968 u4 4),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2470 104),(R Z6803 u4 4),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3276,Z7507,Z3276,Z3276⟩⟩,⟨⟨Z918,Z5028,Z918,Z918⟩,⟨(R u27 Z1566 27),Z6160,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2740 101),(R Z6942 u52 52),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3996 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1128 85),Z5504,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u100 100) 104),(R (R Z6457 u35 35) u99 99),(R u104 (R (R Z2063 u72 72) u100 100) 104),(R u104 (R (R Z2063 u72 72) u100 100) 104)⟩,⟨(R u121 Z2939 121),(R Z7167 u52 52),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4648,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1252 u72 72),Z5794,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u14 Z2345 14),(R (R Z6727 u4 4) u52 52),(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3183,(R (R Z7364 u35 35) u99 99),Z3183,Z3183⟩⟩,⟨⟨Z752,(R (R Z4840 u8 8) u72 72),Z752,Z752⟩,⟨(R u85 Z1475 85),(R Z6007 u4 4),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u34 Z2560 34),(R (R (R (R Z6852 u4 4) u35 35) u52 52) u99 99),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3301,Z7556,Z3301,Z3301⟩⟩,⟨⟨(R u27 Z954 27),Z5278,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1621,Z6226,Z1621,Z1621⟩,⟨Z2790,Z6980,Z2790,Z2790⟩,Z3633⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4100,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1154,Z5578,Z1154,Z1154⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6517 u52 52),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),Z7196,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z603,(R (R Z4734 u8 8) u72 72),Z603,Z603⟩,⟨Z1348,Z5815,Z1348,Z1348⟩,⟨Z2392,(R Z6749 u4 4),Z2392,Z2392⟩,⟨Z3204,Z7399,Z3204,Z3204⟩⟩,⟨⟨Z773,(R (R Z4869 u8 8) u72 72),Z773,Z773⟩,⟨(R u14 Z1508 14),Z6040,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2594,(R Z6881 u4 4),Z2594,Z2594⟩,⟨Z3341,(R (R Z7699 u35 35) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5331,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1649,Z6272,Z1649,Z1649⟩,⟨Z2831,Z7026,Z2831,Z2831⟩,Z3756⟩⟩,⟨⟨⟨Z346,Z4388,Z346,Z346⟩,⟨(R u85 Z1189 85),Z5676,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6596 u35 35) u99 99),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7246,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R (R Z4780 u8 8) u72 72),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1384 91),Z5870,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2432,(R Z6773 u4 4),Z2432,Z2432⟩,⟨Z3259,(R (R Z7456 u35 35) u99 99),Z3259,Z3259⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4891 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1537,Z6092,Z1537,Z1537⟩,⟨Z2688,Z6917,Z2688,Z2688⟩,⟨Z3460,(R (R (R Z7792 u35 35) u52 52) u99 99),Z3460,Z3460⟩⟩,⟨⟨Z1036,Z5386,Z1036,Z1036⟩,⟨(R u101 Z1891 101),(R (R Z6313 u35 35) u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2868,Z7066,Z2868,Z2868⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,Z5474,Z1110,Z1110⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6366 u35 35) u99 99),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2915 57),(R (R Z7139 u35 35) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z501,Z4592,Z501,Z501⟩,⟨Z1229,Z5741,Z1229,Z1229⟩,⟨(R u101 Z2307 101),(R Z6696 u52 52),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),Z7309,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4812 u8 8) u72 72),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1423 91),(R Z5973 u4 4),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u104 Z2481 104),(R Z6823 u4 4),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3281,(R Z7518 u52 52),Z3281,Z3281⟩⟩,⟨⟨Z926,Z5039,Z926,Z926⟩,⟨(R u91 Z1584 91),Z6177,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2753,Z6948,Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4016 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z5510,Z1132,Z1132⟩,⟨(R u121 Z2102 121),Z6472,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2943 121),Z7173,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4680,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5801,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,(R Z6731 u4 4),Z2358,Z2358⟩,⟨Z3188,(R (R Z7368 u35 35) u99 99),Z3188,Z3188⟩⟩,⟨⟨Z757,(R (R Z4846 u8 8) u72 72),Z757,Z757⟩,⟨(R u85 Z1482 85),(R Z6011 u4 4),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2571,(R Z6869 u4 4),Z2571,Z2571⟩,⟨Z3305,Z7640,Z3305,Z3305⟩⟩,⟨⟨(R u91 Z971 91),Z5283,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z6234,Z1628,Z1628⟩,⟨Z2801,Z6989,Z2801,Z2801⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4120,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),Z5586,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6577 u35 35) u99 99),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7201,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4744 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1353,Z5832,Z1353,Z1353⟩,⟨Z2406,(R (R (R Z6755 u4 4) u35 35) u99 99),Z2406,Z2406⟩,⟨Z3208,Z7408,Z3208,Z3208⟩⟩,⟨⟨Z777,(R (R Z4873 u8 8) u72 72),Z777,Z777⟩,⟨Z1513,Z6048,Z1513,Z1513⟩,⟨Z2627,Z6895,Z2627,Z2627⟩,⟨Z3376,(R (R Z7704 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z1021,Z5341,Z1021,Z1021⟩,⟨Z1655,(R Z6280 u52 52),Z1655,Z1655⟩,⟨Z2841,(R Z7032 u52 52),Z2841,Z2841⟩,Z3784⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4436,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1199,Z5696,Z1199,Z1199⟩,⟨(R u44 Z2235 44),(R (R Z6600 u35 35) u99 99),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3099 u108 108),(R (R Z7262 u35 35) u99 99),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u14 Z673 14),(R (R Z4785 u8 8) u72 72),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1389 91),Z5890,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),(R Z6777 u4 4),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3264,(R (R Z7460 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4898 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1547 u78 78),Z6101,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2696 u100 100),(R (R Z6923 u35 35) u99 99),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3512,(R (R Z7796 u35 35) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u85 Z1070 85),Z5413,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1896 101),Z6326,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2890,(R Z7078 u52 52),Z2890,Z2890⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1083 85),Z5432,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6340,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2896,Z7089,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z441 65),Z4504,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1208,Z5704,Z1208,Z1208⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6660 u52 52),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3105,Z7281,Z3105,Z3105⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4799 u8 8) u72 72),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u27 Z1395 27),(R Z5954 u4 4),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),(R Z6787 u4 4),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3269,(R Z7483 u52 52),Z3269,Z3269⟩⟩,⟨⟨Z894,(R (R Z4903 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1552 u78 78),Z6125,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u37 Z2703 37),Z6930,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3550,Z7842,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,Z5480,Z1115,Z1115⟩,⟨(R u104 Z2045 104),Z6381,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u121 Z2932 121),(R (R Z7144 u35 35) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z510 u78 78),Z4612,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1238,Z5750,Z1238,Z1238⟩,⟨(R u101 Z2317 101),(R Z6716 u4 4),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,(R Z7339 u52 52),Z3172,Z3172⟩⟩,⟨⟨Z726,(R (R Z4820 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1428 91),(R Z5988 u4 4),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2519 121),(R (R (R Z6830 u4 4) u35 35) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3291,(R (R Z7536 u35 35) u99 99),Z3291,Z3291⟩⟩,⟨⟨Z932,Z5211,Z932,Z932⟩,⟨(R u91 Z1592 91),Z6189,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2776 u38 38),Z6956,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨Z181,(R (R Z4036 u8 8) u72 72),Z181,Z181⟩,⟨Z1137,Z5530,Z1137,Z1137⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6488,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2948 57),(R Z7184 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5807,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2378 u78 78),(R Z6742 u4 4),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3197,(R Z7388 u52 52),Z3197,Z3197⟩⟩,⟨⟨Z764,(R (R Z4852 u8 8) u72 72),Z764,Z764⟩,⟨Z1500,(R (R Z6016 u4 4) u52 52),Z1500,Z1500⟩,⟨Z2585,(R (R Z6874 u4 4) u52 52),Z2585,Z2585⟩,⟨Z3310,(R (R Z7658 u35 35) u99 99),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z982 91),Z5305,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1640,Z6246,Z1640,Z1640⟩,⟨Z2806,(R (R Z7006 u35 35) u99 99),Z2806,Z2806⟩,Z3668⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4280,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1180,Z5617,Z1180,Z1180⟩,⟨(R u44 Z2224 44),(R (R (R Z6586 u35 35) u52 52) u99 99),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7214,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,(R (R Z4771 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1377 27),Z5852,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R Z6762 u4 4),Z2415,Z2415⟩,⟨Z3219,Z7431,Z3219,Z3219⟩⟩,⟨⟨Z809,(R (R Z4882 u8 8) u72 72),Z809,Z809⟩,⟨Z1522,(R (R Z6068 u35 35) u99 99),Z1522,Z1522⟩,⟨Z2675,Z6906,Z2675,Z2675⟩,⟨Z3385,(R (R (R Z7783 u35 35) u52 52) u99 99),Z3385,Z3385⟩⟩,⟨⟨Z1029,Z5361,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6296,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2855,(R (R Z7044 u35 35) u99 99),Z2855,Z2855⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5452,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1940 101),Z6348,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2900,Z7112,Z2900,Z2900⟩⟩,⟨⟨Z459,Z4524,Z459,Z459⟩,⟨Z1216,Z5718,Z1216,Z1216⟩,⟨Z2276,Z6668,Z2276,Z2276⟩,⟨(R u121 Z3132 121),Z7293,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u14 Z682 14),(R (R Z4804 u8 8) u72 72),(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u27 Z1399 27),(R Z5960 u4 4),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2464,(R (R (R Z6797 u4 4) u35 35) u99 99),Z2464,Z2464⟩,⟨Z3273,Z7501,Z3273,Z3273⟩⟩,⟨⟨Z908,Z5025,Z908,Z908⟩,⟨(R u27 Z1560 27),Z6145,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2734 101),Z6935,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3984 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1125 85),Z5494,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R (R Z2060 u72 72) u100 100) 104),Z6400,(R u104 (R (R Z2060 u72 72) u100 100) 104),(R u104 (R (R Z2060 u72 72) u100 100) 104)⟩,⟨(R u121 Z2936 121),Z7162,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4636,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),Z5790,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,(R (R (R Z6722 u4 4) u35 35) u99 99),Z2329,Z2329⟩,⟨Z3180,(R Z7349 u52 52),Z3180,Z3180⟩⟩,⟨⟨Z747,(R (R Z4827 u8 8) u72 72),Z747,Z747⟩,⟨(R Z1468 u21 21),(R (R (R Z5996 u4 4) u35 35) u99 99),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2541,(R Z6837 u4 4),Z2541,Z2541⟩,⟨Z3297,(R Z7553 u52 52),Z3297,Z3297⟩⟩,⟨⟨Z936,Z5233,Z936,Z936⟩,⟨Z1606,(R (R Z6198 u35 35) u99 99),Z1606,Z1606⟩,⟨Z2781,Z6976,Z2781,Z2781⟩,Z3619⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4072,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1141,Z5555,Z1141,Z1141⟩,⟨Z2150,Z6510,Z2150,Z2150⟩,⟨(R u57 Z2952 57),Z7190,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z593,Z4724,Z593,Z593⟩,⟨Z1344,Z5812,Z1344,Z1344⟩,⟨Z2382,(R Z6746 u4 4),Z2382,Z2382⟩,⟨Z3201,Z7395,Z3201,Z3201⟩⟩,⟨⟨Z770,(R (R Z4857 u8 8) u72 72),Z770,Z770⟩,⟨Z1504,(R Z6024 u4 4),Z1504,Z1504⟩,⟨(R Z2591 u98 98),(R (R Z6878 u4 4) u52 52),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3317,Z7680,Z3317,Z3317⟩⟩,⟨⟨Z1000,Z5318,Z1000,Z1000⟩,⟨Z1646,Z6252,Z1646,Z1646⟩,⟨Z2827,(R Z7023 u52 52),Z2827,Z2827⟩,Z3746⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4328,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1186 85),Z5661,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R (R Z6592 u35 35) u99 99),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7235,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z660,(R (R Z4776 u8 8) u72 72),Z660,Z660⟩,⟨(R u91 Z1381 91),Z5866,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z6767 u4 4),Z2429,Z2429⟩,⟨Z3245,Z7441,Z3245,Z3245⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4888 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1531,(R Z6086 u52 52),Z1531,Z1531⟩,⟨Z2682,Z6914,Z2682,Z2682⟩,⟨Z3443,(R (R (R Z7787 u35 35) u52 52) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z1033,Z5382,Z1033,Z1033⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6306,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2859,(R (R Z7059 u35 35) u99 99),Z2859,Z2859⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5461,Z1107,Z1107⟩,⟨(R u37 Z1973 37),Z6358,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2904 104),(R (R Z7119 u35 35) u99 99),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z488,Z4544,Z488,Z488⟩,⟨(R Z1226 u8 8),Z5735,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u37 Z2290 37),Z6688,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3142 121),(R Z7303 u52 52),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u14 Z686 14),(R (R Z4809 u8 8) u72 72),(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u27 Z1404 27),(R Z5969 u4 4),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u104 Z2475 104),(R Z6804 u4 4),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3277,Z7509,Z3277,Z3277⟩⟩,⟨⟨Z920,Z5029,Z920,Z920⟩,⟨(R u27 Z1571 27),Z6165,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6943,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4000 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1129 85),Z5505,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2093 121),(R (R Z6458 u35 35) u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2940 121),(R Z7168 u52 52),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4660,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1253 u72 72),Z5795,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u14 Z2348 14),(R Z6728 u4 4),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3184,(R (R Z7365 u35 35) u99 99),Z3184,Z3184⟩⟩,⟨⟨Z753,(R (R Z4842 u8 8) u72 72),Z753,Z753⟩,⟨Z1476,(R Z6008 u4 4),Z1476,Z1476⟩,⟨(R u34 Z2561 34),(R (R (R Z6853 u4 4) u35 35) u99 99),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3302,Z7560,Z3302,Z3302⟩⟩,⟨⟨(R u91 Z964 91),Z5279,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1622,Z6228,Z1622,Z1622⟩,⟨Z2792,(R (R Z6983 u35 35) u99 99),Z2792,Z2792⟩,Z3635⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4108,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1155,Z5579,Z1155,Z1155⟩,⟨(R Z2166 u108 108),(R Z6518 u52 52),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2975 121),(R Z7198 u52 52),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z605,(R (R Z4737 u8 8) u72 72),Z605,Z605⟩,⟨Z1350,Z5816,Z1350,Z1350⟩,⟨Z2398,(R Z6750 u4 4),Z2398,Z2398⟩,⟨Z3205,Z7400,Z3205,Z3205⟩⟩,⟨⟨Z774,(R (R Z4870 u8 8) u72 72),Z774,Z774⟩,⟨(R u14 Z1510 14),Z6042,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R Z2616 u52 52),(R Z6882 u4 4),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3372,(R (R Z7700 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z1016,Z5337,Z1016,Z1016⟩,⟨Z1652,Z6274,Z1652,Z1652⟩,⟨Z2834,Z7029,Z2834,Z2834⟩,Z3757⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4412,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),Z5677,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z6597 u35 35) u99 99),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R Z3074 u52 52),(R (R Z7259 u35 35) u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R Z4781 u8 8) u72 72),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u91 Z1385 91),Z5871,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2433,(R Z6774 u4 4),Z2433,Z2433⟩,⟨Z3260,(R (R (R Z7457 u35 35) u52 52) u99 99),Z3260,Z3260⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4892 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1539,Z6094,Z1539,Z1539⟩,⟨Z2691,Z6918,Z2691,Z2691⟩,⟨Z3465,(R (R (R Z7793 u35 35) u52 52) u99 99),Z3465,Z3465⟩⟩,⟨⟨Z1037,Z5387,Z1037,Z1037⟩,⟨(R u101 Z1892 101),(R (R Z6315 u35 35) u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2874,Z7071,Z2874,Z2874⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,Z5476,Z1111,Z1111⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6367 u35 35) u99 99),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2923 57),(R (R Z7140 u35 35) u99 99),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z506 u78 78),Z4596,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1231,Z5746,Z1231,Z1231⟩,⟨(R u101 Z2310 101),(R Z6698 u52 52),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R (R Z7311 u35 35) u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z690 14),(R (R Z4814 u8 8) u72 72),(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u91 Z1424 91),(R Z5974 u4 4),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2484 u108 108),(R Z6824 u4 4),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3282,Z7519,Z3282,Z3282⟩⟩,⟨⟨Z927,Z5051,Z927,Z927⟩,⟨(R u91 Z1585 91),Z6179,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2758,(R (R Z6950 u35 35) u99 99),Z2758,Z2758⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4020 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,Z5518,Z1133,Z1133⟩,⟨(R u121 Z2106 121),(R Z6478 u52 52),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2944 121),Z7176,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4684,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5803,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2367,(R Z6732 u4 4),Z2367,Z2367⟩,⟨Z3192,(R (R Z7369 u35 35) u99 99),Z3192,Z3192⟩⟩,⟨⟨Z758,(R (R Z4847 u8 8) u72 72),Z758,Z758⟩,⟨Z1483,(R Z6012 u4 4),Z1483,Z1483⟩,⟨Z2574,(R (R Z6870 u4 4) u52 52),Z2574,Z2574⟩,⟨Z3306,(R (R Z7654 u35 35) u99 99),Z3306,Z3306⟩⟩,⟨⟨(R u91 Z973 91),Z5288,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1629,Z6237,Z1629,Z1629⟩,⟨Z2802,Z6990,Z2802,Z2802⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z4204,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u85 Z1175 85),Z5587,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2217 u99 99) u108 108),(R (R Z6578 u35 35) u99 99),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2979 121),Z7203,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4745 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1354,Z5837,Z1354,Z1354⟩,⟨Z2407,(R Z6758 u4 4),Z2407,Z2407⟩,⟨Z3209,(R (R Z7425 u35 35) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u14 Z780 14),(R (R Z4874 u8 8) u72 72),(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u14 Z1514 14),Z6054,(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R Z2641 u99 99),Z6901,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3378,(R Z7719 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z1022,Z5350,Z1022,Z1022⟩,⟨Z1656,Z6286,Z1656,Z1656⟩,⟨Z2847,(R Z7033 u52 52),Z2847,Z2847⟩,Z3786⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4440,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1201,Z5699,Z1201,Z1201⟩,⟨(R u44 Z2236 44),Z6654,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3100,(R (R Z7263 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨(R u14 Z674 14),(R (R Z4787 u8 8) u72 72),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u91 Z1390 91),Z5894,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R Z6779 u4 4),Z2438,Z2438⟩,⟨Z3265,(R Z7475 u52 52),Z3265,Z3265⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4899 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1548,Z6105,Z1548,Z1548⟩,⟨(R Z2697 u100 100),Z6926,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3515,(R Z7837 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u85 Z1072 85),Z5415,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1898 101),Z6328,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u104 Z2891 104),Z7079,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5441,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6342,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u104 Z2897 104),Z7090,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z443 65),Z4508,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1210,Z5705,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6662,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z3106 57),Z7282,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u14 Z679 14),(R (R Z4800 u8 8) u72 72),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u27 Z1396 27),(R Z5956 u4 4),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),(R Z6790 u4 4),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3270,(R Z7485 u52 52),Z3270,Z3270⟩⟩,⟨⟨Z898,Z4933,Z898,Z898⟩,⟨(R u27 Z1554 27),Z6126,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),Z6931,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3551,Z7846,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3888,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1122 85),Z5481,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 Z2051 104),Z6383,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u121 Z2933 121),(R Z7159 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z511 u78 78),Z4616,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1240,Z5751,Z1240,Z1240⟩,⟨(R u101 Z2320 101),(R Z6717 u4 4),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3173,Z7341,Z3173,Z3173⟩⟩,⟨⟨Z733,(R (R Z4822 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1429 91),(R (R (R Z5993 u4 4) u35 35) u99 99),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2523 121),(R Z6833 u4 4),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3293,(R (R Z7537 u35 35) u99 99),Z3293,Z3293⟩⟩,⟨⟨Z933,Z5214,Z933,Z933⟩,⟨(R u91 Z1596 91),Z6190,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2777 u38 38),Z6958,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3614⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4040 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1138,Z5537,Z1138,Z1138⟩,⟨(R u44 Z2130 44),(R (R Z6497 u35 35) u99 99),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2949 57),Z7186,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u44 Z578 44),Z4712,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5808,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2379 u78 78),(R Z6743 u4 4),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3198,Z7389,Z3198,Z3198⟩⟩,⟨⟨Z765,(R (R Z4854 u8 8) u72 72),Z765,Z765⟩,⟨Z1501,(R Z6018 u4 4),Z1501,Z1501⟩,⟨(R Z2588 u98 98),(R Z6875 u4 4),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3311,(R (R Z7659 u35 35) u99 99),Z3311,Z3311⟩⟩,⟨⟨Z985,Z5307,Z985,Z985⟩,⟨Z1641,Z6248,Z1641,Z1641⟩,⟨Z2811,(R (R Z7007 u35 35) u99 99),Z2811,Z2811⟩,Z3670⟩⟩,⟨⟨⟨Z300,Z4304,Z300,Z300⟩,⟨Z1181,Z5618,Z1181,Z1181⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R (R Z6587 u35 35) u52 52) u99 99),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7229 u35 35) u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u14 Z621 14),(R (R Z4772 u8 8) u72 72),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u91 Z1378 91),Z5858,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,(R Z6763 u4 4),Z2418,Z2418⟩,⟨Z3221,(R (R Z7435 u35 35) u99 99),Z3221,Z3221⟩⟩,⟨⟨Z810,(R (R Z4883 u8 8) u72 72),Z810,Z810⟩,⟨Z1527,Z6078,Z1527,Z1527⟩,⟨Z2677,(R (R Z6908 u35 35) u99 99),Z2677,Z2677⟩,⟨Z3388,(R (R Z7784 u35 35) u99 99),Z3388,Z3388⟩⟩,⟨⟨Z1030,Z5370,Z1030,Z1030⟩,⟨(R u36 (R u34 Z1726 34) 36),Z6301,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2856,Z7051,Z2856,Z2856⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5455,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1941 101),Z6353,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u104 Z2901 104),Z7113,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u14 Z471 14),Z4532,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1219,Z5722,Z1219,Z1219⟩,⟨(R u37 Z2278 37),Z6672,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3136 121),Z7296,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u14 Z683 14),(R (R Z4805 u8 8) u72 72),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u27 Z1400 27),(R Z5965 u4 4),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,(R Z6800 u4 4),Z2465,Z2465⟩,⟨Z3274,(R (R Z7503 u35 35) u99 99),Z3274,Z3274⟩⟩,⟨⟨Z910,Z5026,Z910,Z910⟩,⟨(R u27 Z1564 27),(R Z6153 u52 52),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6937 u35 35) u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3988 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1126 85),Z5496,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R Z2061 u72 72) 104),Z6449,(R u104 (R Z2061 u72 72) 104),(R u104 (R Z2061 u72 72) 104)⟩,⟨(R u121 Z2937 121),(R Z7163 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4640,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1250 u72 72),Z5792,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u14 Z2339 14),(R Z6725 u4 4),(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨Z3181,Z7350,Z3181,Z3181⟩⟩,⟨⟨Z749,(R (R Z4829 u8 8) u72 72),Z749,Z749⟩,⟨(R Z1469 u21 21),(R Z6005 u4 4),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u34 Z2547 34),(R (R (R Z6850 u4 4) u35 35) u99 99),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3299,Z7554,Z3299,Z3299⟩⟩,⟨⟨(R u27 Z941 27),Z5264,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1615,(R (R Z6199 u35 35) u99 99),Z1615,Z1615⟩,⟨Z2784,Z6977,Z2784,Z2784⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z4080,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1147,Z5556,Z1147,Z1147⟩,⟨Z2162,Z6512,Z2162,Z2162⟩,⟨(R u57 Z2953 57),Z7191,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z596,Z4728,Z596,Z596⟩,⟨Z1345,Z5813,Z1345,Z1345⟩,⟨Z2388,(R Z6747 u4 4),Z2388,Z2388⟩,⟨Z3202,Z7396,Z3202,Z3202⟩⟩,⟨⟨Z771,(R (R Z4858 u8 8) u72 72),Z771,Z771⟩,⟨(R u14 Z1506 14),(R Z6026 u4 4),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2592 u98 98),(R (R Z6879 u4 4) u52 52),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3321,(R Z7683 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z1011 u52 52),Z5327,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1647,(R (R Z6257 u35 35) u99 99),Z1647,Z1647⟩,⟨Z2829,Z7024,Z2829,Z2829⟩,Z3750⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4368,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1187 85),Z5662,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2229 44),(R (R Z6593 u35 35) u99 99),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7242,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),(R (R Z4777 u8 8) u72 72),(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u91 Z1382 91),Z5868,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2430,(R Z6768 u4 4),Z2430,Z2430⟩,⟨Z3257,Z7442,Z3257,Z3257⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4889 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1533,(R Z6088 u52 52),Z1533,Z1533⟩,⟨Z2684,Z6915,Z2684,Z2684⟩,⟨Z3456,(R (R Z7788 u35 35) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z1034,Z5383,Z1034,Z1034⟩,⟨(R u101 Z1889 101),Z6307,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2861,(R Z7064 u52 52),Z2861,Z2861⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5462,Z1108,Z1108⟩,⟨(R u37 Z1974 37),Z6359,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2905 104),Z7122,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z495,Z4548,Z495,Z495⟩,⟨(R Z1227 u8 8),Z5736,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2291 37),(R Z6690 u52 52),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),Z7304,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u14 Z687 14),(R (R Z4810 u8 8) u72 72),(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u91 Z1421 91),(R Z5970 u4 4),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2476 104),(R Z6805 u4 4),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3279,(R (R Z7513 u35 35) u99 99),Z3279,Z3279⟩⟩,⟨⟨Z921,Z5032,Z921,Z921⟩,⟨(R u27 Z1572 27),Z6169,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6945,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4004 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1130 85),Z5507,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2096 121),(R (R Z6460 u35 35) u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2941 121),Z7170,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4664,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1254,Z5796,Z1254,Z1254⟩,⟨(R Z2350 u38 38),(R Z6729 u4 4),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3186,(R (R (R Z7366 u35 35) u52 52) u99 99),Z3186,Z3186⟩⟩,⟨⟨Z754,(R (R Z4843 u8 8) u72 72),Z754,Z754⟩,⟨Z1477,(R Z6009 u4 4),Z1477,Z1477⟩,⟨(R Z2563 u52 52),(R (R (R Z6854 u4 4) u35 35) u99 99),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3303,(R Z7562 u52 52),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z967 91),Z5281,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,Z6232,Z1626,Z1626⟩,⟨Z2794,Z6986,Z2794,Z2794⟩,Z3637⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4112,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,Z5582,Z1158,Z1158⟩,⟨(R (R Z2167 u98 98) u108 108),Z6525,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),Z7199,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z608,(R (R Z4740 u8 8) u72 72),Z608,Z608⟩,⟨Z1351,Z5820,Z1351,Z1351⟩,⟨Z2401,(R Z6752 u4 4),Z2401,Z2401⟩,⟨Z3206,(R (R Z7402 u35 35) u99 99),Z3206,Z3206⟩⟩,⟨⟨Z775,(R (R Z4871 u8 8) u72 72),Z775,Z775⟩,⟨Z1511,Z6044,Z1511,Z1511⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z6883 u4 4),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3373,(R (R Z7702 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z1018,Z5338,Z1018,Z1018⟩,⟨Z1653,Z6276,Z1653,Z1653⟩,⟨Z2837,Z7030,Z2837,Z2837⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4416,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1193,Z5678,Z1193,Z1193⟩,⟨(R u44 Z2233 44),(R (R Z6598 u35 35) u99 99),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3093,(R (R Z7260 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4782 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z5872,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2434,(R (R Z6775 u4 4) u52 52),Z2434,Z2434⟩,⟨Z3262,(R (R Z7458 u35 35) u99 99),Z3262,Z3262⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4893 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z6098,Z1541,Z1541⟩,⟨(R Z2694 u100 100),Z6920,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3495,(R (R Z7794 u35 35) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z1040,Z5388,Z1040,Z1040⟩,⟨(R u101 Z1894 101),(R (R Z6316 u35 35) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2881 u52 52),(R (R Z7073 u35 35) u99 99),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3881,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1112,Z5477,Z1112,Z1112⟩,⟨(R u101 Z1998 101),Z6377,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),(R (R (R Z7141 u35 35) u52 52) u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z507 u78 78),Z4600,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1232,Z5747,Z1232,Z1232⟩,⟨(R u101 Z2311 101),Z6710,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,Z7317,Z3155,Z3155⟩⟩,⟨⟨(R u14 Z691 14),(R (R Z4815 u8 8) u72 72),(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1425 91),(R Z5975 u4 4),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R (R Z6825 u4 4) u52 52),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3283,(R (R Z7533 u35 35) u99 99),Z3283,Z3283⟩⟩,⟨⟨Z929,Z5199,Z929,Z929⟩,⟨(R u91 Z1586 91),Z6185,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2768,Z6953,Z2768,Z2768⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4024 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,Z5519,Z1134,Z1134⟩,⟨(R u121 Z2109 121),Z6482,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2945 121),Z7177,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4688,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5804,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2369,(R Z6734 u4 4),Z2369,Z2369⟩,⟨Z3193,Z7383,Z3193,Z3193⟩⟩,⟨⟨Z759,(R (R Z4848 u8 8) u72 72),Z759,Z759⟩,⟨(R u85 Z1487 85),(R (R Z6013 u4 4) u52 52),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2578,(R Z6871 u4 4),Z2578,Z2578⟩,⟨Z3307,(R (R Z7655 u35 35) u99 99),Z3307,Z3307⟩⟩,⟨⟨(R u91 Z977 91),Z5292,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1634,Z6238,Z1634,Z1634⟩,⟨Z2803,(R (R Z7003 u35 35) u99 99),Z2803,Z2803⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z4220,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u85 Z1176 85),Z5605,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2219 u108 108),(R (R Z6579 u35 35) u99 99),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2980 121),Z7204,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4768 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1355,Z5849,Z1355,Z1355⟩,⟨Z2411,(R Z6759 u4 4),Z2411,Z2411⟩,⟨Z3210,Z7428,Z3210,Z3210⟩⟩,⟨⟨(R u14 Z789 14),(R (R Z4875 u8 8) u72 72),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u14 Z1516 14),Z6058,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨Z2642,Z6902,Z2642,Z2642⟩,⟨Z3380,Z7720,Z3380,Z3380⟩⟩,⟨⟨Z1025,Z5352,Z1025,Z1025⟩,⟨Z1657,Z6290,Z1657,Z1657⟩,⟨Z2852,Z7034,Z2852,Z2852⟩,Z3789⟩⟩,⟨⟨⟨Z406,Z4456,Z406,Z406⟩,⟨Z1202,Z5700,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6656,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R Z3101 u108 108),(R (R Z7264 u35 35) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4788 u8 8) u72 72),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u91 Z1391 91),Z5906,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),(R Z6781 u4 4),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3266,Z7476,Z3266,Z3266⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4900 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1549 u78 78),Z6109,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2698 u100 100),Z6927,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3536,(R Z7838 u52 52),Z3536,Z3536⟩⟩,⟨⟨(R u85 Z1073 85),Z5416,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1899 101),(R Z6333 u52 52),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2892,Z7080,Z2892,Z2892⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26505 ok26505)
