import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s23452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720902490964012) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 9298113871936450363438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8634058124478226382986) (lf 846751504118808584) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372081034554964132026) (lf 990882085357715492) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 79791760605869319544422404) (lf 954873077803057163) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745411214) (lf 806221308240166920) (lf 11745411214) (lf 11745411214)) (node (lf 53332287348761) (lf 891789696731267084) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522841) (lf 8590835800) (lf 3522841) (lf 3522841))) (node (node (lf 7822230220957885309060) (lf 8412471988117571960860) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 1112510063769780238) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162911) (lf 990869989521440782) (lf 123710025162911) (lf 123710025162911)) (lf 3195219)) (node (node (lf 12684861589) (lf 7379481348182792060968) (lf 12684861589) (lf 12684861589)) (node (lf 8523341871) (lf 5460866824533992112136) (lf 8523341871) (lf 8523341871)) (node (lf 111830139851395718072385586) (lf 999880487445659668) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 878307490654584856))) (node (node (node (lf 1335431) (lf 1135001673426501676) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 9371846814931498893376) (lf 2751766537) (lf 2751766537)) (node (lf 6375989263) (lf 999873891315466248) (lf 6375989263) (lf 6375989263)) (node (lf 139104999932092) (lf 999920069864292394) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1155085) (lf 1135023667417153620) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 999897532694511624) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 891789699281633292) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 10330428896601853558792) (lf 9150368772665060474908) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 1112479278249050138) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585337444088905816) (lf 891790800135438350) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3490145)) (node (node (lf 10671579279) (lf 7379481350381815316524) (lf 10671579279) (lf 10671579279)) (node (lf 12953559225) (lf 6936615357632695353352) (lf 12953559225) (lf 12953559225)) (node (lf 8121131109) (lf 738675008532152346) (lf 8121131109) (lf 8121131109)) (lf 878304192388087836))) (node (node (node (lf 2483200005) (lf 954870335466537012) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 9150539933640156676168) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 639588120282644492) (lf 14430150867) (lf 14430150867)) (node (lf 70926889590881) (lf 990895279363031100) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 7600842271574514024582) (lf 1135032463510175844) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759972) (lf 806234502648332300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332555767837) (lf 76974404763660) (lf 53332555767837) (lf 53332555767837)) (lf 3424567)) (node (node (lf 85232590957988797898440714) (lf 8412670146501176623132) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570745373) (lf 7382392874) (lf 68723570745373) (lf 68723570745373)) (node (lf 13208400242012121219110) (lf 6051225691885624573972) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 12953313433) (lf 9297996777246626889772) (lf 12953313433) (lf 12953313433)) (node (lf 8486466154191170060422) (lf 666607518889443336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547861) (lf 999883785980543002) (lf 16443547861) (lf 16443547861)) (lf 783713205909569566))) (node (node (node (lf 4765048839) (lf 1135009370007896122) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 9371909876321398472788) (lf 59927477723173) (lf 59927477723173)) (node (lf 1098999269653364884) (lf 693631314334793740) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3244301) (lf 990900777055387718) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 8265096191712208519192) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 98415686828044) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 8117261024846317568014) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3227973)) (node (node (lf 51129237020685) (lf 7895981169550786134046) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 12013371480) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449976939) (lf 990873288056324116) (lf 7449976939) (lf 7449976939)) (lf 3375485)) (node (node (lf 55528088969251) (lf 9298167914032467279916) (lf 55528088969251) (lf 55528088969251)) (node (lf 876635) (lf 8117306057544056471560) (lf 876635) (lf 876635)) (node (lf 13872496543863466033208) (lf 90167201579044) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 1144021518340046878)))) (node (node (node (node (lf 155655) (lf 837764098019508268) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 7084387492795500675124) (lf 1368103) (lf 1368103)) (node (lf 630797) (lf 891787500258377736) (lf 630797) (lf 630797)) (node (lf 70926889492573) (lf 90168544296996) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 900803497552822404) (lf 1026930679290298440) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 385069) (lf 1112467182413004808) (lf 385069) (lf 385069)) (node (lf 53332287332425) (lf 76973062045708) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 120953661915228) (lf 3277083) (lf 3277083))) (node (node (lf 5838725143) (lf 6862963500321660567580) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 98415821045774) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 7305757407988951777294) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277145)) (node (node (lf 14832607389) (lf 7822320299542938452008) (lf 14832607389) (lf 14832607389)) (node (lf 12953575583) (lf 6936606350433440595976) (lf 12953575583) (lf 12953575583)) (node (lf 2007251) (lf 8191345242015231868948) (lf 2007251) (lf 2007251)) (lf 1026927927625547800))) (node (node (node (lf 1597579) (lf 878300895061114926) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 8265105220901695832128) (lf 11342766217) (lf 11342766217)) (node (lf 1695887) (lf 74775381508104) (lf 1695887) (lf 1695887)) (node (lf 115457138711704186634747966) (lf 122053039210538) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 918820095354028164) (lf 1117010368419266646) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 74774777528328) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 999876089399148556) (lf 14967087323) (lf 14967087323)) (lf 3326251)) (node (node (lf 10268893333) (lf 7084387479601361141788) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 98416626335770) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843421) (lf 78072708268046) (lf 1843421) (lf 1843421)) (lf 3539303)) (node (node (lf 14966579351) (lf 9150368781461153497132) (lf 14966579351) (lf 14966579351)) (node (lf 1859779) (lf 8190993954647226564616) (lf 1859779) (lf 1859779)) (node (lf 8389566549) (lf 84669777657882) (lf 8389566549) (lf 8389566549)) (lf 954870333855924252))) (node (node (node (lf 10000343173) (lf 1035935128759353396) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 9150548940839411433544) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 666609713483513868) (lf 14430134419) (lf 14430134419)) (node (lf 3162371) (lf 999902478752006204) (lf 3162371) (lf 3162371))) (node (node (lf 106505) (lf 1135043454868357240) (lf 106505) (lf 106505)) (node (lf 93696104730989123072213014) (lf 846775145632071692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105180088500219139439820828) (lf 6936642382528994508814) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3391803)) (node (node (lf 8043492070650799079562) (lf 8265105201110486532124) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557187765) (lf 103366106382396) (lf 106115557187765) (lf 106115557187765)) (node (lf 2040039) (lf 8117261028144852451348) (lf 2040039) (lf 2040039)) (lf 3506547)) (node (node (lf 15100780697) (lf 8265042159511796252716) (lf 15100780697) (lf 15100780697)) (node (lf 4899528713) (lf 693629112224530440) (lf 4899528713) (lf 4899528713)) (node (lf 991351) (lf 8191345245313766752282) (lf 991351) (lf 991351)) (lf 878304192522305566))) (node (node (node (lf 13355786375) (lf 954870336271843392) (lf 13355786375) (lf 13355786375)) (node (lf 12617883812) (lf 9298167936022699835476) (lf 12617883812) (lf 12617883812)) (node (lf 103367511432038939215052822) (lf 693631315811188748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211535) (lf 999907977518104646) (lf 3211535) (lf 3211535))) (node (node (lf 83418980840614172431630340) (lf 9150593950447406153752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 693632411363393550) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 693632416530776078) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 10478164998020038606868) (lf 9371720695450234617886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100905906333) (lf 16576938072) (lf 139100905906333) (lf 139100905906333)) (node (lf 16779141346) (lf 846758099712180244) (lf 16779141346) (lf 16779141346)) (lf 3506557)) (node (node (lf 55528894341157) (lf 7084360467899201519662) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794253) (lf 738665114269679624) (lf 1794253) (lf 1794253)) (node (lf 8523849851) (lf 846766898489557028) (lf 8523849851) (lf 8523849851)) (lf 878300894658461736)))) (node (node (node (node (lf 9518673074317735018500) (lf 954870334929666092) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11342766243) (lf 8265096207105371308084) (lf 11342766243) (lf 11342766243)) (node (lf 1810637) (lf 999873890375893000) (lf 1810637) (lf 1810637)) (node (lf 68726792364093) (lf 103362683437098) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 900812294652502148) (lf 1144024269602144328) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 368681) (lf 806234502379896840) (lf 368681) (lf 368681)) (node (lf 48933972287513) (lf 846753701665669132) (lf 48933972287513) (lf 48933972287513)) (lf 3359007)) (node (node (lf 14429659287) (lf 8412490002516081475612) (lf 14429659287) (lf 14429659287)) (node (lf 105016045559963) (lf 846775146168942612) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 846754802519474190) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277149)) (node (node (lf 121508719730829) (lf 8265096200508301541416) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325179) (lf 8190984947447971807240) (lf 17114325179) (lf 17114325179)) (node (lf 2056403) (lf 999880488385232916) (lf 2056403) (lf 2056403)) (lf 711654512359882780))) (node (node (node (lf 7158066364012550996100) (lf 954870335063883822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524425) (lf 9371954901322555981888) (lf 12416524425) (lf 12416524425)) (node (lf 1695945) (lf 6051171644292049518604) (lf 1695945) (lf 1695945)) (node (lf 1148555360443547838) (lf 891816087560699964) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1171471) (lf 1117015862219309152) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 98415418540040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 8191345237617185357836) (lf 14967070931) (lf 14967070931)) (lf 3326257)) (node (node (lf 12416393365) (lf 9150422815860589019164) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 1112497970618089508) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442787) (lf 990869990729809934) (lf 15772442787) (lf 15772442787)) (lf 3260781)) (node (node (lf 122606218076303) (lf 9297969755648862617644) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459221260487163908) (lf 5682263782215928414216) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7852433461) (lf 846761399589240858) (lf 7852433461) (lf 7852433461)) (lf 1116978478823964700))) (node (node (node (lf 11074183301) (lf 878307492936286266) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 9371954905720602493000) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973385237) (lf 8117234002149041668108) (lf 5973385237) (lf 5973385237)) (node (lf 3514795) (lf 103362683846716) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 1144052853146370172) (lf 10134659219) (lf 10134659219)) (node (lf 1515671) (lf 990890333708189708) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715324264476) (lf 8191020979543525720078) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 3277117)) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 103366106546236) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876169) (lf 693635715065659412) (lf 1876169) (lf 1876169)) (lf 3408249)) (node (node (lf 123155906789528) (lf 9371846803936382615596) (lf 123155906789528) (lf 123155906789528)) (node (lf 13490512009) (lf 8117261021547782684680) (lf 13490512009) (lf 13490512009)) (node (lf 2040055) (lf 999883788262293530) (lf 2040055) (lf 2040055)) (lf 954870333990141982))) (node (node (node (lf 13355901063) (lf 1026927930309902400) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 9371954913417183887446) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 7305649320498383061004) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178773) (lf 120953527566424) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190661) (lf 8412426952121298173980) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639529) (lf 738668412200583182) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 738668410120208398) (lf 69825498701855) (lf 69825498701855)) (lf 3342663)) (node (node (lf 10537361549) (lf 9150485867354883948574) (lf 10537361549) (lf 10537361549)) (node (lf 9298010295745849426076) (lf 122057804054622) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429720636300764741676) (lf 846758101188575252) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 878287699444989976)) (node (node (lf 99517413499043) (lf 9150449847353957941294) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794255) (lf 74774038790152) (lf 1794255) (lf 1794255)) (node (lf 16980599019) (lf 891802893421166628) (lf 16980599019) (lf 16980599019)) (lf 954870334661230632)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 7822320312737077985344) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 8191345235418162102280) (lf 6375989319) (lf 6375989319)) (node (lf 139105067049149) (lf 120952453791786) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 352267) (lf 1026937276360065108) (lf 352267) (lf 352267)) (node (lf 434227) (lf 891811141637423112) (lf 434227) (lf 434227)) (node (lf 66526963769369) (lf 846753704350023692) (lf 66526963769369) (lf 66526963769369)) (lf 3309861)) (node (node (lf 14429642887) (lf 6862972507520915324956) (lf 14429642887) (lf 14429642887)) (node (lf 1126003273486450842) (lf 81371242848276) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010329689) (lf 8117459183229922230286) (lf 70925010329689) (lf 70925010329689)) (lf 3211615)) (node (node (lf 10551816850382935736334) (lf 8265105207707556298792) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 5460875831733246869512) (lf 1581121) (lf 1581121)) (node (lf 1728691) (lf 7305649328194964455450) (lf 1728691) (lf 1728691)) (lf 878296495806578716))) (node (node (node (lf 73733) (lf 1144021519413788718) (lf 73733) (lf 73733)) (node (lf 90068884478223274941366282) (lf 9372081002112122585152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843401) (lf 639588118806249484) (lf 1843401) (lf 1843401)) (node (lf 70927023841345) (lf 999902477678215228) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 81605370723245044522893318) (lf 1144037459983581280) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 101716973625493) (lf 1112467182681440268) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 999876090338721804) (lf 16846119067) (lf 16846119067)) (lf 3473717)) (node (node (lf 32437673631771) (lf 8265042150715703230492) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 999897534573559844) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789605) (lf 999877191192526862) (lf 15369789605) (lf 15369789605)) (lf 3211631)) (node (node (lf 8191210140077751713934) (lf 7896044227642150830124) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504854519879) (lf 7305577260705321746440) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16712114357) (lf 891797395863027738) (lf 16712114357) (lf 16712114357)) (lf 1144021518205829148))) (node (node (node (lf 2617319431) (lf 1008913531397734458) (lf 2617319431) (lf 2617319431)) (node (lf 4094009357) (lf 8265105231896812109908) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 666609719254876172) (lf 134155184283858) (lf 134155184283858)) (node (lf 3260681) (lf 108859033845830) (lf 3260681) (lf 3260681))) (node (node (lf 7748434236364146507923) (lf 8265042148516679974936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564839) (lf 98415686811660) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 6051225688587089690638) (lf 139103322218653) (lf 139103322218653)) (lf 3440961)) (node (node (lf 33537051025421) (lf 9298275991627431346204) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 135802974470214) (lf 106115557138589) (lf 106115557138589)) (node (lf 2039977) (lf 8191093040436098662420) (lf 2039977) (lf 2039977)) (lf 3506553)) (node (node (lf 2885984291) (lf 9298113870836938735660) (lf 2885984291) (lf 2885984291)) (node (lf 745549) (lf 693629117995892744) (lf 745549) (lf 745549)) (node (lf 2039929) (lf 891802890870800420) (lf 2039929) (lf 2039929)) (lf 1116979578335592478))) (node (node (node (lf 2751668233) (lf 1135012668542779456) (lf 2751668233) (lf 2751668233)) (node (lf 7449468943) (lf 9372081019704308629600) (lf 7449468943) (lf 7449468943)) (node (lf 66526426882133) (lf 738667311950757900) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326229) (lf 122053173428312) (lf 3326229) (lf 3326229))) (node (node (lf 7822122132367603810436) (lf 6346436651858344083484) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 891811142040076302) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 738668411596603406) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260747)) (node (node (lf 121506572230805) (lf 8264916056523206393896) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592303) (lf 16576938092) (lf 4362592303) (lf 4362592303)) (node (lf 69826438291503) (lf 8191246162823429537812) (lf 69826438291503) (lf 69826438291503)) (lf 878296495538143256)) (node (node (lf 125906229502117) (lf 8265042160611307880494) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925315) (lf 846751502642413576) (lf 1925315) (lf 1925315)) (node (lf 17114816731) (lf 90167201955876) (lf 17114816731) (lf 17114816731)) (lf 1116985075893731368))))) (node (node (node (node (node (lf 155653) (lf 878297596391964716) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 9298167915131978907694) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 846751505326768136) (lf 1679437) (lf 1679437)) (node (lf 2072701) (lf 999889284478255140) (lf 2072701) (lf 2072701))) (node (node (lf 92919001325703) (lf 954873085252239432) (lf 92919001325703) (lf 92919001325703)) (node (lf 12752117902) (lf 630578722608611336) (lf 12752117902) (lf 12752117902)) (node (lf 66526426882121) (lf 76971719868428) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162395) (lf 999920070803832924) (lf 3162395) (lf 3162395))) (node (node (lf 1237015) (lf 9297915703657241051164) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 78072573747214) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 78072573673486) (lf 140202833862815) (lf 140202833862815)) (lf 3359063)) (node (node (lf 14832345237) (lf 8264925063722461151272) (lf 14832345237) (lf 14832345237)) (node (lf 8523341855) (lf 5682227753418909384712) (lf 8523341855) (lf 8523341855)) (node (lf 2023669) (lf 81371108933652) (lf 2023669) (lf 2023669)) (lf 900827138058944536))) (node (node (node (lf 1597575) (lf 1135014320024813612) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 8265096213702441074752) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449731087) (lf 999873891449683976) (lf 7449731087) (lf 7449731087)) (node (lf 139104597278908) (lf 120953527566378) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 3020136461) (lf 1144030866671910996) (lf 3020136461) (lf 3020136461)) (node (lf 1532083) (lf 1112511162878771208) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 891789699415851020) (lf 6376104027) (lf 6376104027)) (lf 3195179)) (node (node (lf 10330573028832560988180) (lf 9297942725255005323292) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738222026781) (lf 846775146571595802) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101321437) (lf 990869989521817614) (lf 15101321437) (lf 15101321437)) (lf 3514795)) (node (node (lf 12819095707) (lf 7822203208151649861676) (lf 12819095707) (lf 12819095707)) (node (lf 106115624304824) (lf 7305550239107557474312) (lf 106115624304824) (lf 106115624304824)) (node (lf 8121131093) (lf 990876586591207450) (lf 8121131093) (lf 8121131093)) (lf 864776899690758172))) (node (node (node (lf 172037) (lf 963877534721294388) (lf 172037) (lf 172037)) (node (lf 4094009387) (lf 9298113886230101524552) (lf 4094009387) (lf 4094009387)) (node (lf 14698586323) (lf 639588121490604044) (lf 14698586323) (lf 14698586323)) (node (lf 70926889590849) (lf 990895279497248828) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1006739465) (lf 1144039662764933220) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424759956) (lf 1112479277309526028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057693) (lf 76974404780044) (lf 68725987057693) (lf 68725987057693)) (lf 3506487)) (node (node (lf 85232590957989897410068490) (lf 9150539909450900865052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 95507501207548606221221916) (lf 12013387818) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15503777959) (lf 6936669407425293664276) (lf 15503777959) (lf 15503777959)) (lf 3342703)) (node (node (lf 15100797081) (lf 9298023798844391161900) (lf 15100797081) (lf 15100797081)) (node (lf 8486466157489704943750) (lf 666607519023661064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547829) (lf 84669643816986) (lf 16443547829) (lf 16443547829)) (lf 878297595452440606))) (node (node (node (lf 9597689991) (lf 1135014320964337722) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 8412724220483030745172) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283796) (lf 8117261023746805940236) (lf 134155184283796) (lf 134155184283796)) (node (lf 3260685) (lf 990900778263347270) (lf 3260685) (lf 3260685))) (node (node (lf 46732801187861) (lf 9150539907251877609496) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 76973800800268) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811278492) (lf 8191048001141289992206) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3260741)) (node (node (lf 51131384569877) (lf 8264916051025648255006) (lf 51131384569877) (lf 51131384569877)) (node (lf 103915996946589) (lf 16576774232) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315742819) (lf 81371108556820) (lf 7315742819) (lf 7315742819)) (lf 3391869)) (node (node (lf 29140078370853) (lf 9371954890327439704108) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175328519692063703050) (lf 8191093033839028895752) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 13872528070710259286072) (lf 8117414159328276348964) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 774711504212951080)))) (node (node (node (node (lf 286727) (lf 864785695783780396) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 7822320306140008218676) (lf 3154452519) (lf 3154452519)) (node (lf 7315628109) (lf 891787500392595464) (lf 7315628109) (lf 7315628109)) (node (lf 70926889492541) (lf 990895278289027114) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 900812293645844612) (lf 1035937878545055816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362461225) (lf 1112470480947937288) (lf 4362461225) (lf 4362461225)) (node (lf 66526963769429) (lf 76973196263436) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 120954869874780) (lf 3293467) (lf 3293467))) (node (node (lf 10268893331) (lf 7084324429206577840156) (lf 10268893331) (lf 10268893331)) (node (lf 33539064422427) (lf 98415821193230) (lf 33539064422427) (lf 33539064422427)) (node (lf 9371954918371161194654) (lf 846754801177296910) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178845)) (node (node (lf 103914386137229) (lf 7896107275837910876200) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 7305541231908302716936) (lf 17114341567) (lf 17114341567)) (node (lf 2007219) (lf 990873289130475540) (lf 2007219) (lf 2007219)) (lf 1116999920173121560))) (node (node (node (lf 1335443) (lf 864786795295408174) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 9150548936441364922432) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165199) (lf 74775381524488) (lf 13893165199) (lf 13893165199)) (node (lf 115457138711704186634616894) (lf 8590819370) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 918828891447050372) (lf 1135024766928781398) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 135798813720584) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853203) (lf 76973062422540) (lf 14832853203) (lf 14832853203)) (lf 3211569)) (node (node (lf 84122774184073) (lf 7822257242551085383708) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860085) (lf 84669777731610) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 78073916227598) (lf 6913040483) (lf 6913040483)) (lf 3178861)) (node (node (lf 12819095695) (lf 9297942734051098345516) (lf 12819095695) (lf 12819095695)) (node (lf 6778691657) (lf 639585921125171208) (lf 6778691657) (lf 6778691657)) (node (lf 8389566517) (lf 84670985617434) (lf 8389566517) (lf 8389566517)) (lf 963877533110681628))) (node (node (node (lf 11074084997) (lf 1116999922052169780) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 9371909869724328706120) (lf 59926403964965) (lf 59926403964965)) (node (lf 1744981) (lf 6936642381429482881036) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 999902479959965756) (lf 3227907) (lf 3227907))) (node (node (lf 149534520999944) (lf 1135043458626453624) (lf 149534520999944) (lf 149534520999944)) (node (lf 1515699) (lf 891811141905858572) (lf 1515699) (lf 1515699)) (node (lf 105181121531399715726983196) (lf 7305577264003856629774) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3440955)) (node (node (lf 8043618172539944263818) (lf 8412724189696705167388) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557187757) (lf 135802303381564) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892553) (lf 8191048004439824875540) (lf 1892553) (lf 1892553)) (lf 3539315)) (node (node (lf 15101075613) (lf 8412616112101741101100) (lf 15101075613) (lf 15101075613)) (node (lf 48933166964745) (lf 6936669400828223897608) (lf 48933166964745) (lf 48933166964745)) (node (lf 1040503) (lf 990876587665358874) (lf 1040503) (lf 1040503)) (lf 864777999202385950))) (node (node (node (lf 10134610055) (lf 963877535526600768) (lf 10134610055) (lf 10134610055)) (node (lf 11611177100) (lf 9371954912317672259668) (lf 11611177100) (lf 11611177100)) (node (lf 1108007568553951430) (lf 693631317019148300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293455) (lf 108859034009670) (lf 3293455) (lf 3293455))) (node (node (lf 83418980840616371454885892) (lf 6346391615862070296604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543145) (lf 693632415926796302) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 738668407033200654) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 10478164998020038606860) (lf 7822320294045380313118) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7084401006900703232156) (lf 120958292426844) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68726792429613) (lf 8117414150532183326740) (lf 68726792429613) (lf 68726792429613)) (lf 3359103)) (node (node (lf 88255274414894044227608610) (lf 8412526041208705155118) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1925325) (lf 74772696612872) (lf 1925325) (lf 1925325)) (node (lf 8389615675) (lf 891802892078989348) (lf 8389615675) (lf 8389615675)) (lf 878307491728326696)))) (node (node (node (node (lf 1106053) (lf 963864884028997643) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 9298185932829023305780) (lf 11745435815) (lf 11745435815)) (node (lf 1679501) (lf 74774039166984) (lf 1679501) (lf 1679501)) (node (lf 114852675792889672658419772) (lf 108857557303338) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106507) (lf 963886881576763476) (lf 106507) (lf 106507)) (node (lf 532525) (lf 98415417835528) (lf 532525) (lf 532525)) (node (lf 66526426865689) (lf 8117414146134136815628) (lf 66526426865689) (lf 66526426865689)) (lf 3440927)) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221082) (lf 98416223518740) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 846754802653691918) (lf 1843297) (lf 1843297)) (lf 3293533)) (node (node (lf 8117414155484147122316) (lf 9150539916047970631720) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 630578721870413832) (lf 12819226783) (lf 12819226783)) (node (lf 2056371) (lf 999880488519450644) (lf 2056371) (lf 2056371)) (lf 878288799225069596))) (node (node (node (lf 1089541) (lf 1008913530592428078) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 9298185939426093072448) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1843407) (lf 639588115719241740) (lf 1843407) (lf 1843407)) (node (lf 140204243140798) (lf 891816087694917692) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080497671) (lf 1117015865977405536) (lf 2080497671) (lf 2080497671)) (node (lf 93091568007182266614972436) (lf 639588116323221516) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 990868891083964428) (lf 16846151899) (lf 16846151899)) (lf 3375413)) (node (node (lf 101715094446217) (lf 9371783744745506291740) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977645) (lf 98417297260580) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 990869991937769486) (lf 1876069) (lf 1876069)) (lf 3309933)) (node (node (lf 122608365592731) (lf 7084387488397454164012) (lf 122608365592731) (lf 122608365592731)) (node (lf 1459221260487196676) (lf 6051198663690790535176) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16980582645) (lf 846761399723458586) (lf 16980582645) (lf 16980582645)) (lf 1116999920441557020))) (node (node (node (lf 1105927) (lf 900827140340645946) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 9371972920119112007752) (lf 4094009381) (lf 4094009381)) (node (lf 6241820693) (lf 8191020978444014092300) (lf 6241820693) (lf 6241820693)) (node (lf 3383707) (lf 990900775847395398) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 1144052856904466556) (lf 10403094675) (lf 10403094675)) (node (lf 1564851) (lf 1112510063635562508) (lf 1564851) (lf 1564851)) (node (lf 139103053766813) (lf 666610817424326670) (lf 139103053766813) (lf 139103053766813)) (lf 3326269)) (node (node (lf 15944730714125) (lf 9150611967044938924060) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100906021045) (lf 103362683920444) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876137) (lf 7305649324896429572116) (lf 1876137) (lf 1876137)) (lf 3424633)) (node (node (lf 123158188507292) (lf 8265096202707324796972) (lf 123158188507292) (lf 123158188507292)) (node (lf 13490512009) (lf 8191047997842755108872) (lf 13490512009) (lf 13490512009)) (node (lf 2089207) (lf 84669778198554) (lf 2089207) (lf 2089207)) (lf 963877533244899358))) (node (node (node (lf 13356032135) (lf 1035935129564659776) (lf 13356032135) (lf 13356032135)) (node (lf 3154468879) (lf 9298185957018279116896) (lf 3154468879) (lf 3154468879)) (node (lf 9076798001593970114710) (lf 738667310608580620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 120953661784152) (lf 3195157) (lf 3195157))) (node (node (lf 117110136316053) (lf 9150296715071022415900) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 1112479277443743758) (lf 8120639513) (lf 8120639513)) (node (lf 52232909938719) (lf 8117306060842591354894) (lf 52232909938719) (lf 52232909938719)) (lf 3162443)) (node (node (lf 12684861595) (lf 9371846796239801221150) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808193998979228) (lf 135804585082974) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788191944845393964) (lf 846758102396534804) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 878288798956634136)) (node (node (lf 125906229436579) (lf 9298023799943902789678) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925327) (lf 74774173007880) (lf 1925327) (lf 1925327)) (node (lf 16980599003) (lf 891802893555384356) (lf 16980599003) (lf 16980599003)) (lf 1008898684836642856)))) (node (node (node (node (lf 1597573) (lf 1026927928967725100) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 7896107289032050409536) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 990866692060708872) (lf 7449731143) (lf 7449731143)) (node (lf 139104664395965) (lf 7248478250) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1155211) (lf 1035944475614822484) (lf 1155211) (lf 1155211)) (node (lf 483379) (lf 1112497968739041288) (lf 483379) (lf 483379)) (node (lf 66526426767385) (lf 891789697939456012) (lf 66526426767385) (lf 66526426767385)) (lf 3326245)) (node (node (lf 7895918115861830975622) (lf 7822203199355556839452) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 98416223698964) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313305) (lf 8191246159524894654478) (lf 70925010313305) (lf 70925010313305)) (lf 3277151)) (node (node (lf 10551960982613777399830) (lf 9150548923247225389096) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8657575997) (lf 5682236760618164142088) (lf 8657575997) (lf 8657575997)) (node (lf 9224480056518695862450) (lf 738675007189975066) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 783712106397941788))) (node (node (node (lf 1409392645) (lf 878304193998700596) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 7896161336625625464904) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123159128408264) (lf 8117206980551277395980) (lf 123159128408264) (lf 123159128408264)) (node (lf 70927023808609) (lf 103361341489212) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 927828394254614662) (lf 1144037463741677664) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996881045) (lf 806225706555179020) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 999876090472939532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506485)) (node (node (lf 50031738724379) (lf 9298059818845317169180) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311901) (lf 1112511164757819428) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 78072708431886) (lf 16443547813) (lf 16443547813)) (lf 3244399)) (node (node (lf 10671595673) (lf 8264979109117012951084) (lf 10671595673) (lf 10671595673)) (node (lf 12027664488512367419398) (lf 666607517547266056) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980549861) (lf 891797395997245466) (lf 16980549861) (lf 16980549861)) (lf 878294296917508126))) (node (node (node (lf 4764803079) (lf 1026927929907249210) (lf 4764803079) (lf 4764803079)) (node (lf 7315365933) (lf 8412679184486756958292) (lf 7315365933) (lf 7315365933)) (node (lf 120960574963860) (lf 693631311247785996) (lf 120960574963860) (lf 120960574963860)) (node (lf 3326217) (lf 108860241805382) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 9150485864056349065240) (lf 1220629) (lf 1220629)) (node (lf 1564823) (lf 76973800783884) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 6936669404126758780942) (lf 139103053717661) (lf 139103053717661)) (lf 3547567)) (node (node (lf 51129237069837) (lf 9372062967922403770396) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472885) (lf 120958292295768) (lf 139101174472885) (lf 139101174472885)) (node (lf 1646761) (lf 738671709997269012) (lf 1646761) (lf 1646761)) (lf 3539321)) (node (node (lf 11208532131) (lf 8265105209906579554348) (lf 11208532131) (lf 11208532131)) (node (lf 876621) (lf 738665108498317320) (lf 876621) (lf 876621)) (node (lf 13872528070710259515480) (lf 90165859401764) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 1116999920575774750))) (node (node (node (lf 4899151881) (lf 1135014321366990912) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810447) (lf 9372081032898448162936) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106603545) (lf 738667312084975628) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375385) (lf 122054381387864) (lf 3375385) (lf 3375385))) (node (node (lf 7822230220957885309074) (lf 7822176177757792567324) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 98415820865550) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 738668412804562958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293515)) (node (node (lf 121506572230797) (lf 9150359772062875484200) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592287) (lf 12013535342) (lf 4362592287) (lf 4362592287)) (node (lf 13503516619794991923246) (lf 891794097328144404) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 878297595049787416)) (node (node (lf 125906229436549) (lf 9371846805035894243374) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925339) (lf 8117414143935113560072) (lf 1925339) (lf 1925339)) (node (lf 17114816699) (lf 90168544133156) (lf 17114816699) (lf 17114816699)) (lf 1116999921246863400))))) (node (node (node (node (node (lf 286725) (lf 810742500255236140) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 9150611976940543574062) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 761933) (lf 8117459179931387346952) (lf 761933) (lf 761933)) (node (lf 68727732019293) (lf 999889284612472868) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 110512261243017) (lf 963880284506996808) (lf 110512261243017) (lf 110512261243017)) (node (lf 104465350049934) (lf 1112466082901360648) (lf 104465350049934) (lf 104465350049934)) (node (lf 48934106505241) (lf 990868890009813004) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195163) (lf 999920070938050652) (lf 3195163) (lf 3195163))) (node (node (lf 2080579607) (lf 6420241642551826022428) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 98415821029390) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 78072707891214) (lf 140202699579551) (lf 140202699579551)) (lf 3490135)) (node (node (lf 12684861581) (lf 9150368779262130241576) (lf 12684861581) (lf 12684861581)) (node (lf 12953575611) (lf 6051162634893771505672) (lf 12953575611) (lf 12953575611)) (node (lf 2056437) (lf 81371243151380) (lf 2056437) (lf 2056437)) (lf 954870333587488792))) (node (node (node (lf 1204363) (lf 1144008872681259052) (lf 1204363) (lf 1204363)) (node (lf 92919941079177) (lf 9150539929242110165056) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695943) (lf 999873892657643528) (lf 1695943) (lf 1695943)) (node (lf 2089087) (lf 120953661784106) (lf 2089087) (lf 2089087))) (node (node (lf 81000834017453136196747268) (lf 1008923977362178134) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466531) (lf 74774038863880) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 891789700623810572) (lf 6241869851) (lf 6241869851)) (lf 3260715)) (node (node (lf 84628054252196339615170568) (lf 6862999529118679597084) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 990890334647713818) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 999877188910776334) (lf 15101321437) (lf 15101321437)) (lf 3457381)) (node (node (lf 14966579355) (lf 8264925065921484406828) (lf 14966579355) (lf 14966579355)) (node (lf 1630403) (lf 639585919782993928) (lf 1630403) (lf 1630403)) (node (lf 8121131061) (lf 999883785980166170) (lf 8121131061) (lf 8121131061)) (lf 878307490923020316))) (node (node (node (lf 303109) (lf 1008913530995081268) (lf 303109) (lf 303109)) (node (lf 3020251149) (lf 9371900862525073948744) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (node (lf 70926889394241) (lf 990895280705208380) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122893) (lf 1117019164512288870) (lf 122893) (lf 122893)) (node (lf 9002839869819446395028) (lf 98415686270988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725718556701) (lf 5682263785514463297550) (lf 68725718556701) (lf 68725718556701)) (lf 3522871)) (node (node (lf 120407194837147) (lf 9298113862040845713436) (lf 120407194837147) (lf 120407194837147)) (node (lf 95509714830349899919622172) (lf 999902483382517820) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1108012517094375590) (lf 7305604288900155785236) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3482023)) (node (node (lf 15101075615) (lf 7822320301741961707564) (lf 15101075615) (lf 15101075615)) (node (lf 1646665) (lf 666607520231620616) (lf 1646665) (lf 1646665)) (node (lf 16443416757) (lf 84669778034714) (lf 16443416757) (lf 16443416757)) (lf 878300893987373086))) (node (node (node (lf 10134560903) (lf 1144021520219095098) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 8486511196778003169364) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 8191048000041778364428) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 999907976175927366) (lf 3293453) (lf 3293453))) (node (node (lf 83417800140907063963435012) (lf 8265105198911463276568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825639465) (lf 98415686975500) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 693632415188598798) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293509)) (node (node (lf 51131384569869) (lf 9150359766565317345310) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 16576790616) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315742763) (lf 81371242774548) (lf 7315742763) (lf 7315742763)) (lf 3416479)) (node (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695949) (lf 738665112927502344) (lf 1695949) (lf 1695949)) (node (lf 136905708437688) (lf 8191201135623248773156) (lf 136905708437688) (lf 136905708437688)) (lf 878296496611885096)))) (node (node (node (node (lf 286731) (lf 878307491996762156) (lf 286731) (lf 286731)) (node (lf 6912548903) (lf 9371846808334429126708) (lf 6912548903) (lf 6912548903)) (node (lf 6241755149) (lf 891787501600555016) (lf 6241755149) (lf 6241755149)) (node (lf 70926889361469) (lf 103361341259818) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7379454317793297612932) (lf 1117002671837872200) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 385065) (lf 806229004821676040) (lf 385065) (lf 385065)) (node (lf 53332287332377) (lf 76974404222988) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326235) (lf 122054381502558) (lf 3326235) (lf 3326235))) (node (node (lf 10671562903) (lf 7822194192156302082076) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665770) (lf 806234503185203220) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9371954918371161129118) (lf 8117414147233648443406) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195229)) (node (node (lf 121506572181645) (lf 9371846801737359360040) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 630578720528236552) (lf 12819325103) (lf 12819325103)) (node (lf 2023635) (lf 990873289264693268) (lf 2023635) (lf 2023635)) (lf 1135014318682636312))) (node (node (node (lf 1597587) (lf 878307492130979886) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 9150593972437638709312) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 5460875833932270125068) (lf 14966972559) (lf 14966972559)) (node (lf 140204511772894) (lf 8117459208518689669180) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 918828892453707914) (lf 1026943873429831776) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 33538661720085) (lf 74774173081608) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846135515) (lf 76973196640268) (lf 16846135515) (lf 16846135515)) (lf 3244337)) (node (node (lf 10268893321) (lf 8264979100320919928860) (lf 10268893321) (lf 10268893321)) (node (lf 33539064438813) (lf 98417296883748) (lf 33539064438813) (lf 33539064438813)) (node (lf 7181492323) (lf 8191345238716696985614) (lf 7181492323) (lf 7181492323)) (lf 3195245)) (node (node (lf 14966579343) (lf 6862999537914772619308) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463857270788) (lf 639585921259388936) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7852564565) (lf 8117414153830718210074) (lf 7852564565) (lf 7852564565)) (lf 1008892087766876188))) (node (node (node (lf 10000375941) (lf 1135014320561684532) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898317) (lf 9150593976835685220424) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241853525) (lf 7305577262904345001996) (lf 6241853525) (lf 6241853525)) (node (lf 3252619) (lf 103361475870780) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 1144050654123114616) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 98415686647820) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726917660) (lf 666610816082149390) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3506491)) (node (node (lf 8043618171440365453450) (lf 9150593952646429409308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 103366106398780) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892521) (lf 693635713723482132) (lf 1892521) (lf 1892521)) (lf 3252619)) (node (node (lf 15101075609) (lf 9150485875051465343020) (lf 15101075609) (lf 15101075609)) (node (lf 5973286921) (lf 7305604282303086018568) (lf 5973286921) (lf 5973286921)) (node (lf 974951) (lf 990876587799576602) (lf 974951) (lf 974951)) (lf 878307491057238046))) (node (node (node (lf 11208351879) (lf 1008911878976176192) (lf 11208351879) (lf 11208351879)) (node (lf 12617883788) (lf 9298185950421209350228) (lf 12617883788) (lf 12617883788)) (node (lf 1108007568553951382) (lf 738667307521572876) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 108860241985606) (lf 3326223) (lf 3326223))) (node (node (lf 99516339658901) (lf 7822131141761518780444) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 738668407637180430) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 6936714440123032567822) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 10478164998020038557708) (lf 7896107270340352737310) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9298023808194401697948) (lf 135804450865244) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788191944845590604) (lf 8191201126827155750932) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 7084387489496965791790) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679499) (lf 990866690986557448) (lf 1679499) (lf 1679499)) (node (lf 8523833403) (lf 8117459195324550135844) (lf 8523833403) (lf 8523833403)) (lf 900827139132686376)))) (node (node (node (node (lf 1138821) (lf 963877534184423468) (lf 1138821) (lf 1138821)) (node (lf 15503532199) (lf 9371846811632964010042) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 74774173384712) (lf 14832738445) (lf 14832738445)) (node (lf 114852675792889672658288700) (lf 990900775847247914) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122891) (lf 1008922874092453972) (lf 122891) (lf 122891)) (node (lf 532521) (lf 135798813179912) (lf 532521) (lf 532521)) (node (lf 66526963769417) (lf 8191201122429109239820) (lf 66526963769417) (lf 66526963769417)) (lf 3473695)) (node (node (lf 10671546503) (lf 9297933718055750565916) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065261234) (lf 98416223682580) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690051161) (lf 846754803861651470) (lf 53332690051161) (lf 53332690051161)) (lf 3342685)) (node (node (lf 1302559) (lf 9298113868637915480104) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 630578722004631560) (lf 17114325167) (lf 17114325167)) (node (lf 1859795) (lf 999880489727410196) (lf 1859795) (lf 1859795)) (lf 878294296783290396))) (node (node (node (lf 872488965) (lf 1116999921649516590) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 9298276011418640646208) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679561) (lf 6936615359831718608908) (lf 1679561) (lf 1679561)) (node (lf 70927023841401) (lf 891816088902877244) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 3154370575) (lf 1135030260728823904) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447589) (lf 806222408020246540) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 990868891218182156) (lf 14967070875) (lf 14967070875)) (lf 3391797)) (node (node (lf 12416393353) (lf 7822284264148849655836) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 135800692604964) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693605) (lf 999877189850349582) (lf 7315693605) (lf 7315693605)) (lf 3342701)) (node (node (lf 122606218043535) (lf 7379535393577343860780) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 666607514460258312) (lf 1630279) (lf 1630279)) (node (lf 16712114405) (lf 846761400931418138) (lf 16712114405) (lf 16712114405)) (lf 1134992877333479452))) (node (node (node (lf 1006706695) (lf 954870335869190202) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 9372062992111659581512) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785941) (lf 666609717912698892) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211529) (lf 999907975236354118) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 7822176175558769311768) (lf 14161191059) (lf 14161191059)) (node (lf 1466535) (lf 1112511163147206668) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 666610817558544398) (lf 139103322218709) (lf 139103322218709)) (lf 3350935)) (node (node (lf 33537051025429) (lf 9298185919634883772444) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 135802303545404) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711983305) (lf 738671708655091732) (lf 16711983305) (lf 16711983305)) (lf 3449251)) (node (node (lf 123158188507288) (lf 8412670155297269645356) (lf 123158188507288) (lf 123158188507288)) (node (lf 1646729) (lf 693629116653715464) (lf 1646729) (lf 1646729)) (node (lf 2023655) (lf 84670986158106) (lf 2023655) (lf 2023655)) (lf 1008913529518686238))) (node (node (node (lf 1122313) (lf 1116998270033264704) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 9298276029010826690656) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 8117306059743079727116) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 120954869743704) (lf 3227925) (lf 3227925))) (node (node (lf 117110136348821) (lf 9297870667660967264284) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 98415820488718) (lf 12953526453) (lf 12953526453)) (node (lf 69825364418591) (lf 8191093037137563779086) (lf 69825364418591) (lf 69825364418591)) (lf 3195211)) (node (node (lf 14832345243) (lf 7896161313535881281566) (lf 14832345243) (lf 14832345243)) (node (lf 1564735) (lf 12013387884) (lf 1564735) (lf 1564735)) (node (lf 110016824868412175078228012) (lf 891794095985967124) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 878294296514854936)) (node (node (lf 99517413531813) (lf 9371810776238875213870) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695883) (lf 74775380967432) (lf 1695883) (lf 1695883)) (node (lf 16980598971) (lf 990882084149723172) (lf 16980598971) (lf 16980598971)) (lf 1008913530189774888)))) (node (node (node (node (lf 1138823) (lf 1116987274916986924) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8265042170506912530496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 990866692194926600) (lf 5302181903) (lf 5302181903)) (node (lf 139105000128732) (lf 7382695978) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1171595) (lf 1117009268907638868) (lf 1171595) (lf 1171595)) (node (lf 417827) (lf 990890333439754248) (lf 417827) (lf 417827)) (node (lf 103972048137830297584173128) (lf 8117459182130410602508) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3457321)) (node (node (lf 1253401) (lf 8264925057125391384604) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 135799619190804) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 891790798793261070) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 10551960982613777367054) (lf 9150593959243499175976) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11806492703664705601592) (lf 6051171642093026263048) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2007157) (lf 8117306067439661121562) (lf 2007157) (lf 2007157)) (lf 878300893853155356))) (node (node (node (lf 2483134469) (lf 878307492533633076) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 8265096218100487585864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5839167571) (lf 8190993956846249820172) (lf 5839167571) (lf 5839167571)) (node (lf 70927023808577) (lf 103362683666492) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 927837190347636870) (lf 1035953271707844708) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702859460757) (lf 806229005090111500) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 999876091680899084) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 85232590831888008332066826) (lf 9371846795140289593372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33538661785629) (lf 98417297424420) (lf 33538661785629) (lf 33538661785629)) (node (lf 134155788370084) (lf 78073916391438) (lf 134155788370084) (lf 134155788370084)) (lf 3260783)) (node (node (lf 12953313437) (lf 8412553061706957799468) (lf 12953313437) (lf 12953313437)) (node (lf 7896134315035445444742) (lf 8117233999950018412552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980549845) (lf 891797397205205018) (lf 16980549845) (lf 16980549845)) (lf 774706006654812190))) (node (node (node (lf 4764852231) (lf 1116994971498381370) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 9150548947436481200212) (lf 7315234829) (lf 7315234829)) (node (lf 1098999269653364884) (lf 6936669403027247153164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 8191345269503022563398) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 9371846792941266337816) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023615) (lf 135799082156044) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 7305604285601620901902) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3178821)) (node (node (lf 51131384569883) (lf 9372080982320913285148) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557073053) (lf 135804450734168) (lf 106115557073053) (lf 106115557073053)) (node (lf 16711753897) (lf 738671710131486740) (lf 16711753897) (lf 16711753897)) (lf 3187075)) (node (node (lf 15235063971) (lf 9371909854331165917228) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 7305649318299359805448) (lf 745551) (lf 745551)) (node (lf 13872528070710259515448) (lf 990882084149346340) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1134993976845107230))) (node (node (node (lf 4899282953) (lf 1144019867797536832) (lf 4899282953) (lf 4899282953)) (node (lf 104465350049934) (lf 16576774195) (lf 104465350049934) (lf 104465350049934)) (node (lf 53332287348809) (lf 738667313292935180) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408153) (lf 7382859864) (lf 3408153) (lf 3408153))) (node (node (lf 7822230218758660702340) (lf 7895963154052764991516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 135799216209934) (lf 12953526441) (lf 12953526441)) (node (lf 105785658228184424395685918) (lf 846754799298101262) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342667)) (node (node (lf 121508719730843) (lf 9297933724652820332584) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 16576938094) (lf 4228341791) (lf 4228341791)) (node (lf 13503584176538449985582) (lf 891794097462362132) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 878300893584719896)) (node (node (lf 6641602578041397330052) (lf 8265096203806836424750) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794187) (lf 8191201120230085984264) (lf 1794187) (lf 1794187)) (node (lf 16846250171) (lf 8191345250811324891172) (lf 16846250171) (lf 16846250171)) (lf 1135014319756378152))))) (node (node (node (node (node (lf 90119) (lf 878300894926897196) (lf 90119) (lf 90119)) (node (lf 8412526040113757855876) (lf 9371972905825460846638) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 893005) (lf 8191246156226359771144) (lf 893005) (lf 893005)) (node (lf 70926889558109) (lf 999889285820432420) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 756688309476966532) (lf 1008916280780783688) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3154485289) (lf 806222407751811080) (lf 3154485289) (lf 3154485289)) (node (lf 66526426882073) (lf 999876089398771724) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 999920072146010204) (lf 3244315) (lf 3244315))) (node (node (lf 5838675991) (lf 6641602571436743295004) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 78073312411662) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 78073915850766) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3211609)) (node (node (lf 14832345229) (lf 9297942731852075089960) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 630578717441228808) (lf 12953575599) (lf 12953575599)) (node (lf 2007267) (lf 81372451110932) (lf 2007267) (lf 2007267)) (lf 1008913529116033048))) (node (node (node (lf 1335435) (lf 1144021519279570988) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 9371900858127027437632) (lf 11342766245) (lf 11342766245)) (node (lf 1827023) (lf 74774173548552) (lf 1827023) (lf 1827023)) (node (lf 70927023726687) (lf 120954869743658) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 774704907278172292) (lf 1026938375871692886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466515) (lf 98415418376200) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 990868890010189836) (lf 6376087579) (lf 6376087579)) (lf 3309867)) (node (node (lf 10330573028832560988168) (lf 7084360458003596869660) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 33539064504365) (lf 1112510064575086618) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 78072574050318) (lf 1843423) (lf 1843423)) (lf 3359079)) (node (node (lf 10671546511) (lf 8412499018511429255212) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 8117206978352254140424) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 84669643440154) (lf 8389566565) (lf 8389566565)) (lf 954848892238331932))) (node (node (node (lf 9463472261) (lf 1026927929504596020) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 8265105225299742343240) (lf 7315234859) (lf 7315234859)) (node (lf 14698602707) (lf 6051198665889813790732) (lf 14698602707) (lf 14698602707)) (node (lf 70926620958785) (lf 999902478617788476) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122889) (lf 1135033563021803622) (lf 122889) (lf 122889)) (node (lf 319511) (lf 135799081615372) (lf 319511) (lf 319511)) (node (lf 105181121531399715726983244) (lf 6051198666989325418510) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3359035)) (node (node (lf 6862900449933387776138) (lf 9371900838335818137628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 95509714830349899516968988) (lf 1112511166368432188) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892581) (lf 693635712381304852) (lf 1892581) (lf 1892581)) (lf 3391859)) (node (node (lf 12953297049) (lf 7896107278036934131756) (lf 12953297049) (lf 12953297049)) (node (lf 5973286983) (lf 6051225685288554807304) (lf 5973286983) (lf 5973286983)) (node (lf 2023543) (lf 84670985994266) (lf 2023543) (lf 2023543)) (lf 837756401438113822))) (node (node (node (lf 11208302727) (lf 900827140743299136) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 9150593983432754987092) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 693631315676971020) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 999907976310145094) (lf 3326221) (lf 3326221))) (node (node (lf 83418980732527781374738436) (lf 9150548914451132366872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 135799082319884) (lf 3825639449) (lf 3825639449)) (node (lf 9298167940976408625308) (lf 693632415322816526) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3342661)) (node (node (lf 10478020865789331144716) (lf 9297933719155262193694) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 139100905971869) (lf 12013535320) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449960491) (lf 81372450734100) (lf 7449960491) (lf 7449960491)) (lf 3441021)) (node (node (lf 55528894308389) (lf 9298185928430976794668) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679555) (lf 738665113061720072) (lf 1679555) (lf 1679555)) (node (lf 2056315) (lf 846766897147379748) (lf 2056315) (lf 2056315)) (lf 878297596123529256)))) (node (node (node (node (lf 286739) (lf 900827139401121836) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 7896161325630509187124) (lf 6912598055) (lf 6912598055)) (node (lf 7315496973) (lf 990866690986934280) (lf 7315496973) (lf 7315496973)) (node (lf 68727329366109) (lf 103361475477546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 900812294652502150) (lf 1135017070347386952) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 532527) (lf 1112473779482869768) (lf 532527) (lf 532527)) (node (lf 66526426865737) (lf 7305757406889440149516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 122054381518942) (lf 3490077) (lf 3490077))) (node (node (lf 10268893319) (lf 8264916049926136627228) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 1112479277846396948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 8191201123528620867598) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244381)) (node (node (lf 121508719730837) (lf 7896161319033439420456) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325087) (lf 8117197971152999383048) (lf 12819325087) (lf 12819325087)) (node (lf 2056419) (lf 990873290472652820) (lf 2056419) (lf 2056419)) (lf 1144021517937393688))) (node (node (node (lf 1597603) (lf 900827139535339566) (lf 1597603) (lf 1597603)) (node (lf 11342749833) (lf 9298167925027583557696) (lf 11342749833) (lf 11342749833)) (node (lf 15101190345) (lf 5682236762817187397644) (lf 15101190345) (lf 15101190345)) (node (lf 140204511772862) (lf 8191246184813662093372) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 7527046286980775231620) (lf 1035951072684589152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593337380) (lf 98415418392584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 76974404599820) (lf 14832853147) (lf 14832853147)) (lf 3309873)) (node (node (lf 10268876937) (lf 8412553052910864777244) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 891811143516471332) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 990869990595592206) (lf 15772459235) (lf 15772459235)) (lf 3244397)) (node (node (lf 14966841503) (lf 7084360466799689891884) (lf 14966841503) (lf 14966841503)) (node (lf 1459221259950292996) (lf 639585922467348488) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7852564533) (lf 8191201130125690634266) (lf 7852564533) (lf 7852564533)) (lf 1008913529384468508))) (node (node (node (lf 11074117765) (lf 1144021519816441908) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723179) (lf 9298167929425630068808) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133264076821) (lf 666609716570521612) (lf 51133264076821) (lf 51133264076821)) (node (lf 3318163) (lf 103362683830332) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 1144050657881211000) (lf 1812111379) (lf 1812111379)) (node (lf 1515687) (lf 135799081992204) (lf 1515687) (lf 1515687)) (node (lf 105181121517887267174711324) (lf 8117234003248553295886) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3178813)) (node (node (lf 8043618172539877081226) (lf 9298167905236374257692) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399665325) (lf 103362683437107) (lf 103916399665325) (lf 103916399665325)) (node (lf 2040037) (lf 693635713857699860) (lf 2040037) (lf 2040037)) (lf 3375481)) (node (node (lf 105563720745112) (lf 9298059827641410191404) (lf 105563720745112) (lf 105563720745112)) (node (lf 1646791) (lf 693629115311538184) (lf 1646791) (lf 1646791)) (node (lf 974935) (lf 999883786920116250) (lf 974935) (lf 974935)) (lf 900827138461597726))) (node (node (node (lf 13355835527) (lf 1008913531800387648) (lf 13355835527) (lf 13355835527)) (node (lf 103365704188044) (lf 9150593984532266614870) (lf 103365704188044) (lf 103365704188044)) (node (lf 1108003719927611542) (lf 6936714439023520940044) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3457297) (lf 999920069864292440) (lf 3457297) (lf 3457297))) (node (node (lf 117108525703317) (lf 8264852999531353325596) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705081) (lf 806234502782550030) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 7305649321597894688782) (lf 53332690001951) (lf 53332690001951)) (lf 3260743)) (node (node (lf 10537361557) (lf 8265042151815214858270) (lf 10537361557) (lf 10537361557)) (node (lf 9298023808194401632412) (lf 120953661784115) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13429788191944845590572) (lf 846758101054357524) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3506559)) (node (node (lf 88255274414894044227608580) (lf 8412553062806469427246) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695939) (lf 999873890375516168) (lf 1695939) (lf 1695939)) (node (lf 17114833147) (lf 8191246171619522560036) (lf 17114833147) (lf 17114833147)) (lf 954855489308098600)))) (node (node (node (node (lf 1204357) (lf 1008900883859898412) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 9298185936127558189114) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 74775381344264) (lf 1695823) (lf 1695823)) (node (lf 114852565098911132447113276) (lf 108858899480618) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221195) (lf 1008922877850550356) (lf 221195) (lf 221195)) (node (lf 1369129474180087848) (lf 846775145363636232) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 53332287234073) (lf 846753703007846412) (lf 53332287234073) (lf 53332287234073)) (lf 3490079)) (node (node (lf 14429708439) (lf 9371720694350722990108) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 135799619026964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329693) (lf 891790797451083790) (lf 70925010329693) (lf 70925010329693)) (lf 3162463)) (node (node (lf 52228882915343) (lf 9371900844932887904296) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 630578723212591112) (lf 17114325151) (lf 17114325151)) (node (lf 1859763) (lf 81371243315220) (lf 1859763) (lf 1859763)) (lf 774704907143184412))) (node (node (node (lf 1409359877) (lf 1135014320159031342) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 9372062987713613070400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843405) (lf 7305550241306580729868) (lf 1843405) (lf 1843405)) (node (lf 70927023841377) (lf 990895278289256508) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 5301854223) (lf 1135030264486920288) (lf 5301854223) (lf 5301854223)) (node (lf 103916265447573) (lf 639588120886624268) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569883) (lf 990868892426141708) (lf 14698569883) (lf 14698569883)) (lf 3424565)) (node (node (lf 828746454143238280) (lf 7822320292945868685340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723839311925) (lf 1112510065246175268) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604257418382426148) (lf 999877189984567310) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162479)) (node (node (lf 122608365592719) (lf 7822257251347178405932) (lf 122608365592719) (lf 122608365592719)) (node (lf 56630687899719) (lf 6936642379230459625480) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712114389) (lf 8191246166121964421146) (lf 16712114389) (lf 16712114389)) (lf 1135014318951071772))) (node (node (node (lf 1543577607) (lf 963877535123947578) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 9372081006510169096264) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206549) (lf 666609718046916620) (lf 134705007206549) (lf 134705007206549)) (node (lf 3227913) (lf 108858899628102) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 7896107267041817853976) (lf 10403111059) (lf 10403111059)) (node (lf 1466519) (lf 76973062119436) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 666610818766503950) (lf 123709890928797) (lf 123709890928797)) (lf 3375425)) (node (node (lf 51129237069845) (lf 9371972895929856196636) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557138605) (lf 1112510067527876678) (lf 106115557138605) (lf 106115557138605)) (node (lf 2040009) (lf 8117306064141126238228) (lf 2040009) (lf 2040009)) (lf 3473785)) (node (node (lf 123158188490904) (lf 9150539918246993887276) (lf 123158188490904) (lf 123158188490904)) (node (lf 647245) (lf 693629116787933192) (lf 647245) (lf 647245)) (node (lf 2023639) (lf 846766893926006820) (lf 2023639) (lf 2023639)) (lf 1026927928028200990))) (node (node (node (lf 2751537159) (lf 1116999922857476160) (lf 2751537159) (lf 2751537159)) (node (lf 3154436111) (lf 9372063005305799114848) (lf 3154436111) (lf 3154436111)) (node (lf 48934106603593) (lf 8191093036038052151308) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277077) (lf 122053039210584) (lf 3277077) (lf 3277077))) (node (node (lf 6641530511650192507012) (lf 9371657643955939688476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 846775145766289422) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664186958) (lf 738668411462385678) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244363)) (node (node (lf 103914386186389) (lf 8265096195010743402526) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592315) (lf 16576790636) (lf 4362592315) (lf 4362592315)) (node (lf 13429788191944442740780) (lf 8117459186528457113620) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 774702708119928856)) (node (node (lf 125906229469349) (lf 7822320302841473335342) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794243) (lf 7305757404690416893960) (lf 1794243) (lf 1794243)) (node (lf 17114816747) (lf 999889283538681892) (lf 17114816747) (lf 17114816747)) (lf 1026927928699289640)))) (node (node (node (node (lf 1204359) (lf 1116999921515298860) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9150485886046581620800) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 990866693402886152) (lf 7449862223) (lf 7449862223)) (node (lf 139105000128700) (lf 8590655530) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1269899) (lf 1135023663659057236) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 1112510063367127048) (lf 417811) (lf 417811)) (node (lf 103971162662587912732344344) (lf 8191246158425383026700) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522857)) (node (node (lf 48929945329673) (lf 8412499009715336232988) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026805) (lf 806234503587856410) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088922200) (lf 891790798927478798) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3342687)) (node (node (lf 10671579287) (lf 9298167911833444024360) (lf 10671579287) (lf 10671579287)) (node (lf 12953575613) (lf 639585916695986184) (lf 12953575613) (lf 12953575613)) (node (lf 8389599349) (lf 8191093043734633545754) (lf 8389599349) (lf 8389599349)) (lf 837755301926486044))) (node (node (node (lf 106501) (lf 900827139937992756) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 8412670170690432434248) (lf 1417261) (lf 1417261)) (node (lf 12470404365078758055954) (lf 639588120148426764) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 70927023611969) (lf 8191345264005464424508) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 927837191354310794) (lf 1117018065000661092) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 6936804533563976614036) (lf 1112473779751305228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057749) (lf 76973196804108) (lf 68725987057749) (lf 68725987057749)) (lf 3408183)) (node (node (lf 85232590957989897477251082) (lf 8265096193911231774748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 68723570810909) (lf 98417297440804) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 78073916407822) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 15100797085) (lf 9150422824656682041388) (lf 15100797085) (lf 15100797085)) (node (lf 8486430125394151096454) (lf 8191020976244990836744) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980549813) (lf 990876586591584282) (lf 16980549813) (lf 16980549813)) (lf 878296495940796446))) (node (node (node (lf 4764917767) (lf 1116999922454822970) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 9298122900026426048596) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154714497172) (lf 7305604284502109274124) (lf 134154714497172) (lf 134154714497172)) (node (lf 3195149) (lf 990900776921169990) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 7896161310237346398232) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 76973196337164) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 693632413846421518) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195205)) (node (node (lf 33537050976269) (lf 7822194193255813709854) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472877) (lf 135804584968280) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117019166727536808) (lf 81369766379540) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3219847)) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 876623) (lf 738665111585325064) (lf 876623) (lf 876623)) (node (lf 113643749955258445950812216) (lf 999889283538305060) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1135014319085289502))) (node (node (node (lf 40134926082057) (lf 1144021520621748288) (lf 40134926082057) (lf 40134926082057)) (node (lf 12752117926) (lf 630578718045208584) (lf 12752117926) (lf 12752117926)) (node (lf 66526963769431) (lf 846753699786473484) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 8590819416) (lf 3490073) (lf 3490073))) (node (node (lf 7822230220957683957892) (lf 8264898035527627112476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 990890333842407438) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862871) (lf 78071231496206) (lf 140202833862871) (lf 140202833862871)) (lf 3162451)) (node (node (lf 10537312397) (lf 6641611585233067819048) (lf 10537312397) (lf 10537312397)) (node (lf 8523341883) (lf 5239505895649074839560) (lf 8523341883) (lf 8523341883)) (node (lf 13503584176538181550126) (lf 990873288056700948) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 878304192119652376)) (node (node (lf 8412526040113757855906) (lf 9150539919346505515054) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925259) (lf 846751503984590856) (lf 1925259) (lf 1925259)) (node (lf 16846119099) (lf 990882085223497764) (lf 16846119099) (lf 16846119099)) (lf 1144021519011135528))))))
set_option maxRecDepth 524288 in
private def p23452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ee04e80ba9d33027474c40ab813602aa054c09b015111ae2eb846a88e7175c239446d8bae11b2238c5d708e13dee2148f249ef315f427d8f778e7a1c6e39f871a9e27024c0a980cf1e2602927bac2e102620ae407b4f7388ce0f8c1dd86f50ebe1baa3a0c3e507e2137a38ec71d0e813dc6313857c91a310b4254852511a13dbe032806705c13c8604d84151e413db608e81d08e8f15842be465b813610540c380470151024636a865a811f023c0098090845b18442664207859216043a386be83ff08b41704019840e00640ff4f6b85ea0bfc07b4f6984620b827b3c64f0d151b1616486db0d893d9612e8f648cbf1d7c32f4e0d84ba09147064f65848e31fa18bc2a3062d3d8e437887f0c7621da7b0c04307ba0f5c22984cf075a1c46388873f0dc53d7e0648bae9ebb17e43184f5b8c2215ca7acc0c919793d5e0ea827f059a04da7aac0630092021a7a9cf3f09c53cae1ef83dd07ae1844795431585460c527a8c39b068911be2eb846e8d631b543584f2b9e5615ca7a7c02104011a5e3918696831b026c0c64f4d9d3e1b3a7a5c023080119ce3af86729e93084c13f4f2f8a0e175c08b846e8ceb1d3433a46838d061d7436e4511813a144428480bb08823cba3e3c4a90f8d3d1e023808a9e23175c78840bf813a02fa534c51b14d13d1628d84c69e871044294843a9e83012c09a822b01213cfe2fa83149e7b0ea42cd4f3b883e37ca79cc51709993cde350872a9e6b04bc0444f33809e09a2798c22118e11b4639883450e7e1b42333c6d50ccd1c363af870c9e5f01ac2374f2d813a3c8c00980ba9e571cc475c84cc9e5316f430f4f27813e034c3114f25813a018c05d4f23882a0274790c187015114462eb85d30a213be62eb85d30a0d1a2639f86889dcb143c3894edf854e0a940184e9d9d3a15ca357c71d0d5d23460d685088e67069c0d582e08a1f1c74399450b8a1e0fc428548c987e60fec28448b1822611b235ec5d307221af2318c5d30c6121f61aa85f50c3d218615080ed05f20b0a42ec8610c86217243cc8c9116221e431a887c916318f432188d090eb21d47728edf11611f762c8858508bd1f6616882cd03711f2e3e587dd0c861f623e3c52509c51bf637e83e28bcb17442f247c1901204e43de4235846a1f0232bc74d0cad08d63de82350f8d1dae77c876a8e5b1d7c3964eb18ba23ac2085c3071d61009e0148027002a00741fa811102150c3e14d8139061d3c7e14d830e9e3b1db43b54f1b8ab2155c04548759dca21d278cc4a7032e04f236fc75f0dbd3c5e0e48f1588720222789c13d1d3e1972788c44108dd3c3e1d68f0d8cce1b543734f0b802a00940eb835b01ed1dde24c87768d6f1d5435b4f0781c20ac2363c76d0d8d209678388249e13027c1a98ed29e0f202c31e881c9e0b028c09c8c4484fb0e1c13e4f039dce0ac2780c0dd1dc73b8c158427d842609f2774c5c905d23ba277fc5bb0c3d238e17e88b987160e8a436c8e310da22e277ec16318c53bde1c88ef685630a641584eef8ba617bc31641259dde049277dc2a106b60bd42df82c29df31db43a7469d8e8a1a7277bc09f1deb0a8c2fd831a917321f432388b89de71b643a9c7550ea53bc604e82809a83355c6a0815b188d3bbe32887589ddb038403c8bb290db18ec31e886c8627027c15183129dd70a8417a82c29dd317841578ee78d6a1d42772cee5116a190c4364ee58c82191c43c4d6b902e19044104d439a86056c6b54313870a0c4a771c1230d6a19f2770c0e103ce2eca35ac7650d691af62fd86308ca7194c35e82c88e4f1db4393467f8b860b12328c6510cfd233615185d30bf6166a160c2a105810b1615082c491932324466863910e90c3614d830c9dbf19144644edd881e09442b285728e071db438142838bde18ba140c28105b20a0a76dc18303ad3b660738ed78dc619de39f86769dab110422f4623895e052215fc2a1057d188631185850c413b4e15185f506311fe62eb8111088211b23f9c2a306251fbe3f987f909161fba768c5850b221172767c44d08a2333a766c04f1d353b2e09b817f82fe3b2604d804d01513b1e39786e18e9a1b82762c2d9074511a62e78468831b1054026818d01511c1e36f875f0e0d0efe1d283be91c72334458863f10e9118e47182db0c65116e22d858908c53b0e2c2859108b1238e2e9846d0b2218b2085c10d021614241fe803091c3238447188e708ea23a24cec0f308bd264e761899b133a11d44c94ec39d86266423c89909d8711fc245898e91c33b04472847911c13b0623f848b11bd02f604e80bc9d7f149c2874e95813a02ec05e808b0112045c1c983031d293a6e04d8e9a9d7b0ebc326c6e10c9a1cbc2b84239813208e2350c75d0d413aee3318eb98e7e1c4275bc4070a6a01141d746a7818632ba327c64f0d4d3ad637286998e3a1a62351c75f0d453ace2b3827504713ac62d985e48e8f1d943a346e98eba1ba2757c0210032022a756c5650ae13aae16486b30eda1af272dc3c91cb53aa6350875d0cb93a9e1c9827e9d4b08bc0454ea3995e032460b4e97872e17bc74b4ea1825a0b8274fc75d0d051a16342875f0cd13a76399871d0cc93a6e20980aa9d3310a405e47218e461c8274bc5d30a0618c274ac5d5042a0b8218bc3910bf60c5a749c5d31d23086c2a245418a5615022edc5c90bb5) (q (ReplayFast.packedGroup 6 0xc2473c5c50589239612c82551bcd236e6378c9711b3094c63c48d791ca235c47388d908fe236a473c4870902293246bc8e5148e235c24c8a4891cb23a483888e5092a239a838c49b092e29ba474c47d09061214474506f80ba107405c4c6f84ba095c12d8c6e9fef16947fb48e180a203da068c0d101ed1c8e470872320de120423d8a66a0df29742468a6e8e47124c391848714b141b612e857289cf3aec26444e189c20fa4273506b882602a208ac115021a0222834c14d0daa0522833c429087513ee31384faa0cb02fc286851120661372831c01701513a762078e9d014941860ba8622a0bf119c82ec05d0775416e25a81a50a11416675980eb0656133a82bc611099d3e762528f9ca0ab113c7c650538e22133a828c3d108751c563698714a09f104c0bf504d8d1a1c52825c30b0dfa1aa411d50498cba0292823c3ad0e221322822c4292087068405d504183423dea81fc2b701ed40f62b2823ca07700e41e68faea07318cc31682cd0b0a179276fc5a10bb518a625a814a8be700c476f821705c117c62f885f308010e061c08628a06f09d411d5035882a061c26f4fb380de3eca819c395050540c62c2858909fe11b416d8630a05f160c2c6845e90c30d9c430502d8b7e2182779c0e10245177e32182ef0bbe3bcc1ce502b8bde18c279cc4a31e7140a61cb8630a04f013c791502589be139c250860320471b04464c72b0ae50fce1f988c90a0e0e5c31750218d3a1ae27f7cfef13391b561c786d4a03f05d480ec4af09bd406e1fd84dea03312bc0a6501787c63ae4263501582de06944ce4fc1896a3f0223ac3bb08ea12040735013885a06b405d50119f1a128c7f5500f8b2a15a2806c271017d402e08f80e68d371a6c39a50098dbe0eb20fcc5c303f13ea67d481409ff309d47fc500784ae15848028fe89ff3025c2b286fd0d1a1aa47fc4eb59d6a07b27ddc41b1f7506d60da80ba9ff33fe409e50058a1e1b0a801c0450a6a0eca800c5650d813ffe37686f483f307e41604ffd84e608da7fdc2730473159411c4755885601a43aa4ff9801e08e27fbc2e90bb93fd620383ac9fe717ec7f8c3910c5d3fbe1c7814c9f5b010c7d64fed8e021bba7f5ceb907c511d6244847507753fa629a8fce9fcf199c0524fe5822e11c2383c3ad0e0e127a7b4c2291ed13f8e20f86c08eab0ef43aa83be9fc30be41614fc39f86029233cc6790e293f7e224846e9fbb05e4069814c9fb710040a685fd06293f6625484dc9faf07cc0184fd58ace08e27e9c3910bf60c527e8c02104053f3e2b085709f9b145c2634fcb808e02a27e4c6770cc53f1e33a86869f7316e47dc4f9f80963e7a3aec75d02993f1607b85c501f13c960d6842d1e493f0e78683ae9f8306940a44fbf8dda1c3a7dec46707753d4e2b381d91ea53eee2b386f29f730bec2f241018056080207dc101002e03ea060c1a101813ede0d08f749f6b0e3436a4f9b82a63e6a7d6c4051f593ece21580bc9f63114c0734faf88a20eb27d6c45307593eae220846c9f531a241f14ea1826a3a827c6c4a31f193e9e1dd8fa5875a3e8e37486dc9f4313e438d86ee9f2b3e547ce4f9f845e021a7c0c0431f013e76067815702793e6e067813c9f33061c20a80ac9f2f102c30485769f2b1a0c7744f93803e02227c8c1d904713e3e75f86dc9f1b14542644f8b80d200c27c4c40b0c1215ca7c3c3c907593e1600980ba9eff3dfc11c4f839ede021a7c0c5711d8e3ba27bfc6a90df93dd60b7899c9ea709ec11c4f3f89461bf278cc44d07593c4e0ed80309e17058401d80a48ec705bc3b14ee988a60eca760c0511ee93afe25286c09d67129474ac0cf0281267606981488edb129c3a54765825204c4170476381a603e22bec56104f215f23afc42b00de02ea3aec2a31ea5144621685108eab018c74a474d83023c2a3a5c03b1e251d2612d8f648e8b1694774473f812e3c6239bc5c513391c962138ebe88c7174c231472389323b0211bc099046d08f604c823c8a8317342a0423b813208ea36dc0991d65177e2e485de8bc717242f145dd8b9217722f0c5c90bc118ae2e5862a8c53172c3144143812e050a0a0c097028104fe04b813e827b025c09e42af85320aba159c299056502e604a80b8814b024c05246d585463cfa34fc6db0d3d1a0636d86808d7f1d5435f46d38daa1b4a354c6d50d511a6e36a869a8d1b1b5434646798daa19e2336c6d50cd910fe3af843e8de71d7c37947058e461c12347c7230d1d1c5e3a287248cdf1d1433747098eca1d8a364c7650d911a463b686908e031cfc38440118e9a0042376c74d0dd91bde3ae86f68d831d7436046498eba192237fc75d0e6d1bee3ae87168b031d2c2c046f98e92160221fc701087d1bde37f843e87c71be41f146f58dee0f8a379c6f507c51b0e37d83e28d831bcc1f142c98d860b2235fc6c10591192e35f82c88023192c00846498c92004275ec4071d793df60b880a907d20522085c5d1021522c622488b08507174c1414623813e188a0a5c09f0295051e04f8146829b027c0a6414f813e053a1e1c3a50785030604e80c08c5b174c316431b85460c6a18cc2a3063118be2e9862e8293027c0a440ad813602b2057c09b015d029e04d80a68c67174c31940d9854e0362161c2a105853a462ea8e908a8b17542a243c1874a0f021dec3a50779) (ReplayFast.packedGroup 6 0x27c00e8c61004e0054012815502ba313c45a8ca68f833c24856809b013e00746308c9106ca202409c87bd1d2e32bc7dc882486270adc04d809f003a31840138015004a0d6c77d8c9101f2057426a8ca6856f026c04f801d18c20adc189815d21510c4e04d801d19220adc856809f18c21f2c1898357038a1f023e5c09b003a21d47dc82b7013e318443c8ef71056217409c88e50f9520ae778809b003a027461c8c8304e620aa43ac09b003a32ba384c7090ea10ade04d809f003a31841fe83ed09c6329c0ab815d0e1e313c64885c5056e007404d90ad195e17941848874a15b007404d8c83048e32aa854c529194d177e2cf85de86130d5c1ad8308a14f17b431540ed848a03b283dc2f70b8607dc1624d6b8bda13c431548b589aa03e21b3c36706ca1e5a1a8c36306a22022184cd6b103900761848027002a007484f489f818a337a44ac5c501ea3baa3a6c02705ea0ff41f684e30e9a07443c8c38907450c4e1a483128e1f227c45a84c51129009e013812f2152009c0978309813a429a11ac3fd07da26ba013c09f0f2242b40e1809d046a33340138153023a0aa401d80cf01ca19d438786770cc619c474f8cff217242b485d8527039a348c6958d25094a10347598f0b1e7241ec184823f0c060dbc68550bb87fa0fb429484e31df6074a3cdc2730f351e4604e8cdf046b031401340ed84ba386a013c0ed0136027c6308c4f05f20ff41f683f50f2205440ab8ca70a52138c7848efb06ca3ac4657886d206608d4013813720570f5421d42358136027c630809d1872320c654902b032e0e5c11a47918136027c630809d187242e48568527038632a40cb8790a173072485640ed8136027c6308c83189e0be41618c910b0a0c2c0aa83190f3e07240768192a16f0944816c40f014903b607683fd07da0be40c482c3205a171426e50b582ae3182856c3ed07ea10ec1ea90ac913f42d426084c3113d42d63d384bf0f6942ce0628d22a163159474e50a98136027485450af8dc21bd2856c09b013a42ae85390a9971a031c61c50a7819203145d250a5874a0e9c4d948b9860222e27bec1a102e23df4054801f07ca02ea08ac08b022a3da27bbc57f1eee13da38fc66d0e3d1a160cb873f0d0a41ba7b3c4a5061641ec7b39036a1470b7c13f50a1808e41da84fc0890ab6021a36dc1d90db5166e30d859aa13b12a4213909880b3051c05f831104fd015e02b8058a137138c26f84010c36186422a8f3ca133148c28640af809e02ba84bc04f04ce02aa84ac04f20d504fe252830b20f6003c09f40af84ce02ba1a2c39b068940de2b39036a12710ac037875f077a065423284f8a123149c21d508f9e46061c00981d71d320e641388296857f0be415f508d80d2022a75fc0970ace3afa845c3f900613dd612f80a4896f034c7ba84b70c4642267e2845901f1421e31f8a1e9e9f004c7a75085884a0f4403483bea10710947a15081823a144c0ea507f80c63a6283ec0471d350d163068344a0f70c2c0ae814081af035c0cf8148a0f30bdc15f5077830a029a7bcc0bb017a06541388f78a0eb18442b08e9ca0e70a6c1be86c4a0cb0be407981369d83014415d820300560a940ed8ec0a01b0f3478c4f57812e1594127830b07c61b0c344864f0282003c81e413f9d3e1a8409f82371b2706548064417881200fc1d64035882e00d42548d93083235f41e78f56882f3d5c1e780350a52104420b8d7d083a106466a8d93035a41927abc035082e3d0a3aac523087500d601a8d7d0832364c20e8cd50eaa3c945e14d5d875a2c6e38884c68eab00d46be841d19aa105c20c8d93035a02ec036806b017e149c03a8f570c9b0e1c13f43d78dca143c2b640359b1a0f5c58d864d1b26108466a803507a21d5401980470096315c6ae90731b2e098c29a80a50cc21b841d9844d1b0900d63268d931b1a2f0c6c28d9720ea00cc2108cd500de105c1eb844d079a00d41d68c570dca1b8c209804f0c9e3ae46ae80bd1f1a09c40a880ad047e35940ec8238a0eb0f5c22683cd006a00e41d68c570dc641ac75c81511f1900d61e6844d084233541eb8035075a1b8c75c8f8d20e7056c6a781a10ebd19366c6864d20e6315c20b907500d20f441df854d011541ce29383cf082641ca828c41320a119362938d85089a365c20b864d08260f3c21d464d98ae19346ae804b20eb2f0c061905d19a9193662b83df07ae098c29a864d200541ce20b843aa0e30fa421d44e789ce029282ec1ad0ebd3bce1738ef2a03b104c7e54fd182f64072511ca23091e12245164a2589162872511ca23092a28926ebc41109bd016602c86528777106c1dd4a09a0420aca103c52b040d270e037842b077926ce088846e9363004c7e849af8a52137a4d6c41d20b925c6212854d077d242e23383c71475241e21480ba8c3b13542de861c91cb140c19ec3970c650ce62e482f3020a1afa19ac46d0e450cb619c833d065a2822194c3350646241c18f890a86470cd41918329135d0cd648489ad066a26ca46dc8e511b523664b7897111b2093412f8de092e325bc130824f04ca31b24b7c96f138626c418f89c092df25bc4d9832b135d25be1928337135925b612d824704ae375a0dcc10d0371239e07988e68aef25bc4b8847f12d915be2b783db0aed239612e88e498df3c340524a49985e033c61648e98226))) (q (ReplayFast.packedGroup 6 0x158420d86f29c8b101472250d384b6184479b46d3871618ca1a3c6d3068d04fe0ae813e8bfb17f418c4e9582aa3a52868cec7219f159412385729f0302647c046d187361b42866c5610ae500ae101802b01fd432e07f802b0409432683a86e4857314d483a413382660ae21b1c3630405431e2b090bea1470b6c85150c58dca143c2b750c38a6a3af2860c3370c5542fe022853504ae3af285ec2a1054a080a85dc04308a21c1a85cc19104d108ae115822505c142b608682e085730ae4470438f871e0db2854c6250e8d429e2b2824b1f2142662b08ebca12312940ae8f56a11f0e3413f4fe988563fa283ac50f1d59408e12d8f5a9ee310b40d88f71029d3ab61238eac9e6f158481146d184b6182c36885728da71b4c39a422784ae159479b41ff844e07fa79bcf37201941b625784e48d37011429a8c030d3607b27d4c275048e3ea279bcf371f21417e287857482ef034c0bb88e0a0a312bc0a54f95812e3e527d4cfa91e6e300a806c53504ae15c2753c75f1d4e3eca801cf69011d3ff637f872a9fbb12bc7ee4fd783f63f5a080c01702011336204803f02b6133475d80a4836b01ac0da44cd894a056c2664fe98baa175c03783c29fc7110422c4fd582b2057c5d84fd182be1144787cf0f01493f2625284a317a51a0e7d686831f393d560978f549f773eb47868c989f5307647ea4f95894e1b027c0c4a30ace3f8a311c1750342188c7b8c01f01753d9e03181429e6b10b40d680be8583170c1604f27883e3dc275ac0451d6912de0b784b69e27099483a4f0b80863e52774c40b1f0114463af85109d67090c7b3432d881e41b2191c32d06453a9604c8fba822b101c08a4e51880a3f42315c2e90c55393e25490988e1f05443874e4b883a417a722c0392019300e2038c029c7b010c774474585321d12708c37f214d37a621290509ae7104c0564d15880e400a64cc40d1e1522561ac88948bbf0d6c2ef48e785f2239a430c5bf10c12dbe0888f109163175c4584b2b895e05d42714b19870e0a1256fc22f011d2ab625184f88ec711341e384168d4b01240978762802300440628ade853f10941e88f4280ab12a4026c52509bd0046352809520fa104c5568e9b015a0154019804d16320a7c14e80110d0e0a6c0a8818702e22caa5a0c1791e4d03967e480e48d4b08fc5a08c990d4a1a2414d80c7018a2ab456f901d209e05c432d815116322cae5958eb316dd326614d829d1ff9300e12b8fe896ab12bc0be84e496a705cc18881a3028d2d4609d80e6969f069425a81730291050e0248f3480af050c64c8057169d0456228900280af050c64c8d151ae600ec71e8b5300ae300c1ea8b5516a2018c7bd907f0726393c08a840f009637a429a845107661b942878fe91ca1345602b8c0307aa2d545a880491c2234540318f7b20fe0e4c08a4e118286031464c4db580963a925a9c143193209147084b4f818a345236bc3070bc90aae0d58f68847710941de414380ae08ec60140578192326402b8db502e23c4c68a81a11efa005c00980e982920fc405d405780ae101c72740578192326402b904f1ae6114471e40578072015c1d683cd1c79015e37186770192326401c904f1ae6033c02b8de9009e41ac0a88fa880af032464c904f1ae6033c0638d150852104c37380910dc619dc36e8e9f0dca1abc01c8b4f16a642440a88157015a02a445a8e45047e004c0ca81ad0a523d0c74c8e4b078a09c425382210286423c14b811d06ee03a404082ab00ae1b5c1ce5091819232648278d73019e1b8c33b80391f533ea40734fd1889a3e3279ec3a71e793ef625184190d813ed625a90149f53047c71e4f85882a3f4275aceb5075d3c4e80e80c718053c26220846a9da7070c0444e3589463f8a4b8c427212108ee11d80691da638d211dc3d512e208ea769c047203a0f547698d15082639440a8904f02e235cc6da80cf1e26149c7844f139ca210ec2138f099c963bde13c86848477011c80e83d51da6104c044865b209e05c40dd81c91c8a35cc22d8db50876114c4b5842704753b4e0318f7b037602224b8ced31c7a0f1c71a806912e13b9e06786849da7011c04580691c6a0f1c71e4ed1885202fa74bc3551f6918ae3158ee71fed35ae04b830b0ace3ea245ad06b08523e1243cc0d3028d01ce1d280731e2521d620c8fbc90bb05840af8bfa905717ac30a48258b5e0ac2309c5a70c2520862e280f31fc11f2e1fe83f5038214323e0c2f10bb9184e2b585eb065e184a3dac09f069a3b4a3cfc37f1ad51e6e03d81268247041c091474d8b560ac2367c38b0a4e18ca315c5a5055d177e17a83678b7e0b021a8c3011d610d0e2f58f1e86270e5431942b78bd218aa11dcd15032e392a013ced10c39007604f809b013a0aa400e8c8318723184856802702a20adc1858273046e1b3c1a1839b195d08de3508e9f047608dc1f0800f02810ade856802701360074648836306b2202c1a8837702a20d9c41085df1f722072013c027215a1e5c04d801d1906027461c809f18c20adc3da831319220d5c3d1834f0f3e0ddc2ef8fb90f6116e62dc85e48627027c18e830b0f3e1fcc1c6879a856f009c856809b013e00746308c831e120d9c3cf830b1921009e04d809f003a318415b8313004e0d6c77d8c9102ba1d3465340278626009c0eb4313856e0c4c3e082b70136) (q (ReplayFast.packedGroup 6 0x2cd41428393072a14342388b5b16c232a461c8cad194e32ac63984a3084202548034b61812603146948d1719e2349c6928d2316bf106c251900696b7116c5ad8b5f16c203148608cb71896299a5b1c25504ba37fa5b0cecf1a6614645334b5f9a5a03146584b5b889a299c28d8515197a031469c4a6794b228f42418a66966b0f94599c44904fd075621a846d0822104c047821303aa08bc1188559050a3c947bd80630286069c238808911ae00cc59a82e116662d6c5898b61159a095429a8f0c966b2cd45b28b6316ba2b3c5b48b5f0a6a09548979098a18311442268c50945f031469341d5870e0e4c0ea4a258c6a18ec5174a239446289450f4a279cea114c6c34997944e0a544cb45d585fa437a236c281210a086c2ea83d107ca01a41de8f251ef611240d3846d0b324002811c03f22b20292810c049096d2d5680e804700d20724044435386a62d520c5c18b1d913f760368fa1a11e02fa649c56118bb102c8114755884e1d52494c3c51e85249e1b4862086a7063c06983531fb9249612090ea8b0710842338fa11359110e15881690d1e1aea199c64321810ca61579021044505de17380e1056504ae22d80d30266027c19391571d86012c7b7817701e604ac170822b03b6080c01885c11e7905de22d80d31d863f140bb8459088645aa193c58322950c8e0ac815f19890c861948323064e24941908926864f0ccc19389289897145c28c8ca6934b014415d8204821f03140648b9a821b043408780ba9307324c625815718b925e64d289790512260a4d2c28d05222692224c0bd072602ea186c5ed06190366224811301b145e62db85e4a29f1a34354914e877f01bc21583bea2ef0a8c15381a102de051a8bac58b0b320a84153845901fd45ce0b88fcaa2e309541228b2ca2df091c8ad516da2da09d413c8af4a2db2c241398b429f17026c02382a5054e0e947c54f71896a3dc28abc58b0b32116275fd15718ed0f7674f840b049e0f7475f500f8b22403a8b5c3150299438e17c90e2a2b3456433051698836119c86e86270ddf1bbc38d84f6a2cf065427e5163a2c632ba89ac40b226945960b1861109a1458e86e8cbca2c3058464c8ebb20a913f620d86270a32119c27e4f75807a3dd28afc80703ce206a8aec5910c3d0446088847088c729442318a469ef32c5c58a82e0836b10b40da4c8b8aca322a55fc6270a323de255ecabf157a0b828adcac7158a0b828acc6e10765455e3138c7c9b5b0afc0474b7782a636b25bacb7516ee0b823eed1570fba1d026a1cd4302b205946a4459b8c32166a2c3c5870ad1455e1f883e50e823ca427151559ca6114c6ba515388aa035407c5081857642027eacfd51796054c5db508180a24202865c451089a362a534c6210c1a29a2828c45308a239c2188c1a306224142840c3af075a14cc22590ca8be73eb43718eb90cee114c34180cf21da065484080e6847701a41e8823a84bf17cc10c82e084930924126825f19d5454603483d102850f7618583dc87bf042c1a881d687bb0f741ef914f8282003c11e404d8952060c026514d8c1a3ce267ec46714e314643138a7099db034c0b780f6849333b41248cfc86a70d4c07f514b8b1a116227dc423094e065c27d51499f7217942da8202a28f1b847d751458b1617928a1c2a1054a07f2836c56517e53ac675885e50b6e139236acb411fba1b548365105854244128a0c5331e9d18ae31a862aa27f182c866511da23a0f341e48e54a27b14d42ba511ba2360f341e48e529cb7396c60b83c71819396e1e68e5a9e1b102464c8f0d1c7944ee2518421202d44e65ef83c717b92c6e58d8d14a26f1084360512f883e44ba89ac609219944ce29e855e87c70f8c898ceb9099d0f0603483c0a25f18242b084090126145c2518e35202e1cac1d5912a9f1f3e3c7d6449389261782896c5290822138a2b6c5610c1215b2895c5610ad90dae15082a306d544a61f084c69fa300fc2048fd0a24f158489151258a6a431475b51238c16057c74e512183ae04340e94aad88ce2ab2846c3d3211931be01f84090ec605946374edb825e3b6a789c1651e25447e7d18ff4803314ec2df8018a23b30441e38c06a237303c1e38c04a233305c2268c1ea22f00fc26e84e3089605447874177857605da836c17920d92d5e7f48b569fb310442918fd89d830604760511582a643f482451139d5240f211bc30b046d41460ba9050a0af114c2519056a223060c270510f82c2182474e510d88323e52885c0631b6944260c484e0a20f09546f8510585ea0b82881c255048a3782785c4a51e1541de0279076a20301bc21583bf1efb3ecc10d8ea681d303a47be50ff889a414c72250fd883e3e5287bce45094a43da7d7c0431f5d43ee08f815701cd43e606a8458a1ef435c36e50f5883e3cda879c5611f5a3b1c811504da1da41347ce4ee59dca15ba878cfad0e2243b2074c013002e06840b880e8a1df02ec00f80f705ea073a876c4a508a6055c264507784ce41da875c2750ace07647bf50e988560efc3af85430356069c800cf691d42023a379c6f30e711c5e04c90008a6f1c5c29b50e788ce224a872c26b06e521861f883e51042218426e50e390420b0c2df84e0a1c322c41e150df870e0e8a2bac407075e3b1c2ba50dd80b621d286dc5611c6943660058080a1af158420d86c0a1ab) (ReplayFast.packedGroup 6 0x113c87d4de3825e40826d8c6091e71144629184a9035a3cd484e851120663f626d7cf211e663e626bac04f1e411bbe23386ef1c950d9e0fa83668247121c0914d6f8bee18b2131c53504c535b62028f80932f055c4cb43eb87d6406a696c75f017601ac23844d986023ac20f7c4d906c218820f5c1ef000a07aa688ce4b1f463ada280c5011fc9343e8988730992f011489e4c9588523d2c74c44b98fe60c5406984b914c131be16c82cd0465312e20290fe97ff453c39a4bfd884a0f3c7a14b65819e05540734b61819e010c0a98ed9082d2d7e1e38e4a96b7104c4b84b55819e11d45374b4ba0ba142e21681ad036a3cd42938b4b08de142a131c26316692d2e2c884b108061432285c5090a1612cc201436785ee0d9a5a4c2a105ee0b824f1c9e311a2182471b49e38c16183473849698b4a3c0c7fb496192c2276c4b184f513c525865a4896109da25a25a4c4ef09e227725a3c40520992d1612c8e0c944b18f45124b358812408a2b6c40b0ad92c6e2069160957f10148764a6f880a43c236dc4051e1515f6211857c8b63090436d437f81a63fba0bbc5b102ed0c361bf830c8eab10443aa4a6b87aa442a533c4051c79288e08b8a228227044c7ef4a65831e426a530c09f1fb5297e04c8f7e94bb107c7bb4a5b8bee100252cc17120d5290e1e590dc947f4214023854d21190066136801891a323446888a3f018e2ffa51fc8d11a2228fc2098a42947f38ec1ea897100ae02cc72686270a3228fc21d84251c620f1c2338462947f234468883d5147e023c0e4901d1487031464b4a3f87aa25c405985291c82128c71d844d080a234468880570a3208bc6f38045018a325c7e58b5502a238c41e3904691a32d2c5a488d117fe41fc7bd83d5086e06ac0d390671ed2070c04748d19c762344720844d0072391437186770192325c82780e91ade36c406790fa91a310a47a188d107aa2ffa468c4291e860f3c7188a3f016606d40d68f3511a211bc72785910805290620f8abe947f38ec51f8d6f031a032464b4a3f80b60f2c43a86f1012200dc08f8081018e03241108d11192e409c6f34a2f8df6424a386c22f211917ce0348db4816f15848028fce816702cc68785f317fa3dec0ca8063145e10a405b83c50876144c51f8e3f080a41040a18daf209a35b22f9c0b7079a38e205bc0b31a1e10a451f8e3f080a28bc05b8bfd019200e464a904f01d235b46d784531f5a055c06785f30d061b943718399032a1abc33b80bb017e039c009827100f202ac11f8296816f02cc687907f1ef60e4c0ca8a3f1c7e10145a38b452082069c6d78e390d0635b482791511eaa3254717822b007e1d8c0ad8de50dce09547f340b3947e38fc2028a2f018a031c64a8bfd203a413c8b981511ada36bc02180cf0e1a1bac5208fad21e21a0c3718513016602dc33b8de91c5e11d471c4a41818a32540638bfd203a290c0e48de91481290e1e280c5192a031c5fe8047011201a4520470d818a32548278d6d145e031c5fe91731b5e033c51f8e3f0086114c80e8151080a1c3433986df21da039c7d684971c710cb62b0832c945f104c64a80c917fa10dc83f8a2e948338bc1e38e38947f28fc5fe865b192a14a420880c51a1e0f548334a3f947e031c6874a3f8a52104483383c51c92391c2b090bf1bca03248138c9494770f14289843a85ff07440e982ff026d188e2148622945f03146874a238a023eaa508c609141f184402b4997808617ca4bac25d220d25ae00b8f9291b30974881458f88a211346bb44cd8c1213322c1cf7b00c63b4a23bc12f0302073a21bc437010511b67dc80f6886b09646374421894a14540cb858286c725dc4c98295144507561b18200825b122423b848f14dd020e041843522160a02041c1d5026a10d423683e907ca020c09688d90bca10847489132884316542c7842091b316242c284219366141c201c3950c5d04b620181d5025a11b42388083082204bc22d8135086a104c03a8421218225dc2e885490a9e3ee408585e5062625d42c5859d12d60e4c0dd81c11d42082446c83c7193e32946518627132d2366521893714320cec4c48a3f1416079c17283288843100c0ea812d08da11c4208812f08b610d446c897708424104140497794ce25dc51d849514b925de23e847f148124d600b801f0115236622890cb089a36342b08934884340e40ea810b1f72153c2a484350106100c096846d08e21044097845b084223640dc896b12eb25d45328a6314d626445088a59147a0edc0f384f51bdd25d64bb847d09de262451f8a0b148a25d4521497794b6263c5308a0f14be13c44bac1e70c6e381a4b5c96b12ee11f44ba41b9872606e249acd771aae236e1e390be91b303147674421826a17942c2810b1f721044097845b08260f947bd8063089206ec0e0826b06360dc446c88db00ae10847058e411bc63ea47214421889a146c4e9440381060754097846d145e41047bd81950376070420884130806108449a8e6f1afe39c46df825d0ed924d6201841308221084049845b163605842298935052a23ea58dcd811aea35546c18b5f1b0928be2088413080610848598b35163628ba59ac0c519e12c6e13185351e1a03146664421995232bc6538c4f195631cc2518c4b0c12114c58d408383aa04b4097843508da104420983e908060f9404182130ab2)))) (q (q (ReplayFast.packedGroup 6 0x125432085a71dbe1d4c4868767018113c61868137010a0d641a4835b09e207dc05182bf92760eac49f89451256250c24a82bf0c261c2476f44f1826e02843cf808506ae0a8447680c91202097460d84f1073e08aa09bc2f90b7204da480cb6d04ba2b4a47fc0c9018a241c5d348f9971e031c4838c3a91ef23d450184c1140123d626284c313f907de53681f6826f1e7c042835706b20d241ad82f9039a07041ea813701e20aec43c80a7104223b4148855b105520861c0882111ea258c4af89671da62592410c9c1137626dc76989be87030e0447b882113c123de26284c313a523d647a8139121a244c4878ed3122923d65e880c918c523ce148882b91e620ac26184bf11f523ce4ca899f0982240a478c97911de23cc32088f091e725ec14689a891e325f414689aa91df34cc0628cb691db2d8c659825718e923ae1238c6c9057264447f4821898227621ffc3ff21150ff61fe83f700611e7e0e6879e8f83269c1d589a28f3f02141ac835b09c24194042835906b61384473835700961e7c112c22504011e7e042835906b6138407982a1073e40bc750476f832e2d1a3b5c22f09e33d3c6da437588a611446df432f889a114c6a34315862a056c0ab8c58862b32dc0a98d8e861f031467042c18a36145465e42b7989e42d465341f980da02ea0fbc955128212fc4a5408585f23b14042410186fa0c3a072c075026d0306198882a810b02140e685bf038e2084310841109be12b430f408590420c5471c8e4d071203040e382f903ee07e40e6830d010a24bc47889571282254c4a584f10ed60402042c30d039a071c0608e4d071238e418a8821056e021449980e511ea38fc4a642bf927e19044a142b78b4216b44a14085861a073415b812f010903964ae82c1128902161868085057e071c41081cd09c207dc11f80c11c9a0e247248e39062a0be408e82a9058616740728e310f3e23b44ae82c194e6253c080895881cb371c6578d871cea033c01d80e519310ade15f8ea31c9a071c41084e101820e247248e39056e1e7c4768958856f071c41084e1018239341c48e491c721e7c24588ed129d07de18a8e4901820afc0e38e390f821dbc14481f68203122c31d810083ef07dc410831501820afc0e38e391c921f0471d85ad1c9a0e241ba88eb05820cbc15b81cd121d0ade48a89170c6a13c424582b68f830c343e08915122e244c31a8056861b0be42dc42c1920a0a342ac88f883ef0afc0e380c11c9238e418a88ef03ee153c48f8911050e156448041f790420be40fb891f051224420fbc2c103ee0c343e0cf6511a10c3648a890d122e2424482891311f216a431a830d0e9e1f02477c2bf038e030471c831510420be47178e3b0b860b0c0e69111125a3ee4197848b11ee390470f432f9262256419789128edf2464491832f12091dae2d185a912b10ade48a891712260adc3b585da857f071c3b78415031a0afa3b7c621018239341c48e491c720c5441081cd038e1dbc7dc879f11da2564245894e91db3ee4476891d129a123c49c828d0ab623fa476c48b097e23cc4ad89210c6e13c46998f351d0d1e7e7dc893f1236250c24a8937051a156c47d476f838e073441088ef125623b449f8945128e18dc278879f0ede1c8428f48ef838e07344778fb912a225644ae8923129e29cc31d80b51cf63cd469549519f7223dc4a8891d129a02d431a88b51a5523de25f8e7511eb190431b895a91df23dc47a88ef0c6e12fc73a4a73929e23d4278895c925b24b4723894e924323cc05a8920857f0afc1f4c04f015102167268389062a02141f481c70295051e4688243191102160e38e4d07120c540a583f1010a38f2080c5db0ed63842042c3151c9a0e2417c8879026e0be443c82c30b86051c00b8085015209b408040c1839a0302536ca730982130c5364a7394c6131453940c19c9a0e2472483151bae054415f909502a2438c4108d43028e052c314801f07e203047688c7f02ca05846f44c7f98fe30b40b18c3498ff31fc6278c591892113428d8efc98ff058c02b80b3192231fc28b84511df93b467688c511962329c65b8c851876114428c8efd84e627f2768c0c5199e057c6864dd79c9a05441c48e49062a21e40978dd71dfa413c78180c9018e3b4461d4f0397a22e3c0ac8bfa9dfb04bc8278efd1e06056c0648bca9e072e240638ed118693bf60b2815d1706031c7688c2e93232644262899e9da7122c3208e749baf054441084e11da612b46eb4ed38b7e187a726c2f90745392617c90de95ab2b540648aa284330e1c10c91048f4f1ec43d3801c9c8f0cbc4874e418c76257271fc63512a138c64958931091624b23d3c7a709161eb26a1c15121c6260a080c879028e040415f420183b608025bbc3e707ee137a4c1ce311306350c0b08b76930738c44c14e3d839a10ea71dc90d12560cbc4a2493b926e24ec25f89389c3f39d470f8caf049a0e0271cc5d307164412718ce311c7231140ae8c509c73055477e4e3182be350a499c92d126218ec4994e2f92aa24bc1978910933b131426188968973031c5c743158382071c18a8385097226743f944b987e20fdc1f484b8920f01b4483431585f20e141618585062938360628cce9bd3031466445ed818e2e521c0c90f122a12fc486430d8bda1b1c78e830d04ea0e026f3c3c71ca23efc43a4de5806e) (q (ReplayFast.packedGroup 6 0x51604280c105a60b5413f907f085202fc16a82d305960b5c0d0814481b3021416982d504fe41fc2c985970ad2030404e82cb05ae104464a84af080e03640a2ca8d01922af206cc0c1010a0b4c16a827f085202fc2c985970ad202742088c9501b212a47a185290942065474c801320fe0a841538145038203dc2c5859905ae155c22f8335159a1d2c5894145854a0a840a2836b04d615442ad8202828b0a8c150826d06422a5c0648ac881b312bc254819505460a840c484d3030606f4136896f159202cc5918b11081e1db2060c085013a165c2c982d505a6104c13f85691d3232540098f23010a10a416982d504fe02fc74c801320d605142c98599035a12ea053c41b1ff1021606080a70a8e03645848b0503e62a1c1868085061107ce0f9830881b30b542cb85450a8e14fc05380d91f1607cc0fb80c515b107de0fb8279084615842bd87390e5a03146018ac081b3151c29f80a7018e2abc5538279084615842bd80c50e722a04396808518062a42060c0c101b22a1c1868b0516120b54169828522da2bd40fd90771f522bba0fdcb051616164c2c582d305960e8c30f81fb15ed0366060833301820b541698285018e2abc55380d9018a2a0454990771f522a42199c279018e2aba06ccaa71562164c2c582d305962a5c1d1861f03f5030606080d886132bbc7d48af481b3029c2cb858b0a7a0f542c582cb0bca157a060d085014e07cc06082d30b26162c165854f0c5e0e8c30f80d884cf083419440d983be0b54169828522da0a8c15080d904ce27d44f489ed13e20cac3154267852a25fc199898481b3261c14a89f28183029c0f9804b228614cc16a82d305960b5c13383d501b2023c06080c515b2456c203812f1d5a2b3455d872f01e30f1c8a340c1960a2ad4078803f06123af2053c54d0aa615642ad80a7045e030455780c7161103062a685530ab2156c053822f018241dc1868a87018a2a02186c0c9018e2ad2060c30d05aa0b4c14285930b160b2c1d1861f01810c3655380c7160903060608a8715622a5c13c81fb8736182c4f940c1818e2c2c57b839b0c1645b44f940a785aa0b2c119908505aa087c1698285014e030416985930c5e03640fb81fb160a158485f8309878e2bea0fdc279018a2b9456c8c030a6a1cd45038a050d6218f414b41f795c2031458440a785aa0b2c11982d305ae40740fb8b7516f62cfc29a80a7030a2d320fbc2d5059608cc80e8151008e07dc5778b2f04f2413c52c8b5b161a2c7c7738b3883ef0b5416985930c5e087c14281f722da07ec8278b1483f70a8c15084070ac2403429a8735140e27bc50289eb0d620ba414b831f0c7a25a20fbc2d5059608cc83e901d217240742c580db0b3211840c282d505a60a148b682690f8226820f9c04b217903c62b285611685036656580c515f1030656080c515dd029e2c9858b05a60b2c15182a1063a182c1d1861f1466284c18f8a16810b013c85e40318a0a0e5c08b86310b2211ca00ec0c1010a0d5c1ac82f9003a41dc05380f10cfd00760608553003a4194042839f038200c40e6835706b20d6c0f981f701b107ce042835b06b20d5c0e6801d006207041cf906503e607de479838083e723fc88280c9153d036656981f6806300740e6808506b20d6c83284e0803b0734060808506b20d6c17c82a1073e04bc33f801d09c200c48178f6e806313842e1845f074e12ac22284e307da3f5a00ec12f08b60ffc15082f9010a0d241ac81c1073e04bc060867f03e607ec18681cd06ae428400e803120f60d6c4158993061100c62eb90a51ede00c4458862901b10ffe06082f9025e19fc0fd907b010a0d5c850839f039a0d641ad82a105220e0422e8ad31ede0ffa22ec08506b60d641ab830d039a03140e090a105220e0406082f9025e19fc0fd907b1ef623c4580821907ff0f540454309994e03147bd8d22803b41ec1ac835b003a116c3d387ef0e1e0274148830911dd0ff60fd81f30b860a847eb83ff07fa0afe3008f3c826f0bc424785e08183030409b9064844b404c1404137810a0d5c06088e7026e03cc2e2879f057e089488242bf873e0212112c58d08b907de47c9104826f012c11240c189e203c4042835706b2029c2dc8137057603041a4835b03ee176c0e6839f07024414186829105121484415821311ea0afa2edcadd0a6a2b0a0fbc08506b60d642dc81cd03ed16e627880850f3e03c41ab8359014e0aec1a4835b039a070409788791f7223b4410452185220a244158521070e084c882452191ee248a278c521018202141ab835906b60be40e6839f09e235cc1c081f70ad6091c14882891892456c4158453042628022d6c25711d513c6042852101821e7c2d685b920ee13c22dcc247190916b604281cd018204dc3cf835706b20d241ad8d731f72329c86089c50b722752290c0c10f3e02141ab835906b6073429083811ae632ca290c39f06ae0d641ad8d7315ba32cc62a910508a60a44144882b042623dc48d44f184ae091c6ee40c1839a02141ac835706b613c41c0830d026e0d242d689cb13ce27544de89e513be244432085a9091e030429087210ed116b6042835906ae0d6c2788381061a04dc1a4831d0c2627244da89c5139e27342f585ad0c82122c30a87670ea6176a309c08506b20d5c1ad84f1061a0d241d585b98702274c4ec89b713ae) (ReplayFast.packedGroup 6 0x99413688148c3b0fdc1f3802d1a66335c674852906fe1d722eec7a510a20cc443d406980d2019423745af9fda127a2c5c9c9138e11fc4e645898b124572165d09d059606a4788452182e60694314449381f643e407b439d880a357212cc25900ad0da60628f5e858f44a47c441dd86060772159c0e10c250a9641b864310690496179812506d10a8617385af03ce0acc15086bb058e194415243698b46124a182c2e701ba16ac19f8ee2839f11ec0838ef2804f288414a898d0d620e742c58a51004e0c1452a864314ae073c17bc5290c41073e510829313a20a544c686b1073a0e6c2c58a51004e0bdc506830311ba0c1452a85a50c86295c29086b50ea21aec3288369127a073c06e81231496288c2498a448a433c1c1588a4501ba1354493893c804f288414a898d051e27ec14989d10d620e742c58a510736084c2ee87510d6a15642a98a5514a6190c2d08a570c3a2834157882503be036c11986d906d224f429080268db3188432d826e8bbb288414a898d051e27ec14989d10d620e742c58a51073615642a98a550c86295c74b8a150bba283430ec36506cd177652985dd148a1354761861c8bbb16842f0849311ba07240e1893d12e604e4071844d08850e761ce86d90ea6288414a898d0ab2154c52a8a530b4217721ceca21051e27ec14a898d04260a4c4e8839d0d630bbc2ac8a54873b0e748478a14873b0ddc1ce831d063e0c94506836714ad009e52284d5004d088e1068222868712a42714169868605a434786cc8593173c164870508d118ae52d862e8c2b35240788c6282d705a4078816a856f0adc2a0c0f10a81066e09c819a84cf079c03f82668c270b9c3a645f1898a35222f2c0e301be1df22edc5af03ce0ca22ebc5a51e0116e617a8357074516b6094801c8b17191c14a8a550ab2263229cc56501321b0432e4393812e101c87b437380b6047c04043718a2e1dba120c37111b232241208c7886e323642d6430f819e3bda184c3f120e101365ec8bd502a203c45d8804d17a205945e5840d01260e4c0628b9b06e2144c2938309061d0dc65478a8d17ae44d42b0872b1c6a2f4c0d6890703a607441cf8764861f18242068fc9098e1c4c287830e861311345e741dd84260c22026c04d178e1044294825503ba44443018bd5224a0f142c541dd809a2f542258bc7081234543728bc717aa14d483a8bc8809b2f540ee8bcb04b214a4204841101260dcc02684df17a612841b8437397aa07745e582590a5200fc20484110126112c1b9912d0c062f5c866872f0dc2043c7fa83c520cd0dce25084a917a60dc65eb841f1e6e182c5ec41dd97aa103c2088529012607745e4856506e244b488887c707e212842258bd3007e0dcc36e89291fe90dce360841f17ad0dc65ea8bc90aca14a4301835f1dba2f6439586ff021e074c0d68bd717a609d479341dd951e2a3406a83710b36077429c89a486e30aec896837306e212b41cf831a8a2312b42f884e4872709445e4430f9dba2f22155c1a70555054e39c8f2681e30584078815301922f4428883d5164e2c94187907f1ef60e4c0e181a7200514461ea830f0107419c041907e81e303240a980f10a222f3a2c5d067021d14461ea84110a52419c44f40f18b16103c0a980c90076054407880c5173614a420890670a222f4c5eb83c517b214641e78bcd08a23ebc23387070dba047437d916703a103c62c5841102a614a40a8829f07aa419c7a183f1225a03c40628ce681e3180c207832d018a1cbc0788cdc8b330f1c7d74597878e164e23385190c4e118a2c6c4a12259162e06280c902a614a467280d917a915fe28c90ba8af329dc53c8643146115066bf815b1a8d148607182b08a0b0bd417e820283d70aa40f544f18b7a1162269c4a30c123f3225dc0cf094a114c7d686dd0dc63a7c33b8eb920b112c62f88f288957083c2bc854083370df478f819b0d2e1b321e0c6271e4e15fc1f0853f09ee11941e0445d8946107c80b430d89460c3222ac0cf1bc9111625a814887ff102c3048ee51b610fb61ea81fa86d717ac08040d581aa01440c782bb08aa03fa1acc4270962100219ac04b0e190cce2b2824f1eb50c8601f815b094a411a186c095226d00ae15d805100550c261c990ac85af16ac19b82ae85ab16dc36b42cb8966141a152c07f02410a8e2d0849b0bc1046608c88e8854316bc0f38a0904450a161f083db0a2a113426341fb83f6019c032900083f7022404582291d41030628c80c083ef135422c41f38132159c20d86fc828b3e8c5af40c1879645a2053c1c50175021605380850182095c1238b2c818303040538085047e2cf456c841304a623440c280ac8183029c8b88084814f029c04280c104ba07ca060c085047e0b5416982cb054a0b5c15081450aa603041024145810a08fc16a82d305960a9416b82a103fa0306027916f15b1029e042823f009608bc8a14085810a03040538ad9028a07ce0648aa6828b0b5416982cb05ae3dec03190411e4a06542048b2916e21db47bc83d502850366214907f07aa020c21d40a7810a0b4c16a827f20fe03042148ea7017e065406c81f3028a07dc05380c91539029e04282d305aa09fc83f80a701922a4a053c4a502b6021416982d504fe41fc0648aaf014e2a620fbc09703e62b845658ad10836129479b860915c907ce207840b15a1))) (q (ReplayFast.packedGroup 6 0x213c424883f076e12ec4214735872a3d22387c02307de239405d470d8b6e1162384c0c307ee0f9c00d83a7005a1edc27286430f660b547dc85b70e0b03dc22f46ff8b7a0e9c22f46fd8a4e1af236cc3e7003602a2353c63b1031141606183e7005e006c1f7865907160e8c21d85510a0a09a2281c5030d7919c606183e7003602a479081cb0c42196632c8671117618d445b46718c76190446946599196233c31b88b2814f008c1f780a68c930a44406462987520e9474841e5a2be078c0f28846866f0cdc447461d8c3a234c31f88b68c3b191431c88ba8a17142c4658647116d18663fa863f20661ffa2f1c0b1033907de2de81f68abb233c31c88ca8aab0e5c141451f818621ec43b86350c8221fc472886e8a17190c32288b289df1e2c321878089db0b3c76244bb89fe11aa23cc5d30bde3cf216bc2e305ad11ce446888f0c6a2242152c2a51059115e22b87fc886b10d446344578fd6190c3fd4435918a190c43943ed90ce2234321888e866f01fc3c6424d8aa210ea0f0c3e7003602ac1ae80a883b31de43cc80dd100d057e2e2845e81df07642b38a5e81b33ee407e40c38186036430e81e108a211340af80ef196e31640c1847283c3030c06c861d195e057e064815e81b30e9406c8e5b018603bc441889703c2093444e83370ab61fc219bc3a5074e0bc42f187590e42147c274846b112613bc27687d1067a228a126c02f003615747dc85550fe22104101889903ce37ea0f0c0d9074a03bc72d88830186155c384415f874a036472d80c301de00bc00d8c1702be220c384855d1f7215543f88841040622640f38be882bf036460b80ef2232114423981831789030e07780d9074e0e94294852708d6030c6069119182e439c61240c3874a0364294852702be396c1d3846b01de006c01680c3037e070c07c843507da224c441878500f21fc42ae889d090e39d465781611b0d030e01183ef074a02ec0f08ca5018634820f0c02307de02ec0f0824d196d078601183ef01760e9c1d2846b03c21a9c69541e1889a224c2338cbd018634e20afc52901de036482783a51cb60fb436c40ef82be03bc0f08cae85970614835425982aa12ea126c0c31a65057e22580d9074e057c22d84590b8216f42e282cb0142006c016847882bf03bc5b38b6907f20fdc1f3802907de14a40af818914ca18a20afc3a501b203bc72d844b007e10241d686e70cce015c126815f014a099473f424d874a036472d844b007e10241d686e70cce054412c40ef889603641d381e101de0cdc22b81510312060c22f85c10b8a093222bc3f7066e44b40f080ef089603641d28409007e396c1d686e70cce115c30c864888af0e9406c8e5b08960784077803f08120eb4372850f066e18a422b83f70a1644b2324c05702be096612c80a48a17180c0428f3d16f20cb45be433783c203bc225801b074e00b422d84590b8216f42e2833708f33f1406c802307de11e432481c30a15192606c83e7005e006c01183ef0876156c10190e50382142e05d836888f3036402b815f04990cde06c82cb82a20604126c057005e006c1d28409007e396c1d686e70cce3dd4052823f04ca09341028de083c3006c8278f2108b503be06c83a5194a2e5c72d80ef03c232dc72286dd0dd2458c28580c71885078631480d9172e00e41d28e5b194a2b9c572844b07f20fdc1f3802907de14a4896845714ca187c66085ef1fea1b7437482cb22c503be06c8b9700720e94652805b1cb6112c017801b074e05440778175030631ac62c845f012e033c08f80e70b82171433886770c921b8c32c83b106e6087c0f0820318f903be0a880d9172e00e41d28ca500b6396c22583a708b6116465b80ef02de16dc2028e451bce31ac36e8cbd094a1ba42859047188626b4240847f0f1503661d383a501b21bfc294852708d61c3437e870508b611646528cbd08f203d42de84670302072c42188ab00ae0cdc435470d8dfe14a406c83e70036008c6578e750152413c52c84050392072c6c38dc701120f144cb46fd874e0e9437f852708d614a406c801b0dfa41ac23c8ca5197a0fb487346fd874e0e9437f852708d6036400d80230dfa07244498089010e1e142ae848711391c2644b849911391c16827865b08b512ee2028043097512661d383a5093211fc3c289b311251bfe1f383ef2055187622583f7206a187237ec451089a1bf432d818318b11bf665b861da09e0fb206cc3e707de036481543ed944e11442268d8e81b3036400d80231e2d0d9e204911681b30fdc00d802d01b2015c1b3912d0a5211cc314812f01ee0d6c76d4367810a0d9c06c80570142006c0168479062a18a43588b53169e187458e83ec8db310e4441461d874e0e9423581611d0e398c73a861d21cd1ac60788d5088f3006c1d3802d025e422221ac6290d621ea42268a2686cf006c1d3802307de0e941ea8f43011602240a18559136618a43d987ab0f5211e451340d980360d9c06c84390b050d9e0af831d01420fdc00d8023005a10d4358812f04b203dc04388ef0f320d9c89646b18c521ea4239861d1b1d18a61fb83a708b6117c2de912c8c3b112c23984511ce911ce1fb83e7135d10d61d280c51a4210d4695415f82be05640b28473063a031430e447382b20c7405083a700460fbc1d290430176404c6de81a708e637446e38dd508ce) (q (ReplayFast.packedGroup 6 0x2a20bbc0e301c21edc0e4878c8207155c2a781031182082c180888f075645e445041038a9e082c0618637020622b47dc81cd0a9e211c21c888902da226400d8023005a1e2407e849101c2156404687f700fe2eea081c557018618dc1058301020605dc1069179112d08361058fb9039a05b418088410f0a00bc00d8023074a15648a487f1011a079c03f913882ef221c0b688828207030c31b820b0602172c1d383a50756221c2a4855911161fb41068fb9107e0a6417281e7041e221423790a50a02040c3c187cf02ee0e0c755420f818618dc1d588870b4e17a421e828b041e07343c1428b8a56172c394858109560a6414d882f107e214c1a490de841f1a040e7420b8c4a03cc06187c103eb05b4434854f02bf10e443881098756219a079c0c3073203cc31286390f82157421c816d0a9e223c45083ab118103ce07988d30186057c285839911960bbc0fa88c10f3e232c1d383a507562284103874f0eb61c0c47287df1fe6218c08484bb115504262e48483021241cc06183a9074a08242a28435041e0edc152846909d20c4a103c5a1074a0a8c2f0878d09062dbc45541f58416030c1cc815f01e6234c2a384350a16232c17781f50aa6115c10383ed072a100c31988e50bf613a427f87df10c622ac1bd829b09060edc08482c88417030c1cc815f0aa6115c14582a4840f083410584350c520a920fac15f018610e4285415f8a9e057a0b6c01b074e00b416a85b722f20af417d870482bf03cc4698549118e23041d483a70ab2155c3fe888f075622842db88cd10c60b543c682ed00fe057c7dc884c82bf083418f85da81eb16dc07a40f381860ea41d2864501e6057c0b681f50f5e187474984030a9e22bc2c285fb115a156442c87f5064a0bac1068557110e0be416a878700fe176c42280f585f603d4161875d058907d60b680f302be0b5c2a784390c520b8c3ac83950806239431985850bce17ec27486d70ab2081c0fa837b06361fc444d878511262154175820d020e1214183431b87561fdc45e8789114e216c175820d020e11ec183c3b705360b22103c7ed110622243c1888510a6222c175820d0b52041c2e7843d05360ddc10342e39122230c1d588a285af0e9c2db82bd0e12116215ec3a709ae1c320fac7d707561f420b6c0f302be0a3c2ac82950fcd057e06186430f66057c42f855d072217ec7e981730635057e061839902be13bc06181c90a15057e14d83990186190c285855d03ea057c3ed837b05da04140b686bf04ef082406183a9074a151421a820f041a0a9439a845683eb030c1d483a50b9a173c21a88a90a8a13fc16c863282db030c321815f0fb604141bd855d0d2605b4189828109d2178a0b6c399051e0a920afc0c3037e142a079c0c30c86006c01681510676057c06d81f50a16157428180f301ee3f1407c82bd10be0ddc0b688e50fb505b61d3813902d212f422c40f382a2030c0fa850b0aba140c1cc80db0676190c1d281c30fb60b5c1bd80f316de212c0b688a905320b8c3a6885f0b9e042435985fb0d7a194c348840309d2067413b82a485af036c19d8151003600b407f889d057a131442f8377027205a20fac151003600b40fa82d51f7203fa0fac151003600b4236416d81b60cec0a8801b005a212c07b82e30e9a1acc363836b0651057e0fa82d7060e030c321845b02da057c425416d8186142c2ae83990676190c1d383a505320b8c3a686b302da13bc5b788a908be173c2c28403054a0de414584570a9a10d42ce820f0ca505b619d82e30e9a1aec34786510186190c285845b097a15741d3816d08be40c4454810701920482183c1510186142c2ae864307ee0f9c272889d098a1b6462880c50e1e333a16bc1f505ae3ee40a887a708b60cec06185490ab2153c18386090c0e1314420889b0fe22264171874d0a56079c29b86b8860f0f9c00d80a918a10be644b854f075622b216bc1f502a21e9c22d83a505ae2674262815b114615242ab85030eb2226c4418d45076e224a16bc1510f4e03245de801b00463c6a0fac2d71f72030c32183990a16057c183889d01be13bc0fa85c3117e0eac3cf41f585f215740a8839907520e9c4668fe1058a0dbc0fa829508ad0c1e1d385c508c1057e0a883f707ce0e9c0af42d786760544061864307320fdc1f383a7074a0c1c25e84e309ca1e9c2ae884b05320b8c2d580dd09de2dbc454845f0b9e16142e08403117e0a941bc828b08ae153421a820f0b3a194c359876105ae14d430b85eb1fe2217a2cec1090653070c3ed4307867605440618645005e006c1d287670fde116c2f283070b3a140c3ac84390dae0ca42da85592292152426281571126226442088830fe2226c0f383b71b31167642280e3112d0ca62f283a508721b5c2ce85b50ab21524194845101c61d4c7294329874a226442088830fe2226c171911b03ce083403a83288fdf190c42580e308b622722f2c5e5108203743c2476788b61d9a3e0c61d10fe21ec31b886e8f4f0fdc1f383a709ca16dc22f479f88720fb23b2c7651ec50af61d483a7062e0af4466450387ee00b40a68503029115762ae86430c7a234a0afc15f09c91db62e985ef010a3cf23b4c5bd074e11623b3c8a301c6213a3b2c765117618f445947658c8e18fc467475d805e006c2a7855903a91d661d383a509751d4e1d383a5108a) (ReplayFast.packedGroup 6 0x99a053c02901e6023443f80310eb221ac0538529039205b400d802d01b205b443481c90f0211ec2d480c31f7220f417381cf01c219f46bf86b50c1a3c1a053c08d01e600c40b68869005221fc3ac886b07ee0f9c00d802307de00b43d284e5098a029c7dc81c3107a03fc05d80a90201029e3d28869003600b43c080f901be11ec6bf408d806200a41fb83e7003600b4180808d02da072c0e680a709ca03e405a8103228a0372081c3e7003602a40b683f709ca00a47dc88a30f72213c262810181c6040a06ec39f063a072c016816d039a0fdc0e28149014e0c042e880230eb2046c17082091dea04047dc80dc820305b47dc87c90efe20ec42a87a110ae041423d830481bb00b400d80f907ee052406e87c50efa1e74420813901be17c206ec29b005a006c07c83e7015204042f28103098a1e143e8889305ce0414309837d01b9040e7068c5082030a6c3d487930ee21eac1be82e7020a0acc06ec5cf1d5502d60e5802d0036073407c83e701520fdc0e28149130622e43dc408d80620f9c1f78557087500c6061808d0c8200a4079803110fe21bc37e80f30062147c079803110a2030c046864110de1f3405a81c90f02041417980c301e6172406e867b02020fb424d879a8203030c320843910dd0376082837d053600a4079887f04ee194a05ac02d07ee053c07987cd10a217ac3d285dd020204e436586cd0d6e1a3c0b584bd098a21a405a878103c620f422d82e901b61d3205ac37d053600a4079887f04ee0ce2018c0c3011a190401183ef006202d432c87af037a02ec140883305120a3440c87f506ba238a05ac02903961b3c3dc403181860234320802907ee00b40a880b50242037432c8845067e00c40a4812681bb0e140a883f7005a07140a48103039a054400d802d024203dc0e280a707ce02a436788270f1e213c05180dd185a1f84413878f06820bcc082810682430e1417a8206820f1e3c42780dd0c261aec06386510241040e1a587f2816b030c0468641005202d442c86cf10c902d6016815107ee05340818331053602342e480290186041c32c81c5039a1f843c7837d02720dac17981050d9a1b2432586970412066405a864d1071041e19880c3011a190401183ef071616e40918845006202ec0b48281106500c617483a5038200c43c388a5020e121c2eb416987ce006c0a880a90faa074409c80b5033630bc097810e82470cc41f3801b02a202a41d3802d074a07140e680a701ee0a040b4819b0f8a1dcc17480dd0c261aec328812309761f4a0cdc139016a30bc0788cc482d3054400d802d01ee1f0c3bd88290272037462280c51989040e198829b0186023432085c90052040c40c8827038a07341c587bf0ef20df409c836b05e6041436586cd0d7e1a5c104819904fe02d44014103805a05441fb814d018600a408182890cb220e4053827d05221ffa081c3e70036054405480a30512030c046864100460a440b481cd014e040c09c8c2f018e3c545c1416990661cd43fa4103838a029c14087c2811b00a40798877119e0e2c04685b9103e008c1448835044a0c4a046c84b01e621dc01488cf011a0c7419588e310be1fec2fd8403051a20d2046c0f310ee00a4467884b011a16ac1f383ef020605a43c582e70c260abc06e81df0f66066c47187fb03ce093445f419b83c20d74120881e82d322cc07988770052233c1fb83e7003600b40e081c70fb605243d984e30152130c093885f06fa04e430a80db02d1049e1c58ef4820703cc43b8029119e0e2c1fb802d0d661b1c081878b0382071c3ed81490f660dac77a885e820700a446783a50206041408387db006222a2081c6bb0ca203cc43b8029119e212c04688b30716040c17383a50242049c06d80e101ba120444e87b31152116c788818905a20e8a081c07900f61fec2ad888c811b07140e581cd0fb61ecc3c5833f05ce03743a686b30d8e0dac37e885e805303cc061862502061964014863510ee023442581c5039a072c3ed878b0f66041417380dd067e1d3435d8651024201ec21c888c82ef207c14387fa811b040c07980c3005218d443b86250cb2030c31a83f7005a07140e681cb0fb605243c587b3020a023442f838506921fca046c5e9074e0e94198819b09d213d423588a88053030c08186250cb210e410588a101e621ec0bb80c30206189432c8473075623040e581cd0f6e170c45082f5003600a4011802d0f1a03e406f8eeb20f619fc1a487fd011a0ff419b8a8a841718940618103010a03cc43d81770b8a082c32c843908e6078c3c688950f6e0bd41fc83f707ce006c01183a30b720d2441180ab01121804051807b150a3cf2105c3f907ee0b741c282be840f0d241d141e3874e1cda0bbc103119603cc43d80c30c4a196442682e90b4a05dc45081e30a9a231c2a9855b118211cc103874f0ea21c9c35a84ab106e17540e6831d03961e3415880dd0f6d078e08180c30c4a19640f184390ffa157c314828d106d078e0bb88a1020603cc43d80c30c4a196400d83a7005a170422f845909ae073407b417782ee151c46083ab0a96223a0bbc0c30206189432c81770aa623041d58439111d05de463884d0186040c31286590ffa10e4239807d0206232c2d281370ea21ad43ab869d05d203cc43d80c30c4a19641f3801b0446077c0f1882302ee0ac418e826f0396))))) (q (q (q (ReplayFast.packedGroup 6 0x3b8205ac0c3003a00a405a828f0ab21d9481988330c8e20d2071c2950ffd037e14a87f080f701ec06140a7875214f203dc07b003a00a406f8765124e40cc053880d051220b2053c029003a1d94819824d0c8e029a06fc559005201ec05a8927003a19243f540b5851e0a5430c87e6815300fc85840a38bb2028a053c293103d01ee00e81d7003a00a400d802d014e16f42d985bf01861d9407f80a9016a1e944348877107a1304245807a816b191c8198226815300743b2802910de40cc11240a78052030c08580a3803a00a43b68764811b17442e9876480f7038c6bf401d87ce006c07980a9014609b404680a301e600b41fb8385029a0f9c00d80a900f600a400e81cd003600b429487690f5203e44c1401d811a030c0178385070e0e2c1c4802307de112416d83e7003603cc054807b03a2007405382d503de15442ad8205016a09043538826814702341c4838500460fbc22482d305ba0f9c00d80f3015201ec01483a9074e0d6c1af859b0335023601480df06be0d341ad83e7003603cc054807b074e008c1f781c50146070405d808d033713c4053c02d07ee053400d87a90fa203fc42a8811033620c413e82910fe102361f780230146070405d8029069a00bc1af80f3005a0fdc0a6835b07ce006c05483a9074e0e9430d84df16de142422f81ef025e02142a8855b0502166c101808d014e2b54590819715e5028e014835f06b60f9c00d80f3015201ec1d483a7005a03dc05185bd08c2079c120853d03b2206c1038535162e2c542cd41e78052006c1ad835f005e08142a981fc814700b400d80f70f5220442f280a303c331241238c54838b00b41fb814d003607340e281e101ee1ea43e888551022179478240df87ce006c07980a900f600a41fb802d01be0e8c0e282f503ee05240f087a90a52260a06fc07b03ce225c06f88a307460c04061863b1139079e0f380f3074607de00d802d1ed5079e37f802883c316f400d83a7005a073426a80f708c1072e0148125874e07da079c0290186072c1b0807b01e616f42d98897113a18ec451903311c620c414687f081e700a40618085039601ec23c80f3024a225c451863b06a22272092c3a709b61182079c02906c2049203dc02900f60d6c77d80f3024b060c31040f3805201ec77d844b003600b4141407b83ce0834014801b089600b40f080ff01e62ddc1f380a900f60fdc09290691305049610f83f7005e006c016834d06be05340fe81251a810836014801b089600b40f080ff01e62ddc1f380a907ee114c0f385e501c607043e28149130618541a681391075079e014844b01e607845bb807b0c420d7c0f341e1838e00a41b0801b037a0784790862083c30784106845107de008c05d807b043e006c04390aa841b0fbc01180bb00f6087c00d8087041a03240638c2c841b2e640628b8083c3006c016844b038e03f2079c1cb089600a4079802905ee00a403d835f024a07340f0420787520e9c5868b0f0b35079e148879883c3087c017801b03fa112c01680ff07ce02a4011808703c21e74776877083c3087c017801b03fa17945d98c4700f2028c3bc4125843e00bc00d81fd075202342dd853c81e73bec00d802d0396073407c407b80f6154c03d81e7089600a4092835b01e50496042802908f2156417e802f003600b41d1812505b60784102801d1dd603e40e5855b03df0f9c1f7843a83cf00a42ac802f003616ec2df80df01e6049410281e18ce209b2092c2fd07460fbc01183e7003631bc84f855b1c7903ce014802f003607841af82050482156c40d83ab101d037e0bb802880f700a403d81770ffd01ee06180f30fea10e401887fb00521fb40f78795091e07340e287750f7601ec06f8105024900c62a7843900621fda079c63b0ff6153c3fb855700630eac3f6402981e608343698527041a00c401487fd051a20dc079838b0522208c2dc884d08060fdc1f383ef116e10ec2ab8551119623040f38287063a0d743a284e31d86081a143c50501e50a0e2d680f884ef00fc7e1426784b2370a08bc46f022e1432126c83305122062113c28f1069089614788328053156c07983e7006200a4469838b12e218ca107cb33017903ce079803110f50836018802911a5049e0ae812684170fec1f9412184ca0482084c163021108261ca827e840f122c24c41e98816134a0f2c3a706b1078e2058332839f102c6d840838b06020a080c03b020104de2d181368333104402a417787160a0a018c603006105b62028f8e826304c4877416b8076445209fce9f027d05a604c8924824f1a841ee4123880a411a090c03b2245046e01d910e8213102c82b4107881643ca081c407200d0406132912681eb101c80640e1880e089a06cc2570d3502d60bb8834814f1eec3df82870f8502360f287f70fd207a43f2407f8a9e155c07a80e110e100c607983f707ce00c404680a710de037405a84e31f7201fa05ac0f3011a00c42a78871016a03d406c40e1821221a205ac0f300620234053886f01ba20f405a807e81bb153c43882d501b321a41d5855710cd01fe41e801b005a1e0403f886901fa12fc24680e11afd01fe2a78871074e16dc2ab84610ab2219c06d87eb00fe0a8205ac0f3011a00c4053854f10e2169c014887f0a9221cc1fb83e709ba06240ba82d50aae0c5c3c0855910ce214417387eb0656) (q (ReplayFast.packedGroup 6 0xf54294829f0eaa0c240758027030601240978edb225a2b7c4b585df01ed03ae61c8c37187a164c621402787aa14a43aa829f0cb6009c64d8ca5193e189c28c827913f20c4c5284027812a0f543aa865b004e32ac6548caf04f215842038f270e721cec3a190d50dda19b44d684f320dd009e1ea8529010a3d0c1fa83090eaa0a7c208865b01d608bc0258db515be3d0475780f500ce01948a481f50312137c896902f1dde07ec17e8027062201f40e981b906de09ec14a898083eb1f7443081750376071c10185770a6614ec0fa8451008625dc1d884db08be1b742c886e90c5a392c1418cbc81d714a418487551e8610441c480eb0312137c2258f090716119c15f8a470a323302075c3890fba05d40758c53057e3152075c04508a20e2c5af82bf0dd62344633867301d50e2e1698cb8871331dc75f8c7d08ce14642314387884619a439c80b90e8e06543128e4e870b1554283437b8cb63c840278be486df0dbc64340558a46104421384a9213a141c0d48f1108de01542c48fd886f3116c51e40eb855a03aa1bbced701d50dce655865b1ce105ee20a84af02f50dbe3138c8c86d7116c531436184c2114c0b1832086bb113c8b24359889a127a1a8c24718b505ee0bd84e2869b0d7c136434b89460a821a4cbc702da2eca098c0bb002604c21a2c53f14b90d061218567066d0cfe5a08b828677025c04c8bc881e712bc0bc80f282b3056402643399faa2e0c0aa8b80866f0264253904a8667388c1858dca866315940b6432b989e3ed4630405583120152194c11f1486119c2d74005800a40b207cd0a3085601bc7f4809d04fe0b3c10d83c3116203e2192c62714b90c8e0598c2117a60a645f743218c22101429a8d1506421b941f0905e864310148298d14863f0f1c78c422b8e2e197485b4087809608ac043431b888213720a3c749168a051a18cc14308b50c5e18881fa862b182c7164307880e0f5c533430582c2182464c811b0cc60f8489842a5825e0a9400f8f9e86031c5c39590ce85fb0e841cf82e085f70a0448d42f98cea125c07342f7889a0f8a17ac3c704b10bc62528da485df12942518db685db033c75942eb807a095405242e780c60f4c7f490e885cb1bc4336906e85c700046f342dd889a0e7216bc53521923452169c56100390b462258603218a3452164c4191ffe290a0a2c1450b310b16202844d16be0f1c7d242c38ac2114400e42bf878e3442142c05d012a10641e38b5f00623efc142407380de10ac7538f7d21c201ca15ecfe51a59088e1118454856722c407f87f901ed0abe33c84ce854b04bc0fe429b854a0a6c62b42a581e232d40ab8c68854735bc31685f901c509d604b84a704e90a8604c8275883e159c13a82a082a7159c13a8ea502a50a863798f26816b058464c8ebb01690a76211819709f61c7c05c414b82e6052a14dcd8d02b6353a0fbc25b03ed02d620280b4840f2174103408d8816023214cc40b212105b604b816c84bf102412f41cb881a072a145c3cb05150a4e20f83c0851700dc1b94287881a0c820e4c1c9011d0a0e0138283144a421a141ca51149e18d4526427d8072010c01f8b8084ef0c543588c6a83a307443c881d680f70e5c03d425f807e3c3a129c579144a29d431c8a2c826716f47f14129880a299c38880b481a3014415d81810252034206ec183025e012c25780d301ae0dfc09980dc849b03c41918cc8847b102413b416f881a12940ad84e68257012c09786a502de12dc0d1812a845b39147d18a42844f453438a834481eb03d4238407f834201fa112c44d0245088e7e38f9c841b43046538453189d081e5db8165177908160ad804c83fb0aec0c088e083ef182c7a84137853a04da0facc45032e314a0f7c55b030200aa0f3c44708d503ae067815501d5076625680e2839705948a641c582e23f020d8c25704a623420cdc2712151053e254842d01c5044e089814e82bf17342e783b881e7034c1bf80f2826f0a6c11e401b80361442092c01b0c55046600d84b081f3006c12f40f580360462079c01b14c1038e00d840081bf41e46d640dd84563e0a061c27301c102d622984c8814f17fc18c40a383623dc421681f91f4102360b2822c80ff05bc43c407d80fa01fc516847d145501fe24a8483145101f650f8a1d08fe286a03dc01b1eba296c3184079807603c4052403189463dca017d0512196360a016c03f1d3900a66a688d102ba362a011c4072199007668a8ec701e9006e00d801d0046156403d82950061008e0118079003a00a444e802f0aa60a543fd4029804601e400e80c30c7a00a401682e2805300a47778527003501ee01180df003900be44683ab117d00b601485bb0aa6021423c80e3003b006c00e8029005a16f443485bb02bd00b600d8439003a006c0148867005a1fac2a9802e805b0074433807b10e6006c0fa88770052087c178807d0abe029c0ef82230d3e1d6c09b802c80f7007400d80290a8e00be017887080f310e400d402f875600b609288688047072c00dc0c3003a02d403d802907520e9c04680850b36006c3b285ef08f240cc77f85bd105a21c443483ab10ce0a342ad87ea803700a42d9801b003a02d4051887700f60fdc1f384df05aa075a00dc01d016a00a42ac87eb01ba1e0403c801b0046021c2a7887100f600bc01684db00fe21a441e820301fa) (ReplayFast.packedGroup 6 0x35e058814d01420074187844d209e2d6c06b83c5018e0a745e08bd514de146c614429da09e108c2b082d3053a41dc1a4429d853a2f2c0838bb0853b15842118095094a05b414e8bb686232f0412c8bd485f7061417d42ff8816324c3088d0e81af413c29381a5096a05c406b82fe829b02c40a6430f816205341ea8b5a80cb109c032430181a23b0217ec037201503d620380f485cb102c1ae426184c20c82161c41915590a1620282848583101418f4031883200c214ec40b21a50a0e2b08c8a829b03140a6419782b6097a0a6c0c10846007425e8279029a149c202844d018e2e4c1408b87032e116c7da8b83094a0c043048b96832f27f428d8b96829b09e400e84bd0096149c213822f07aa2b7c7578f410876452409784372182116c4fb89fd092a27fa099c40d0505037e0d284b501bd03d621180950ac20532060c0f5018a00740608133089a031c0cb4133803a09e421182c1080a113402282d31972128c1628169190208ec84284650a7e0c9466040c184f2108c63b84a30a2a031c5c28ebf018208ec14e9084818303043778c7081df09ec07740f581ea04cc062801d089a031c5c2819785a62e4a099c3d5018a109c293843b086e0c2413c801d089a04cc1698cc10a3627e44fe819722a2116a099cc7d18f2146c30489fd140604cc19f42bf837624fa14ec46506890a0e0b0905483a3435c38541c799722e4c72286dd1ada32220cccca502f6316206fd05b01be14320bdc405028905368578d14823313441ec84ca80d314a40c18411009204bc1ea8edb0112454c18484d900d2235a089ccfd178903d625e80c5002d03ae132902c81bf3fcc0894027878e431a00ec017003a009c06f804f212a41dc52c81511a1a34bc6808ce10ac2101c18586d11a65037e0138d23209e33cc76782d31a5d009e06f804f20ee3b3452c823f01d603d4211904f04f2046401380c718362fec5e88bed183215842038336804f2d6c1e280c718362fec5f68c1f08a2010c01340eb809e296483b90950846413c51f83d5045e3d0456f8b5b1d5e07240e38111229203ac71b8e711c3236fc7378279080e0d02075c45b06c5037e06f80eb01eb031c60740eb81be413c08c80eb01be031c1618c1a81bf413c209901d147e0f548b9815116b605341ea8b5b082645cc51f904f01be35dc6c48d4901ea363a06fc3d5209e40740c280df16b6104c8b98a3f01d6116c0bd81991cbe372c74580f584f2017407a4199857e163c169417b8166397422882ad078e282a075c0eb018e2f82075d04f082640741ea917302a22d6c075414d9afe394c737830f1b7d04660638bbc81eb146414e40eb9aae37f46ce8279019e1a140638ded147e2f8200ec017187600740759151097103ae6538cb309720f3c2f990c105a631d200ec0171876007464e8ca7097232cc0758561025e2b7c46d8c7481d70f5425c401d802e30ec25c801707aa32746538c3b04f200741178db52182116c03383c713ee262458c80b9852a286200eccb30ac231d4106801c80cb148c0cc81190685009e3058384802f009c1e28065082a196c0c38529209e2d6c8358f991e860c2400b8741225a16f443e87dd029a0d7c0754065804e019461c80b916fe0f2c5fe8c36817330e414f83c7186d0196013806517fa02e45c683c9193502e61e683c71715019604a83c5053e1d5413c806519520dcc64d8caf0ac2101c79387390e861cb486a866d1806129c8378c7318c20654117893520c1019614f83c50a5209e404283091e861d54211841100aa065c0e880c1045e012c6da8adf1e823abc029806700ca04bc088914901ea04b40c4897709c640bc301861b05fa117c0e98595032a151405c855f0cd219ac299872d0e3a05ea0e8c29f032e15841e28529061210440e8818909be112c00e41d1878a0a0c0c1812f011e08c40e84283832e0f1c16984511899065e1e38ca082f715bc2be824706dd03d6096811d0fba05d41e38c4d0086317c07a8c8e81830f1c6384055878e327a013c02700aa0302075c1d301d6075a02ac18700aa2ff484a904f02f6065c1728221218e334c69a8d1d1a4e0a0c52142e5998e33dc6788cf519de0e1c5214197973a431c5d5417b818e09e40c380551f3208fc8358033002e2ff484a904f0a520c440cb901902f63e142fa83551e51065e1c48c2118262f546048e4b032e0b92188cbb306f62f8c5ef8bdd08a20c421c4c423012a15842038eb7192e1b74301858d0d810e1e7d181b9880e40ea075d1210fb23b2a060c02701d606e45bf8c3f070e30f461c8039030614a42088bfd186e290c37586df1fea112c26f84a10182310a1c3c18300a90e1620390d11fe906e60758027018e06e219fc3850a1109f65388cc083732e340c18bfd171601545c88e4b0de219b413c906f032a065c19f405597fa12a40bb805481d7009c5fe81b904fa30e46168c37006e047c22880eb187a290c37586df1fea30fa075cc2d187211445fe84a901d6292402a8c3f02ee3fd40a88ed88623447c725427d818e06e65fe8b7f171a2e0413c827d08a206e45fe8b8b00ba109c5c98ff50dbe0e1a141c6f101220a2a0bbc529225a15540bb81d283eb025c2538561080e0b2207ac0cf02aa03d45b241b9971a2e045c58b9117261144725827d223d03d67e3873e81d71494254817501ae069417f40278cb6))) (q (ReplayFast.packedGroup 6 0x25406280030162007465640d78416030c28340c78b2212cc06181170a0d030e25985f701c5025606380c3012a104c001840501ae370c52c81710256013c0568e771bf208fc2518e1b084603ba06bc0950006031c20280c3209e12f40178d8308b6108c05884a502ae033c70d827b1ad60bec4684095812a031e00180df0186413c1638413000645cc1ea8dc51d022d6c1b88e78812b030c00180c7012a41dc165804717d63ea45ef409581ae064c06384230816030c25e8003012a2fe483e823f028a3cda0c9c0c30006129425180c70826064a06bc0c30826000c649872b018e07ac06b8279094a128c0c9c19322e604ac60842798846025408141eb99261cac06385610846030c2058413000602540278a5903d6064c252829921ae2fac51f8e1283272f3c1a08dc081af102c06184130006025406b8bdf21ae45cc2528d9a81bf031c60a40d797be28fc6f540c38006031406180d70006031465684231956158404a80df18e6040c12b8535094a3ba419540df818a000c65680d70a4e0f5413c8cab195e1824213843b086e158425e804b045e0cd419b8eaf01be313c22d820d056e0c1c48d853303aa064a06bc003018a32b46558561081632a4186872b018e2e341ea8caf01ae15b489a82af18e5087e2b08f268213128c2028561021107ae04a8e3482133fac08441c58a6a299a095c17120c6071206ec0dd025503f6024812f12d6023c07e821f03d50b1e0018d84858b00ec0b08fb0855f08fc11791411b690a7676b8454846f129c164408d811a03aa0f2c4671291062e2d88ea905d505164f18a0f1ce9036e2b287171191030e0638b8c80f3104c0c5405d880a3cfa02acbd90c162f2a01ac40f00f1000e0018055018600d4744833f209e365c2098047147e45cc1658e6b1ba60bd446840358186000c02a805d01b600d41e283cd16b6308c28a906d058900d602e80db006a113402a80c7080e2fcc16b8be6806b413c02a804f20ee296401a8055028a09640638bd6828b01540638c0081b701540638c1c80bb01540238a59209e28fc02e83c5078e2d6c6dd8e611afa0a74733405d808e3a6c11f906b02a228fc8278a590596015402e8d8d006b00d46b88d4f0532359202ec40700aa010c7d786e50dba1b8c32786e90cee3ae406d81450c2209641728f611b7636a402e8ffb001e11d20a2c0551c6636cc707841d0661036e02a8e431c4a08dc6e640c38006015432d833f030e196c84a80c700aa2f9c0618bf2802316542b481e48007031402a8ae3197e101c0a28cb5058e036c65183c7000632ec2138527055e0042163c0550bd9036e65a8cbf22a2421462b82c7066a151c6618c7b0a3614d406d42c7a2a2149c19a82c6828b01540638b95028a01a462b414580aa32fc1918ca3018e2e542088407028a32ec1a0c3d512e10cfe0638c26866f04bc17b432588a23632157c44d197e04bc17b8cc318f6182428d804504ae0aba008c055196a0f1c02e841d18ae010c2cc86dd0dc61ba433b89ad08ca416c634829b16a9000e1e3805d080e015400880028647015414f85ec860b07fc18042c7996a32fc65d8cc318ae430463d81150e2207a2162c055012a30746138c2b1846102c226860922750abe29a857507c20e72053c5fd014e038a139c44f055e115211bc273046d000e0a28002811b3aec04640db81b6113c1b542858c123d120fec6090a360b1a0b3c25d0609000e2268407012a128c16282851bce00c42108b5f08ce000c308860f0c0a059c2b186eb087e1a3c37c4087825e01440c080d1057607f48ba80fb0926007c19385bd010e0e7c1c784768643060481f42ef8e26143c7c44261813e12bc0714251889a0b5a0e6c40705ad071e12e825b171104b609689768333148c2548f2f21390356208818f01aa166c3e340c18d8203020bdc251007e1c5c824416988163f3a0a6c60b1d3903d61ba8d4881af14d42b640c18dba105a05cce451ada1b7202ac0d70846025405880550142007422684050172030407a909502a205348088567018e2fc20a6c0c7184103d606080b901620154050801d01ea031c251840508462f940b48bf081eb030405c80b100aa028400e904f0826035c6108d911c06391437286e30c9e19dc22a8dcf02e202b411f8f531c51030605c80b100aa028400e8405089a108c04a85610182128c28a90111c6a03d480b81510dba182484a8e4517d1030605c80b100aa028400e80d708460304027907714b2031c19140c1817202c402a80a1003a113406b80c705a62f8a05cc0b100aa028400e8405089a413c20980d708460254023901d22e60b2c0a880b911a2030472890110e16159c3748b5f147e385a060cd911b9e09641e38a3f1cc902e680e8151080a113421180950ac240440598261029a12946cf8d4b066a0bbc1e3810680ab031418f80b900aa035c0e340b9818a0c7c02a80b10182035c65c83d5066a2b7c650812f02f6315202ac0c500aa0c7c22684070ac2035c21180950172128c28a8e35202e1b743048e45172d02e60638b9080ab101c2b080b10182035c04a804b063e12f422683d5066a08bc56f8f411d5e04bc088914908b625dc28981cd00aa117430480c50331015625e845b089a031402a80b913110c7e05880c500390c3e22782fe85ef0f5456f429d8a2a1dba0a6c405084602542b0861105ed) (q (ReplayFast.packedGroup 6 0x435406b42e385be01ac107424d84e203820dbc0070ec5036631781b701b107fe1268515085207fc13d42c38192002214ec0c908710936214842703fe0cfa11dc00d068107fe21385170852146c1a441e388320a620d9c30b03c506b62148907017e19340e9410983ae0d7c27040d9872a02fa038c0b118390186827838480bf026c04e8008801b104c0848171015a08fc52c804f0256413c038840b00c206b4191805f0802088406c8535083e128c00680b6835b29640278413025601c4229812700e2114c52c804f0816018416983ab07623e0436e8e450751049e16982aa821304240388061209e049c1bd83a7089a0b4a093c45305a60eac1f081190751042683b807100c204241dd83f5209e0fec1ae8119853a06e2084c07100c2324c395872f0dc2042409383ed1c8a10fa084c30d1c8a0c1a038c0a10039018682783d516b6196c22d806100ea02c4205901d02a228fc023856108c62964038834507ce107c04b901080e3106c1e38881202210040b683dc80c301d432d80b1082628fc02383c106f60d248b982cb083610fc1ae80970211017e82783a6801304641d0806108420e5c03883d700120dd41e3844d00be0f541cf851b0a4e0cdc1bc411980c210841cb807107ae00241ba83c707460ddc02d803907260fcc2938427074601c41eb841b00c210841bb840b1f6a416c220846508a63e9a038c07108ca0b8c1cb82c3074209341ba839f00c2108472286e31d7200e422683770816146c14287070942129408f83f3202a1102038c3cf05c610941d1806108420ddc205805f035a0e4411d83bd0742007c0388039073e18241268375072e1134722851b01de1b94371839d047e143c75c84a5225604641f9853302a211147a781b303fd0936030842107460e5c722824d0db90b8e1cb83cd07420b0e19a805e849b35b41c341eb880a0d2a00cc61b0031037612d860b07360d1c89f405f80be0f5c17d83a306ee009c1cb405f80c2108417d805f06ee0e7c30483a104ae44941e6839680c312f400e83a280bf0bec8a883a3072e0074220844f07460b4c1bb400983d6111c06e800788ce10641e3844d0a2a128c20286dd0dc61ba437d87011d7221d41dc82c309ee12741ac84c7000e002402f8061070617a42cf82f31f7a1bdc362852d0b01037611683a1078e113428a812308ce10642518405097a0eb47d6804508820bec06e808707e605741ec40dd835a0e446f180dd032a0bec27c804520121c62091c4a305c6048a0edc1db041d053e04e814e807b00f485b41e38aca078c2528bfe8007000c126424980060922231c0031d9d11860018ae888b3000c575445780062c1a22ac0031605111e0018ab68883000c616443f8006337a21ec00319d110e60018baa886f000c5d64435800634ba0cec0030339108e0018d1c8843000c61d441d8006335a201c00319a510060018cd087fb000c66243fb800633221fcc0031a3d0fde0018d1287eb000c66d43f3800630ba1f7c00319cd0fb60018b9a87cf000c66e43e1800633621eec00319c50f660018c3487af000c61b43d38006332a1e1c00317450f060018d16877f000c5d343bb80062e821dbc00315110ec60018cea8757000c5ce43a9800633c21d3c003198d0e960018af08197000c06543a3800631021d0c00316fd0e7e0018c42872f000c61c439180062ae21c7c00319c90e2e0018d228713000c6994387800630ca1c2c00319a90dee0018ccc86ef000c61f4375800630f21b9c0031a6d0dc60018d3e86df000c682436b800634a21b1c0031a610d760018d0a86ab000c6844349800634921a2c0031a350d0e0018ba88683000c69a433f800634e2198c0031a410cae0018d3a8647000c5cc431f8006341a186c003173d0c1e0018cfe85f7000c61842f7800633e217ac00319ed0b9e0018cfa85cb000c67742d18006349a163c0031a790ade0018d02855f000c5d742ad80062e92155c00319e909ee0018d2a84f3000c543425180062bf2105c00315d907ae0018ab2835b000c55a419b80062bea09dcd6d209104b6096858a81bf09b44b040c588160942002c68b0d12193c3318005207902c600180c5181e2e9c0588c0500de41748228c1917a2129c001841f018a2e9c7d98271183615841e783bf0a7e15ec39e871b2126146460f40b18006031460d80b10ac22e9c20d80df0016014c74c9013208a09c460c8bd1094e101c52f8bec81bf000c20d83b5018a303c60d8ba72236037c375873910ea0eec60c8465035a3cd40cd872481bf000c0628c1b080e02c45d3865f0d461b7c2cc8bbd209e2e3c049803f205a43542508fb717a204ec81b8bec81af1c6439c84fd1b26087a062c0d7018a037a0c9c4391495037e7bd83d516d63d9c6c58f25034e0b9c738845b20a23a0c238890b1cbd035e0018d2f018b000c1ea80c501ae30ec0018d2304ba2c0457f83d501be33cc0258db5066a0bdc19b81fb003e346408e8ccf1d9e0f1c7e88b611a1a2d4c67040df8006348c16980271d9e454468c40d794d641fc7bd83d5086e419c0e18085011e0aac5ab8b5d004e2cda062c0a1008e020c00e40b1847e097412b8b8f1d9a2f82020c2ad00820ddc68a409581ae038a001c095018a02c4001865b01bd045e29a85291e860c243a082d1225903be0118ec71fe9025604a80031ce6031604a831e8163) (ReplayFast.packedGroup 6 0x91412e8bf080030f1c0038001058102a62c28586813f0f3c88040318d1a07ca000c001006101ce0398b8a8137091409d4087813a10a40714083868e03a40018083010e2f945ed8be717c62f1c253840705422fa2043c34701d20cec8278413000641dc6ba83e91d9a013c032807102a208fc7e480870816026c6008bb701662fdc0e8905481373f2404d8bb1061e2f5a04dc09b18462fcc0f18c0a81370bfc22781b31769021e5e088d117e22f541768c2680cb303c609806517f1020e0418087013e10e421485291e5a000c20a809b00f7304c6108429079e302415e8c2900f633f4613409f85e610e2043c347010e0bcc0414087878a101c75b90c70dca0ae45f94083a09e020c043809f08720c8c205830d0143114c16b409fa09e104c21480e9013e2f045ea88d1030a22d40ca868314762d1a04fc00301d2413c12b809f176e2f2c059815700ae14d41ff409f81d210a482782cb030a004c45a80bd0a6a0654138809f17b21b6c5e2409f8a6a095c7cb80e10e5e2ed437081c4810f020c60d83bf17f610a41658bed0026093405e408380e2020c5f88083209e0d845da4083a09e020c21c83610645020e209831d03be09a405681711d36004c82784291d3202ec13881bf20ce0f14070831080cb2fac0328b8d02ca099430880a880cb0ab421486110816096c5f590cf0e5604fc0748bce805b091415b4003969600b404180091f6a149c0018065013e0b1c2018453097a0b4422d851b127e05cc53488d08107104c0954065805a3ed40018b4b00ca102c1c2837108a6059a032c03f04ba000c2b08f130a4e12d421381a50a1a3ed40018b4b1fe60194290811b07f500b60018b4b005a0e3c205808707da10fc226808307de10f400482d302ce0f8419b83fc810f2d2c03a8083021e0022041cb4b001a0fba016cb4b005a413c00480c9169600b4827800901060974001815b094a025c043803f205a19741568b4b0006413c004840d22a20f0486b836a810f2d2c016904f0012020c12e800302b61034252803f089a40b412f816f04c6198c1e3851b1d72133c308808722a20aba043c3c306aa0a941724083969600b4041808708720b448a883c70845021e1e682d081072d2c001802d209e00240ad84bd0106413c004825f168a095406482f5010e10e2016c52700062d2c016840308a6010c0ab80cf014200245ad83c51f5a096434186e311a2065433b81851eda039a050cb4b005a100c001845305a20284143851b058d02865a5802d0006100c064843905a2010c22983c708460cd416382f50a3609540b7402d969600b405082c300062d2c006811906d502865a5802d06f62d2c001840b094a113472286e31d720a1420e402d80062d2c050832307aa2d6c1c2841d00121584304815b04ba00b2050c0a10006113c0678157081612945a584e90086031c0048b5b078a3ebc34186dd0dc63a7c33b814101ce0df408286950cde032a063c043089e033c0ab825d02de097c81684970cc219d416240a18006102c5a582ad08a60f5413d8b5b02ce002204fc0031696056c0b0838f1f6a100a032c0571fe6052a02fc03920a63e1a012c4a504e5000e001821b1696000c0048015886a00341b14003969612a4292800300be002481a8415030e138c2de8f99084e413c032835f03a606bc0928ed50a0d000e063829d01420974001818904da00544058ef1051e200200ac189037a13b484e820911c6200414687e280072d2c14e825d0eaa109c063809f002a009425485251df20284274912d046a16f42ab8177069a205c3cb881d01e204e4001861f09da17bc84e87cb035206bc88280f682731ed44048797063a0d6c40282e90b4a0ac422186bb02721c843de851d03821dda0bbc755018e155c254912d0c062d2c14e825d013e14940bb803b01e23a743d687a30f621594323831e82ef1d5406385250aae12a45a5819902ee21b20ccc3691db61072082c1050339004620884270952004404a40c78822149421384a9012a2ff4008c0c70022066414a846e853b2d2c3aa83d505390a5616d862e843703245a581c981620d8a0ccc4270eaa0f3c0cc41758b120c6a0a4c03907923e9a088c60901b5041e10d855e81071134168407d8a2a0892013ce7b020e39a40418e07004e309403e8d9504420a2c32a86df1cf6020c703807d1b2a04547464107804e30945fe81111d0d020e7478027184a01f46ca833f010632f420990971d1a015c0278e690792041c6ba8e86809f013c09ac09d00e5020e09a80279d1a0cfc03e8d95004e39a41e88a3f010632f4025825d1c0e14d4786829f1d0d009e19f8a6b1c0e39ec0138e8e80fb0cfc03e8c2507aa3d9a09ac0c91849044619f806f1cf641143af8dd1032a088c6ca807da09e3d6200ec425084e00740888431011d0076212842904f6109c19f83f107ca05240e4851303fe0e2400e8431011e24d409a812f083a0b1c12e8561081e05ac21e906102ea0704758829500f907262148331086210a413d8427067e119c21983c7148d0526214833104f6109c19f846707e20b544cc842f011e24d40e4812f0386407447e841d029203c400442d588520cc413d8427067e119c1ea808f1316122424a898f05aa266a06bc40701ad0d1e21c800d086d0ce619c8fd517110bee5a9827e82272eec5dc811317850bce2148f4281af)))) (q (q (ReplayFast.packedGroup 6 0x140a0803f001e444c0754031800e10e42b280830012097420780030686013401883bf082214a480f910907da180c2b9872b221a2ff41e14031800e10e415785650106002412e800306863e243988eb903d211341564007800e01fc01d400780e601542068003040a3f240038aab1fd22a8c54a8a9b083205ea003c055000600c45f78bc9000e14545f5400797e201540398007099a2fd2018c07300aa08142068007000600c401a8c2117aa23441858227185100d6018807300aa081401a807300aa10340038093007e02340524035806a0192018c05500063f240398205081a00ec214804d030200f402c805105760acc07f80fb003e0334153844901763a647a48301032a070c07c8533006201c460a8c0b0a2a0792038c41f00aa000c7e48073081a001c04980b680632f546138c09006204f202cc07300aa103402c8be50316309a02cc07300b215940398055081a024c332865d0cc6193c7de90db1d72073c03890a717cd01c61388fb3181900f60398055040a000c610807b17c600f4038866480f7000c5e98aa10076060402a8fc900e608142068429009a014415d80ff003e033422480bb1d32065407c8c23027a00c46034071800630840398055081a0ae202cc03f216d015601a8070807700d40398007000600ec6108c1b1782128c05a8517185100ee01a8071007601cc20480070006058464c86631d7201545f7905517d50156039803b000e32643318eb90cba058422984090126159402a8e35039e30aa02ac00302ce309201dc003177e00d45de84a3176a01cc01f840900b22f0c20f822a806b00d401d8bc1184e1044214809d009a000c2948183035a137c00d9029019500ee01a841100e610a4026803b00aa2fcc5e1803f01822f9c02880e100f614cc06d90b702b230040f782f281b701540268429082200d45e1803b00e600fc0608be700a203845eb80031846103c32e910d013e302a060c53500f50156039803f0076103c208800701260134001852900aa2ff40c49025083e106c603407b80e6001c75e83c505e500ee2b0906c806b10440398007013a000c04180350c4614a417980d1032a01ec03980f10076001c207902d0cca19742878e9f01823e6c5eb8bc9083e14e2068c529085202fc0fc81ad1a5a08240c480de806b188c0018c2100e6103c6088007006a19843708faf17fa4472039c083172e020c0398b8117262e1c2b282470132000c5c880d1171e102c3048f890e561cc47de8eb917163ce40378157208a2e0a068c04d01062e4c068807317022e1c29482f322120f145c68603080e43447d740d1810601cc5c08b87172e0344311808317122e040018b9117262e0c19c84a7019e0c2c0a08f4d03ed03460418b8917262e5c305824700062e445c7840b0946058c28b8f2b01b501ce0018083172201342148b8701a201cc5c7841101c22e0c2538b93080e2e5c1508b9481c30d4c079407381062e1c5c980031722102c5c680d10aca026453f8a83013a03140008073170903460418b9300a22e147d48b9480fb128c03e408d880a000c332865d0a1e436c64980b280cb000c0418071184630045ca84a302ca00fc046851500c9032e0018c210a5230a45fe8c0903ce33f460940558c46032c204841108520274001856117fa0af415180550166009c0ac814c80ab158404985290822013420f902502a2060c74e811302d60152065c00301062e4c5c88b891706025c25380cb0c162e5a065c08317262e5420381c721e90306208804d0942129c5eb832d0c0614a426e404d81820344065844b0006104401f840901ce097407b841704be1b7429480e10c4601340828c2320da4432082c4170dba102404980ef21ae180c250836681c3032c068844b01ce097407b8529082e1b74204803f082203040018343086e1584077910d0c06038207bc0c1078e0ab41e282f30195039e60980c10006308420c8439085202740688409007e032c208844b08ce0f1c7d380530a520bcc03d80ba8183039c6048c0b0ac2000c603841f01a2103c1e180930196112c31182f3179a0f1425380c081cf0f3c84180ca81c32cac1f640d1810603445c640d7832633f2068c0830012032c17980d1079e2e2a068c00301062e4400480cb0c462e0c2538097172a020c004842900062e445c980d7172d0166038820502a203441038429208a068400f806d00b1032e038844b0006020c20280cb184e308c5ca803f04ba038405286631d723e3460a40e1886e020c5ca807102c2081403f8bc2819701c404180cb172610e422d80e10006032c610841f00e2128c0418b93007e2aa45528439080a112c60985151f1a06dc112870b18120f1451740cb88b6032c2b080030106039c5c8841f001201c4001808317221014225807f1706025c8088b8c81cf032c2b0844b00e2000c01f825d018e3a743048c24819701c4001808308b6032c5c8834301c301fc10240d1810600240b083228197107c03884a308960b4c202808301960edc13c80090756024c01f825d1e26081405b83bb01a614cc0688b530609032e20f85610196020c0388405089601fc5c18f950e1607a45cb407f885201fc82281a11fb9032e214815100e2081403f9045034245dc036806b017e04c41c6832705c1031e251841f0ac2103c049803f00ba436c1f186670dba02942b583b2800f) (q (ReplayFast.packedGroup 6 0x3ee20382b881f3102c14240db897a00ba00dc01b00d101ae03582188113018c044408b80c6022a06cc0db16b1030e06d8b30808b092c0228565218502a6054900f08bd00ae028807b04060aec136401b8186036200cc1830036444401580190c3d03de19e8313016d01961e4845100c9019e1b68fb900cd01fe0018d80800f01fc00340d181a2001a06cc0d9000d027e04f800681e7083c0034087810e001a078c2f3000d013e0a780068023013c003400980120042061c009018503ae15e8006814f002405340e9826a001a00dc0090035039e822800681c7188c00340e1821a001a06fc9c3000d036e7f4800681af22d400340d381d2001a066d067000d032e8498006818f04fc00340c18e66001a05fcf2d000d02f605e800680db01b4003406b80d6001a05dc00901c5018e0318006816f02fc00340b58176001a057ce99000d02960d080068147069c00340a18356001a04ec429000d01be0378006813705144f18e7e812b3cc41108c7b18ee007463e4093800e11247a48107041d01ee03d8006811b001c10189b103b5020e00382cf056a26c4107407b84023d3c107407385c6001a038c00700da084c74c406980120a8a033c25300ce190431d86471471019e033863f0c8a29ea033ca350c6e28da030c0271cc6436c736402991a200a40b181551b95015e04b823680ab443487e8ca2806b057401a404d8816044201ac24f036500c6003856100de10ac5204025801218c42fb81d8803b189c1e5846701ad00561928e72801f028c003400d800e00240da87550a46104421684a9079e02540ba846e80130274003c015000e0e2c168801d0012003c006804904a2066c1b580250782106c1ea8003069200c421f84af02f20dfc0fd4031812600342538103066e0ea2012c015000e0e2c14f800e803b00741c54015802a0034034800f801e00560068031000e0052007c00d000a0324007401d831a003200bd0d903d9001e0038009209e0032003c017004a001c12e840d001a00741d48535006a10fc0ad82eb166a08f4332844b078a1a6407e4035801a1a9422582d7060d007601a800304ba007402682e505560e9410581b6809b1134006812f009212f429a8d1504c61b940a8816500c2143c8ba80d31bc61a946768f970346067c1938b491f060c8402b4035a2a20032012c007066e003200bc00d05a2115422b8003068206dc2119151000d005603a81c8801b000c00b8009002a100c0068384802b005c0048015080a0154021804d006a415403e870b079a0f1c0028a3f004a019a01ac0710069013611d8372802f001c00b804d002a10041c2841d225e100a00bc04d00aa005420083850126101400b8463082e1b7486d8402809b005402a801708b6118c03983c707aa0584202804d094614547c68b1b02521c4c385823f04aa0a24299871d0df61dac1ea82f705ca0a4c173404d878e0d1419a804c80e70f540b0803f00fa3eec1488255131208bc1554015802e0052038c15102c240740044055802e015400ac1c9002a0b0a02ac34900aa0dea033c40509460cac1fc84190e2e0dba02ac36b05a2114c006800902c2031a011c3c5004500f6206809a805b09740b44025801a108a011c51303fe10ea00bc02d002e00940018529000e0f5414f8023070a0dcc1b583f906e2114423383c70a32291c7848a3c80470f542948309082210ec14f8409007e000c2b0803d0c063bbc0118e9d0e561cbc0a886e10fba1d0408b83df08963c248178ff500aa10041a285990691015614f83d50a5243f403383c700aa0cc2033c3d5010a0ea421f804b062d00f62948409007e024c001841116560d9c89681510312029401e865d078e435c1a484a7087d009600180c9065614a41a0800505a20a7c1ea84230b2e0b1a00bc4bd0012009400b832a804b003432d8024805b08fc0168f99001100b612e802c80cb1464194401d803a08441ea8eae803b0074033822905020872030c15b00060f742308459036e0f9a02cc46711bd007600e84bd00b20f54033831880b30074033821507aa3d1c004854305be000c0a184711b6a1134026890b12ea0162026c04d06e50166226890b16360f4a00ec01d00ea08540e4806707aa3d1c2a1854900120f5403382df00063d0c29484711b6a1d040c4824904de04b200ec075042a072403383d51e8e00242a182d905be112c7888549000601a47a185290c66023c6da811d003a0fe41b9838506e20f1c23384090afd0076001801d009a015628c862714e229442418a76809b049c1a0403d86aa0f4c0808330806b00d40038008806b0094006800505a2391436e800d000608ec6b682b6804b00140038009006a0d8c1b58055007a00940c283f6804b0544195840b0c2200940b883ee807b00d41b18007001201340038009006a0d8c02a832b082602bc01e82f680ab001c0308008809b0fdc195841307d23b2417b8361070900f61b7803b8816028201ac36b00620e14002811f006e001c004832b1f3235d411f82f70442101c08a8535079a1b9c75a809121b100c6003904f0011003e0c68008800f0324002c007061a020c00380090872097400183430aca00c41dd8005077e0abc17781ca800b001c21c80830012159401883bb000a0c8c09082ae800b104400380310776020c004843904ba000c1a1804d0daa0fb40ac84a70616) (ReplayFast.packedGroup 6 0x3954062811900ce37ba005c407082605fc0698003001636247378dc91d0a010c22880cf0b3202c420d86e50dba1b8c08f864f0e2e19dc5a890368017104c0bf80030046002c03f803b1bee00d483b80b280171294209817f00060f1c226804500161b8c75c80f9004d008e2038565082605fc06980031a96370419781cd0b32367c37290770a1e3174059400b880e39142cc80671ab10006001809d01d6002420385650132004c0078029083200bc00584a31f7a017437a86dd0e161aa43768d1503d204dc01183c702be0002011c41302fe034c6e3856508260a640118d5520ee35a2011c16d00462afa005c02f0832104c0bf845b01a6002c6df84a70065002e20c840708ce242c1e3803700863ebc7d386e50016014c327823904e202ba01bc4070aca104c0bf80d31a92015c081402f8832101c2b28099082605fc069802f01ea129c37a86ed0066114452183c700ce01146ab4033880e02642b286c3082603ec6fa83e920ee05447ab8e36805f104c0bf84070aca0264229844d1f7a1cac7c48d868053004c209817f0052163c8aa40298012004c007802920ee104c0338039080e159404c8003005e3fd41e283cd019a026c7298e590a261172017c4070aca026437286dd0a1e01847c48315219d00a6004841302fe004c06984070aca02640e68d991aa637cc6f68deb083e055c8084013882605fc0018009013a003c6d781911e4235d429480bf01e22ff47cc80130066011c05183c5015e09c4035807101ca112c05481d701760e6425080290132101c0e68ff50dba1c5c01784191e7500be6f790d71c0900a67fa86e50dba1abc3748297044201dc6ed8ddf10ea3762004c009005201e46b18003059606140698e29008e035c6d381951c36088c7118bfd1c2e01947154029805200bc0a888d10012104c00180d31b5e05fc7148e23006e358a014c413008e01440554009801236bc014402f882602b484a826880530024209817f01a600a4001805911a201d46c58dcb1d060ccc25380cf1d2a1a1c33a802f05fa39c203ac009082605fc069805911a2027400780751a9a031c36e8e451b0501d6004841302fe034c014800300b2234401b8dcf1cee0f3412c4037806e01d41e683c9013e395a03ac07d04cd0166209804701560024028c06704d10026004804705950026028807920ee01641108d5b1bf237fc04f8df11c1201940048e0280b3014402c8079013a01d40408e711b16116c08f88d501c2039416582cf00f5020603a807920ee00e404e800f032241ac00980b5015e09c429480f117fa028c1e2806b01ca075c1cc82970d561ab435186df0cae0eb41ed8f911ab637e41458df080eb01e4209844b005e0644056906b002601c6057809d00e601ac07285290211016603c807100b200bc04e808080b301c403c809d00b2020422d4059a0ee01c403a8303013e01e404e805901030644835807b802603ca02cc09d1ce2000c6c58e5f1d0603ac08f805880a301e483b809d097a000c06d845b00f60b2c0c280d301ae004c0ca80a1015e0144110809f01d63d2447d898f0102047c0ab8dc28103360c6c884671af501ee04f807920ee00e40c280d301ae0654028822100f6360c6e18e5707921a0a03dc3cd1c8a1b9c048808100b635ec1118db880a3356c6fc82231b41003e007823f08263b340568051030a25b2028c00f047e104c0568051048606144684051801e08fc20980ad1d9a37840c281b0801f003c120804f8192019a026c5c714fa06dc06c400f848201340078cb3000632e40068c8901322b6c56b8cbf0ace35b400086dd1942391402580e8809b003404e80030a522ff4075800f197232842338cbf01ee09f2007c24700a20904033800f048e013402781e1080e40ec36e86e914862ff4640404f83c232140018c87009e08b408c8c8106a201bc073404f80ce0902026c247158e2b14007809d028e090411f804f190a013404540518006321a027cac7158a1044028804f01aa14bc29889a480a3063c15d8051158e2b1404e82b3190e01ec045c103011101ee2038039079a420436e86e9148601ea026c1470482013415d805100060acc643822d00f732041e780de809b06040a3400f81da00366578cab1906027c64d8cad0836091c0068ca703d6013465484a5001e3182015c051005601ec0f8808c80d70b3c166827e80cf012c08281030115008604e80630179006e7a4807a801b14a4208809d019a0f1408780391956101c1e7855b0aa2326c6568caf0036106c2b090c718e601ac057801300423d3c4d8823f0552019c0068c911952182c06e913f01de0544395844b1f2a0fac1308c6080cf07541b28357069e019a035ccab082214a406683c5195a431c639809d003632bc1e78c9b0aa2156c2038acf04e204440358217190600240158ca902a6128425380bb18c202a40be83ea80d703cc00980211e9e26c40ea908f06ca01ac0334111995e32b46558407001a3244654825b043e3ff489f410f882214a408180cc8113018c02480b5017a022c0ee800480eb01d4119400581120012045c08b0009023e0478004821b08c4002410784520012082c22f0009040e1ea8004820304bc0024047808e0012024c0490009012e025800480c7018c0024093812602f207fc40b03f9000620280008013148c00440fd878e048a02fc40500bd))) (q (q (ReplayFast.packedGroup 5 0x7608681070181006600080110026113468a86e31d72394400c82d300160a6c00dc1030009004e2268003002614d412b8d150dca143c7cb8026802b032400a401981a6039c00580628027000c0098d9f01a6039c63b80178192018a009c44d000602740098063016a065400b8d590086055c7ce8b470d06033c17c8686802f000c59d8085013a413c0448c77078a09740cb4013800604646ac904f001500460088013002b000400440138192004608180b1000a005403380b11c020734712400580920404002400b8192002600180390012002c00683cd0022128c28a82dd002632fc3048cc280270034004800b0022391436e86fb0a2a128c20f80b919020f3c0654011879a00e404e8011094e004c2038017218e158487e86dd1fea06e41d7844b0a66006c64e8c71189a104407885290ab6006200dcbfd006232da00bcca317fa32d2009cca117fa32ca008c01100de2ff40738c62802332740718c5e8017002464f806f17fa039c6588cb918ca009c2528609001a00e41e6851b05b900261da80090022002c00640119976106402d83b5013a1044078852900d2156c2a88cc3001a03ac65f851900ca119c203899918ae052404a844b003100261e4801101c6004c65c90c7001231da009c00d013a104403483b5002633040fa8c6a8023106c02d8017003632cc20385610022003200dc22d0019005e6588cb9001a027472283930dca319428780e7014a324c00f806d016e0bec0594013813a03ac00e800c8023119c02b814918c6001c106400b996a32ec1168ca28013013c04e841101c60024053800104da0a0c20380f10a52000c007800d00160ed4075801101a2119c20c80a11026276c01289dd09d61b0c164850f0042012c2b885330035004663280b3190e0c2c4dd89b90aae11fc4df400b8016027c64f400b880e027c6408c5f194a09d46514009813a01cc0008283080e03c41e280e30a5210440018bfd00ce155c2ad855101d6003401c808300560394391844b01520eb404386dd0942002464f805518bd00263748a4318ca32ec04b90d68003002400780130002002c00880470016104c0bf80d30046005a008c4130021008e0118d5f1bb6114c1698e1c8047391422686e50dc6143c75c80ff1b5604646b340178016104c0bf80d31ac2377470c8da30086114408a853500821b943738e0b0d3202441658047023e08841e680168017104c0bf80d300060fa483b800b00ce05440118d611c42386471380651c29008e508802309460bc2011cc4b1abe384c229805e802302ac16582688017000c0084001813e0024009841302fe034c001800f0002002c72e8d791b6e) (ReplayFast.packedGroup 3 0x2742028e771b060004251800d002e02d407381951b86003c3a54007800e413c006803f0016000c73b8e711c36370c0ad803d1cf9002e00580110002013c006401180160044000800c8023004400b80e6802302740088195002e02d2008c0110016097401f8013003240b432e8e9f003e14d46cd8f9d1aa9007e01f8011001609740098019205a19942878f0d005a361200cc00b0a81004e064801a8017004c000800b00cd004e00880130032000400580110002113400f8063004209c407384a30206001413b80f90e261c7410f829a803f027403180b500221454226808501fa030c081800508b6007404781c3057d)) (q (ReplayFast.packedGroup 2 0x3152002c00b000a03240588e88800b001c0058003010a027400685330192018c05a801100ce040c00e8005011e116c0dd81c3001e09ac049810b070100460268b72801b001c2268409007e0ecc3718eb9001a0324005800300c6039c6e7813300363532006c44d02b6003c59a4007801639c4003800b0006) (ReplayFast.packedGroup 1 0x101e2005408140018002001c0058003013a001465980091972018c28a80b501ce06546338b470036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23452 : (runProg 6 (evenMask 217) (s23452,get4 s23452 0) p23452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h80 h85 h88 h98 h104 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u116 (R u104 Z2891 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2897 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2902 104) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s23452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4314,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5557,Z932,Z932⟩,⟨(R u101 Z1904 101),(R Z6837 u119 119),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z3155,(R Z7555 u119 119),Z3155,Z3155⟩⟩,⟨⟨Z165,Z4553,Z165,Z165⟩,⟨(R (R (R Z1197 u85 85) u88 88) u119 119),Z5954,(R (R (R Z1197 u85 85) u88 88) u119 119),(R (R (R Z1197 u85 85) u88 88) u119 119)⟩,⟨Z2230,(R Z6962 u85 85),Z2230,Z2230⟩,⟨Z3439,(R (R (R Z7832 u108 108) u119 119) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z511,Z5082,Z511,Z511⟩,⟨(R u91 Z1427 91),Z6148,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2415,(R Z7101 u85 85),Z2415,Z2415⟩,Z3699⟩,⟨⟨(R u80 Z709 80),Z5330,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u27 Z1571 27),Z6714,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2929 57),(R Z7273 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4362,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),Z5716,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1973 37),(R Z6875 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z3208 u118 118) u128 128),(R Z7618 u85 85),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z247,Z4616,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6010,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z7006 u118 118),Z2276,Z2276⟩,Z3517⟩,⟨⟨(R Z586 u16 16),Z5112,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1502,Z6240,Z1502,Z1502⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z7144 u128 128),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩,Z3762⟩,⟨⟨(R u80 Z752 80),Z5421,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u80 Z1644 80),Z6737,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2948 57),(R Z7317 u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4436,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1096 24),Z5758,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u121 Z2093 121),(R Z6899 u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3276,(R Z7720 u118 118),Z3276,Z3276⟩⟩,⟨⟨Z352,Z4688,Z352,Z352⟩,⟨Z1355,Z6046,Z1355,Z1355⟩,⟨Z2342,(R (R Z7035 u118 118) u128 128),Z2342,Z2342⟩,Z3575⟩,⟨⟨Z643,Z5159,Z643,Z643⟩,⟨Z1520,(R (R Z6441 u85 85) u119 119),Z1520,Z1520⟩,⟨(R Z2616 u52 52),Z7174,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3824⟩,⟨⟨(R u80 Z809 80),Z5452,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1815,(R Z6761 u118 118),Z1815,Z1815⟩,⟨(R u121 Z2980 121),(R Z7378 u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4506,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,Z5795,Z1113,Z1113⟩,⟨(R Z2168 u98 98),(R Z6925 u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z3375,(R Z7785 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z475,Z5022,Z475,Z475⟩,⟨(R u91 Z1393 91),(R Z6094 u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z7062,Z2378,Z2378⟩,Z3635⟩,⟨⟨Z689,Z5214,Z689,Z689⟩,⟨Z1542,(R (R Z6642 u108 108) u118 118),Z1542,Z1542⟩,⟨(R u37 Z2703 37),(R Z7221 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3873⟩,⟨⟨Z887,Z5492,Z887,Z887⟩,⟨(R u37 Z1885 37),Z6800,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z3076 u52 52),(R (R Z7498 u85 85) u118 118),(R Z3076 u52 52),(R Z3076 u52 52)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z5587,Z936,Z936⟩,⟨(R u37 (R u34 Z1912 34) 37),(R Z6853 u118 118),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨Z3172,(R (R Z7565 u118 118) u128 128),Z3172,Z3172⟩⟩,⟨⟨(R Z189 u72 72),Z4568,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5960,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2234,(R (R Z6968 u85 85) u118 118),Z2234,Z2234⟩,⟨Z3446,(R (R Z7840 u118 118) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u27 Z531 27),Z5090,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1447,(R Z6162 u119 119),Z1447,Z1447⟩,⟨Z2430,Z7119,Z2430,Z2430⟩,Z3729⟩,⟨⟨(R u80 Z713 80),Z5373,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1585 91),Z6720,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2933 121),Z7278,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4372,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1025 116),Z5725,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R Z6882 u118 118) u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z3233,(R (R Z7624 u85 85) u118 118),Z3233,Z3233⟩⟩,⟨⟨(R Z295 u72 72),Z4640,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,(R Z6019 u118 118),Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R Z7017 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3525⟩,⟨⟨(R u80 Z592 80),Z5127,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1506,(R Z6282 u118 118),Z1506,Z1506⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z7156 u108 108) u119 119),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3792⟩,⟨⟨(R u80 Z757 80),Z5428,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6743,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2952 57),(R (R Z7330 u85 85) u119 119),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,Z5765,Z1101,Z1101⟩,⟨(R u121 Z2106 121),(R Z6904 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3317,(R Z7725 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4722,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u27 Z1377 27),Z6058,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2351,Z7042,Z2351,Z2351⟩,Z3591⟩,⟨⟨Z666,Z5165,Z666,Z666⟩,⟨Z1527,(R Z6522 u118 118),Z1527,Z1527⟩,⟨(R u120 (R u116 Z2678 116) 120),Z7182,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3840⟩,⟨⟨(R u80 Z816 80),Z5466,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u34 Z1822 34),(R Z6766 u85 85),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7383,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4520,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u118 118),Z5800,(R (R (R Z1143 u85 85) u88 88) u118 118),(R (R (R Z1143 u85 85) u88 88) u118 118)⟩,⟨Z2195,(R Z6930 u119 119),Z2195,Z2195⟩,⟨Z3384,(R Z7790 u128 128),Z3384,Z3384⟩⟩,⟨⟨Z483,Z5039,Z483,Z483⟩,⟨(R u27 Z1398 27),Z6105,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R Z7067 u128 128),Z2382,Z2382⟩,Z3642⟩,⟨⟨(R Z694 u16 16),Z5221,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1546,(R (R Z6652 u108 108) u128 128),Z1546,Z1546⟩,⟨(R (R (R Z2748 u85 85) u118 118) u119 119),(R Z7241 u108 108),(R (R (R Z2748 u85 85) u118 118) u119 119),(R (R (R Z2748 u85 85) u118 118) u119 119)⟩,Z3878⟩,⟨⟨Z901,Z5510,Z901,Z901⟩,⟨(R u101 Z1891 101),(R Z6805 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z3106 57),(R Z7521 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4336,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z964 91),Z5618,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z6864 u108 108),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z3178,(R (R Z7587 u85 85) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R Z193 u72 72),Z4588,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5974,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2238,(R Z6985 u108 108),Z2238,Z2238⟩,Z3460⟩,⟨⟨(R u91 Z548 91),Z5096,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1476,Z6190,Z1476,Z1476⟩,⟨Z2434,(R Z7125 u118 118),Z2434,Z2434⟩,Z3746⟩,⟨⟨Z717,Z5383,Z717,Z717⟩,⟨(R u91 Z1592 91),Z6726,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2940 121),(R Z7284 u118 118),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1035 116),Z5737,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z6887,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R Z3260 u128 128),(R Z7702 u118 118),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z300,Z4662,Z300,Z300⟩,⟨Z1330,(R Z6026 u128 128),Z1330,Z1330⟩,⟨(R u101 Z2313 101),Z7022,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3551⟩,⟨⟨(R u80 Z603 80),Z5135,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1510,Z6368,Z1510,Z1510⟩,⟨(R u121 Z2532 121),(R Z7161 u119 119),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3814⟩,⟨⟨Z765,Z5441,Z765,Z765⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6748,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u57 Z2956 57),(R Z7350 u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4178⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5773,Z1105,Z1105⟩,⟨(R u34 Z2132 34),Z6911,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3337,(R (R Z7732 u119 119) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z434 65),Z4730,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),Z6078,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2355,Z7048,Z2355,Z2355⟩,Z3602⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨Z1532,(R Z6530 u128 128),Z1532,Z1532⟩,⟨(R u120 (R u116 Z2685 116) 120),(R Z7187 u128 128),(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z3859⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z5472,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨(R u104 Z1851 104),Z6773,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7391 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4532,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5822,Z1148,Z1148⟩,⟨(R Z2221 u108 108),Z6950,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3412,(R (R Z7820 u108 108) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z499,Z5067,Z499,Z499⟩,⟨(R u27 Z1403 27),Z6115,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R Z7088 u108 108),Z2392,Z2392⟩,Z3651⟩,⟨⟨(R u80 Z699 80),Z5274,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1551,(R Z6678 u118 118),Z1551,Z1551⟩,⟨(R Z2776 u56 56),(R Z7246 u119 119),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z4052⟩,⟨⟨Z914,Z5539,Z914,Z914⟩,⟨(R u101 Z1895 101),(R (R Z6815 u85 85) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z3136 121),(R Z7536 u118 118),(R u121 Z3136 121),(R u121 Z3136 121)⟩,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4344,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z5708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),Z6869,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z3194,(R (R Z7612 u85 85) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4600,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5994,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2242,(R Z6991 u128 128),Z2242,Z2242⟩,Z3495⟩,⟨⟨(R u91 Z558 91),Z5103,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1498 u85 85),(R Z6225 u119 119),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2441,Z7139,Z2441,Z2441⟩,Z3752⟩,⟨⟨(R Z745 u16 16),Z5390,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6731,Z1606,Z1606⟩,⟨(R u121 Z2944 121),Z7311,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4132⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4420,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1065,Z5752,Z1065,Z1065⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6894 u108 108),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨Z3268,(R Z7713 u108 108),Z3268,Z3268⟩⟩,⟨⟨Z326,Z4670,Z326,Z326⟩,⟨Z1347,Z6032,Z1347,Z1347⟩,⟨(R u101 Z2322 101),(R Z7028 u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3568⟩,⟨⟨Z621,Z5150,Z621,Z621⟩,⟨Z1514,Z6382,Z1514,Z1514⟩,⟨(R u116 Z2571 116),(R Z7166 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3820⟩,⟨⟨Z776,Z5446,Z776,Z776⟩,⟨(R Z1786 u33 33),Z6755,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u121 Z2976 121),(R Z7367 u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1109 24),Z5789,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6916 u128 128),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z3355,(R (R Z7780 u108 108) u119 119),Z3355,Z3355⟩⟩,⟨⟨Z455,Z5014,Z455,Z455⟩,⟨(R u91 Z1387 91),(R Z6090 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z7054,Z2371,Z2371⟩,Z3616⟩,⟨⟨Z679,Z5190,Z679,Z679⟩,⟨Z1538,(R Z6592 u118 118),Z1538,Z1538⟩,⟨(R u120 (R u116 Z2691 116) 120),Z7210,(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3863⟩,⟨⟨(R u1 Z836 1),Z5479,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 Z1875 37),(R Z6778 u128 128),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z3052,(R Z7492 u85 85),Z3052,Z3052⟩,Z4242⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4546,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u24 Z1158 24),Z5852,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2226,(R Z6956 u118 118),Z2226,Z2226⟩,⟨Z3420,(R (R Z7825 u108 108) u119 119),Z3420,Z3420⟩⟩,⟨⟨Z507,Z5073,Z507,Z507⟩,⟨(R u91 Z1423 91),Z6134,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2404,(R Z7093 u119 119),Z2404,Z2404⟩,Z3666⟩,⟨⟨Z704,Z5320,Z704,Z704⟩,⟨(R u27 Z1558 27),(R (R Z6708 u118 118) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2824,Z7260,Z2824,Z2824⟩,Z4064⟩,⟨⟨Z927,Z5544,Z927,Z927⟩,⟨(R u101 Z1899 101),(R Z6832 u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z3143 121),(R (R Z7549 u108 108) u118 118),(R u121 Z3143 121),(R u121 Z3143 121)⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,Z5570,Z933,Z933⟩,⟨Z1905,(R Z6838 u128 128),Z1905,Z1905⟩,⟨Z3158,(R Z7558 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z175,Z4556,Z175,Z175⟩,⟨(R (R (R Z1198 u85 85) u88 88) u119 119),Z5955,(R (R (R Z1198 u85 85) u88 88) u119 119),(R (R (R Z1198 u85 85) u88 88) u119 119)⟩,⟨Z2231,(R (R Z6964 u85 85) u108 108),Z2231,Z2231⟩,⟨Z3441,(R Z7834 u118 118),Z3441,Z3441⟩⟩,⟨⟨Z512,Z5086,Z512,Z512⟩,⟨(R u91 Z1428 91),(R Z6157 u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z7104 u85 85) u118 118),Z2418,Z2418⟩,Z3716⟩,⟨⟨(R u80 Z710 80),Z5333,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u27 Z1572 27),Z6715,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2930 121),(R (R Z7275 u108 108) u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1013 u52 52),Z5718,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1974 37),(R Z6876 u119 119),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z3210 u118 118) u128 128),(R (R Z7620 u85 85) u118 118),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨(R u8 Z261 8),Z4620,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6012,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R Z7007 u119 119),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3519⟩,⟨⟨(R Z588 u16 16),Z5113,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,Z6250,Z1503,Z1503⟩,⟨(R u104 Z2463 104),(R Z7152 u108 108),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3763⟩,⟨⟨(R u80 Z753 80),Z5422,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6739,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2949 57),(R Z7326 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4146⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4440,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z1097 24),Z5759,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2096 121),(R Z6900 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3277,(R Z7721 u119 119),Z3277,Z3277⟩⟩,⟨⟨(R u8 Z354 8),Z4692,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1356,Z6048,Z1356,Z1356⟩,⟨Z2345,(R (R Z7036 u119 119) u128 128),Z2345,Z2345⟩,Z3578⟩,⟨⟨Z644,Z5162,Z644,Z644⟩,⟨Z1521,(R (R Z6442 u85 85) u119 119),Z1521,Z1521⟩,⟨(R u116 Z2630 116),Z7177,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3825⟩,⟨⟨(R u80 Z810 80),Z5462,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1817,(R Z6762 u119 119),Z1817,Z1817⟩,⟨(R u121 Z2981 121),(R (R Z7380 u108 108) u118 118),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4508,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5796,Z1114,Z1114⟩,⟨(R (R Z2169 u98 98) u108 108),Z6926,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z3376,(R Z7786 u128 128),Z3376,Z3376⟩⟩,⟨⟨Z478,Z5026,Z478,Z478⟩,⟨(R u27 Z1395 27),(R Z6095 u119 119),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2379,Z7063,Z2379,Z2379⟩,Z3637⟩,⟨⟨Z690,Z5215,Z690,Z690⟩,⟨Z1543,(R (R Z6644 u108 108) u118 118),Z1543,Z1543⟩,⟨(R u37 Z2706 37),(R (R Z7224 u85 85) u118 118),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3874⟩,⟨⟨Z894,Z5493,Z894,Z894⟩,⟨(R u37 (R Z1888 u33 33) 37),Z6801,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R Z3077 u52 52),Z7516,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4326,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z5608,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1913 37),(R Z6854 u119 119),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z3173,(R Z7582 u85 85),Z3173,Z3173⟩⟩,⟨⟨(R Z190 u72 72),Z4572,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1206 24),Z5964,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2235,(R (R Z6969 u85 85) u119 119),Z2235,Z2235⟩,⟨Z3447,(R (R Z7841 u118 118) u128 128),Z3447,Z3447⟩⟩,⟨⟨(R u91 Z541 91),Z5091,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1455,(R Z6166 u128 128),Z1455,Z1455⟩,⟨Z2431,(R Z7121 u108 108),Z2431,Z2431⟩,Z3742⟩,⟨⟨Z714,Z5374,Z714,Z714⟩,⟨(R u91 Z1586 91),Z6722,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2934 121),(R Z7280 u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,Z5729,Z1029,Z1029⟩,⟨(R u101 Z1997 101),(R (R Z6883 u119 119) u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z3234,(R (R (R Z7631 u85 85) u118 118) u128 128),Z3234,Z3234⟩⟩,⟨⟨(R Z296 u72 72),Z4644,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,(R Z6020 u118 118),Z1321,Z1321⟩,⟨(R u101 Z2307 101),(R (R Z7019 u108 108) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3546⟩,⟨⟨Z593,Z5129,Z593,Z593⟩,⟨Z1507,(R Z6285 u119 119),Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R (R Z7157 u108 108) u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3810⟩,⟨⟨(R u80 Z758 80),Z5429,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u34 Z1726 34),(R Z6745 u118 118),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u57 Z2953 57),(R (R Z7331 u85 85) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4160⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z5767,Z1102,Z1102⟩,⟨Z2117,Z6906,Z2117,Z2117⟩,⟨Z3321,(R Z7726 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4724,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u91 Z1378 91),Z6066,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2352,Z7044,Z2352,Z2352⟩,Z3593⟩,⟨⟨Z668,Z5172,Z668,Z668⟩,⟨Z1528,(R Z6524 u118 118),Z1528,Z1528⟩,⟨(R u120 (R u116 Z2679 116) 120),Z7183,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z3841⟩,⟨⟨(R u80 Z819 80),Z5467,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1827,Z6768,Z1827,Z1827⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7385 u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4524,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1144 u85 85) u88 88) u118 118),Z5801,(R (R (R Z1144 u85 85) u88 88) u118 118),(R (R (R Z1144 u85 85) u88 88) u118 118)⟩,⟨(R Z2217 u108 108),(R Z6931 u128 128),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3388,(R (R Z7794 u118 118) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z484,Z5058,Z484,Z484⟩,⟨(R u27 Z1399 27),Z6107,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,(R Z7082 u85 85),Z2385,Z2385⟩,Z3644⟩,⟨⟨(R Z695 u16 16),Z5268,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1547,(R Z6662 u118 118),Z1547,Z1547⟩,⟨Z2771,Z7242,Z2771,Z2771⟩,Z3880⟩,⟨⟨Z905,Z5515,Z905,Z905⟩,⟨(R u101 Z1892 101),(R (R Z6811 u85 85) u108 108),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z3112 57),(R Z7532 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z5641,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6866 u108 108) u118 118),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z3180,(R (R Z7598 u85 85) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4592,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5978 u85 85),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2239,Z6986,Z2239,Z2239⟩,Z3463⟩,⟨⟨(R u91 Z554 91),Z5099,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),(R Z6206 u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2435,(R Z7126 u119 119),Z2435,Z2435⟩,Z3747⟩,⟨⟨Z722,Z5387,Z722,Z722⟩,⟨(R u91 Z1596 91),(R Z6728 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2941 121),(R Z7285 u119 119),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4124⟩⟩,⟨⟨⟨Z35,Z4396,Z35,Z35⟩,⟨(R Z1036 u88 88),Z5741,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u120 (R u104 Z2045 104) 120),(R Z6888 u85 85),(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R (R Z3262 u119 119) u128 128),(R Z7703 u119 119),(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩,⟨⟨(R u8 Z305 8),Z4664,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1331,Z6029,Z1331,Z1331⟩,⟨(R u101 Z2316 101),(R Z7024 u118 118),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3563⟩,⟨⟨Z605,Z5137,Z605,Z605⟩,⟨Z1511,(R Z6374 u108 108),Z1511,Z1511⟩,⟨Z2541,(R Z7162 u128 128),Z2541,Z2541⟩,Z3816⟩,⟨⟨Z766,Z5443,Z766,Z766⟩,⟨(R u34 (R Z1737 u33 33) 34),Z6750,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u121 Z2973 121),(R Z7351 u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4180⟩⟩,⟨⟨⟨Z88,Z4476,Z88,Z88⟩,⟨(R u24 Z1106 24),Z5778,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u34 Z2135 34),Z6912,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z3341,(R Z7776 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z437 65),Z4732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),Z6080,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2365,(R Z7050 u118 118),Z2365,Z2365⟩,Z3604⟩,⟨⟨Z676,Z5180,Z676,Z676⟩,⟨Z1533,(R Z6531 u128 128),Z1533,Z1533⟩,⟨(R u120 (R u116 Z2686 116) 120),Z7206,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3860⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5474,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u116 Z1854 116),Z6774,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7395 u118 118) u119 119),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1151 24),Z5841,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2222,(R Z6952 u108 108),Z2222,Z2222⟩,⟨Z3413,(R (R Z7821 u108 108) u119 119),Z3413,Z3413⟩⟩,⟨⟨Z501,Z5070,Z501,Z501⟩,⟨(R u27 Z1404 27),Z6116,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2395,Z7089,Z2395,Z2395⟩,Z3661⟩,⟨⟨(R u80 Z700 80),Z5276,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1552,(R Z6680 u118 118),Z1552,Z1552⟩,⟨(R Z2777 u56 56),(R Z7247 u128 128),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z4056⟩,⟨⟨Z918,Z5540,Z918,Z918⟩,⟨(R u101 Z1896 101),(R (R Z6816 u85 85) u119 119),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z3137 121),(R Z7537 u119 119),(R u121 Z3137 121),(R u121 Z3137 121)⟩,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z5709,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),(R Z6871 u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3203,(R (R (R Z7615 u85 85) u108 108) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4604,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5996,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2243,(R Z7002 u108 108),Z2243,Z2243⟩,Z3496⟩,⟨⟨Z560,Z5106,Z560,Z560⟩,⟨(R Z1499 u85 85),(R Z6226 u119 119),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2447,Z7140,Z2447,Z2447⟩,Z3754⟩,⟨⟨(R Z747 u16 16),Z5394,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u24 Z1621 24),Z6732,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u121 Z2945 121),(R Z7313 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4424,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1066,Z5753,Z1066,Z1066⟩,⟨(R u104 (R Z2059 u72 72) 104),Z6895,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z3270,(R (R Z7715 u108 108) u118 118),Z3270,Z3270⟩⟩,⟨⟨(R Z348 u72 72),Z4672,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1350,Z6034,Z1350,Z1350⟩,⟨Z2325,(R Z7029 u119 119),Z2325,Z2325⟩,Z3569⟩,⟨⟨Z628,Z5155,Z628,Z628⟩,⟨Z1516,Z6384,Z1516,Z1516⟩,⟨(R u116 Z2582 116),(R (R Z7170 u118 118) u119 119),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3821⟩,⟨⟨(R u80 Z804 80),Z5447,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1787 u33 33),(R Z6757 u108 108),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u121 Z2977 121),(R Z7368 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4492,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1110 24),Z5790,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6919 u85 85),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z3359,(R (R Z7781 u108 108) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z459,Z5018,Z459,Z459⟩,⟨(R u91 Z1388 91),(R Z6091 u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z7057,Z2374,Z2374⟩,Z3620⟩,⟨⟨Z680,Z5191,Z680,Z680⟩,⟨Z1539,(R Z6630 u108 108),Z1539,Z1539⟩,⟨(R u120 (R u116 Z2692 116) 120),(R Z7212 u118 118),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩,Z3864⟩,⟨⟨(R u65 Z859 65),Z5481,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1876 37),(R Z6793 u85 85),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z3073 u52 52),(R (R Z7494 u85 85) u108 108),(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z4244⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4548,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1164,Z5872,Z1164,Z1164⟩,⟨Z2227,(R Z6957 u119 119),Z2227,Z2227⟩,⟨Z3432,(R (R Z7826 u108 108) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z508,Z5079,Z508,Z508⟩,⟨(R u91 Z1424 91),(R Z6142 u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2406,(R Z7094 u128 128),Z2406,Z2406⟩,Z3668⟩,⟨⟨Z706,Z5324,Z706,Z706⟩,⟨(R u27 Z1559 27),(R (R Z6710 u119 119) u128 128),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2829 u56 56),(R Z7262 u118 118),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z4068⟩,⟨⟨Z929,Z5550,Z929,Z929⟩,⟨(R u101 Z1901 101),Z6833,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z3144 121),(R (R Z7551 u108 108) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z5574,Z934,Z934⟩,⟨(R u37 (R u34 Z1910 34) 37),Z6850,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨Z3166,(R Z7559 u119 119),Z3166,Z3166⟩⟩,⟨⟨Z187,Z4560,Z187,Z187⟩,⟨(R (R Z1199 u88 88) u119 119),Z5956,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2232,(R Z6965 u85 85),Z2232,Z2232⟩,⟨Z3443,(R Z7835 u119 119),Z3443,Z3443⟩⟩,⟨⟨(R u27 Z518 27),Z5088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R Z6158 u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,(R (R Z7105 u85 85) u119 119),Z2427,Z2427⟩,Z3722⟩,⟨⟨(R u80 Z711 80),Z5337,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1580 91),Z6717,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2931 121),(R (R Z7276 u108 108) u119 119),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4366,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5722,Z1018,Z1018⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6877 u128 128),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z3211,(R (R Z7621 u85 85) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z272,Z4624,Z272,Z272⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6017 u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),(R Z7008 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3522⟩,⟨⟨Z589,Z5115,Z589,Z589⟩,⟨Z1504,Z6270,Z1504,Z1504⟩,⟨(R u80 Z2465 80),(R Z7153 u108 108),(R u80 Z2465 80),(R u80 Z2465 80)⟩,Z3780⟩,⟨⟨(R u80 Z754 80),Z5424,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6741 u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2950 57),(R Z7327 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4444,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u24 Z1098 24),Z5760,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u121 Z2100 121),Z6901,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3280,(R Z7722 u128 128),Z3280,Z3280⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4700,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1357,(R Z6050 u85 85),Z1357,Z1357⟩,⟨Z2348,Z7037,Z2348,Z2348⟩,Z3579⟩,⟨⟨Z648,Z5163,Z648,Z648⟩,⟨Z1524,Z6514,Z1524,Z1524⟩,⟨(R Z2646 u119 119),Z7179,(R Z2646 u119 119),(R Z2646 u119 119)⟩,Z3830⟩,⟨⟨(R u80 Z813 80),Z5464,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1818,(R Z6763 u128 128),Z1818,Z1818⟩,⟨(R u121 Z2982 121),(R (R Z7381 u108 108) u119 119),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,Z5797,Z1115,Z1115⟩,⟨Z2170,Z6927,Z2170,Z2170⟩,⟨Z3378,(R Z7788 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z480,Z5029,Z480,Z480⟩,⟨(R u27 Z1396 27),(R Z6098 u128 128),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,(R Z7065 u118 118),Z2380,Z2380⟩,Z3639⟩,⟨⟨Z691,Z5219,Z691,Z691⟩,⟨Z1544,(R (R Z6648 u108 108) u119 119),Z1544,Z1544⟩,⟨(R u37 Z2710 37),(R (R Z7225 u85 85) u119 119),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3875⟩,⟨⟨Z896,Z5496,Z896,Z896⟩,⟨(R u101 Z1889 101),(R Z6803 u118 118),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7517,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4328,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u27 Z945 27),Z5616,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1914 37),(R Z6855 u128 128),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z3174,(R (R Z7585 u85 85) u118 118),Z3174,Z3174⟩⟩,⟨⟨Z191,Z4580,Z191,Z191⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5966,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2236,(R (R Z6970 u85 85) u128 128),Z2236,Z2236⟩,⟨Z3449,(R (R Z7847 u118 118) u128 128),Z3449,Z3449⟩⟩,⟨⟨(R u91 Z544 91),Z5093,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1469,Z6178,Z1469,Z1469⟩,⟨Z2432,Z7122,Z2432,Z2432⟩,Z3743⟩,⟨⟨Z715,Z5381,Z715,Z715⟩,⟨(R u91 Z1590 91),(R Z6724 u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2937 121),(R Z7281 u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1030 116),Z5735,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1999 101),Z6884,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R Z3258 u119 119) u128 128),Z7699,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R Z297 u72 72),Z4652,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1324,(R Z6021 u119 119),Z1324,Z1324⟩,⟨(R u101 Z2310 101),(R (R Z7020 u108 108) u119 119),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3547⟩,⟨⟨(R u80 Z596 80),Z5131,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1508,(R Z6350 u85 85),Z1508,Z1508⟩,⟨(R u57 Z2499 57),Z7158,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3811⟩,⟨⟨(R u80 Z759 80),Z5431,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6746 u119 119),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u57 Z2954 57),Z7347,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4162⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z5771,Z1103,Z1103⟩,⟨(R u34 Z2128 34),Z6908,(R u34 Z2128 34),(R u34 Z2128 34)⟩,⟨Z3322,(R (R Z7730 u118 118) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z406,Z4726,Z406,Z406⟩,⟨(R u91 Z1379 91),(R Z6074 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2353,(R Z7046 u108 108),Z2353,Z2353⟩,Z3595⟩,⟨⟨Z669,Z5175,Z669,Z669⟩,⟨Z1530,(R Z6526 u119 119),Z1530,Z1530⟩,⟨(R u120 (R u116 Z2680 116) 120),(R Z7185 u118 118),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3854⟩,⟨⟨(R u80 Z822 80),Z5470,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u34 Z1833 34),Z6770,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7386 u119 119),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4526,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u118 118),Z5805,(R (R (R Z1145 u85 85) u88 88) u118 118),(R (R (R Z1145 u85 85) u88 88) u118 118)⟩,⟨(R Z2219 u108 108),(R Z6946 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3390,(R (R Z7796 u119 119) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z497,Z5064,Z497,Z497⟩,⟨(R u27 Z1400 27),Z6113,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z7084,Z2388,Z2388⟩,Z3645⟩,⟨⟨(R Z697 u16 16),Z5269,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1549,(R Z6664 u118 118),Z1549,Z1549⟩,⟨(R Z2774 u56 56),Z7243,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3881⟩,⟨⟨Z906,Z5521,Z906,Z906⟩,⟨(R u101 Z1893 101),(R Z6812 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z3118 57),Z7533,(R u57 Z3118 57),(R u57 Z3118 57)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z971 91),Z5671,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),(R (R Z6867 u108 108) u119 119),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z3181,(R Z7599 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4594,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5980 u85 85),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2240,Z6987,Z2240,Z2240⟩,Z3464⟩,⟨⟨(R u91 Z555 91),Z5100,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1495 u85 85),(R Z6222 u118 118),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2436,(R Z7127 u128 128),Z2436,Z2436⟩,Z3749⟩,⟨⟨Z724,Z5388,Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z6729 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2942 121),(R Z7286 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z5750,Z1044,Z1044⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6890,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨Z3265,(R Z7704 u128 128),Z3265,Z3265⟩⟩,⟨⟨(R u8 Z308 8),Z4666,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1344,Z6030,Z1344,Z1344⟩,⟨(R u101 Z2317 101),(R Z7025 u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3564⟩,⟨⟨(R u80 Z608 80),Z5139,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1512,(R Z6376 u108 108),Z1512,Z1512⟩,⟨(R u34 Z2560 34),(R Z7164 u118 118),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3817⟩,⟨⟨Z768,Z5444,Z768,Z768⟩,⟨Z1765,(R Z6751 u85 85),Z1765,Z1765⟩,⟨(R u121 Z2974 121),(R Z7352 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4480,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z5787,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2150,(R Z6914 u118 118),Z2150,Z2150⟩,⟨Z3352,(R Z7777 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z441 65),Z4943,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),Z6084,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,(R Z7051 u119 119),Z2367,Z2367⟩,Z3613⟩,⟨⟨Z677,Z5181,Z677,Z677⟩,⟨Z1535,(R Z6532 u128 128),Z1535,Z1535⟩,⟨(R u116 Z2687 116),(R Z7208 u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3861⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5475,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6776 u118 118),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7396 u118 118) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4228⟩⟩,⟨⟨⟨Z141,Z4542,Z141,Z141⟩,⟨(R u24 Z1152 24),Z5850,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2224,Z6953,Z2224,Z2224⟩,⟨Z3415,(R (R Z7822 u108 108) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z504,Z5071,Z504,Z504⟩,⟨(R u91 Z1421 91),(R Z6118 u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2401,Z7090,Z2401,Z2401⟩,Z3663⟩,⟨⟨(R u80 Z701 80),Z5277,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1553,(R (R Z6702 u118 118) u119 119),Z1553,Z1553⟩,⟨Z2778,(R Z7258 u108 108),Z2778,Z2778⟩,Z4060⟩,⟨⟨Z920,Z5541,Z920,Z920⟩,⟨(R u101 Z1897 101),(R (R Z6817 u85 85) u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z3138 121),(R Z7546 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5710,Z985,Z985⟩,⟨(R u37 Z1971 37),(R Z6872 u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R (R Z7616 u85 85) u108 108) u119 119),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4612,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6006,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2244,Z7003,Z2244,Z2244⟩,Z3512⟩,⟨⟨Z565,Z5108,Z565,Z565⟩,⟨Z1500,(R Z6232 u128 128),Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7142 u118 118),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3756⟩,⟨⟨(R Z749 u16 16),Z5400,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1629 u16 16),Z6734,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2946,Z7314,Z2946,Z2946⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4428,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z5754,Z1067,Z1067⟩,⟨(R u57 Z2067 57),Z6896,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3271,(R (R Z7717 u108 108) u128 128),Z3271,Z3271⟩⟩,⟨⟨(R Z349 u72 72),Z4676,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1352,Z6038,Z1352,Z1352⟩,⟨Z2329,(R Z7030 u128 128),Z2329,Z2329⟩,Z3572⟩,⟨⟨Z640,Z5156,Z640,Z640⟩,⟨Z1517,(R Z6390 u118 118),Z1517,Z1517⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7171 u118 118) u128 128),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3822⟩,⟨⟨(R u80 Z806 80),Z5448,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1813,Z6758,Z1813,Z1813⟩,⟨(R u121 Z2978 121),(R Z7369 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4502,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),Z5793,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2166 u108 108),Z6921,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z3372,Z7782,Z3372,Z3372⟩⟩,⟨⟨Z471,Z5020,Z471,Z471⟩,⟨(R u91 Z1389 91),(R Z6092 u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z7059,Z2376,Z2376⟩,Z3632⟩,⟨⟨Z681,Z5192,Z681,Z681⟩,⟨Z1540,(R Z6632 u108 108),Z1540,Z1540⟩,⟨(R u116 Z2693 116),(R Z7213 u119 119),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3866⟩,⟨⟨(R u65 Z866 65),Z5487,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),Z6797,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z3074 u52 52),(R Z7495 u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩,Z4246⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4550,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5942 u118 118),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2228,(R Z6958 u128 128),Z2228,Z2228⟩,⟨Z3433,(R (R (R Z7830 u108 108) u118 118) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z509,Z5080,Z509,Z509⟩,⟨(R u91 Z1425 91),(R Z6144 u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2407,(R Z7096 u85 85),Z2407,Z2407⟩,Z3670⟩,⟨⟨Z707,Z5325,Z707,Z707⟩,⟨(R u27 Z1565 27),(R (R Z6712 u119 119) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2830 u56 56),(R Z7263 u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z4072⟩,⟨⟨Z930,Z5552,Z930,Z930⟩,⟨(R u101 Z1902 101),Z6834,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z3149 121),Z7552,(R u121 Z3149 121),(R u121 Z3149 121)⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4320,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,Z5576,Z935,Z935⟩,⟨(R u37 (R u34 Z1911 34) 37),Z6851,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨Z3170,(R Z7560 u128 128),Z3170,Z3170⟩⟩,⟨⟨(R Z188 u72 72),Z4564,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1202 24),Z5958,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2233,(R Z6966 u85 85),Z2233,Z2233⟩,⟨Z3445,(R Z7836 u128 128),Z3445,Z3445⟩⟩,⟨⟨(R u27 Z522 27),Z5089,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),(R Z6159 u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,(R (R Z7106 u85 85) u128 128),Z2429,Z2429⟩,Z3726⟩,⟨⟨(R u80 Z712 80),Z5338,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u91 Z1584 91),(R Z6718 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2932 121),(R (R Z7277 u108 108) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4368,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 Z1019 116),Z5724,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6881 u118 118) u119 119),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z3219,(R (R Z7622 u85 85) u128 128),Z3219,Z3219⟩⟩,⟨⟨(R Z294 u72 72),Z4628,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6018 u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R Z7016 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3524⟩,⟨⟨(R Z590 u16 16),Z5116,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1505,Z6272,Z1505,Z1505⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z7155 u108 108) u118 118),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3784⟩,⟨⟨(R u80 Z755 80),Z5425,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6742,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2951 57),(R (R Z7329 u85 85) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1099 24),Z5761,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u121 Z2102 121),Z6903,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3283,(R Z7724 u118 118),Z3283,Z3283⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4704,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u27 Z1374 27),(R Z6052 u85 85),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2350,Z7039,Z2350,Z2350⟩,Z3589⟩,⟨⟨Z665,Z5164,Z665,Z665⟩,⟨Z1526,Z6516,Z1526,Z1526⟩,⟨(R u120 (R u116 Z2674 116) 120),(R Z7181 u108 108),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3835⟩,⟨⟨(R u80 Z815 80),Z5465,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u34 Z1820 34),Z6765,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2999,(R (R Z7382 u108 108) u128 128),Z2999,Z2999⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4516,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z5799,Z1138,Z1138⟩,⟨Z2175,(R Z6929 u118 118),Z2175,Z2175⟩,⟨Z3380,(R Z7789 u119 119),Z3380,Z3380⟩⟩,⟨⟨Z481,Z5033,Z481,Z481⟩,⟨(R u27 Z1397 27),(R Z6100 u128 128),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2381,(R Z7066 u119 119),Z2381,Z2381⟩,Z3641⟩,⟨⟨(R Z692 u16 16),Z5220,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1545,(R (R Z6650 u108 108) u128 128),Z1545,Z1545⟩,⟨(R u37 Z2716 37),(R (R Z7226 u85 85) u128 128),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3876⟩,⟨⟨Z898,Z5497,Z898,Z898⟩,⟨(R u101 Z1890 101),(R Z6804 u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z3105,(R Z7519 u118 118),Z3105,Z3105⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4332,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z5617,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1915 37),(R Z6863 u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z3175,(R (R Z7586 u85 85) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R Z192 u72 72),Z4584,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5968,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2237,Z6983,Z2237,Z2237⟩,⟨Z3456,(R (R Z7848 u119 119) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u91 Z546 91),Z5095,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1470,Z6180,Z1470,Z1470⟩,⟨Z2433,Z7123,Z2433,Z2433⟩,Z3745⟩,⟨⟨Z716,Z5382,Z716,Z716⟩,⟨(R u91 Z1591 91),Z6725,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2939 121),(R Z7282 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4384,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1031 116),Z5736,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 Z2042 104),Z6885,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7700,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z298,Z4656,Z298,Z298⟩,⟨Z1329,(R Z6022 u119 119),Z1329,Z1329⟩,⟨(R u101 Z2311 101),(R (R Z7021 u108 108) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3550⟩,⟨⟨(R u80 Z602 80),Z5132,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1509,Z6366,Z1509,Z1509⟩,⟨(R u121 Z2519 121),(R Z7160 u118 118),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3813⟩,⟨⟨(R u80 Z760 80),Z5432,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z6747 u128 128),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u57 Z2955 57),Z7348,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4164⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4468,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1104,Z5772,Z1104,Z1104⟩,⟨Z2130,(R Z6910 u108 108),Z2130,Z2130⟩,⟨Z3326,(R (R Z7731 u118 118) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z411 1),Z4728,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1380 91),(R Z6076 u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2354,Z7047,Z2354,Z2354⟩,Z3598⟩,⟨⟨Z670,Z5176,Z670,Z670⟩,⟨Z1531,(R Z6529 u128 128),Z1531,Z1531⟩,⟨(R u120 (R u116 Z2684 116) 120),(R Z7186 u119 119),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3858⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5471,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z6772 u108 108),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7389 u118 118),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4528,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1147 u88 88) u118 118),Z5820,(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z2220 u108 108),Z6948,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3395,(R Z7818 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z498,Z5066,Z498,Z498⟩,⟨(R u27 Z1401 27),Z6114,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z7086,Z2389,Z2389⟩,Z3647⟩,⟨⟨(R u80 Z698 80),Z5270,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1550,(R Z6665 u119 119),Z1550,Z1550⟩,⟨(R Z2775 u56 56),(R Z7245 u118 118),(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3885⟩,⟨⟨Z909,Z5526,Z909,Z909⟩,⟨(R u101 Z1894 101),(R Z6813 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z3132 121),Z7534,(R u121 Z3132 121),(R u121 Z3132 121)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z973 91),Z5696,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1958,(R (R Z6868 u108 108) u128 128),Z1958,Z1958⟩,⟨Z3183,(R (R Z7602 u85 85) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4596,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5986,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2241,(R Z6989 u118 118),Z2241,Z2241⟩,Z3465⟩,⟨⟨(R u91 Z557 91),Z5101,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,(R Z6224 u118 118),Z1496,Z1496⟩,⟨Z2438,(R Z7138 u108 108),Z2438,Z2438⟩,Z3750⟩,⟨⟨Z739,Z5389,Z739,Z739⟩,⟨(R u91 Z1598 91),(R Z6730 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2943 121),(R (R Z7290 u118 118) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4416,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,Z5751,Z1063,Z1063⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6892,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨Z3267,(R Z7712 u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u8 Z309 8),Z4668,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1345,Z6031,Z1345,Z1345⟩,⟨(R u101 Z2320 101),(R Z7026 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3566⟩,⟨⟨(R Z615 u108 108),Z5148,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1513,Z6380,Z1513,Z1513⟩,⟨(R Z2563 u52 52),(R Z7165 u119 119),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3818⟩,⟨⟨Z770,Z5445,Z770,Z770⟩,⟨Z1773,Z6753,Z1773,Z1773⟩,⟨(R u121 Z2975 121),Z7365,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4484,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z5788,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2162,(R Z6915 u119 119),Z2162,Z2162⟩,⟨Z3353,(R (R Z7779 u108 108) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z443 65),Z5013,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),(R Z6089 u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R Z7052 u128 128),Z2368,Z2368⟩,Z3614⟩,⟨⟨Z678,Z5182,Z678,Z678⟩,⟨Z1537,Z6580,Z1537,Z1537⟩,⟨(R u120 (R u116 Z2690 116) 120),Z7209,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩,Z3862⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z5478,(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨(R u37 Z1873 37),(R Z6777 u119 119),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7490 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4544,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u24 Z1154 24),Z5851,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2225,Z6954,Z2225,Z2225⟩,⟨Z3417,(R (R Z7824 u108 108) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z506,Z5072,Z506,Z506⟩,⟨(R u91 Z1422 91),Z6126,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2403,(R Z7092 u118 118),Z2403,Z2403⟩,Z3665⟩,⟨⟨Z703,Z5278,Z703,Z703⟩,⟨(R u27 Z1554 27),(R (R Z6704 u118 118) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2779 u56 56),Z7259,(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z4062⟩,⟨⟨Z924,Z5542,Z924,Z924⟩,⟨(R u101 Z1898 101),Z6830,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z3142 121),(R Z7547 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4360,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5714,Z989,Z989⟩,⟨(R u37 Z1972 37),(R Z6873 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R (R Z7617 u85 85) u108 108) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4614,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6008,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2245,Z7004,Z2245,Z2245⟩,Z3515⟩,⟨⟨Z580,Z5109,Z580,Z580⟩,⟨Z1501,Z6238,Z1501,Z1501⟩,⟨(R (R Z2460 u16 16) u40 40),(R Z7143 u119 119),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,Z3757⟩,⟨⟨(R u80 Z751 80),Z5401,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u80 Z1635 80),(R Z6735 u85 85),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2947 57),Z7315,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4142⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4432,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1095,Z5755,Z1095,Z1095⟩,⟨(R Z2086 u33 33),(R Z6898 u118 118),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z3274,Z7718,Z3274,Z3274⟩⟩,⟨⟨(R Z350 u72 72),Z4684,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1354,Z6040,Z1354,Z1354⟩,⟨Z2341,(R (R Z7034 u118 118) u119 119),Z2341,Z2341⟩,Z3574⟩,⟨⟨Z642,Z5158,Z642,Z642⟩,⟨Z1519,(R Z6394 u119 119),Z1519,Z1519⟩,⟨Z2594,(R (R Z7172 u119 119) u128 128),Z2594,Z2594⟩,Z3823⟩,⟨⟨(R u80 Z807 80),Z5451,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1814,Z6759,Z1814,Z1814⟩,⟨(R u121 Z2979 121),(R Z7377 u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4504,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,Z5794,Z1112,Z1112⟩,⟨(R (R Z2167 u98 98) u108 108),Z6923,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3373,(R Z7784 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z472,Z5021,Z472,Z472⟩,⟨(R u91 Z1390 91),(R Z6093 u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,(R Z7061 u108 108),Z2377,Z2377⟩,Z3633⟩,⟨⟨Z688,Z5213,Z688,Z688⟩,⟨Z1541,(R Z6636 u108 108),Z1541,Z1541⟩,⟨(R u116 Z2697 116),(R (R Z7220 u85 85) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3868⟩,⟨⟨Z883,Z5488,Z883,Z883⟩,⟨(R u37 Z1880 37),(R Z6799 u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3075,(R Z7496 u85 85),Z3075,Z3075⟩,Z4248⟩⟩,⟨⟨⟨Z161,Z4552,Z161,Z161⟩,⟨(R (R (R Z1196 u85 85) u88 88) u119 119),Z5953,(R (R (R Z1196 u85 85) u88 88) u119 119),(R (R (R Z1196 u85 85) u88 88) u119 119)⟩,⟨Z2229,(R Z6960 u85 85),Z2229,Z2229⟩,⟨Z3437,(R (R (R Z7831 u108 108) u118 118) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z510,Z5081,Z510,Z510⟩,⟨(R u91 Z1426 91),Z6146,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2414,(R (R Z7100 u85 85) u108 108),Z2414,Z2414⟩,Z3697⟩,⟨⟨(R u80 Z708 80),Z5327,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u27 Z1566 27),Z6713,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2831 u56 56),(R Z7272 u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z4076⟩,⟨⟨Z931,Z5556,Z931,Z931⟩,⟨(R u101 Z1903 101),(R Z6836 u118 118),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z3150 121),(R Z7554 u118 118),(R u121 Z3150 121),(R u121 Z3150 121)⟩,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23452 ok23452)
