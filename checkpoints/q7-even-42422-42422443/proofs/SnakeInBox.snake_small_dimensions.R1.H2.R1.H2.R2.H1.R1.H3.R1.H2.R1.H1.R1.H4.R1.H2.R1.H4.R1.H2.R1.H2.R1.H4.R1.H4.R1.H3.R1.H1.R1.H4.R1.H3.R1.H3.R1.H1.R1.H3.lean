import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s12281 : Store4 := (node (node (node (node (node (lf 286727) (lf 7315628109) (lf 3277077) (lf 792711602964168718)) (node (lf 33537319477261) (lf 139103053717661) (lf 3309953) (lf 96767358402586)) (node (lf 1433647) (lf 139104396091627) (lf 9372081028500401651824) (lf 130849266335812)) (node (lf 95509714816837451367415836) (lf 17114833147) (lf 78070694395916) (lf 95509714816837451367415836))) (node (node (lf 113261375897743) (lf 16040714383) (lf 3350935) (lf 792711605111881742)) (node (lf 88521357582479) (lf 9371954918370892693662) (lf 8855446048566051340318) (lf 10738073632)) (node (lf 106114751783085) (lf 62129856946257) (lf 9529876494) (lf 140752253354076)) (node (lf 70922862567473) (lf 1139548161054703836) (lf 792721498568917004) (lf 70922862567473))) (node (node (lf 46732801155093) (lf 14430134471) (lf 3244369) (lf 9530114062)) (node (lf 1008911880453062808) (lf 17248821409) (lf 9371810779537410097204) (lf 130849266335780)) (node (lf 33538661720085) (lf 2023669) (lf 1466404) (lf 33538661720085)) (node (lf 55531042054213) (lf 70927023808625) (lf 990888681219162124) (lf 55531042054213))) (node (node (lf 1319065) (lf 1117015867118911640) (lf 3285391) (lf 1071953475719790612)) (node (lf 128655344124076) (lf 7449976939) (lf 9298239982621621616704) (lf 11811815472)) (node (lf 1515577) (lf 16980549813) (lf 13289021510) (lf 1515577)) (node (lf 876623) (lf 9482770504547611443392) (lf 13288128524) (lf 876623)))) (node (node (node (lf 9666409167489918418951) (lf 5436465223) (lf 3522841) (lf 1152999578522517518)) (node (lf 51131384569877) (lf 9298167940976811278492) (lf 9372026936926361485336) (lf 129752707727386)) (node (lf 11879702671) (lf 9298240007368015970476) (lf 98418102239244) (lf 1071965570347958342)) (node (lf 12953575611) (lf 16846119099) (lf 1071934784021839884) (lf 12953575611))) (node (node (lf 3288604687) (lf 7584096337) (lf 3195205) (lf 8781442890692871716878)) (node (lf 122608365609119) (lf 70925010329681) (lf 9297969753449839362088) (lf 96761587040292)) (node (lf 132503030833321) (lf 62129856716849) (lf 12013043732) (lf 132503030833321)) (node (lf 96718788228421268019740704) (lf 69826438225983) (lf 990879885126008844) (lf 96718788228421268019740704))) (node (node (lf 10182981059645553180693) (lf 9076798001593970114710) (lf 3195229) (lf 122055320911886)) (node (lf 6912548903) (lf 1876069) (lf 9298059832039456702516) (lf 15838576676)) (node (lf 466995) (lf 2023635) (lf 891809487940640816) (lf 466995)) (node (lf 1630279) (lf 70926889590897) (lf 4563894284) (lf 1630279))) (node (node (lf 119857371906203) (lf 6376087579) (lf 3252619) (lf 120952453726228)) (node (lf 33538393350181) (lf 16846266603) (lf 9372081002112122585152) (lf 129754184122416)) (node (lf 12416622761) (lf 1040503) (lf 135804584968272) (lf 12416622761)) (node (lf 1794253) (lf 3514795) (lf 130849266335756) (lf 1794253)))) (node (node (node (lf 122891) (lf 6375989319) (lf 3326235) (lf 720654009731645454)) (node (lf 1302559) (lf 69825498701855) (lf 8855211860285916020764) (lf 792721499911225376)) (node (lf 131403519221903) (lf 110621361578709332567834702) (lf 1466380) (lf 14764703824)) (node (lf 12819325103) (lf 68726792364093) (lf 5368872972) (lf 12819325103))) (node (node (lf 5436088333) (lf 1744981) (lf 3342661) (lf 78070694838286)) (node (lf 1318945) (lf 15101321437) (lf 8855337969871575646252) (lf 1071953475719790628)) (node (lf 1080969475564880040) (lf 132507192107185) (lf 84667764465690) (lf 1080969475564880040)) (node (lf 141300197695665) (lf 9445881521099734106302) (lf 96760244764684) (lf 141300197695665))) (node (node (lf 14429708439) (lf 15101239497) (lf 3277151) (lf 84666958954516)) (node (lf 126455515512999) (lf 15839568098) (lf 9372026952319524274228) (lf 11811651632)) (node (lf 417815) (lf 1859763) (lf 999895880608145456) (lf 417815)) (node (lf 117661570236615) (lf 70926621089857) (lf 108856349327372) (lf 117661570236615))) (node (node (lf 18143888236565) (lf 14832853147) (lf 3539321) (lf 1153052355081388052)) (node (lf 59927477755949) (lf 2056427) (lf 8855446079352376918102) (lf 13288128572)) (node (lf 16711688377) (lf 2023655) (lf 2023504) (lf 16711688377)) (node (lf 128657491869900) (lf 3195149) (lf 14898937868) (lf 128657491869900)))) (node (node (node (lf 81605370723245044522893318) (lf 14966972615) (lf 3408183) (lf 792711602964299790)) (node (lf 88521357615255) (lf 140202833862815) (lf 9371810766343270563868) (lf 87966299488288)) (node (lf 1450033) (lf 132507192058031) (lf 806241099852414990) (lf 15838576720)) (node (lf 17114325167) (lf 141304224653533) (lf 84666958954508) (lf 17114325167))) (node (node (lf 1812111379) (lf 16443482325) (lf 3260747) (lf 1071934784022282254)) (node (lf 106113677893785) (lf 141302345490593) (lf 9372026947921477763116) (lf 120952453726244)) (node (lf 417827) (lf 132507124990128) (lf 87966299349024) (lf 417827)) (node (lf 1153027620231053472) (lf 70927023841401) (lf 294924) (lf 1153027620231053472))) (node (node (lf 1261038684137005078) (lf 1008923978503880856) (lf 3244397) (lf 96761587040276)) (node (lf 12416589993) (lf 1108016365720846534) (lf 8855446067257749012544) (lf 11811717168)) (node (lf 1515671) (lf 8121131061) (lf 122057803939908) (lf 1515671)) (node (lf 1646665) (lf 9482770506747171700960) (lf 129749620391948) (lf 1646665))) (node (node (lf 51129237069845) (lf 105181121517887267174711324) (lf 3416479) (lf 10335059994)) (node (lf 59926403915789) (lf 110016382146554406048989228) (lf 9372026976508780085344) (lf 120952453726276)) (node (lf 1126004372998078618) (lf 17249018041) (lf 792711602964119564) (lf 1126004372998078618)) (node (lf 5436448781) (lf 3326221) (lf 17180917772) (lf 5436448781))))) (node (node (node (node (lf 286739) (lf 6241755149) (lf 3408153) (lf 78069352267790)) (node (lf 51131384602653) (lf 9298167940976811344076) (lf 1144046255204073483) (lf 84667764604954)) (node (lf 61026184060967) (lf 139104396091565) (lf 9372081032898448162936) (lf 15838576708)) (node (lf 95509714830349899516968988) (lf 16980598971) (lf 990869989521211404) (lf 95509714830349899516968988))) (node (node (lf 2214715405) (lf 1071978770998018190) (lf 3440961) (lf 8117360104038119899150)) (node (lf 122606352326807) (lf 1843297) (lf 9372026940224896368670) (lf 129753110380576)) (node (lf 132503030849709) (lf 62129856946225) (lf 12013649934) (lf 129757271130206)) (node (lf 70922862567457) (lf 1153060609204256988) (lf 87964957016076) (lf 70922862567457))) (node (node (lf 10182836931263069331474) (lf 14967038151) (lf 3293521) (lf 1062927584633421838)) (node (lf 10773132750418941878306) (lf 1153045214564941984) (lf 8265042163909842763828) (lf 140746078945316)) (node (lf 12349513906) (lf 2056437) (lf 2023460) (lf 12349513906)) (node (lf 11953868503918762827842) (lf 70927023808577) (lf 999895880608120844) (lf 11953868503918762827842))) (node (node (lf 85232590831888008332066826) (lf 6376104027) (lf 3309935) (lf 491540)) (node (lf 15704998060) (lf 7449960547) (lf 9372026958916594040896) (lf 1071953475720052784)) (node (lf 4362543145) (lf 16443547829) (lf 16577511494) (lf 4362543145)) (node (lf 876635) (lf 9482761497348356702400) (lf 120952453726220) (lf 876635)))) (node (node (node (lf 1646761) (lf 6376005711) (lf 3162395) (lf 693632411967373326)) (node (lf 51131384569869) (lf 9298154428528259072156) (lf 6641584557038233780252) (lf 9445804907121590779930)) (node (lf 16040468655) (lf 9298226494919463764140) (lf 12013043724) (lf 122059079008326)) (node (lf 12953575599) (lf 2072701) (lf 96760244633612) (lf 12953575599))) (node (node (lf 5436088335) (lf 101553901350691461298487368) (lf 3227973) (lf 78069889466382)) (node (lf 87421577519247) (lf 70925010329633) (lf 9371756729744811786280) (lf 96762392346660)) (node (lf 132504104607913) (lf 70926084186193) (lf 5369126932) (lf 132504104607913)) (node (lf 106115691323553) (lf 115457138711704186634616894) (lf 999887084514967564) (lf 106115691323553))) (node (node (lf 2080579607) (lf 14430150857) (lf 3277149) (lf 129751902421006)) (node (lf 11745435815) (lf 55531981545509) (lf 9371846808334429126708) (lf 15972810788)) (node (lf 466967) (lf 2023603) (lf 96762392371248) (lf 466967)) (node (lf 98530627489893313900199942) (lf 70926889590849) (lf 122052099407884) (lf 98530627489893313900199942))) (node (node (lf 981886983952629915) (lf 14967087323) (lf 3424633) (lf 655380)) (node (lf 26941055082509) (lf 1941739) (lf 8412724213885960978504) (lf 130853695766576)) (node (lf 12416622745) (lf 974935) (lf 655411) (lf 12416622745)) (node (lf 1794255) (lf 3383707) (lf 140746078945292) (lf 1794255)))) (node (node (node (lf 221195) (lf 7449731143) (lf 3309861) (lf 720654011073822734)) (node (lf 52229017165851) (lf 105785658228184424664186958) (lf 6641611578635998052380) (lf 792721500716531744)) (node (lf 11745419407) (lf 110620845065368920025317422) (lf 2023436) (lf 1071977664975962192)) (node (lf 12819325087) (lf 114852675792889672658419772) (lf 163852) (lf 12819325087))) (node (node (lf 5436219405) (lf 51132995624981) (lf 3162439) (lf 990869989521653774)) (node (lf 4362346527) (lf 123710025212065) (lf 8412724198492798189612) (lf 491556)) (node (lf 1080969475564863656) (lf 141303419363505) (lf 792721498770374688) (lf 1080969475564863656)) (node (lf 141300197695649) (lf 9445881518900173848766) (lf 4026826764) (lf 141300197695649))) (node (node (lf 117658348617879) (lf 16711852233) (lf 3318163) (lf 84667764260884)) (node (lf 1384489) (lf 16376439010) (lf 8855301948771138011194) (lf 96762392510512)) (node (lf 93696104730989123072213014) (lf 9224480056518695862450) (lf 12013928496) (lf 93696104730989123072213014)) (node (lf 126457663258823) (lf 116061638510497148122693696) (lf 5369266188) (lf 126457663258823))) (node (node (lf 33537319477275) (lf 1810525) (lf 3187075) (lf 720660608143589402)) (node (lf 59926672416781) (lf 1941613) (lf 9372026971011221946454) (lf 655420)) (node (lf 16711622825) (lf 2023639) (lf 129754385449040) (lf 16711622825)) (node (lf 5436448837) (lf 3244301) (lf 1071978764487606284) (lf 5436448837)))) (node (node (node (lf 11678236815) (lf 13893165199) (lf 3391803) (lf 78069889269774)) (node (lf 88521357615247) (lf 140202699514015) (lf 8412616103305648078876) (lf 10737975328)) (node (lf 3288719401) (lf 9372026984762365821102) (lf 98415820701710) (lf 15972810832)) (node (lf 17114325151) (lf 139104664527069) (lf 84667764260876) (lf 17114325151))) (node (node (lf 5570207763) (lf 134155184283858) (lf 3342667) (lf 108861181181966)) (node (lf 123708011454621) (lf 17248821469) (lf 7084360467899201519662) (lf 122052099571748)) (node (lf 417811) (lf 140753663541424) (lf 98417028759584) (lf 417811)) (node (lf 1153027619828400288) (lf 70927023841393) (lf 140746078584844) (lf 1153027619828400288))) (node (node (lf 1261038684137005076) (lf 1117015867253227672) (lf 3309933) (lf 96762392346644)) (node (lf 101166882300070) (lf 1108016365720846502) (lf 9298167925027583557696) (lf 108863462883376)) (node (lf 1466535) (lf 16980582645) (lf 2023492) (lf 1466535)) (node (lf 44535120453701) (lf 9482770506747171700928) (lf 108857020432396) (lf 44535120453701))) (node (node (lf 33537051025421) (lf 121510733455517) (lf 3359103) (lf 792718201376342042)) (node (lf 59927477723149) (lf 110016824881924623630434348) (lf 9372026978707803340900) (lf 122052099571780)) (node (lf 68723570860085) (lf 1153058410315284664) (lf 78069352218636) (lf 68723570860085)) (node (lf 6241755205) (lf 3162383) (lf 1153052355081388044) (lf 6241755205))))) (node (node (node (node (lf 9518817198302440800262) (lf 7315496973) (lf 3424537) (lf 78070694445070)) (node (lf 33537050976269) (lf 8265136760400524181660) (lf 9371810764144247308312) (lf 990876586591518746)) (node (lf 11879702695) (lf 9298240007368016167116) (lf 98415820259340) (lf 999907975236288582)) (node (lf 1564735) (lf 17114816747) (lf 999877188910170124) (lf 1564735))) (node (node (lf 3288457229) (lf 6510223433) (lf 3547567) (lf 8191147080333092323342)) (node (lf 105014166282383) (lf 53332690051153) (lf 8264952085320225423400) (lf 130852622024736)) (node (lf 106114751783081) (lf 70926084202577) (lf 1062947927880466446) (lf 9445804944504986124382)) (node (lf 70922862534705) (lf 2089087) (lf 87965493886988) (lf 70922862534705))) (node (node (lf 10182981046451145187346) (lf 14967038103) (lf 3342675) (lf 1071934784022380558)) (node (lf 10773348927599370608674) (lf 15504023779) (lf 8412616116499787612212) (lf 14764703780)) (node (lf 134152768102578) (lf 2007267) (lf 96761050193968) (lf 134152768102578)) (node (lf 11953940561512800755778) (lf 70927023743041) (lf 11811553292) (lf 11953940561512800755778))) (node (node (lf 85232590957988797898440714) (lf 6241869851) (lf 3359091) (lf 5369266196)) (node (lf 15704998062) (lf 8255299691) (lf 9298276011418640646208) (lf 120958090969136)) (node (lf 8120639513) (lf 16443416757) (lf 120952453726259) (lf 8120639513)) (node (lf 99740291233317385855844362) (lf 3162371) (lf 122052099571724) (lf 99740291233317385855844362)))) (node (node (node (lf 13423149208) (lf 7449747535) (lf 3244315) (lf 8117261024846317568014)) (node (lf 121506840682651) (lf 9298167940976408625308) (lf 8855193845887406506012) (lf 87964957048864)) (node (lf 97318524477583) (lf 62129856897071) (lf 108856349188108) (lf 8781650087062056714310)) (node (lf 12953575583) (lf 70926889492541) (lf 4026695692) (lf 12953575583))) (node (node (lf 5436219407) (lf 5839167571) (lf 3260741) (lf 999877188910546958)) (node (lf 105014032031887) (lf 70925010313297) (lf 9371756731943835041836) (lf 999895880608120868)) (node (lf 864788446912544936) (lf 62129722499121) (lf 792718200235491354) (lf 864788446912544936)) (node (lf 141300197744817) (lf 141304358887647) (lf 10737680396) (lf 141300197744817))) (node (node (lf 5838675991) (lf 15101255881) (lf 3342685) (lf 130851414065166)) (node (lf 15503532199) (lf 59930162274341) (lf 8412724202890844700724) (lf 17180917796)) (node (lf 516147) (lf 2056419) (lf 98418102501424) (lf 516147)) (node (lf 98531217821735768159698950) (lf 70926889525313) (lf 491532) (lf 98531217821735768159698950))) (node (node (lf 119859250970779) (lf 14832853203) (lf 3449251) (lf 14764703764)) (node (lf 59926672416805) (lf 1958123) (lf 9372026963314640552008) (lf 140749300564016)) (node (lf 16711622837) (lf 2040055) (lf 1466448) (lf 16711622837)) (node (lf 1925327) (lf 3490055) (lf 14764703756) (lf 1925327)))) (node (node (node (lf 9887797121271134789642) (lf 5302181903) (lf 3424553) (lf 8191075022739054264334)) (node (lf 52229017165839) (lf 105785658228184424664121374) (lf 9371756723147742019612) (lf 8191147090228696973344)) (node (lf 12819226767) (lf 110621361578709332567638062) (lf 806232303759261710) (lf 14898937936)) (node (lf 17114325179) (lf 141304224768221) (lf 130849265844236) (lf 17114325179))) (node (node (lf 5436219425) (lf 51132995510293) (lf 3162443) (lf 999877188910612494)) (node (lf 106113677910173) (lf 17248821471) (lf 8855446056262632734764) (lf 557092)) (node (lf 434227) (lf 141303419347121) (lf 806241101060374560) (lf 434227)) (node (lf 141300197630113) (lf 9408965512754617893054) (lf 4563697676) (lf 141300197630113))) (node (node (lf 1253401) (lf 16711950537) (lf 3375457) (lf 5369004052)) (node (lf 1333096279248805926) (lf 16376496357) (lf 8855446063959214129210) (lf 990888681219326000)) (node (lf 1564857) (lf 2007157) (lf 108863664209988) (lf 1564857)) (node (lf 126458200129735) (lf 141304358969585) (lf 120952453627916) (lf 126458200129735))) (node (node (lf 15944730714125) (lf 105180088500219139439820828) (lf 3219847) (lf 87971265249306)) (node (lf 33538124849165) (lf 68726792478821) (lf 8855464099248444571744) (lf 14764703804)) (node (lf 9150449853405299277976) (lf 1693419988264583224) (lf 720654007852449804) (lf 9150449853405299277976)) (node (lf 6241787981) (lf 3260685) (lf 15838576652) (lf 6241787981)))) (node (node (node (lf 13825720463) (lf 16040845519) (lf 3277117) (lf 9529753614)) (node (lf 105014166282395) (lf 9371954918371161194702) (lf 9372026939125384740892) (lf 108862389141536)) (node (lf 4362477609) (lf 1974385) (lf 78070694699022) (lf 17180917840)) (node (lf 1581121) (lf 1153060609606975724) (lf 10334978060) (lf 1581121))) (node (node (lf 29138736029715) (lf 1761367) (lf 3178833) (lf 990869989521752078)) (node (lf 1008894837821505688) (lf 15101304993) (lf 8855446057362144362542) (lf 655396)) (node (lf 1482931) (lf 140753663525040) (lf 96760446189604) (lf 1482931)) (node (lf 565315) (lf 70927023841377) (lf 96761587040268) (lf 565315))) (node (node (lf 10805780631) (lf 1117010369560772760) (lf 3342701) (lf 999895880608120852)) (node (lf 12550791341) (lf 1108016365720617126) (lf 9371954901322555981888) (lf 990888681219424304)) (node (lf 1564823) (lf 16712114357) (lf 129754385449028) (lf 1564823)) (node (lf 1646791) (lf 9482770506747171569856) (lf 990900775847247884) (lf 1646791))) (node (node (lf 51129237069837) (lf 123709890928797) (lf 3383707) (lf 792718202181648410)) (node (lf 15906250925) (lf 110016824868412175078228012) (lf 9298276037806919712880) (lf 655428)) (node (lf 35738221977645) (lf 2056315) (lf 78069889089548) (lf 35738221977645)) (node (lf 7315497029) (lf 3440913) (lf 720654007852498958) (lf 7315497029))))) (node (node (node (node (lf 4764852231) (lf 15906611405) (lf 3490073) (lf 9529622542)) (node (lf 51129237020685) (lf 9298167940976811344028) (lf 8412616101106624823320) (lf 10335420442)) (node (lf 12819243183) (lf 8855504637150434525356) (lf 98417028366348) (lf 13288210502)) (node (lf 8523341855) (lf 17114816699) (lf 9529573388) (lf 8523341855))) (node (node (lf 5435940877) (lf 7583965257) (lf 3178821) (lf 96766553096206)) (node (lf 122606352326799) (lf 70925010329693) (lf 8486313014205142695976) (lf 96761050169380)) (node (lf 132503030849705) (lf 70926084202545) (lf 96760446189588) (lf 132503030849705)) (node (lf 70922862469153) (lf 70927023726687) (lf 87966299193356) (lf 70922862469153))) (node (node (lf 10182981059645553156114) (lf 14430036119) (lf 3178845) (lf 120955809267726)) (node (lf 10773348927599370633253) (lf 128658297356515) (lf 8486403092794760036404) (lf 14898937892)) (node (lf 16376045746) (lf 2056439) (lf 98418102403120) (lf 16376045746)) (node (lf 11953940565911115702338) (lf 70927023611969) (lf 1071953475719790604) (lf 11953940565911115702338))) (node (node (lf 102815008792731) (lf 8255168603) (lf 3391859) (lf 120952453627924)) (node (lf 1417261) (lf 15906726115) (lf 9372062987713613070400) (lf 122057602613296)) (node (lf 12953526453) (lf 991351) (lf 122052099571763) (lf 12953526453)) (node (lf 1695949) (lf 3416479) (lf 655372) (lf 1695949)))) (node (node (node (lf 106507) (lf 5436465167) (lf 3277083) (lf 6493974567954688507918)) (node (lf 14765236378) (lf 53332690001951) (lf 6641602571436743295004) (lf 10737713184)) (node (lf 105015240155279) (lf 69826438324327) (lf 12013142028) (lf 130855172161606)) (node (lf 17114341567) (lf 70926889361469) (lf 4563566604) (lf 17114341567))) (node (node (lf 3288604685) (lf 102157552558725185994768402) (lf 3293509) (lf 9529950222)) (node (lf 8191210140077751713934) (lf 12987084341976450695200) (lf 8265042159511796252716) (lf 11811553316)) (node (lf 1080969475564880044) (lf 70926083956785) (lf 98416626008090) (lf 1080969475564880044)) (node (lf 106115288670369) (lf 9445881521099734106334) (lf 1071944679626637324) (lf 106115288670369))) (node (node (lf 5838725143) (lf 16711868617) (lf 3162463) (lf 140747018862606)) (node (lf 15503581351) (lf 64328208785445) (lf 8855464075059188760628) (lf 999895880608219184)) (node (lf 417831) (lf 2056403) (lf 990888681219186736) (lf 417831)) (node (lf 127008023060679) (lf 70926889394241) (lf 130849266171916) (lf 127008023060679))) (node (node (lf 1286173) (lf 16846135515) (lf 3506553) (lf 15838576660)) (node (lf 33538393350157) (lf 1925347) (lf 9372026969911710318676) (lf 557116)) (node (lf 12953526425) (lf 2089207) (lf 974928) (lf 12953526425)) (node (lf 1925339) (lf 3178765) (lf 1071977664975962124) (lf 1925339)))) (node (node (node (lf 1171471) (lf 7449862223) (lf 3506473) (lf 87970459942926)) (node (lf 52228882915343) (lf 105785658228184424395685918) (lf 8855301932278463594524) (lf 96767761055776)) (node (lf 16040452239) (lf 110621361578709332299202606) (lf 792711603165724686) (lf 1071978764487606352)) (node (lf 12819226783) (lf 139105067180253) (lf 84666422083596) (lf 12819226783))) (node (node (lf 1225005489071439884) (lf 14832804051) (lf 3195211) (lf 9530015758)) (node (lf 123705863954589) (lf 15101321377) (lf 8855464070661142249516) (lf 13288128548)) (node (lf 483379) (lf 140753663541484) (lf 98417028661280) (lf 483379)) (node (lf 1153027620231119024) (lf 2105473) (lf 5369004044) (lf 1153027620231119024))) (node (node (lf 1261025489527685140) (lf 16711950489) (lf 3514795) (lf 294932)) (node (lf 11879653543) (lf 1892455) (lf 9371900858127027437632) (lf 999895880608284720)) (node (lf 1515687) (lf 8121131093) (lf 12013142084) (lf 1515687)) (node (lf 126458200178887) (lf 141304358904001) (lf 557068) (lf 126458200178887))) (node (node (lf 33537051025429) (lf 105181121531399715726917660) (lf 3375485) (lf 84667764342810)) (node (lf 59927477723173) (lf 110016824881924623630630956) (lf 9298185957018279116896) (lf 17180917820)) (node (lf 11585104751533025091634) (lf 17249018101) (lf 78067741605900) (lf 11585104751533025091634)) (node (lf 7315529805) (lf 3293453) (lf 15972810764) (lf 7315529805)))) (node (node (node (lf 13825851535) (lf 14966972559) (lf 3309885) (lf 792711604306575374)) (node (lf 122606352326811) (lf 9371954918371161194654) (lf 8855301933377975222302) (lf 999887084515360800)) (node (lf 97318524526761) (lf 70926084202605) (lf 98415820800014) (lf 129757136912476)) (node (lf 35738221944865) (lf 1153060609606910172) (lf 1071941381091704844) (lf 35738221944865))) (node (node (lf 29139004497941) (lf 52232641470535) (lf 3211601) (lf 999877188910710798)) (node (lf 1008911880453079192) (lf 141302345474209) (lf 8855301945472603127860) (lf 129749620490276)) (node (lf 1532083) (lf 111830139851395718072385586) (lf 12013043748) (lf 1532083)) (node (lf 581699) (lf 70927023841345) (lf 96762392346636) (lf 581699))) (node (node (lf 12416458905) (lf 1117015867253129368) (lf 3260783) (lf 11811553300)) (node (lf 15704899756) (lf 1925227) (lf 9150666030031676768320) (lf 999895880608383024)) (node (lf 9076653869361316282518) (lf 16980549845) (lf 130853897093188) (lf 9076653869361316282518)) (node (lf 876621) (lf 9482770506746634698944) (lf 999907975236206604) (lf 876621))) (node (node (lf 18143888187405) (lf 139103322218653) (lf 3211649) (lf 8117360110635189665818)) (node (lf 15839133869) (lf 110016824881924623227781164) (lf 9372063014101892137072) (lf 129749620490308)) (node (lf 95507501207548606221221916) (lf 8523849851) (lf 891790796242665484) (lf 95507501207548606221221916)) (node (lf 5167947789) (lf 3227925) (lf 78067741655054) (lf 5167947789))))))
set_option maxRecDepth 524288 in
private def p12281 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16ca0e7c249039e0982146c3ad06350a1e131820b07d908860da8728840b0a1c0f4828c81930324110868e8193032435e41e5840a0bec00a412d811a01a2064c4910b7200cc35780270c3a0b6c3658353014e1b1c06486c5054a098c10681f9001e195c09681e50e6609d411a86b486a70b8422986c8819316e401986af05b61b2c10680270c3a029c36381f9001e195c06486c9091a114c248806106a6024404d867904d212043a04491837a1ad2229c2df01fa114a246c0c90d9216e4013861d014e1b1c01986af03f2195c046867904d21234237809106251236073845785d6114e08480de819316e401986af05b61b2c10680270c3a029c36381f90cae003c09680c905c2023433c86b304d203ec237801501220fbc1b483e5037e1ada21cc439008e05ec13c444d84ca115a1d4c2eb01c50dee208844c862b0fbc00a43138212006a17ac1c3089609d2110c5b900621af2096c12d0b71058e04d801c825b195c04286b2824707cc0e1412185ea071a064c1f70b7204b4073875f00620b6c34786cb014e0b8410683210d8e195c00a83f707de118c39580c90036024404d867904d2114a064c1190202048c090811f062a0c4c24b848d07520e9c0648163035104b61bd812d06420444365412d82120bcc00f801b044204b407d86b2825b150c2a0849100620cdc34781b5014a02841ba812c8ebf16e41bdc0330d5d0c660da82c10e510b6e01381110c39036e18c80cf05b5032e06580da835303541bd81a88ebb0624382406780ce05e2232c20b04561194149427784c609da3adc2a504551d661c180e28eaf066c1d94755855a0c9411543e985760fa23a9c0d108b51d4611b823905cd1c2604f80bc853b087414e43e987320a0a1b1c3630289045e17681168763091c0e8439387d20e4a10cc1dd04310e1e01c8750832b0e1c0ca83b085630ac414142e985d2005223bc1130e110e4e23b83928ea3024c13480188e9f0aec141430d85c20c3417c474d85aa0fd23a5c09708dd1d2608280de814f029c10f801c86a70af405e42e988d60712173c2e905ce0d4a3a3c5a706a60ba40f84117822e03923a2c231057a0a123a1c2eb01fa037a3a0c07508a51cb60fd872c8e7f086c00f4737840e0e64182472d846a070a1c0c3e307c20e041d94601832a0e1c1d9458b858a0b6a26fc1e703da0c1a240c40f03c911e6132806280bf017c3964475820e057a15cc24700a506460c8870480bb06d415c812f0266041c1ba805d014608fa14ec3ad053911ce110858a88af00e403c801888a700e400c42f585ea09e2227c0610019111617c8459045d08fe0da80be8467021c00a422f846a071a01dc233047e00ec117443984ca00e4031443780be0302212c26908dd10860f680de8757086c010437581ae03640af436984360072121c01309bd086610c8242838706f40e141c7837a071a0e2c1bd038908461b38374839b0da41d54065837e0732031c01300c9006600980628023004400c41cb837e072a00ac00f0029082610882090c01102621284088823108420843ed88ea0fb2004c45700110cfe23c833e886b114c240441f88a6107a1f2c47307c900162398004883311cc227422f888a08ba0f2c43903c90fb621b81e487cb10d40f241538832054a004c3ed001100161f28004876b0dc439b40cd86e203321d7c36f075d0ece1b783b487630dbc1d8434b86de0eca16cc37105b10b6e1b882da85bb0dc416e424986e609220adc34b02b51cf610d84618212007a228c46108a111be0078075007211bc00a45a784de169a39dc0d901ae027404cc09902bd1ce60f381eb0509118e229846282230884088472980c2030238bc091017919ce22c82f88ca30bb408580de8b4f09b41a942118ca20844109871680e7169c04080728b4f169c03d86728e1b0bbc07243f188ea0fc2225c44b08c210b2384c11502bd05e609f819302f11c1609f817885e30bc41a9446786f20f7219fc467067d01ce039859a88d300bc2f443ff88d20ffa205c40b08e6109a328c6010e12085c3824601841a082c3864277854e09da20ec46108390fe621083f88b17045c00f444988ea11221cec73304ed0d7e1af839c86a30bb4072415b82b60d4416d41118222007a207c461081d0c6e199831a85f71ca417d44fd840e0bac0f8445b814202940af42a188a6116a14fc2a103d60a7a057c15902aa02ba21dc43b03c911f6214843e88f711f423d44df84d2025c031442988ea10a2237c06308db1cac1f7446b87f210842184465889e11cc21e44238c02196c013858a8837009c34c441580fa1942203c6e10db6076c36c435b86da0d6a202c08b0cc50f9e1b78381075d05de1f3841b02ed10060b381b6874711b4235414780b20e8c237413d827a051a1f5c46d08090fa61f58465067d0dee211846d08290d6e1ad837a877f014c0af43a387d2101a0a2c13d028905de09b8176873f10b416ac461080101a61388068828704f40a142d187460d0c1cf41bb85a20d1416a41b9837605540dc41b189be13f41df84fe835b06c40d6815e8487090c0e8445988b210ae234842a819b033416e4737819e0b1416d473587ea1cce230844a8e6306f40fe82cd03891cbe0de81c5018a10bc209c453082510ce239843287f711cc1fd472d80ba057a395c47308151ca622d845307ed1c9e1b880cd02bd) (ReplayFast.packedGroup 6 0x10cc21580070432019416682f9004e0b8438d40658a860bfa008c061036a07640ff800d01ae03641608453018208fc037801507ee0fbc1f982a108260fec219842b0636001e04881d903fe12340e3823104b208f4013856d0e0e115c10a8007002201940c9830d0e351236166826708bb076c35b431b81a607fc10c82ff059a009c063831b0cd50bfe2a086570d8e1ad439d8678840306d417984b105fe0ccc0ff86410c9a080422e82c100c20fe4060806f00290bfe1798221096212340ec864105820184006811f05fd12360da813101a606d40ff861d05820184060860700de00541fb8413018e0504317445386da0dbc1f043238e2204e43354221864608841f2c0f9004e1af2110c027058207fc13381c508620fe400a806f04410c8e19183d381f21872191c1ff05e612c40e2843107f2005431780850c0d0c5630381390c8d0806170832105f104860438235040208cc0f183f50e660fcc21581fd024105361418289046201bc0a642f181ca1c3417842fb8642102a16ec07500c60c52157c66b0d0e109438a40f187a603c4370406b811a01aa0bfc08d04e205fa078c3d305ba11cc157833901e203cc0dd826701fd0b761e98718855f0c8c38d4267859a1af2122c2e504ce0f92067c0cf05b9014e1228052839b073417d82ae87a7145c24680f108e60f4a206c34106920db411d825c87a706ec206833907a6114c07fc0ff096d145e374848d806603c2031c21700c5113628c81c281e303c42f3437b88fa0dec22644178642105a23ec265046a01e413a429f86e60dbc14f40f181e2171223cc20b0eb50e1e1c3872c88db1cb42c940f18bea03fc07885f5065a06ec1f6840f096d118e22b845986da097a17ec1fd038a116417e418f831e0d2a1edc09304d20a521d0c3a107b5111621782a103bd1076166868e882f0b34205440f88e60ce2206c2cd0d5d102e17082ee87a70c8437543cf806a16b20c0c21b03010c6e0a086f280d709c4035430785760c1a031c01300c50c1e144831b040907a639a8014835307a40f7830883030dc41b981d682ff026c035415182221c3c0a7c1dd0015053600a846b0385002e030800a821f043c0a4c0a50035002e005800c82771cb4205844c82731cb4235823280a30bac07e830680171cfc08783690436044406c800b03a607440ad80510e4d04d60ed869c81ab081c3a3407d840e0c140f7828280c709a41f2400985d6042407040058ad6001428e8033000a018c2b580fd0a2d001603e8207000a00cc2078538800b018c09d803100c6039c09b813503fe04e406a800901fa00140a8838b03020052002c07d040e018c0738149029e053409b813503fe0bac07e80a70aa2082c0a8801508c60fdc1f880050592104c20f843f03b60c141e9817f063a06a41e7822a82a30214293413b81fa152a09cc0fd0a89035607e853c80fb107406a807d01fa018a06ac063001303f42464005837a003c09c813b07de00141fb841300c6039c2b58151029e002420b853d0292053c06a83d280c715ac031851d088a15ac03180330a2d018e20682070a66018c019840f827604dc0ff86f301de029c2b3840f0a6201ec134846c881f04ec09a81ff0a5611f404280470e9a0052031c4450a8a14cc206813b026e07fc053855108f214b403d826900c6103c1fa86b3002911e6046809b00d11036206841d806607fc2b286f3011603bc00a83f307fe11e4295440d8a66111403ec54f0a961074296807d081a0ffc23c8526883b026c1b4854903b6107429345338a6600cc29cc02f0a7114ce222848d8a6600c42a5419181c6064406f446383fe03d4246846285a70d0c1a682d28a43116c00e445786e601440af44458ad6115c29042018402111235ac2690e9519ce1068754807706fc01d445381e6114a0b9c173019508ce101823285df07f433981c4858f0bbc16346b381de03d429e457184e20234144447d811a09c43a24479846a11f220ec0870e5a0e7c20e407d80fa04ec09b84788ad7009c2b5447d827604d4043804688c704e409a80c4883b04ec09a8235008d0f4e09c813501850ac613582b0870f11f4115407180e20e1a13cc26304f10d8617580de86bb0d840a2419983320d2a0b6c16d06ba05120c0c181083a0fd2188c1a1071e0f4a0b5c16b02850086221802108c6078c188428783ea0a1a2b1c0f50029143e02a82a3017d10f606c80d707d3116c00d43cf82fe0f3c0c0429382d2050a010c21b088610f42318419052a0a4c048823d0042075c08082d7062d084e05b8368829708340f9872d08fa1d52086c10f021a017c22d80be80b7081c1f4405780b6052c02b41cb8426072a25ac21b03a10a6614c819b069512c630e8637059a192a257c1ff03f2155a236c06308da005217fc2ff096a089c25742ff844a08a425842f78ae2076c2b141df85ee077c17f44918922143a353c2cd0bad15f601685868a33102c00c450f8a9a146401385088923143c01280330a3d115622a84908a1f143c0168504892f174c016857c8923161c01685e688ab009422a448d88260fdc00a448186e611ee1b6825a88ab00cc320406780ce1d7405f445381f603e435343ed8b720b342fa435386a6161c01685c486a7009c01986268327065c0c98350863708e42d342fb88f61152008c007042a004216dc0250c6103c607980ed01e2)) (q (ReplayFast.packedGroup 6 0x4b604f812c82d700240284151803e065c00e414f804e148a09dc511004e053c09d8524829f002428880330aa504fe10d81d2827704942484135804e146a098c00901e1045e09f81168223044401a80330a0d04460888131004e00ac283411180120442098c51500621412032c13f00c9049609f80fd0751044629a80310a11043e10181ff0df104260d6838081cb076c0a840ab83fe02aa06fc1f5050e10fc23c407d81be0fca037c2bb0732081c03e87510609002e0fa867280130024005855a8013002c08880090abe01ba004c00b00de002439e85548013002c29f85290a16002c2ab84af0012156405380310a6d00260df813f0016002429780310a6e026c00e81eb00d9002609f80e500121572072c2e101f20b72004c0fd001101be092814f021e0444230810903da006c21e809b00de02b407283370e0a04c41a681af05b21d4a092c00b0dfa175c018869a821b117435e400b821a002c2dc410d8222002c2fb810d00161cf4062410d8016179c056800b0bea0bf420b40df8856071a062c5e703b61782055c1f303f6178a021c16b0019002e17e80ab008602b4053800b02a207fc084801b0122026c06f40ab85fa010c15e8061029e02b4053800b03fe0444230810903ce07ac0f6801b029a077c05080ab01820a04062806f066e04c2062c01b00c2043c06c80d7087a115c23d40ab83da077c0f382bd036a02d4055810d047208dc1a3838305e102b6084874281570af40d780b506b60a1412d826d049101fe03082c1047d01c61d383250552015615e84f880930aec1cc83de808704243a1800b02a21a8c018871880170424005873f024a19ac379800b0d4201fc00f821f0e2a076435e873f05ee034400d81ff01ea050400a83f707de0fcc209872b07fe01c434380ad01560dd400680550092010c0e08003018904960188134821b07ac0f3873906be0a22005c10f03b2002c0688061089e036406b813b057a043400d84630879043609280bf08c6043209dc44f01ae0364030810f0626116c22b840c81bf1c8c33786890e3e098c237405180a205d409d80df02eb014418a861d01ea18ba09dc02706450116396842d0e660b5411a813b007211f4048850f00890146028802702ea07fc0c1819d059208820cec0270cd6097410382eb01fa0c2c06481e10de60e6c1cb8141027a123c04681908307014406fc02704ee0322028c05101be185a028c6410c0e05d410381ff0c5e02140c182a100a1060e0ff860702ea0cc432683350c9e0af4030820d063a18bc0428207054200541fb83f307e2107c215843f038608ac10a82310c9209ac141838b07360c0418181f10c5e181c30e813d0282060c0ce83c7017e0a6c25642a181ea032213bc0f50de50976013825c84cf1d640c8425d80461a82028c01507e610ac0e282c900a109660ff81e9811607a40bcc38f04ed05d60a88175004e1c620bac64b02a3001c0ff815102ea1bcc3508081002a0fcc2158267038905d601881750222054400386a5083a0bea0bac17502f2064e011864082f300c40bac0070d42054400381ff083a0714218802702520fe400a80850bf9054607c80fb0de600c4003868c825300c4013861081bf00c4320406582160d42003c00700ca07640a8873f021e006c05080d100c2113c1ba837306820d241b6825d04be0af411d40d18ada076c2b04065800e054400d80a1003e07b408782f300ca06d40688131036a077c1ba836d08a60afc12c40d180ca001c0a8801f03da01bc09480de80df06d400d80a10136007c0f6873f021e04440728179068e0d3403782d901a101be0ef815f00be0de40ba406587ca001c0a8801b0136024408880a700ca07fc0378193038a1c94345842704d21cac3a0867082eb03940ba8179068604f212cc341068e0dbc1d041df827e03920c9c2e100de0bec18d82ee82a304240034065876e001c179815107ca01940ec80a70222043c19b82590376099c1a584b709f61c6c2b6844f074e035c06c811f0ad20fa2032c3e502a2001c088826700c905461db800705e60cac0c981db014e04440a78151021e0cdc38581bb091a0c320c9c32b076e001c17981ff07ca029c088814f021e0cdc104834b0376064c0e284fb085e10ac150844103be0ef411543e5800e0bf6073846102121082166c2cd05f90856154822a80df0b34366401183fe08cc235822e800f01bc0038267002207fc10a86f301a6078400a83f70826031c0a0866a842b001c35e406f80de04860ec844e800f009c17981bb00de076c00881d9000e12c410a863b0c9e08640308649001a181c15481210c8e0af41e9c4f5025212ca18fc0270c990c6e18f871c861b0e9c1a584fa84b30c7c38d406f84b201ba17fc0850de90be6202866c84b30f94013819303fe08860e2843107f200540f0c6f3010a19aa032c0650e35064e16680c880df19040ff82f309620714215844108620fe421782a1000e08541e98193002a078437b860300de0a8c15480750c5a182c0308708842b0cac32741e185f2078411541e5863e0b840f24201859a111439841e5871a02140f2419383fe10c41fc8015085e0a8404285ff0c121814166838d0656077a032c31f0815001e003801181f20322003c22104020044199831d03b206d40ff82c100c2030411f800d00de035c06c801507ee0fbc1f982a107f6) (ReplayFast.packedGroup 6 0x81c09982a9018605d61928169874e0152099c0a9075e0f9c0ba40bb81761bcc1db81e081c30ad437940bb835e17c40d785ed066e06bc2fb83a705520c941db85cd071e03f405d86010332038205dc4f90a0204cc05d8281093904ce25c813302d2138a0d7c0270c92009c08c81af0c8e032415a862e835f009c05581af060218ac0bec0f503d105a60be816909a10ad607a825883c30bfc06480f50bcd06be0f080270b69043e15a86e1064e1c6a055c10f015606bc2e943418bd20094322432f8dce1b9412c85c4856b0cbc19286ea85270aec14941ed840607b20f7c26f0681038e0f780e283af086c0eb424f856a093a0a7c367029d097e15e806104bd0d962ef85db0bba098c232417b834205ea19fc0330dd90a9e37c82a70df5057e1d8815e85f30de422d41c7838e1bca0bdc4d3097e05ec270428185020be42c980890bd908ee11d86f2859b0d7c2f3423b8da200b4019857a839b08ec0e6803505990bfe2f383650df9071e0e385e3011216420e3c08b010a19a20dfc5e305fe17920d7c1f9067d06b60d781c7035a06fc1e484e683af04fc12681d683cb02240f2436d8e6a158a0f3c6ad01de079a11fc63d0046178a0fdc23f0c6106460fd8190869300ac018857e843f1aac31085bf0dbe196c1a4867c8323087c225819086cb1c4438e82590e290d7e012864086bb190404bc7150d0e025c157435b805a1612001c141010a000a075c0f501d61b420f2c23503c90cde239833706a50ba60ff82e886a70d4c1abc5e70c8200943704047846a0504001c003008d0d5601785d286a319d4017859a847f08fc2e94279840609e21a4c0f503fe1ad2145c207027a0d941cd828a80f701d403d8652868f03bc37942ff854e17aa144c0090512076c31b42f985f2021c17f4341872a1d3a0e4c1c905210cfe0f981f50ba9028e15d80a2866f03f43284331807201dc023432380be0efa08ac11502910bb6048801c83db022c0bc410b85da042c0f642938732096c037419f833e1bb40d186d0850b059c0a141e18c360024354419f833e0782021c293008509d613a8009050909d62d680330d2d08ee0e685a1005a15d20b9c39101ee05cc1148200832308d413a40e38322038a116c2eb045908760f7821c80f301e411d420d8646083401980250d3203c4309420d86461a4c10686908647008c018802f0c4204c4369431b80ea005218ac0270c4d0c4e07885d2861b002410240b7816e05b41f1430b81e216f2181c0f10dfd081610282850c8200c42c343018df2009c31942f583b20142108c355042106fe1e281be85a7059416941e583f60bd20dfc31d037d03ee07d81e4848b085c12242a183121002132c2a10bb10636132818c8187009c31c40038006030a17ec0330e390bee03b81fb047505360ff814c851b178c2d4828d006a00242e040f9819203e407b85cc842b02142b1420b84160852132c265082a199a143c2870c4d0bc6175830485df06f40f9843a85a70d5c108414782ca051c108429d85a61d5a127c3ad06660a7412783e085c300242e2427d86e6116203ac0850de601d4042827d0012009c30542d587660f7213ec08500661b42132c08700ea1a14019867f0012009c306423b8072099411a872d084e10b439582d50e6610e2029c2b700a508b61338308843b0b2439b420d81e207320c3c3bd030d053e1ab822d067d016613e82c2809b013402c413581520f9c1844111829e049409a820d001214440038110826b142c0a78009026a155a088c111043a008c28f414f8a9a04ec179814e838f06bc0e384e8829f0b84248406580ca00242b6814f0a210196032856d02760bcc19c41178476073a032c06505e604ec2b6406580ca15b401681170a450196032833d0666154a170c1310a8d0b761c68200859b00ac2bc418d8b32175403c858e831706340c5801a854300cc37f429f8d2e1b8401885c4853700ac2bb4291818a175a117c097045d0a362d485e30056160a0e6c0310066009c307418786fe0a440c381cc80530a3414d8029005a1a8214dc641006a185a146c6970c4e00ac3704205850a097410242898012161c143c16b0c6d0a1630b825d0b5906ae2c4802b0b5d04a609481aa8503198c2e680870de901ce03986f284ef0fb42eb425b86da0dbc1ec423f8046106a102c02b0bcd07f61c880e482ef05dc24b803305b505de2de86d3004e187a0a9c17702a5078e13182a5010e07e40ed823505e906c60ff81c4808b07ec02240e581ca1bca0d5c5a3005615ea072c6ef0de203942e640a9870a0eba022c0790089028e1cc820480a7018422780d901ae014c05480a308ae11641ba4053889e018414f80bf0356014c1ba40e185d603820c8c389032105ce0fe8731059a10b40f1839c823f047c0b9416982d20d720d6c1af036206b4271422f83f60dea0f8c2c103e106be1d281ae80fb07fc03e422183ea11e201dc2630075043e0fc810e843f07ec117421d822214ea106c13b0ae5008610b802083e306cc21b41ed843a0a320f3c6f30b96079c3678009004e18b20f3c6f30066172a0f0c1a70ded077e35385b4838f06b40d881bf835a06fa0d7c1c7036206b40d741c787820f141dd84e4837f0f3428141ad87a20f0c0d641af87820ee427041ad8796140203ec07d002906760508248832f049c06541838b4e016a0bac2d30609))) (q (q (ReplayFast.packedGroup 6 0x374036405581960482025c04b00aa1b6202bc37103a90156025805500961b8202ac0f1009f0c542e2404b8096013c13240518066175a027c051065a012c02a803303be013a02ac0ed01e616d2028c6fd0097014402580f103d10146016804a805303c4014404f837603fa025c0f1059901062398700806f10fc1104025806615f2011c20302f9008601180210016009434f85e5005e1b7a012c0230042009401880350b8500960058023004216ac01986948047008401280550bca008c004863e804b002c01085ab0d3e009c00486148043012c01b8207004a0aac010800b076e0cdc02b83a700a21bcc0dc819f009e16fc0118040809f0edc19384e306961804054804e80831bcc04083b7033e06e413883370c4201ac0208601053201b2020c3b70372126413f80590cb606b426b825702da0104242406b866e13741a581990336006a028c00b004200940258057074e0aac1db83370372067c03585bf0b360c9c04981e100a2138a035c0210016009401b804b00d6015c038807301ce085c1d382ab03fe00541f7841907b60d4433e407180ae0e9c10383b7066e04d40dc819f021e138a02bc33700ad010602084c080d7012c012802106aa1b4a025c009004200940c985e6806f0094155802100160edc19b82c30de600dc02581b900d61c4c19386dc80d7068c15583b7071e136c1f384dd074e015e23486e2806f00dc01280210de602ac02b8009047d015e02b8217074e0aac131808302f2111c20c8295012a00243204057866e1c4c2f482b50d8100de012802100160edc1618337006e0aac1db86d30e020c9c0d383a703c100de00481fa804b002c35080218042002c01a80330b5900860058021004a01541db83370b8e16841d38037039a06e40cf84e303320a6400d40558012008400582750056161a01bc2a9076e00da028c299093d01360738308809706e40cf84d8806f13e40f0834b033602cc25040258016008419b80250012043a012c32503550086005803104e9002e0058715001617c4005802500660024373400b809600dc103806b00420c9c08c800b074e00941db8337011a026c0bf8195093a1bcc0d084e3054206240db84d102de0134244803f0b210136379833701de030c06e801a809701ac010832700160edc19b804b0de6013403583a70016008419386f30342138c37985b70b22050414284d0809701ac0108327001600941db83370de6012c026c34b0c02063c1d783e702aa0132025c6f303420c9c1d383b709c601ec058849d017202d424484a30096062c08c81b7080205c426884ff06b2051a027c3e702aa05ec1b18304806f02ac010800b0de600dc0358327074e0edc2f181bf062211fc22481c702f100de010800b006e1bcc07782590e2101361a1814502f500de0358021064e002c1d386f9054e1bcc18881ed089211fa010c0510dc2002e03583a7004a0edc19b82a9064a00dc005804d069618041d7819902ba0614052834f06fa0eac12482bd0041013602a800b804a0edc19b809d001500861db81e109aa12f425084f10342069409b810306d6013c0a9400b801600dc0358325074e009405880610912008419282a9074e13e40ed84ed04aa094412684ff09de13cc0b2804d081211c41694021864a0e9c01982a909f2018424481f30042120c0de80b10a1a177406284ed06ca052c06f825504a2015c17182e509fe13bc0a784028043085c10d81d70042007c16b822b0202076418b836903a2117c048823d08a20a5a005c025076e0cdc04e800b00ab01c4035400b804a0edc19b809d006e01ac15483a7004a00cc19284f900aa04642ea80970ba210d422181c90015015610d821302c6063424e403780d600941db8337017600941db8337013a0144064805500d60c941d38025002e02c403084890da202b401b83fd07460fac02b814109a205b40a1813d09fe058410840ad8da203ac197405580d60c9415483a7004a0edc19b80ad013a0152056c0c9004a02b436a81f50b7a0384368836d03d9038604386588043008416b81d6818704d425c40bb80e202761a58199029101ae0b4806b066e00cc2fb406b866e1bac028c009004b014405d806b0c7e1b7c01285e480d702ec320806b0176021601285e680d7030c1d380bb00a20edc19b86d30b7e0384099806b013a0d2c0424133843e1b42042c6d10d5606bc32d406b84e2023436886ab066e01ac145865b032a02140a0849481c3014405d86ab0b7e1b4c07086dc818702ec028833706821b8a05dc0510176030c1ad8051017600cc061c1330c4902ee05d83b700a20cdc15480c3064a0e9c0ba823b03420af40f0c4f9031e13620bac0510b8a014418a40bb80a202ec0ba8625006616120bac02d0267009c2e140bb81760144099817503c207a6019858683c315e431182b50da105d60168051004e1712099c0510266186401985768267014401680270b61030e061862900661622061c027005a171a05dc05102ed025e2ea85c9062216f2028c0510bce014419b80bb040e0edc09985f1055205d42fb405180a21c540288641076e02ec0288337018603240b483a7040e04cc0ff86f301ea025c33581af811a09c40a08085051612520b4c3370e35030e37e8051866e02ec10383b70266030c02880270c9101461548051044e05a418f40c38186009c31a40c3876e) (ReplayFast.packedGroup 6 0xb62eb81190222014c0ec801c8053027c03f4025804a00b401485a5039a00d4185402d861a009610c8024803b00740644025800204640588273003f09d4000801f06420cac11482270bee00940858720804b0acc135800104ee06ec00d802509d5007e13a801f019200042eb82910216039407c82dd0bf100960da824e803f09d4088800100a603240ec85d7003b17dc07c841680370cac2fc401983b2014a00ac7490b15004e07b8200802303f40da83350582114c0978105020e017c0088099017d00460ab815905820de419a8108801f0dcc02b400b863a00842fc4005863a012a001c3330bf1000600180010db1000e001800506d2028400580650022086c39f818100260cdc0538061001e0774160847709fa12d409f837903e209b413d81ce800700042e280010006101c0f980150002001405386e700021b4400580110582004c1cc82070cbe0014064857101ea053434081eb05da109200ac0010da2002c0008003080e0014053831d01921b9407a81f30116005437383f1006d004e0128004801b010c26240058006000402740038dc20006002800b00ca11540538473022a00040c0873f0436044c008801f0671000600185d700061734064845508e6000c2c985f70282002c002845508e6000c053833900220e642f381f30b26045415f803b00c203141038571041201942f085130be21674000826900ee00e4006804100260334163830700320f740d980b5032e006a00cc25306ee060a009c061040e0afc1cc8571014e11cc10482730026047408d80190366007422d80b50226124a00ec115003a006c0f5811300b6092c1914019817e0f7425d80a106f211da009c013016212ac01684a5003212a2020c2bf07ae0ecc05f81ef012208c4226400d8026029c15f803b00c209cc058800d0986132402084cb0033061c187801908220bba020c061057e029c1ea83d70766097c05f834f0339000e01980030df900ee09e816d0286059c1a182d4805b129c24582d9019e0d34033870c801b010c00680cd098d000e0198002803f13f429082bf073209bc0d983b308cd000e002802d0016004422a86f301de081c15f83990ae207fc08a8473014e0194030807b002a0fcc215800303b2070c0a6823103d609bc24080a3003e00741d98113016a0be41ee400380c2003406980c903fe15c403d801507e60ffc1fb8413014e000c0a681eb05da0aba001c66b0282000c0e080c6805b1154012c40f00150016002802d0bad00160028025006617b2012c02501e20cdc007802d018a002c01280a7000a0c74035402d80660012012c025000b002c00283b700230cf419b833a800b1bf40168337059a003c00285e6801f029c030800b03ba1cfc25a813f001a065c06d8241048e0cec1bc83450582045a002c02d066e001416682f301560d1c053871b0e22003c08681390ca9003e00781bd0e2a1c1c2b7866b010e08d4008813904660b3c165812107ee0fbc1f983f507f2034c209824507fe1ccc01d8047072609e2016c00b067211cc166400b808201340058055014e00b40274055805a1b82028c1db029500b6028802d006601340208063001501462f38041009a0144005404180aa1b6402a85c500aa04c418a804080ab01542eb803300810156020813100490106370808500820c0c3214041810a0104189858080830134379808500aa18c433280fb008101560988640809b01642e2804d014e015401380590c4d018e053858680b3013402a80a70049015637085e7009a0146053835e809b01342fc804d05fa1bb2026c04d0096018c2e28055066e0144103839900b215f2028c055066e01442be406380960bcc02680550276077403082c104fa0cdc0fc806d00e2081c1cc82930ae201641648063046208dc11c82e70612039c03986d70cb2187c35a867a80e701f403a842280e3015419b8051062901b6025804d00660152031c399040e077413e828304c207ac136837703a60b1406a40558dc2179c19b805500c6081c1cc805902ed018e02882da80ab0b0419b81ff00aa081c1cc85710de603bc1ae805983ba1cfc09f83b505e1015619b835f00a3077410d873f06d204fc25a809b02a2044c0ad8457011e07c2026c04d00aa0cfc2fc404d80aa012c02686d900a2013619b805900da101c2e282f302760a4c16482c1040e0e642b881f3037a06c4213843107f201c437386810cbe018c18d82df009901c63688661042a1ac2036c33705e604ec14982c1040e0e642b88209006603142fb85e10be2000619482c903e616742e6859304d200e403b80c9038a03a40a0842708561cbc39584330882000400c822b051e072a02cc0590b8a016436d84070dca1b44036865d027203d40f3406d83c6197a02cc033066e031402c83290bda01ae2f88221087e10a423640598b2a173c2f985ef054a098c0f2405580961c7402a86fd0dc21bcc2f382c1040e0e642b8825b00c201ec077805903b20344037806b059201f40908231050609840f581a9023e007a035c1ff06b901661cc8207029a087417440558582018402a80ab0de6023c02c86d30ba61bec341866501de1c5c2124059811e1bcc05e809100d60164370406b818a178c2cd80790b21016637980ef055d015637e82c100c20d5c04d8163017e006c0d980550dc2071c37985e703d603bc17482c909be)) (q (ReplayFast.packedGroup 5 0x7411782a3011e0302005c007006a018408c811100160774227800f01b21cec15c803a80170014001816b023204440ec82f7089e014c39d810d00fe007c0188023004d001600b82f500060af403081190222001c0ff844f00a609f4002800b01ea009c35a802a801700cc103800a800b04640888004807b0224023403b824a0bac07e83610e9211d201cc2810ac6000e00186f2806f000c335403580061c62019c0030d7d00c60018710805b000c37e402b80061a1a014c0030ced009e0018714804b000c350401f80061c7200ec0030d75006e00186c2802b000c35c40138006179a006c64100070034019800300230024000829e800700340018627050e076410280030512005431d400d801a046400083ce801b0b840018586801703f43a181270459000e0158027001a16b418e80030026002c00082c1036a114c00d831900060bcc09d83370022023a009c003066e17dc18e83250006000407e82f30276144c02e85f8801b00342d680010026077400ac44f01ae03640ee800f00060bcc09d833705d603f43a18127020e057c1ba84df048e00540ea401b8002000c179813b066e0072009c01b0bae031410785f10bda0a940098592803b0cd403781b500fe0a74024401b80060cdc00b82230002000c07e84fd04e2038a006c21904ea178400685d703e6000c179813b0002014c0ec820f066e006c2f785950b9e004c03c82ad0b3e00a42fd401b8b2607cc00182f30276000402981d90bda173402880790bf200a42ce400d8bae000c179813b0002014c0ec812d019217342c9859d0282006c118800c8037048c1cf8330801b000c1038001025a03f417582670561000e00681310036000c013864a8037000c2fa401383e60e1a006c7030007000c01880030026006c098800d0c2d006e00380008027000c009800900020832009c637001b009c0014005811a1cec0344003803e175c1f680030be217b413182a50b260a040c840038bae0fb4098801f0006001400d8205057603240dd831900fe17342c9808d015e05040a182290999000e2eb813106a6175c0988205004a175c1f681bb02620af400181d9044a113c07c83d28007018400180e50b6615ec2c681dd0e6200342438427007e00f4395849b048602342cb400383ee000c105843f08520712001c0c900260e2c00e80030bf2164c18c807f036a050405b84ce804b17c400fc01f004a03c41a94025803e000413a80350db1007e2eb8009004a007c1468129043209d41a4808303b605cc14d401f843200b42eb81190222007c02982b703b203940fe802502160fb40dd82d1003613dc00982ad0b75007e0588119003d) (ReplayFast.packedGroup 2 0x98005005e000c0048001004900160088003801a004c01b825d005a000400b800305ea113a001c00b000a001c069800f03fe000c01c80f507ee0fcc018841307fe00f2007c119022200a40198015001e06d4095801b0006008400c82fa801f005401480610232044402281d900a6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12281 : (runProg 5 (evenMask 217) (s12281,get4 s12281 0) p12281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s12281 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u37 Z1913 37),Z3417,(R Z7041 u74 74)⟩,⟨Z685,Z2374,Z3891,(R (R Z7339 u52 52) u116 116)⟩,⟨Z1148,Z2781,Z5871,(R (R Z7746 u98 98) u104 104)⟩,⟨Z1525,(R u121 Z3132 121),(R (R Z6893 u70 70) u104 104),Z1525⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u101 Z2000 101),Z3613,(R Z7110 u104 104)⟩,⟨Z755,Z2433,Z5294,(R (R (R Z7464 u52 52) u104 104) u116 116)⟩,⟨Z1229,Z2862,(R (R Z6153 u52 52) u116 116),(R (R Z7839 u52 52) u116 116)⟩,⟨Z1621,(R Z3209 u94 94),(R Z6934 u70 70),Z1621⟩⟩,⟨⟨Z475,(R u108 Z2198 108),Z3691,(R (R (R Z7148 u52 52) u104 104) u116 116)⟩,⟨(R Z829 u72 72),(R u108 Z2480 108),Z5607,(R (R Z7544 u82 82) u104 104)⟩,⟨Z1324,(R u121 Z2930 121),(R (R (R Z6386 u52 52) u82 82) u116 116),Z1324⟩,⟨Z1726,Z3269,(R Z6976 u70 70),Z1726⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R u108 Z2275 108),Z3823,(R Z7236 u74 74)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R u37 Z2703 37),Z5748,(R (R (R Z7663 u52 52) u104 104) u116 116)⟩,⟨Z1394,(R u121 Z2979 121),(R (R Z6586 u52 52) u116 116),Z1394⟩,⟨(R u37 Z1880 37),Z3315,(R (R (R Z7005 u52 52) u70 70) u116 116),(R u37 Z1880 37)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R u37 Z1959 37),Z3439,(R Z7052 u74 74)⟩,⟨Z690,Z2379,Z5053,(R (R Z7392 u52 52) u116 116)⟩,⟨(R u85 Z1177 85),Z2803,(R Z6054 u70 70),(R Z7774 u104 104)⟩,⟨(R u91 Z1580 91),(R u121 Z3150 121),(R Z6899 u70 70),(R u91 Z1580 91)⟩⟩,⟨⟨(R u8 Z361 8),(R u8 Z2031 8),Z3633,Z7116⟩,⟨Z760,Z2443,Z5350,(R (R Z7502 u82 82) u98 98)⟩,⟨Z1240,Z2869,(R (R Z6194 u74 74) u98 98),Z1240⟩,⟨Z1631,Z3231,(R Z6940 u70 70),Z1631⟩⟩,⟨⟨(R Z485 u2 2),Z2222,Z3743,(R (R Z7163 u52 52) u116 116)⟩,⟨(R u27 Z945 27),Z2541,Z5615,(R (R (R Z7561 u52 52) u82 82) u116 116)⟩,⟨(R u27 Z1362 27),(R u121 Z2937 121),Z6457,(R u27 Z1362 27)⟩,⟨Z1765,Z3275,(R (R (R Z6982 u70 70) u94 94) u98 98),Z1765⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u37 Z2291 37),Z3854,(R (R Z7266 u74 74) u104 104)⟩,⟨Z1106,(R u101 Z2734 101),Z5752,(R (R Z7682 u52 52) u116 116)⟩,⟨(R u91 Z1422 91),(R u57 (R u27 Z3012 27) 57),(R Z6612 u104 104),(R u91 Z1422 91)⟩,⟨(R u101 Z1891 101),Z3337,(R (R Z7014 u70 70) u104 104),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R u37 Z1969 37),Z3449,(R Z7071 u94 94)⟩,⟨Z724,Z2392,Z5098,(R Z7424 u98 98)⟩,⟨Z1184,Z2827,(R (R (R Z6086 u52 52) u70 70) u116 116),(R (R (R Z7804 u52 52) u104 104) u116 116)⟩,⟨(R u91 Z1590 91),Z3178,(R (R (R Z6909 u70 70) u74 74) u104 104),(R u91 Z1590 91)⟩⟩,⟨⟨(R u8 Z368 8),Z2117,Z3641,(R (R Z7129 u98 98) u104 104)⟩,⟨Z777,(R u108 Z2462 108),Z5469,(R Z7510 u82 82)⟩,⟨(R Z1252 u72 72),Z2889,(R Z6261 u104 104),(R Z1252 u72 72)⟩,⟨Z1650,Z3259,(R (R Z6947 u70 70) u82 82),Z1650⟩⟩,⟨⟨(R u91 Z557 91),(R u108 Z2260 108),Z3754,(R (R Z7178 u74 74) u98 98)⟩,⟨(R (R Z985 u67 67) u81 81),(R (R (R Z2590 u82 82) u98 98) u116 116),Z5649,(R (R (R Z7639 u52 52) u94 94) u116 116)⟩,⟨(R u27 Z1369 27),(R u121 Z2943 121),Z6473,(R u27 Z1369 27)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3282,(R (R Z6992 u70 70) u98 98),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨Z672,(R u101 Z2311 101),Z3864,(R Z7292 u74 74)⟩,⟨Z1110,(R u101 (R u85 Z2746 85) 101),Z5819,(R (R (R Z7701 u52 52) u94 94) u116 116)⟩,⟨(R u91 Z1427 91),(R u121 (R u91 Z3040 91) 121),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1427 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3373,(R (R (R Z7027 u52 52) u70 70) u116 116),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩⟩,⟨⟨⟨Z326,(R u101 Z1995 101),Z3574,(R Z7083 u82 82)⟩,⟨Z751,Z2418,Z5147,(R (R Z7445 u98 98) u104 104)⟩,⟨Z1201,Z2839,Z6122,(R (R (R Z7812 u52 52) u104 104) u116 116)⟩,⟨(R u91 Z1597 91),Z3198,(R (R Z6922 u70 70) u98 98),(R u91 Z1597 91)⟩⟩,⟨⟨(R u1 Z411 1),(R u108 Z2155 108),Z3666,(R Z7135 u98 98)⟩,⟨Z815,Z2471,Z5505,(R (R Z7540 u82 82) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z2908 u104 104) u116 116),(R Z6317 u104 104),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z1656 u94 94),Z3265,(R (R (R (R Z6955 u52 52) u70 70) u82 82) u116 116),(R Z1656 u94 94)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R u108 Z2271 108),Z3813,(R (R Z7228 u74 74) u98 98)⟩,⟨(R u68 Z1032 68),(R Z2641 u116 116),Z5734,(R (R (R Z7648 u52 52) u98 98) u116 116)⟩,⟨(R u91 Z1381 91),(R u57 Z2950 57),(R Z6550 u98 98),(R u91 Z1381 91)⟩,⟨Z1818,Z3311,(R (R Z6998 u70 70) u98 98),Z1818⟩⟩,⟨⟨Z678,Z2354,Z3875,(R (R (R Z7316 u52 52) u82 82) u116 116)⟩,⟨Z1114,Z2776,Z5849,(R (R Z7742 u98 98) u104 104)⟩,⟨(R Z1496 u94 94),(R u108 Z3097 108),(R Z6889 u70 70),(R Z1496 u94 94)⟩,⟨(R u37 Z1909 37),Z3380,(R (R (R Z7033 u52 52) u70 70) u116 116),(R u37 Z1909 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u37 Z1914 37),Z3433,(R (R Z7042 u74 74) u94 94)⟩,⟨Z687,Z2376,Z4717,(R (R Z7354 u98 98) u104 104)⟩,⟨Z1155,Z2794,Z5872,(R (R (R Z7763 u52 52) u98 98) u116 116)⟩,⟨Z1526,(R u121 Z3138 121),(R Z6895 u70 70),Z1526⟩⟩,⟨⟨(R u8 Z355 8),(R Z2009 u104 104),Z3616,Z7112⟩,⟨Z757,Z2435,Z5309,(R (R Z7483 u52 52) u116 116)⟩,⟨Z1231,Z2863,(R (R Z6154 u52 52) u116 116),(R (R Z7843 u52 52) u116 116)⟩,⟨Z1622,(R Z3210 u94 94),(R (R Z6935 u70 70) u94 94),Z1622⟩⟩,⟨⟨(R Z480 u2 2),(R u108 Z2201 108),Z3694,(R Z7149 u104 104)⟩,⟨(R Z904 u2 2),(R Z2485 u104 104),Z5610,(R (R Z7545 u82 82) u104 104)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R u121 Z2931 121),(R (R (R Z6388 u52 52) u82 82) u116 116),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨(R Z1734 u2 2),Z3271,(R Z6977 u70 70),(R Z1734 u2 2)⟩⟩,⟨⟨Z640,(R u37 Z2278 37),Z3824,(R (R (R (R Z7244 u52 52) u74 74) u94 94) u116 116)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u37 Z2712 37),Z5749,(R Z7665 u104 104)⟩,⟨(R u27 Z1399 27),(R u121 Z2981 121),(R (R Z6588 u52 52) u116 116),(R u27 Z1399 27)⟩,⟨(R u37 Z1885 37),Z3316,(R (R Z7010 u70 70) u104 104),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨(R u68 (R u66 Z183 66) 68),(R u37 Z1960 37),Z3441,(R Z7057 u94 94)⟩,⟨Z691,Z2380,Z5075,Z7397⟩,⟨(R u85 Z1178 85),Z2804,(R (R Z6062 u70 70) u98 98),(R (R Z7787 u52 52) u116 116)⟩,⟨(R u91 Z1584 91),Z3158,(R (R Z6905 u70 70) u74 74),(R u91 Z1584 91)⟩⟩,⟨⟨(R u8 Z362 8),Z2032,Z3635,(R (R Z7118 u94 94) u98 98)⟩,⟨Z761,Z2445,Z5351,(R (R Z7504 u82 82) u104 104)⟩,⟨Z1245,Z2873,(R (R Z6201 u74 74) u104 104),Z1245⟩,⟨Z1640,Z3234,(R Z6941 u70 70),Z1640⟩⟩,⟨⟨(R u27 Z518 27),(R u108 Z2251 108),Z3746,(R (R Z7167 u52 52) u116 116)⟩,⟨(R u91 Z967 91),Z2551,Z5616,(R (R (R Z7562 u52 52) u82 82) u116 116)⟩,⟨(R u27 Z1365 27),(R u121 Z2938 121),(R Z6461 u104 104),(R u27 Z1365 27)⟩,⟨Z1787,Z3277,(R (R Z6987 u70 70) u94 94),Z1787⟩⟩,⟨⟨(R Z668 u69 69),(R u101 Z2304 101),Z3860,(R (R (R (R Z7268 u52 52) u74 74) u104 104) u116 116)⟩,⟨Z1107,(R u101 (R u85 Z2736 85) 101),Z5768,(R (R Z7683 u52 52) u116 116)⟩,⟨(R u91 Z1423 91),(R u57 (R u27 Z3015 27) 57),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u91 Z1423 91)⟩,⟨(R u101 Z1895 101),Z3341,(R (R Z7015 u70 70) u104 104),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R u37 Z1970 37),Z3495,(R Z7074 u104 104)⟩,⟨Z728,Z2403,Z5102,(R Z7426 u104 104)⟩,⟨(R u85 Z1186 85),Z2829,(R (R (R Z6088 u52 52) u70 70) u116 116),(R Z7806 u104 104)⟩,⟨(R u91 Z1591 91),Z3180,(R (R (R (R Z6913 u52 52) u70 70) u74 74) u116 116),(R u91 Z1591 91)⟩⟩,⟨⟨(R u8 Z369 8),Z2124,Z3642,(R Z7131 u98 98)⟩,⟨(R u8 Z785 8),Z2465,Z5488,(R (R (R (R Z7518 u52 52) u82 82) u94 94) u116 116)⟩,⟨(R Z1253 u72 72),Z2894,Z6301,(R Z1253 u72 72)⟩,⟨Z1651,Z3262,(R (R (R Z6948 u70 70) u82 82) u94 94),Z1651⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u108 Z2263 108),Z3756,(R (R Z7180 u74 74) u104 104)⟩,⟨Z989,(R (R (R Z2591 u82 82) u98 98) u116 116),Z5659,(R (R Z7644 u98 98) u104 104)⟩,⟨(R u27 Z1377 27),(R u121 Z2945 121),(R (R Z6478 u52 52) u116 116),(R u27 Z1377 27)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3288,(R (R (R Z6993 u70 70) u98 98) u104 104),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨Z674,Z2329,Z3866,(R Z7299 u104 104)⟩,⟨Z1111,Z2753,Z5834,(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116)⟩,⟨(R u91 Z1429 91),(R u121 (R u91 Z3041 91) 121),(R Z6618 u104 104),(R u91 Z1429 91)⟩,⟨(R u37 Z1906 37),Z3375,(R Z7029 u70 70),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R u101 Z1997 101),Z3591,(R (R Z7085 u82 82) u98 98)⟩,⟨Z752,Z2428,Z5151,(R (R (R Z7449 u52 52) u98 98) u116 116)⟩,⟨(R u8 Z1207 8),Z2856,(R Z6130 u98 98),(R (R (R Z7813 u52 52) u104 104) u116 116)⟩,⟨(R u91 Z1598 91),Z3201,(R (R Z6924 u70 70) u104 104),(R u91 Z1598 91)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z2168 u74 74) u98 98),Z3670,(R (R Z7141 u52 52) u116 116)⟩,⟨Z819,(R u108 Z2473 108),Z5510,(R (R Z7541 u82 82) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z2910 u104 104) u116 116),(R Z6318 u104 104),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z1658 u94 94),Z3266,(R (R Z6958 u70 70) u82 82),(R Z1658 u94 94)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R u108 Z2272 108),Z3816,(R (R Z7230 u74 74) u104 104)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z2642 u116 116),Z5736,(R (R Z7656 u52 52) u116 116)⟩,⟨(R u91 Z1384 91),(R u121 Z2973 121),(R (R (R Z6556 u52 52) u98 98) u116 116),(R u91 Z1384 91)⟩,⟨Z1819,Z3312,(R (R Z7001 u70 70) u104 104),Z1819⟩⟩,⟨⟨Z679,Z2362,Z3880,(R Z7333 u98 98)⟩,⟨Z1115,Z2777,Z5859,(R (R Z7743 u98 98) u104 104)⟩,⟨Z1507,(R Z3100 u116 116),(R (R Z6890 u70 70) u94 94),Z1507⟩,⟨(R u37 Z1910 37),Z3382,(R Z7036 u70 70),(R u37 Z1910 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u37 Z1915 37),Z3434,(R (R Z7045 u74 74) u104 104)⟩,⟨Z688,Z2377,Z5011,(R Z7371 u104 104)⟩,⟨(R u85 Z1175 85),Z2800,(R Z6030 u70 70),(R Z7771 u104 104)⟩,⟨Z1553,(R u121 Z3142 121),(R Z6896 u70 70),Z1553⟩⟩,⟨⟨(R u8 Z356 8),(R u8 Z2029 8),Z3620,Z7113⟩,⟨Z758,Z2437,Z5345,(R (R Z7484 u52 52) u116 116)⟩,⟨Z1232,Z2867,Z6158,Z7848⟩,⟨Z1624,Z3211,(R (R Z6936 u70 70) u98 98),Z1624⟩⟩,⟨⟨(R Z481 u2 2),(R u108 Z2203 108),Z3706,(R Z7150 u104 104)⟩,⟨(R Z908 u2 2),(R u121 Z2516 121),Z5611,(R (R (R Z7553 u52 52) u82 82) u116 116)⟩,⟨(R (R Z1355 u82 82) u94 94),(R u121 Z2932 121),(R Z6449 u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨(R Z1735 u2 2),Z3273,(R (R (R Z6978 u52 52) u70 70) u116 116),(R Z1735 u2 2)⟩⟩,⟨⟨Z643,(R u37 Z2285 37),Z3833,(R (R (R Z7249 u74 74) u98 98) u104 104)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u37 Z2714 37),Z5750,(R (R Z7674 u52 52) u116 116)⟩,⟨(R u27 Z1404 27),(R u121 Z2982 121),(R Z6605 u104 104),(R u27 Z1404 27)⟩,⟨(R u37 Z1888 37),Z3317,(R (R Z7011 u70 70) u104 104),(R u37 Z1888 37)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R u37 Z1961 37),Z3445,Z7062⟩,⟨Z701,Z2381,Z5084,(R (R Z7400 u82 82) u94 94)⟩,⟨Z1180,Z2813,(R Z6065 u70 70),Z7789⟩,⟨(R u91 Z1585 91),Z3173,(R (R (R Z6906 u70 70) u74 74) u94 94),(R u91 Z1585 91)⟩⟩,⟨⟨(R u8 Z363 8),(R u57 Z2067 57),Z3637,(R Z7123 u94 94)⟩,⟨Z764,Z2449,Z5442,(R Z7507 u82 82)⟩,⟨(R Z1248 u72 72),Z2875,Z6245,(R Z1248 u72 72)⟩,⟨Z1641,Z3245,(R (R (R Z6942 u52 52) u70 70) u116 116),Z1641⟩⟩,⟨⟨(R u27 Z522 27),(R u108 Z2254 108),Z3749,(R (R Z7168 u52 52) u116 116)⟩,⟨(R u91 Z971 91),Z2560,Z5632,(R (R (R Z7563 u52 52) u82 82) u116 116)⟩,⟨(R u27 Z1367 27),(R u121 Z2939 121),(R Z6462 u104 104),(R u27 Z1367 27)⟩,⟨Z1791,Z3279,(R (R (R (R Z6988 u52 52) u70 70) u94 94) u116 116),Z1791⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u101 Z2307 101),Z3861,(R (R (R Z7279 u52 52) u74 74) u116 116)⟩,⟨Z1108,(R u101 (R u85 Z2742 85) 101),Z5785,(R (R Z7684 u52 52) u116 116)⟩,⟨(R u91 Z1424 91),(R u121 (R u91 Z3029 91) 121),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u91 Z1424 91)⟩,⟨(R u101 Z1896 101),Z3347,(R (R (R Z7023 u52 52) u70 70) u116 116),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R u37 Z1971 37),Z3510,Z7077⟩,⟨Z733,Z2406,Z5126,Z7429⟩,⟨(R u85 Z1188 85),Z2830,Z6110,(R (R (R Z7808 u52 52) u104 104) u116 116)⟩,⟨(R u91 Z1592 91),Z3187,(R (R Z6915 u70 70) u74 74),(R u91 Z1592 91)⟩⟩,⟨⟨(R u8 Z373 8),Z2135,Z3661,(R Z7132 u98 98)⟩,⟨Z806,(R u108 Z2467 108),Z5490,(R (R (R (R Z7527 u52 52) u82 82) u98 98) u116 116)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2900,Z6302,(R u57 (R u27 Z1258 27) 57)⟩,⟨Z1652,Z3263,(R (R (R Z6949 u70 70) u82 82) u98 98),Z1652⟩⟩,⟨⟨Z565,(R u108 Z2266 108),Z3758,(R (R (R Z7207 u74 74) u82 82) u104 104)⟩,⟨(R (R Z1014 u4 4) u52 52),(R (R (R Z2593 u82 82) u98 98) u116 116),Z5689,(R Z7646 u98 98)⟩,⟨(R u91 Z1379 91),Z2946,(R Z6534 u98 98),(R u91 Z1379 91)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3295,(R (R Z6995 u70 70) u98 98),(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨Z676,Z2351,Z3868,(R (R Z7303 u52 52) u116 116)⟩,⟨Z1112,Z2758,Z5839,(R (R (R Z7719 u52 52) u94 94) u116 116)⟩,⟨Z1446,(R (R Z3076 u44 44) u52 52),(R Z6886 u70 70),Z1446⟩,⟨(R u37 Z1907 37),Z3376,(R (R (R Z7031 u52 52) u70 70) u116 116),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u101 Z1998 101),Z3602,(R (R (R Z7091 u52 52) u82 82) u116 116)⟩,⟨Z753,Z2429,Z5189,(R (R Z7457 u52 52) u116 116)⟩,⟨(R u8 Z1218 8),Z2859,(R Z6137 u104 104),(R (R (R Z7814 u52 52) u104 104) u116 116)⟩,⟨Z1606,(R Z3206 u94 94),(R (R (R Z6928 u52 52) u70 70) u116 116),Z1606⟩⟩,⟨⟨Z462,Z2170,Z3689,(R Z7146 u104 104)⟩,⟨(R Z825 u72 72),(R u108 Z2474 108),Z5568,(R (R (R (R Z7542 u52 52) u82 82) u104 104) u116 116)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z2911 u104 104) u116 116),(R Z6353 u82 82),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3267,(R (R Z6972 u70 70) u98 98),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u68 Z596 68),(R u108 Z2273 108),Z3817,(R Z7233 u74 74)⟩,⟨(R u85 Z1070 85),(R Z2645 u116 116),Z5737,(R Z7661 u104 104)⟩,⟨(R u91 Z1388 91),(R u121 Z2976 121),(R Z6558 u98 98),(R u91 Z1388 91)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z3313,(R Z7003 u70 70),(R u108 (R u68 Z1853 68) 108)⟩⟩,⟨⟨Z680,Z2368,Z3881,(R Z7335 u104 104)⟩,⟨(R u85 Z1125 85),Z2778,Z5869,(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116)⟩,⟨Z1511,Z3105,(R (R Z6891 u70 70) u98 98),Z1511⟩,⟨(R u37 Z1911 37),Z3394,(R Z7038 u74 74),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u101 Z1939 101),Z3437,(R (R (R Z7049 u52 52) u74 74) u116 116)⟩,⟨Z689,Z2378,Z5015,(R (R (R Z7373 u52 52) u104 104) u116 116)⟩,⟨(R u85 Z1176 85),Z2802,(R Z6042 u70 70),(R (R (R Z7772 u52 52) u104 104) u116 116)⟩,⟨(R u27 Z1572 27),(R u121 Z3144 121),(R (R (R Z6897 u52 52) u70 70) u116 116),(R u27 Z1572 27)⟩⟩,⟨⟨(R u8 Z357 8),(R u8 Z2030 8),Z3632,(R (R Z7114 u52 52) u116 116)⟩,⟨Z759,Z2438,Z5347,(R (R Z7501 u82 82) u94 94)⟩,⟨Z1234,Z2868,(R Z6185 u74 74),Z1234⟩,⟨Z1626,Z3219,(R (R Z6938 u70 70) u104 104),Z1626⟩⟩,⟨⟨(R Z484 u2 2),(R u108 Z2205 108),Z3742,(R (R Z7159 u52 52) u116 116)⟩,⟨(R Z909 u2 2),(R (R Z2537 u81 81) u97 97),Z5612,(R (R (R Z7557 u52 52) u82 82) u116 116)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R u121 Z2935 121),(R Z6454 u98 98),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨(R Z1737 u2 2),Z3274,(R Z6980 u70 70),(R Z1737 u2 2)⟩⟩,⟨⟨Z647,(R u37 Z2290 37),Z3835,(R (R Z7251 u74 74) u98 98)⟩,⟨Z1095,(R u101 Z2732 101),Z5751,(R (R Z7678 u52 52) u116 116)⟩,⟨(R u91 Z1421 91),(R u57 (R u27 Z3003 27) 57),(R Z6609 u104 104),(R u91 Z1421 91)⟩,⟨(R u101 Z1889 101),Z3331,(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R u37 Z1962 37),Z3446,Z7070⟩,⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z2389,Z5089,(R (R (R Z7407 u52 52) u82 82) u116 116)⟩,⟨Z1182,Z2817,(R (R Z6070 u70 70) u104 104),(R (R Z7792 u52 52) u116 116)⟩,⟨(R u91 Z1586 91),Z3174,(R (R (R Z6907 u70 70) u74 74) u98 98),(R u91 Z1586 91)⟩⟩,⟨⟨(R u8 Z367 8),Z2086,Z3639,(R (R (R Z7124 u52 52) u94 94) u116 116)⟩,⟨Z776,(R Z2458 u44 44),Z5466,(R (R (R Z7508 u52 52) u82 82) u116 116)⟩,⟨(R Z1251 u72 72),Z2879,(R Z6254 u98 98),(R Z1251 u72 72)⟩,⟨Z1649,Z3258,(R Z6944 u70 70),Z1649⟩⟩,⟨⟨(R u27 Z531 27),(R u108 Z2257 108),Z3750,(R (R Z7169 u52 52) u116 116)⟩,⟨(R u91 Z980 91),Z2561,Z5639,(R Z7638 u94 94)⟩,⟨(R u27 Z1368 27),(R u121 Z2940 121),Z6469,(R u27 Z1368 27)⟩,⟨Z1799,Z3280,(R (R Z6990 u70 70) u94 94),Z1799⟩⟩,⟨⟨Z671,(R u101 Z2310 101),Z3863,(R (R (R Z7287 u52 52) u74 74) u116 116)⟩,⟨Z1109,(R u101 (R u85 Z2745 85) 101),Z5813,(R (R (R (R Z7693 u52 52) u94 94) u98 98) u116 116)⟩,⟨(R u91 Z1426 91),(R u121 (R u91 Z3038 91) 121),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u91 Z1426 91)⟩,⟨(R u101 Z1901 101),Z3372,(R Z7025 u70 70),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨Z300,(R u37 Z1972 37),Z3514,(R (R Z7078 u52 52) u116 116)⟩,⟨Z739,Z2407,Z5144,(R (R Z7430 u52 52) u116 116)⟩,⟨(R u85 Z1190 85),Z2831,Z6121,(R Z7810 u104 104)⟩,⟨(R u91 Z1596 91),Z3192,(R (R Z6921 u70 70) u94 94),(R u91 Z1596 91)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R u108 Z2144 108),Z3663,(R (R (R Z7133 u52 52) u98 98) u116 116)⟩,⟨Z807,(R u108 Z2468 108),Z5495,(R (R (R Z7535 u52 52) u82 82) u116 116)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z2906 u104 104) u116 116),(R Z6310 u98 98),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z1654 u94 94),Z3264,(R (R (R Z6951 u70 70) u82 82) u104 104),(R Z1654 u94 94)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R u108 Z2268 108),Z3763,(R (R (R (R Z7211 u52 52) u74 74) u82 82) u116 116)⟩,⟨(R u68 Z1021 68),Z2594,Z5724,(R Z7647 u98 98)⟩,⟨(R u91 Z1380 91),(R u57 Z2949 57),(R (R Z6538 u98 98) u104 104),(R u91 Z1380 91)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3299,(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z677,Z2353,Z3873,(R (R Z7312 u82 82) u104 104)⟩,⟨Z1113,Z2775,Z5841,(R (R (R Z7729 u52 52) u94 94) u116 116)⟩,⟨(R Z1469 u21 21),(R u108 Z3090 108),(R (R Z6887 u70 70) u82 82),(R Z1469 u21 21)⟩,⟨(R u37 Z1908 37),Z3378,(R (R (R Z7032 u52 52) u70 70) u116 116),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u101 Z1999 101),Z3603,(R Z7108 u98 98)⟩,⟨Z754,Z2431,Z5264,(R Z7463 u104 104)⟩,⟨Z1228,Z2861,(R Z6138 u104 104),(R (R Z7837 u52 52) u116 116)⟩,⟨Z1620,(R Z3208 u94 94),(R Z6930 u70 70),Z1620⟩⟩,⟨⟨Z471,Z2181,Z3690,(R Z7147 u104 104)⟩,⟨(R Z828 u72 72),Z2477,Z5604,(R (R Z7543 u82 82) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u57 Z2929 57),(R (R Z6362 u82 82) u98 98),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3268,(R (R Z6974 u70 70) u104 104),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u68 Z608 68),(R u108 Z2274 108),Z3822,(R (R (R Z7234 u52 52) u74 74) u116 116)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z2700,Z5747,(R Z7662 u104 104)⟩,⟨(R u91 Z1393 91),(R u121 Z2978 121),(R Z6562 u98 98),(R u91 Z1393 91)⟩,⟨(R u37 Z1876 37),Z3314,(R Z7004 u70 70),(R u37 Z1876 37)⟩⟩,⟨⟨Z682,Z2371,Z3888,Z7337⟩,⟨(R (R (R Z1147 u70 70) u82 82) u94 94),Z2779,Z5870,(R (R Z7745 u98 98) u104 104)⟩,⟨Z1521,(R u57 Z3106 57),(R Z6892 u70 70),Z1521⟩,⟨(R u37 Z1912 37),Z3415,(R (R Z7039 u74 74) u82 82),(R u37 Z1912 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12281 ok12281)
