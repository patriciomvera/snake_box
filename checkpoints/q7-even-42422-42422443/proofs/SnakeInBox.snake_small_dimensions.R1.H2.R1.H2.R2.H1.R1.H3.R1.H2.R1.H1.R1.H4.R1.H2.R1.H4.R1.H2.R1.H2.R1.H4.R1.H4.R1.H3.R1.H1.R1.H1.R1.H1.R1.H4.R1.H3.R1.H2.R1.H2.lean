import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s15301 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 990873288056553492) (lf 155653) (lf 155653)) (lf 1062952877965025444) (lf 7047274537) (lf 1008892084880957468)) (node (node (lf 10805715081) (lf 792723699739787300) (lf 10805715081) (lf 10805715081)) (lf 16711622837) (lf 8389566565) (lf 7084360455804573614104)) (node (node (lf 18143888236557) (lf 1062970465587003462) (lf 18143888236557) (lf 18143888236557)) (lf 9445602264933595545776) (lf 2105473) (lf 8855401024664405458996)) (node (lf 123705863905425) (lf 12839492374438441811996) (lf 3309867) (lf 720650712538939400))) (node (node (node (lf 2483200005) (lf 738675006653104154) (lf 2483200005) (lf 2483200005)) (lf 1369155863667154990) (lf 1639378441600868452) (lf 1134990678645768216)) (node (node (lf 83418980840616371656237074) (lf 990888681219162154) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 35738222026805) (lf 2089207) (lf 7822284264148849655836)) (node (node (lf 51129237020685) (lf 7382827088) (lf 51129237020685) (lf 51129237020685)) (lf 7047012361) (lf 70926620958785) (lf 9372062987713613070400)) (node (lf 10773348921001831055364) (lf 6510338141) (lf 3195211) (lf 666609715362562060))) (node (node (node (lf 1122313) (lf 990876586591518746) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 62129856946225) (lf 1135009370343440442)) (node (node (lf 14429642899) (lf 96762392526896) (lf 14429642899) (lf 14429642899)) (lf 139101174472877) (lf 139654890217658) (lf 1080958479844114472)) (node (lf 103914654638221) (lf 6241820693) (lf 3195149) (lf 9150666049822886068324)) (node (lf 15503532199) (lf 8657838161) (lf 3318163) (lf 846753700457709580))) (node (node (node (lf 147335430619140) (lf 846764698258341920) (lf 147335430619140) (lf 147335430619140)) (lf 1564851) (lf 70926083956785) (lf 1135039057157390448)) (node (node (lf 828746454143238280) (lf 103359462293564) (lf 828746454143238280) (lf 828746454143238280)) (lf 17114325179) (lf 141304224522429) (lf 1008911881190768704)) (node (lf 855771900802187414) (lf 712729) (lf 3490077) (lf 135804450734150)) (node (lf 828759099802173604) (lf 15369789605) (lf 3359091) (lf 720657308937617428)))) (node (node (node (node (lf 286727) (lf 81370169344020) (lf 286727) (lf 286727)) (lf 8707709976289488437388) (lf 7047258153) (lf 1080987063388209219)) (node (node (lf 97317584773257) (lf 990882084149575716) (lf 97317584773257) (lf 97317584773257)) (lf 12416524441) (lf 16712114389) (lf 8265105198911463276568)) (node (node (lf 33537051025429) (lf 7382827078) (lf 33537051025429) (lf 33537051025429)) (lf 581699) (lf 70927023808625) (lf 8855446063959214129210)) (node (lf 8264866511433774596240) (lf 139103053717661) (lf 3244337) (lf 74772159741960))) (node (node (node (lf 1122437) (lf 84668703916058) (lf 1122437) (lf 1122437)) (lf 132503030849705) (lf 131957302001836) (lf 1080950781652107294)) (node (node (lf 117110136316053) (lf 5369282602) (lf 117110136316053) (lf 117110136316053)) (lf 68723570860061) (lf 8658034793) (lf 8265105201110486532124)) (node (node (lf 88521223397525) (lf 1153042459476607068) (lf 88521223397525) (lf 88521223397525)) (lf 860169) (lf 141304224686305) (lf 8855446079352376918102)) (node (lf 125905692565667) (lf 6510338129) (lf 3178833) (lf 693631313797922828))) (node (node (node (lf 92919001391241) (lf 84669777969178) (lf 92919001391241) (lf 92919001391241)) (lf 93091568025198314593337364) (lf 70926084202577) (lf 1135012668878323776)) (node (node (lf 18143619751945) (lf 990888681219424304) (lf 18143619751945) (lf 18143619751945)) (lf 9298023808194401697948) (lf 70926889492541) (lf 8855446054063609479208)) (node (lf 121506572181645) (lf 16443482325) (lf 3326221) (lf 9372081028500401651824)) (node (lf 1384489) (lf 17181712604) (lf 3408231) (lf 76972793839628))) (node (node (node (lf 85771571798148) (lf 990879885126402080) (lf 85771571798148) (lf 85771571798148)) (lf 1564823) (lf 17181843632) (lf 6198808653873847435288)) (node (node (lf 32437673631771) (lf 103361072988220) (lf 32437673631771) (lf 32437673631771)) (lf 35738356162593) (lf 9445872513900345000124) (lf 1080981569856733270)) (node (lf 10625756950164884652056) (lf 794649) (lf 3326241) (lf 16576659536)) (node (lf 10994520702000933650442) (lf 1099008066820260004) (lf 3187075) (lf 8117306064141126238228)))) (node (node (node (node (lf 1106053) (lf 1153002877057892372) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 8121032745) (lf 94568201715736)) (node (node (lf 10134659219) (lf 90167336026148) (lf 10134659219) (lf 10134659219)) (lf 33539064422427) (lf 16980549813) (lf 9150593950447406153752)) (node (node (lf 51131384569883) (lf 1062970465587003472) (lf 51131384569883) (lf 51131384569883)) (lf 15302557828) (lf 70927023743041) (lf 8855446067257749012544)) (node (lf 2885984291) (lf 138553297895580) (lf 3473719) (lf 74774173237256))) (node (node (node (lf 11074183301) (lf 792718204194914330) (lf 11074183301) (lf 11074183301)) (lf 7084346957107568115856) (lf 69826572574827) (lf 1080959577745129518)) (node (node (lf 7822230218758660702340) (lf 120952453726250) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115557187757) (lf 1153058410315284664) (lf 8855473069064303984668)) (node (lf 103914386186389) (lf 1486246157188874250) (lf 9482761497348356702400) (lf 8855464099248444571744)) (node (lf 99517413499013) (lf 53332689952801) (lf 3178845) (lf 720652913172807692))) (node (node (node (lf 756688309476966532) (lf 1062934181703385114) (lf 756688309476966532) (lf 756688309476966532)) (lf 9002839869819446395028) (lf 62129722695761) (lf 1035945571703898198)) (node (node (lf 84122774184073) (lf 96764405874736) (lf 84122774184073) (lf 84122774184073)) (lf 4228341791) (lf 114852675792889672658419772) (lf 8855473075661373751336)) (node (lf 8117414157133615890572) (lf 6376054855) (lf 3277077) (lf 135798813491208)) (node (lf 57727112224777) (lf 6913040483) (lf 3244397) (lf 76972122832908))) (node (node (node (lf 11745239175) (lf 87968312852512) (lf 11745239175) (lf 11745239175)) (lf 4362543157) (lf 2007267) (lf 8264843990133075312664)) (node (node (lf 85232590957988797898440714) (lf 1153024867290644540) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 70922862469153) (lf 70927023726687) (lf 1080990365949755494)) (node (lf 88521357631641) (lf 6241869851) (lf 3260709) (lf 135805524607056)) (node (lf 130304007577765) (lf 16510673122) (lf 3441021) (lf 990873288056324116)))) (node (node (node (node (lf 1409359877) (lf 720660607472500762) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 1941613) (lf 864774701003046936)) (node (node (lf 1220629) (lf 1062939679261327396) (lf 1220629) (lf 1220629)) (lf 855787295844221082) (lf 991351) (lf 8855193845887406506012)) (node (node (lf 33537319477261) (lf 129749620605008) (lf 33537319477261) (lf 33537319477261)) (lf 7047094343) (lf 70926889525345) (lf 9150666030031676768320)) (node (lf 1017911383462019235) (lf 52232909938719) (lf 3277117) (lf 1062924286098538504))) (node (node (node (lf 10134560903) (lf 990876586591436826) (lf 10134560903) (lf 10134560903)) (lf 483379) (lf 1974385) (lf 1080962876280012852)) (node (node (lf 10268893331) (lf 7382630442) (lf 10268893331) (lf 10268893331)) (lf 139100906021037) (lf 8389615675) (lf 9298275991627431346204)) (node (lf 121508719730843) (lf 14430134419) (lf 3227913) (lf 9372026976508780085344)) (node (lf 6912548903) (lf 6510321697) (lf 3293533) (lf 76970511908876))) (node (node (node (lf 221195) (lf 87965628186656) (lf 221195) (lf 221195)) (lf 1564857) (lf 62129722499121) (lf 1117015862554853472)) (node (node (lf 101715631349897) (lf 990888682427482160) (lf 101715631349897) (lf 101715631349897)) (lf 12953575583) (lf 114852675792886373586534460) (lf 864786797510000686)) (node (lf 10805829783) (lf 712789) (lf 3195163) (lf 135800424103968)) (node (lf 97318121808009) (lf 1876069) (lf 3285391) (lf 1152998479011381260))) (node (node (node (lf 95668115996806) (lf 87968313049120) (lf 95668115996806) (lf 95668115996806)) (lf 8120639513) (lf 1859795) (lf 8264898033328603856920)) (node (node (lf 102265051635858) (lf 129749620490310) (lf 102265051635858) (lf 102265051635858)) (lf 106115557105825) (lf 140754603163894) (lf 8855301942174068244526)) (node (lf 106113677893785) (lf 12839492374438441861204) (lf 3162411) (lf 630578719991365640)) (node (lf 130304812884133) (lf 57731273498665) (lf 123154966773827) (lf 792714905257377812))))) (node (node (node (node (node (lf 286725) (lf 81370840350740) (lf 286725) (lf 286725)) (lf 1062946280693858444) (lf 7584161893) (lf 123156845822019)) (node (node (lf 11879456905) (lf 8117360116132747804708) (lf 11879456905) (lf 11879456905)) (lf 12953526441) (lf 8389566517) (lf 7084387477402337886232)) (node (node (lf 33537319477275) (lf 120953661784134) (lf 33537319477275) (lf 33537319477275)) (lf 9445602264933595480224) (lf 70927023841401) (lf 8855446060660679245876)) (node (lf 123708011454617) (lf 139103322218709) (lf 3326251) (lf 738665110377365512))) (node (node (node (lf 9463472261) (lf 738675007592628250) (lf 9463472261) (lf 9463472261)) (lf 1369155863667154984) (lf 132507057823917) (lf 1143997877900525592)) (node (node (lf 83418980840616371454885892) (lf 96764002959402) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723839311931) (lf 2023655) (lf 8265006121918684200988)) (node (node (lf 51131384569877) (lf 140746079141968) (lf 51131384569877) (lf 51131384569877)) (lf 860241) (lf 70926084087873) (lf 9372081002112122585152)) (node (lf 10773348927598900822020) (lf 53332690051153) (lf 3260747) (lf 666609716033650700))) (node (node (node (lf 9740061028098481635332) (lf 84668704227354) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1482805) (lf 70926084202601) (lf 1008911879311720512)) (node (node (lf 14429642887) (lf 990888681219342384) (lf 14429642887) (lf 14429642887)) (lf 139101174472861) (lf 2072701) (lf 8265006128515753967656)) (node (lf 121506840682637) (lf 14832804051) (lf 3244301) (lf 9150666050922397696102)) (node (lf 11745419427) (lf 6510223393) (lf 3514795) (lf 76971183226892))) (node (node (node (lf 147336437276682) (lf 87966299504672) (lf 147336437276682) (lf 147336437276682)) (lf 1466535) (lf 141303419347121) (lf 1144046256412147824)) (node (node (lf 828750302635278472) (lf 990895278289109052) (lf 828750302635278472) (lf 828750302635278472)) (lf 17114325167) (lf 139104664527069) (lf 1080969475228827712)) (node (lf 1318945) (lf 8120885273) (lf 3211553) (lf 12013338694)) (node (lf 792726454291169416) (lf 16443613413) (lf 3252619) (lf 720657309608706068)))) (node (node (node (node (lf 286739) (lf 81370840432660) (lf 286739) (lf 286739)) (lf 1433647) (lf 8121098345) (lf 1144037459110920259)) (node (node (lf 792721505079361672) (lf 90166262284324) (lf 792721505079361672) (lf 792721505079361672)) (lf 16711622825) (lf 16712114357) (lf 8855401009271242670104)) (node (node (lf 51129237069845) (lf 140746079141958) (lf 51129237069845) (lf 51129237069845)) (lf 1867988) (lf 70927023808609) (lf 9298239979323086733370)) (node (lf 8265006124671624773776) (lf 138553499295956) (lf 3309873) (lf 792708306576998408))) (node (node (node (lf 10000375941) (lf 792718202181648410) (lf 10000375941) (lf 10000375941)) (lf 106114751766697) (lf 138554573168812) (lf 1080956279210246184)) (node (node (lf 6641530511650192507012) (lf 120952453644330) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 68723839311925) (lf 113643749955258445950943288) (lf 8855401011470265925660)) (node (node (lf 88521223397517) (lf 129749754937448) (lf 88521223397517) (lf 88521223397517)) (lf 745539) (lf 141304224686273) (lf 9150593984532266614870)) (node (lf 99517413531813) (lf 8657838175) (lf 3211601) (lf 693631315408535564))) (node (node (node (lf 6198790635083801870468) (lf 1153006175592775706) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103915996881045) (lf 70926084202545) (lf 1144019868133081152)) (node (node (lf 2214797333) (lf 96763332132912) (lf 2214797333) (lf 2214797333)) (lf 9298023808194401632412) (lf 70926889361469) (lf 9371954888128416448552)) (node (lf 121508719730837) (lf 14832803989) (lf 3178773) (lf 9372081032898448162936)) (node (lf 26940786663433) (lf 15101296800) (lf 3457383) (lf 1062926485121712140))) (node (node (node (lf 94567664820356) (lf 87967239110688) (lf 94567664820356) (lf 94567664820356)) (lf 1368215) (lf 1007733) (lf 6641530511643681980440)) (node (node (lf 50031738724379) (lf 1153024867290447932) (lf 50031738724379) (lf 50031738724379)) (lf 35738221944865) (lf 9335178535360133824700) (lf 1080987067414872160)) (node (lf 87046201075363972919820312) (lf 991257) (lf 3178789) (lf 16576741456)) (node (lf 10994736874783047434250) (lf 61029942616135) (lf 3219847) (lf 738671709728833556)))) (node (node (node (node (lf 1204357) (lf 990873288862040084) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 7449976939) (lf 783709907710230552)) (node (node (lf 10403094675) (lf 990882084149657636) (lf 10403094675) (lf 10403094675)) (lf 67623924883483) (lf 16443547861) (lf 9150666008041444212760)) (node (node (lf 18143888187405) (lf 120953661784144) (lf 18143888187405) (lf 18143888187405)) (lf 15302557828) (lf 70927023611969) (lf 9150593972437638709312)) (node (lf 2886000675) (lf 1135030266232471708) (lf 3359035) (lf 990866690986868744))) (node (node (node (lf 1220741) (lf 846761397039104026) (lf 1220741) (lf 1220741)) (lf 8855301943827497320616) (lf 69826572574767) (lf 837768496401563700)) (node (node (lf 7822230220957683957892) (lf 6308888618) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139101174472891) (lf 136905708437688) (lf 9150666010240467468316)) (node (lf 121506572230805) (lf 184725470445649) (lf 3318163) (lf 8855473106447699329120)) (node (lf 125906229502117) (lf 70925010329633) (lf 3195229) (lf 738667309400621068))) (node (node (node (lf 756688309946753158) (lf 1153006175592972314) (lf 756688309946753158) (lf 756688309946753158)) (lf 9002857884217955877012) (lf 62129722695729) (lf 1080981567977685078)) (node (node (lf 88520954929289) (lf 1153018270220681264) (lf 88520954929289) (lf 88520954929289)) (lf 8523341871) (lf 114852675792889672658288700) (lf 9150620980841263448104)) (node (lf 1302559) (lf 16510542034) (lf 3293461) (lf 98415418343432)) (node (lf 57727649128457) (lf 15504023779) (lf 3260781) (lf 76972793921548))) (node (node (node (lf 11745353873) (lf 1153009474127659040) (lf 11745353873) (lf 11745353873)) (lf 3825639449) (lf 2007251) (lf 8486204919017992585240)) (node (node (lf 837756402579759250) (lf 120952453726278) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197744829) (lf 70927023595583) (lf 1117024660526923888)) (node (lf 123705863954589) (lf 6376087579) (lf 3309861) (lf 16576790608)) (node (lf 130304812916909) (lf 135255434215590) (lf 3539325) (lf 792714902975676436)))) (node (node (node (node (lf 2483101701) (lf 720660608143589402) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 1639371844329750628) (lf 1008889889079164952)) (node (node (lf 29139004497941) (lf 90167336108068) (lf 29139004497941) (lf 29139004497941)) (lf 1126004373065261234) (lf 1040503) (lf 864785696924631068)) (node (node (lf 51129505521677) (lf 7382745168) (lf 51129505521677) (lf 51129505521677)) (lf 5436399625) (lf 70926889525313) (lf 9298239982621621616704)) (node (lf 1351717) (lf 12913288357932669026390) (lf 3309885) (lf 74774173319176))) (node (node (node (lf 11208302727) (lf 84668704145434) (lf 11208302727) (lf 11208302727)) (lf 1482931) (lf 62129856946281) (lf 1135006071808557108)) (node (node (lf 10671562903) (lf 140746078945322) (lf 10671562903) (lf 10671562903)) (lf 106115557138605) (lf 17114833147) (lf 9372062967922403770396)) (node (lf 88521223348365) (lf 1744981) (lf 3260681) (lf 9298276029010826690656)) (node (lf 11342766243) (lf 70925010313297) (lf 3342685) (lf 76971182997516))) (node (node (node (lf 352267) (lf 87966299275296) (lf 352267) (lf 352267)) (lf 1515687) (lf 70926084153425) (lf 1135030261064368224)) (node (node (lf 6789122479188201341064) (lf 1062946276331290672) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 17114341567) (lf 139105067180253) (lf 864790096044884020)) (node (lf 12819112095) (lf 5839167513) (lf 3277083) (lf 135801497845808)) (node (lf 101716168319113) (lf 59930430971941) (lf 3309935) (lf 76972794036236))) (node (node (node (lf 9731940489) (lf 90164651442212) (lf 9731940489) (lf 9731940489)) (lf 12953526453) (lf 9224480056518695862450) (lf 8855193843688383250456)) (node (node (lf 102265185853586) (lf 7382630470) (lf 102265185853586) (lf 102265185853586)) (lf 141300197728417) (lf 1153061709118619838) (lf 9372026949020989390894)) (node (lf 123705863938193) (lf 12839366271999406669852) (lf 3195179) (lf 666607517010395144)) (node (lf 130303739076749) (lf 7584161895) (lf 131951059927051) (lf 846758098504220692))))) (node (node (node (node (node (lf 548869) (lf 81371243003924) (lf 548869) (lf 548869)) (lf 1062952877965025420) (lf 8121032805) (lf 1008901980485607470)) (node (node (lf 11879587985) (lf 846766894597242916) (lf 11879587985) (lf 11879587985)) (lf 12953526425) (lf 16980582645) (lf 8855301930079440338968)) (node (node (lf 51129505521691) (lf 6980091974) (lf 51129505521691) (lf 51129505521691)) (lf 9445602264933327044768) (lf 70927023841393) (lf 9298239976024551850036)) (node (lf 123708011454609) (lf 123709890928797) (lf 3178801) (lf 738665111048454152))) (node (node (node (lf 10000343173) (lf 84667093303322) (lf 10000343173) (lf 10000343173)) (lf 97318524526761) (lf 139104127590573) (lf 1008892088102420508)) (node (node (lf 83418980840616371656237060) (lf 96764405612586) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 33539064504349) (lf 2023639) (lf 8486367050803601473564)) (node (node (lf 51131384569869) (lf 129749754937424) (lf 51131384569869) (lf 51131384569869)) (lf 663561) (lf 141304358772929) (lf 8855446078252865290324)) (node (lf 10773348927599102173188) (lf 70925010329693) (lf 3293515) (lf 666609717644263436))) (node (node (node (lf 92919001325703) (lf 84669375315994) (lf 92919001325703) (lf 92919001325703)) (lf 33538661720085) (lf 62129856913489) (lf 1080969473349779520)) (node (node (lf 7895918115861830975622) (lf 96763332050992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996946589) (lf 68727732019293) (lf 8855301938875533361192)) (node (lf 121508719763613) (lf 121510330785941) (lf 3260685) (lf 9298276037806919712880)) (node (lf 15503515811) (lf 8657838113) (lf 3391845) (lf 990868890010042380))) (node (node (node (lf 1206980094170578948) (lf 990879885126320160) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 1466519) (lf 16175169712) (lf 1135043455203901560)) (node (node (lf 828750302635262088) (lf 103361072906300) (lf 828750302635262088) (lf 828750302635262088)) (lf 17114325151) (lf 139104664527037) (lf 1144019870012129344)) (node (lf 35736342732825) (lf 8120868889) (lf 3277089) (lf 16576741446)) (node (lf 828759099802173576) (lf 15906676901) (lf 3424633) (lf 738671707447132180)))) (node (node (node (node (lf 548883) (lf 1062930883168305172) (lf 548883) (lf 548883)) (lf 34637904994347) (lf 66528037642281) (lf 702645114417414168)) (node (node (lf 1204243) (lf 90166933372964) (lf 1204243) (lf 1204243)) (lf 16711622809) (lf 16980549861) (lf 9150548914451132366872)) (node (node (lf 33537051025421) (lf 120952588042320) (lf 33537051025421) (lf 33537051025421)) (lf 1736836) (lf 70927023808577) (lf 8412724209487914467392)) (node (lf 8265006124671490523280) (lf 123160135106716) (lf 3375413) (lf 74772159971336))) (node (node (node (lf 11074117765) (lf 8117360110635189665818) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 138554371768492) (lf 98967590404148)) (node (node (lf 7822122132367603810436) (lf 6979895338) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723570810909) (lf 140754200477940) (lf 8486511165991677591580)) (node (lf 121506840682651) (lf 876611) (lf 141303956119745) (lf 9150666042126304673878)) (node (lf 95119098552453) (lf 6510338081) (lf 3293521) (lf 720652910891106316))) (node (node (node (lf 684626317392527492) (lf 990876587396923418) (lf 684626317392527492) (lf 684626317392527492)) (lf 6936804533563976614036) (lf 62129856716849) (lf 1008922874427998292)) (node (node (lf 1677893641) (lf 96764003221552) (lf 1677893641) (lf 1677893641)) (lf 4362592315) (lf 68727329366109) (lf 8855464068462118993960)) (node (lf 121508719730829) (lf 16443416725) (lf 3195157) (lf 806241099449761800)) (node (lf 26940786647049) (lf 140752589652128) (lf 3178861) (lf 76973196492812))) (node (node (node (lf 94568470151309) (lf 87967910199328) (lf 94568470151309) (lf 94568470151309)) (lf 2023575) (lf 111830139851395718072385586) (lf 7084252369413516525592)) (node (node (lf 85232590831888008332066826) (lf 990895279497248828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 70922862567473) (lf 2089087) (lf 1117015864433901664)) (node (lf 10625756967207516225564) (lf 6376104027) (lf 3195173) (lf 129749620490291)) (node (lf 10994736881380318601226) (lf 108203214755541699262988326) (lf 3375485) (lf 81368558419988)))) (node (node (node (node (lf 89070240841860) (lf 1062930883168501780) (lf 89070240841860) (lf 89070240841860)) (lf 104465417232550) (lf 7315742763) (lf 810731505474502680)) (node (node (lf 14161191059) (lf 90166262366244) (lf 14161191059) (lf 14161191059)) (lf 94905178124558541550665754) (lf 16443547829) (lf 9372026936926361485336)) (node (node (lf 33537319477269) (lf 1153042459476590672) (lf 33537319477269) (lf 33537319477269)) (lf 6912925767) (lf 70926889590897) (lf 9298167925027583557696)) (node (lf 6644129827) (lf 69825498701911) (lf 3440955) (lf 74773099577352))) (node (node (node (lf 1351813) (lf 846761399320805402) (lf 1351813) (lf 1351813)) (lf 8855301943827497287824) (lf 13503521126143666995246) (lf 864790094165835828)) (node (node (lf 7822230220957885309060) (lf 6979977258) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100906021045) (lf 140754200477880) (lf 9298239962830412316700)) (node (lf 103914386186381) (lf 14430150867) (lf 3547567) (lf 9150666047623862812768)) (node (lf 8412526037914533249156) (lf 6510321745) (lf 3244381) (lf 738667310071709708))) (node (node (node (lf 756688309946753156) (lf 738678305187987488) (lf 756688309946753156) (lf 756688309946753156)) (lf 93696104730989123072213014) (lf 70926084186193) (lf 1035951069262037088)) (node (node (lf 88520954912905) (lf 990888681353740336) (lf 88520954912905) (lf 88520954912905)) (lf 12953575611) (lf 114852675792889672121417788) (lf 9150666016837537234984)) (node (lf 52229017165851) (lf 135254360342678) (lf 3326229) (lf 135798813687816)) (node (lf 89464347826474012186542088) (lf 15369789603) (lf 3309933) (lf 1062926485121794060))) (node (node (node (lf 1302673) (lf 990879885260718112) (lf 1302673) (lf 1302673)) (lf 4362543145) (lf 2056419) (lf 8855139800492854706200)) (node (node (lf 86871888846994) (lf 6308888646) (lf 86871888846994) (lf 86871888846994)) (lf 106115691323553) (lf 115457138711704186634747966) (lf 1144046258291196016)) (node (lf 106113677910161) (lf 1810525) (lf 3326245) (lf 7382827059)) (node (lf 130304007577741) (lf 135255434215590) (lf 3359103) (lf 792714903646765076)))) (node (node (node (node (lf 1409392645) (lf 720660609754202138) (lf 1409392645) (lf 1409392645)) (lf 62126769446953) (lf 1639378441600868458) (lf 1080947483117223960)) (node (node (lf 83417800140907063963435012) (lf 1153011673150914596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1126004372998078618) (lf 974951) (lf 1035922482765021212)) (node (node (lf 51131384602653) (lf 140746079060048) (lf 51131384602653) (lf 51131384602653)) (lf 860231) (lf 70926621089889) (lf 9372026958916594040896)) (node (lf 55528894308389) (lf 12913153249393756520478) (lf 3350935) (lf 1152996279988125704))) (node (node (node (lf 1237127) (lf 84669375234074) (lf 1237127) (lf 1237127)) (lf 1532083) (lf 70926084202605) (lf 864793392700719162)) (node (node (lf 10268893319) (lf 846773491667009584) (lf 10268893319) (lf 10268893319)) (lf 139101174472885) (lf 16980598971) (lf 9372080982320913285148)) (node (lf 103914654638229) (lf 6241820755) (lf 3293449) (lf 9372063005305799114848)) (node (lf 11745435815) (lf 53332555735073) (lf 3162463) (lf 792710504929165324))) (node (node (node (lf 1155085) (lf 792721500716531744) (lf 1155085) (lf 1155085)) (lf 1515671) (lf 70926084153393) (lf 1144037460319125600)) (node (node (lf 720660063086346376) (lf 96764406071344) (lf 720660063086346376) (lf 720660063086346376)) (lf 12819325103) (lf 139105067180221) (lf 1080962878159061044)) (node (lf 10671579287) (lf 794711) (lf 3293467) (lf 98418102698032)) (node (lf 101716705222793) (lf 13134604255219359170596) (lf 3342703) (lf 693635711173345300))) (node (node (node (lf 10805715085) (lf 90165322530852) (lf 10805715085) (lf 10805715085)) (lf 12416622761) (lf 8389599349) (lf 810742501127651352)) (node (node (lf 1286173) (lf 140746078945350) (lf 1286173) (lf 1286173)) (lf 141300197695649) (lf 140754603131070) (lf 8855274923874838855732)) (node (lf 123708011454621) (lf 12839492374438441861148) (lf 3244331) (lf 693629114774667272)) (node (lf 130304812884109) (lf 8121032807) (lf 131951059927107) (lf 846758100785922068))))) (node (node (node (node (node (lf 155655) (lf 990873288056635412) (lf 155655) (lf 155655)) (lf 1062952877763625100) (lf 66527500738601) (lf 1080962874132160564)) (node (node (lf 88520417976457) (lf 90165322760228) (lf 88520417976457) (lf 88520417976457)) (lf 16711688377) (lf 16712114405) (lf 9298023787849274884120)) (node (node (lf 15944730714125) (lf 129749620686918) (lf 15944730714125) (lf 15944730714125)) (lf 9445602263833815416992) (lf 70927023841345) (lf 8855301948771138011194)) (node (lf 7084274890716363292816) (lf 139103322218653) (lf 3211569) (lf 74771488653320))) (node (node (node (lf 11074084997) (lf 84667764391962) (lf 11074084997) (lf 11074084997)) (lf 106114751783081) (lf 138554573168868) (lf 1035913685866692636)) (node (node (lf 117108525703317) (lf 103358791122986) (lf 117108525703317) (lf 117108525703317)) (lf 68723570860085) (lf 2039929) (lf 8855301932278463594524)) (node (node (lf 85837127663781805736280084) (lf 140746079191120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7047094281) (lf 141304224751809) (lf 9372026969911710318676)) (node (lf 99517413499043) (lf 53332690051105) (lf 3342667) (lf 693631313126834188))) (node (node (node (lf 92919001325701) (lf 1062934181703188506) (lf 92919001325701) (lf 92919001325701)) (lf 93091568025198314593337380) (lf 62129856913457) (lf 1116998270368809024)) (node (node (lf 1253401) (lf 96764003139632) (lf 1253401) (lf 1253401)) (lf 139100905906333) (lf 70926889492573) (lf 8855401018067335692328)) (node (lf 103914386137229) (lf 14295916693) (lf 3293453) (lf 9372063014101892137072)) (node (lf 15503515783) (lf 141302345474209) (lf 3424613) (lf 76972122750988))) (node (node (node (lf 95118293082253) (lf 87967910117408) (lf 95118293082253) (lf 95118293082253)) (lf 1564839) (lf 140753663525040) (lf 1144050654458658936)) (node (node (lf 1269787) (lf 103361475559484) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 139104127525053) (lf 1080980470345105492)) (node (lf 10625612834976808796184) (lf 991329) (lf 3293473) (lf 16576790598)) (node (lf 828759099802157192) (lf 16443547813) (lf 3449251) (lf 738671708118220820)))) (node (node (node (node (lf 548899) (lf 81371243085844) (lf 548899) (lf 548899)) (lf 61026184060971) (lf 7584161833) (lf 756688309945958424)) (node (node (lf 1812111379) (lf 1062939679261245476) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 16980549845) (lf 8855446045267516456984)) (node (node (lf 51129237069837) (lf 120953259130960) (lf 51129237069837) (lf 51129237069837)) (lf 1867908) (lf 70927023743073) (lf 8486511185782886891584)) (node (lf 1335331) (lf 138553499295900) (lf 3522869) (lf 74773770584072))) (node (node (node (lf 1155205) (lf 792718203792261146) (lf 1155205) (lf 1155205)) (lf 106114751733905) (lf 1135039063399366828) (lf 131952939237488)) (node (node (lf 7822230220957885309074) (lf 7382548522) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11658900736126696718364) (lf 1153058410315284664) (lf 8855446047466539712540)) (node (lf 86322065875085) (lf 876635) (lf 141303419248833) (lf 9298239994716249522262)) (node (lf 125905692598437) (lf 70925010329681) (lf 3342673) (lf 720652911562194956))) (node (node (node (lf 756683911430455428) (lf 84669375430682) (lf 756683911430455428) (lf 756683911430455428)) (lf 9002857885867424759972) (lf 70926084186217) (lf 1008923973939626070)) (node (node (lf 2214797321) (lf 1062946276331094064) (lf 2214797321) (lf 2214797321)) (lf 8523358271) (lf 68726792364093) (lf 9150611973642008690728)) (node (lf 8117414157133615939724) (lf 1098999269653364884) (lf 3227925) (lf 98415418064904)) (node (lf 57727649128485) (lf 17181712544) (lf 3195245) (lf 1152998479011299340))) (node (node (node (lf 94568470126724) (lf 1062937480238071840) (lf 94568470126724) (lf 94568470126724)) (lf 9076653869361316282518) (lf 2056437) (lf 7822122132363240767512)) (node (node (lf 85232590957989897477251082) (lf 103361475838012) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 70922862567457) (lf 70927023824991) (lf 1144037462198173792)) (node (lf 10625756967207516209176) (lf 8255152219) (lf 3227941) (lf 129750358917200)) (node (lf 10994736881380117200906) (lf 108203214782563847118569510) (lf 3416479) (lf 81369229508628)))) (node (node (node (node (lf 872488965) (lf 81371243282452) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 7449960491) (lf 837753103238774808)) (node (node (lf 7748434236364146507923) (lf 90166933454884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 138001394393243) (lf 16443416757) (lf 8264898035527627112476)) (node (node (lf 51129505521685) (lf 6980091984) (lf 51129505521685) (lf 51129505521685)) (lf 663623) (lf 70926889590849) (lf 9371954901322555981888)) (node (lf 15235063971) (lf 53332690001951) (lf 3506491) (lf 74773770665992))) (node (node (node (lf 1122439) (lf 84667764621338) (lf 1122439) (lf 1122439)) (lf 434227) (lf 13503584177088541573166) (lf 1008905282241953844)) (node (node (lf 2080579607) (lf 129749620490282) (lf 2080579607) (lf 2080579607)) (lf 103916399599773) (lf 8523849851) (lf 9372026939125384740892)) (node (lf 121506572230797) (lf 14295916691) (lf 3383707) (lf 9298240000213807661152)) (node (lf 8412526040113556504708) (lf 8657838173) (lf 3277149) (lf 738667311682322444))) (node (node (node (lf 106507) (lf 738678306798600224) (lf 106507) (lf 106507)) (lf 1515699) (lf 70926084186161) (lf 1080987065535823968)) (node (node (lf 101715094446217) (lf 8707854091473201627184) (lf 101715094446217) (lf 101715094446217)) (lf 12953575599) (lf 114852565098911132447113276) (lf 9372026945722454507560)) (node (lf 10805829787) (lf 16510541974) (lf 3162395) (lf 135799081926668)) (node (lf 97318121824393) (lf 15504007331) (lf 3342701) (lf 76973196574732))) (node (node (node (lf 1433759) (lf 1062937480238268448) (lf 1433759) (lf 1433759)) (lf 8120639529) (lf 2056403) (lf 774711505085333528)) (node (node (lf 102265185861787) (lf 6979977286) (lf 102265185861787) (lf 102265185861787)) (lf 106115557171361) (lf 115457138711704186634616894) (lf 1144050656337707128)) (node (lf 123708011454623) (lf 68725718605853) (lf 3375401) (lf 16576790632)) (node (lf 103915460010125) (lf 16510673062) (lf 3383707) (lf 8117360107336654782484)))) (node (node (node (node (lf 2483134469) (lf 738675005982015514) (lf 2483134469) (lf 2483134469)) (lf 1369155862660497448) (lf 1639378441399517284) (lf 1116976280136253464)) (node (node (lf 83418980732527781374738436) (lf 96762392346666) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1548349) (lf 2040055) (lf 1080958479038808092)) (node (node (lf 33537050976269) (lf 129749620686928) (lf 33537050976269) (lf 33537050976269)) (lf 581641) (lf 70926621089857) (lf 9298276011418640646208)) (node (lf 10773132748219717271556) (lf 12913288357932669026334) (lf 3162443) (lf 74774173515784))) (node (node (node (lf 1368199) (lf 84669777887258) (lf 1368199) (lf 1368199)) (lf 1466531) (lf 62129856946257) (lf 1080966174814896186)) (node (node (lf 14429659287) (lf 846773493948710960) (lf 14429659287) (lf 14429659287)) (lf 106115557073053) (lf 17114816699) (lf 8855446048566051340318)) (node (lf 121506840682645) (lf 7852499029) (lf 3178765) (lf 9372081019704308629600)) (node (lf 11342766215) (lf 70925010313249) (lf 3211615) (lf 792710505600253964))) (node (node (node (lf 1206980094170578948) (lf 792721502729797664) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 2023609) (lf 62129454063665) (lf 1117024658647875696)) (node (node (lf 828750302635278484) (lf 1153018270220877872) (lf 828750302635278484) (lf 828750302635278484)) (lf 12819325087) (lf 141304224653533) (lf 1080966176693944378)) (node (lf 12819095707) (lf 991319) (lf 3326235) (lf 16576544838)) (node (lf 6789194545579406164104) (lf 15906676963) (lf 3482023) (lf 693635711844433940))) (node (node (node (lf 11879456909) (lf 792723699068698660) (lf 11879456909) (lf 11879456909)) (lf 12416622745) (lf 8121131061) (lf 1080958478770372632)) (node (node (lf 18143888236565) (lf 120953259130950) (lf 18143888236565) (lf 18143888236565)) (lf 7121298999747529801888) (lf 140204511772862) (lf 8265006135112823734324)) (node (lf 106113677861009) (lf 12839492372788973043740) (lf 3260715) (lf 693629116385280008)) (node (lf 846773498580074636) (lf 66527500754985) (lf 94568469520412) (lf 81369229738004))))))
set_option maxRecDepth 524288 in
private def p15301 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x105c0f549c382be270a4f8c08d013d178e1a085e293df023c04f49ed811a03ea4f5c3e5135527a6011808700d1279e0fd802d00dd279603289e38aa215124f0c28303c1277e1e3838e93bb0fac37849db892a094a4ecc057082e265c2a485388b7f16442df40b5885210b426f8468815f02d400980ae93af0b742d149d58a66154a0b8c54100c90566040803702e2056c0ac85c10095274e26f842693a30f944bf44ff803e064403284bf927212aa245c03507ca0c4a170c2e1097e13fa12ac48b04a9273e105821e939700d44e549cd8ab60cc24e5c3e5061d24d606c893492ef0db44bb49c98a9201924d0c53f00c9260619b809692fb06440f5497787420dea4b3c30d0927124c1f4496580fa25924a6c94d03d5255e2d8837a929b160c29c4187806e061a2dec36d0b79251609085ef803a01922f5c41d0bd30cbc1be45e781a617022edc34106f500462e080108b8b24cc1b885c501d9171e499837101e2171600683548b87023c07841878102061a24ec373093917060eb81dd04dd16f6184835489ef015c4be449d803a176a0f4c05b03d107be02d81ee87db12741f643ef893a0fba0f6c05b03d912ae02d8944893312642554247893613da078c05901e103be02c80ee81db01640764237846e091a031c05700c5019602b80648b4b04a44b345a3847a26822cec5e70b8d160e2ce85828aeb16742ba455f8b3a157a2aac59d0aa916462f585908adb17ac2b645618b8615822d0c5ef0b89166e2e0859a86ab17a41aa459f8bd216f2198c5a3066116462d0833089eb169419843558b3e0cc212ac59104a90b4e16984f486730ce41aa43f589460fd2470c49f129913e624f895683cf128c0f344a1894213e227fc4a109fd12b624f84ac89fb128427e40978482025a1f8c4a307e10fce25183f287ef128c1fb4199847e06621a9c4a506a50d5e25283568bb7015c083808f12ee0192029c05311c1061e06a8025009900f604280d50aae07740eb8981007a061a17ac5c10bb5089e02b841512f900f64c0808505ea089c137803d00f1050e043814291d3104c21b414382860156011806880a70c74474401180a6004402a49c7899e0df24e2c0cf077205ba4e1c15d04dd27064c4841e937f14cc2ae45598bd615622d9c28305fd14de29b85b2937b158c0b749bb87b225fa4dcc453124115062f58540936f06bc0f1496782ae259a4dac4cf083925264a482208aaf00dc012804a8a97155c04f85e90a9526ce08181150fbd26c605d8982835b06b40d7830e935f266c2d545cf8b9e17ac2d5454d8bd615324d6c26905fd26ae1a580330625178e065809e8a9f178c2a749a9837a085214dc23d0535256603d8958934f00dc011807b009d15a62ce856882db0bac0b649a5827e0d2c1c949a3811e02724d0c4bd0535267e09580688bb30a1417f45998bb216622a4c59d0a9115962ec8564933b161c11045798af217a42c2499b8bd616ca4ccc07d028601a24cbc01700c126562c585ac90cb0f0c432455b8bb2156a4c9c92900c126461ec898f86760c424c6c4cf024a10744988062931710744c4c5d50b71252e120823f002924a6498841c90eb0ed41e18874923b005c0e9894a8b1717042c543b7876e24741d483b5125124761db8915074224721dbc3ab07820edc4864987802601ba4c2c03306960c3202fc057003a044c02f4983809e013414480de930305640ad826e92ff00a4187497d803a01944bdc931083517562e085d492f300d4188435581820d524b9c4a105c225ca27dc4a109f524be049801489eb12dc24d8505086613d214cc23d053117de1a3847a8b4f064449744b3893e12ca29cc5a706610b7e2a4859d0b5d0a6616f8298852b178c29c42398bd6173a074c23901d20a522fac239052912d624f84b4895f17dc2fa428b893e0a2c257430584d20c124bbc0ed126614fa4bac41b12870f6418745938bee164a2f2c49f095d1786230845708962492258c49f0961163e24f894288ef11dc27442078846081a29ac5350b1d092611b82488bbf128425d84f88b97179c2f242538476094a29bc5eb0ac5122e2ef85ca8503127c2458281095d11b629b85e108d90fd61e983f492e712fc27d4971892a094214ec23d0539093e11d824e84a308ec128429d897e0a724b7c415083925b605c80e08aa317642a8424d847609324a8c4a5017e0cd41aa44eb893e121c4a8448d891a13ac23a83e892d708f414c494f893e25aa247c48f09d50c1e24f894e81cb11bc23b834e81bb039412e80dc86070c1c12c8302926f0cc403289370b3d25ae1458489096525a638b87390a3e1cf23a2c7190e8a141c3a34967812603d24b2c14312c700bc03449618276257e015806892bb07ec016806a83cb0a0c0f2895b84ce0c024acc02b029201a24abc28709692556017830e92a700bc03541e783820fda0f1c1e304b6079a4a8c28b0965253e14684b2929b121c256494b80c2087c4a4c5410bd6161a0f5c05b03d5251e2f485788b6f15142c0c5d90b6d14ce29985808ae717042b9457b8bd615ea497c01f125e018602b8060928b105c10781ea92870a2c258c48509612506027804d127f0a240f0493d8882106a49dc415083507660ec804e927315e449bc5e90a7d24d6069826e926717a42ab49318baa17042a3492f834224b62a1856f8bc615ba14ec2e10539) (q (ReplayFast.packedGroup 6 0xf3a560c8b31536209a55fc12d151d2af620a8788937311044dc440b8202102c07649f593ea22d255dc2f102dd21460cb8014902b1fbc4e487e681db040407644b7902a041c4284013802612da55cc0cd0216027a55bc29112612ad614784c305912ace4c484208027004c0ab812b01e9286e02c837114352ac61078a25882e06444a641db80b627d206cc1571449009e01380d903b5268e16b82148207040c064824513452abe1768872955b11042df49cd8196273216dc2db09f92aae1488a7a950f016c5434585841e1612503c1c903691076209841c8bd7133c08e85ea8b7f083c110439d80b20dcc2df839c84d309a4503449986e61262554c3eb086926564ca821e81230094068809101592a9e09880f8818b034404880c482db05540b6433186e20444198445188a210fc46e492b889a117c49542dd85ba085221ac417086905b6081816c8aef175420a8aa7127507562bb81d4954f14cc2b98a15043225f2550c371154114de0b7853707012a9610784369437104c2208a1a94db0a545364aa38016028a550c10506f52a7e09b8390939b04540b7454b8192281407f808f0a9503be0818291126226fc077439d82aa0dcc1ce49c780b20dcc4e68a049317271c267898a8b0b0bac08182910442297c2c24a9d89e21c72055c093026202aa54dc059151110d61078434953304bc0794a9785e2088a518ca3115012a5608c811f0fc52a4e08c812510d12a461b8810f06f92a3e0ab80f6951b0214109815b00f1155e06a8556951707cc52d49f3832227ca544c37306a92a1e1b6841706a909061b8836d108503be1b9815501dd08f6120823d01f12a164f280a283b7076c0254a83812604c4018824b01652a061d8833294ff28840324a7d892a093a51ec0d10aad004604480108b8f04442e341a5804206922e2c0590b890b2e2ef82ca92af04144ab498d80ae263251bc3711479103628a840c8657003c195499f804a28da25bc07d133d0b3e16784b687270f1c1c9427f805e0c32054c27f01510ce625283388517121c1454a7b882e07ba49ac12d071d179e220843480df00bc037403b88a6106a01cc13907210046008804d0bce013a008c03b007224d400848f183fa01aa475c8f111d529e614685e494ef292c16f8a52840308044a948f1864623c253ac56f0af929ce1b6837c940b03fc5024a7183f610b24f7c0ff13dd29be24484ac94db010c00481a094d700a41864a69805601ba533c33506a5283e1b6835485730ae44eb449980b20a4420b8a0e81e7024c07942cb89fa25cc16d82ca88fb164c2c6440d88fa103424c45278a4e0a1c2584a65890a12b2531c4b90be9298617184fc896f141c123c4b7048d297e4a3893303da07a4197800b01e124b649681a294bb13841c745998b3215122bbc4af0aed25ae16e896a94b7139c2154a5989120c1a52bc371052228f44df893094ab0ea41994a538236018a13ac21f04ea0882528c14d0059293e0928062949b06442554a47825e257a016c02d148d292e1de8332949300b40fb806a938b0bac08e89c4948f07dc0374931882e24c2522c28903bd14ae295818c849b09fc1264a43819605a22e3c0590522105c2e349af935e0df2327c3510c9d290621a85dd8b061772196c3d307e10cae195800d065a28f41488a3f8aba14cc0f74a3d852204440784a3b826e015251cc27d049928de04880d1016128d61d183329253133c209892887db0f441f6455b887e0cca198c059082a0a4419884f50ab614cc078800b129d271e08e83a706da271a519c459082a0ccc518c5cf08351b3e17886ce941b00a44d849c9832207aa3a0c37d0b7727242dd472b80f6254a2dbc5b700c51b4e01783128d9f0f140b746cd81921a46122866a8d1b08b4181468980520c4a1b4c14d00dd02f602d8a0c815302a41b440b9817a02e400a4393828a13841c9440f8646231a0d2c1cf048a0692060c0c10029102e2ad854500c90da624b825086bb0d741b4868906ce1a321b4c36b06d21caa1aec35d06be0d8434844098a6a17ca1fdc3fb0816103c36940ab806202aa202c31d06460ca43c64403880a102420784030d9d102620286d508121d02202c40b082210143664a2b868228aa517c459066528b6220841c945704844a285b78b6e0dea505c05b141528a60808062944f013402781bd127d24a64948064944b04b407a4a23868225da510c2df0665253e20a81ee83ab06e41fc81d488df13f4250825908de1792498c20f03d90c46275894f062113ee00f83db126112ee25d84fa943f007c0304a1d851e07b250dc3550b9a10722fbc34d0bed164600b811b00c903ae2bd854100ae10542c8806300c203ac00181ee9433033404f4a178baa106a2bac41507b6106c50a85750bad28560c881a09263106c4988060942700740304a1180f6258a507c9cd01e1283620a841b0baa13d24fac41506a911b623689f4941710542c841eb882a07aa504c00b03d501a609b8068940f09ac10a4a05811e03b232ac64f062a1952501c3df07c611ea4d8c9b100992806112804e93ff110427b40d7804a0d2c4d580ad0166125406b824e93fb09bc06b8556927b104c49e49fb809e05740af85c092af0dc407683a71266255a2aac5550b7507660138037010607624fcc007013d27de099809301f127d62f684d081db05541b980ec93e7) (ReplayFast.packedGroup 6 0xb21ebc1c507ae0fca0a5c5e9083d02ce0a58093016627da0dbc1b7094a1c4c288873c894b143c2918720836f147c28e85090e2d00c6018824b036d118e475845b11dd04ee09d89e88863043c0324335877e2aea18dc4890bc903c62af858301e103ae2a08061000a03aa137c0030955099603e896084c712ac10782618af2087a12bc03d04ae0cd2023c047008a005212bc31904c6098412b82650ec60c6c01e826e847700d40fc823a88170f940ff43a78c6a18f41538648873f0aac15186fc873b0a9c4a7438d83220dee01087da847f0cec535423b847e08ec1f281b6866b0c943a7403d806e00f2126c933146d08d62e685b1083626441bd423181260a5c5534159823a0562114ca0f0a7d089619487d2827303d409c805282cf054c1508166842725ec0314211862e0c7c00884050f2d081e147815313d90776316824d0c2107661488ac88393048c0acc4cf0701020e54385b1074d00460ec8011010603463b9876706321dda041c083002203440ac83230ec905660418011062e034625184a50ebe1dac231876880230564068801102c30c8c484415981a2004447d40d180220c5c18e8920814f04844a28ac70a89004601b8011007b00a44a54011802200f4041803700ef258c012804d014e09fa01ec011007a058403b8905064623d203bc011007a058403b8091844a1f2203bc011007a058406880770122055619188668123024405dc323107902461d88091003e02ea03bc011007a05840688863106e0554008803d02c2221c00f8863106e0404454841700ee23cc2e289a081230dcc0aa810100ae102c032800d0a7e15042cf8a890b560e7c2188a80807b009401b8083151a155c01e85c103ba0564048416182c2081c0e483190fa107260b0820703920c6443541c982c2081c18c80d102c2210c0808161112a007c068884300ae0c24459841700ee0cd44864077832200444d5807707b2072450a838d0ad6014c4a38aaa840f0c5c48b41e7803e01920b0c0d1063a079a03bc9ab006e020c51e838d00ee01e4108821313f901de041816105b201dc11a82070461079e1148083006e00441ce83b103cd0e361a5838c83cf00944c2804f009a0f2c0f380bf0ca90e7618488b5108a105c1d6839c81a30044041803701a201e401289fa81a3009401b80830422084c4fe80d10b81118e1f583510ca110fe4df85c280bf016c5124011806e017c5468029002108a618b886c80bf017c011808314022b12112c3230f85082e254873481770c8c446405f80be02ec0ebc323062e1f2205dc05f017605ae191815f862e223205dc05f010600dc0af80bb04160c8c401893910cd057e18b805f80be031e3e9831d0f85017e02f8897063a221a05dca0d00f1017e02f80bb018e00a401b8083136105761ec8688818f031c18e8862818f082c00f831d0ffe272445440bb923e020c01b81d7122e01e40a9886d1016044c00f802900ca12742a38545108a14cc2cd856502be05742e0804b017622d40638a9b03e60eb40c88a7b08c6014c0b582a30d95075e00f820b1581068620b8a4113e502ee02580bb0461017e014805f03420c8c21d84130f6a21543f38113128613da0d0c4130f6e1fac44b8857022610fc4dd84f680bf104c01b8083159a07740eb81e70f4a10ec1ed81a1083617342eb8933128e152402f80791386089418c87a70f8e1e8450287ac844b007c03283190fc1017e1058225045225f44ee87b910b2017c3f641a18f4a0f6c21d8acd03ba075c0e48413006e020c3d58079138606843d487af0f461f0c3d887d08343007c20d85cd0ba215bc50a81a1001e24da3d5c20b10291e9656681dd03ae104c01b8083103210fc50b87a50f920c243d589c314e601e250bc43f0826007c030897f0a8e0f6450b4a73844a08a43174819959a07740eb8413083200dc04187d311ee202c48b801f061229cc42289c300f2082c40c4acd805200dc041804e902b0f6c21d8413102a1eec3e189f307d6290240ac01f083617342eb89470a9220544be80650226216a40cc7d3003e206204ec021022a091404e4acb86a21ca205fc0bf06ad2b260c88a7a947f0dcc08489c7852224b60c88417147e170a3edc24503451ec618489c68b9f047c122892d00c90e3e2e7838e8f571f6c3d889c70f552b1e2c08a229403008c01b8083140201aa562c037136326c403c49dd888a27721cec35107392b0e2a88570846b00dc041821300f20b6411a447788e611da4feca3d13f90346068804c818b139c0624939915a24e402f4ac1901621b444b8921116a27260898065127324e44f94819923e202c4368897116a044c032893913911f863f0811302021f723f0c819020e1f8254dc037010601e411a80bb81760d1614280de812b0d1404a80ac81630b140584a7586e20dfa365c86d14ea014c44b86cb124523be477844911d51d56135825b01bd1b2e122875481e303c400581ee856b0a3c53d40b3856a02ca361c6c90d9614443614a9589ce10b253aca9500a50e360a5838c926f22e42098ac08eab0bbc157475394ea285220ec4c7083909be3aa875304dd107621e841c9253047c032438f882610fc20d433586e224da127c1251251031609c838e8157092c0554091818a0d4c23983350122267c09e824e94e7041c54d89a0871b0e345618390874f0e9c5394ac389c2))) (q (ReplayFast.packedGroup 6 0x208e18b8823119920a618e88cc90470c843c5481d863e1e5a2edc11b0bb5206e40e80529033206440d8796903b0ddc557885c903720643c581cf0f0920663a788cd03a2220240ac3e50e851fae08785b28fc30c6441740eb8126214411840038a820184001857b047225bc4a782a901d51f6e2a78243014117de2a0857b04dd08c611885f715051d0e27387428f8f14041e7464f94ce193a3dbc41715491ec626f842a8f5b0f2432b45bd8b7a14fc52947ab86a2194a1d1c36d074626bc51a47a7829a28422aec8d712ba220a24ac14100590ef61de81548403021c1004219892a1b4a0f4c1910042023c1488a37048a15742b98533033e08640f4459b80fa08061be8200825f021c4ae4111825e279a078c11101e105662cd81588eff080c375477d87860e3a37bc2eb13990dde1bb876905de1e92377c5070cc508ae16b822a838f00840e346cb899e00bc13f830f06760f644e08158838f04540e344c1841e07aa1bbc2eb0d95083614b84c0824f04241a640eb8af608e44b780eb141607ac4a78377041a049a376c63d06251ade107800303d515fe20b820f14ae0dc4195800b0e91107e1ed837a82ab0c5c0aa439d949a15fc2c082fe86630cac1984261848a18e2078c41706e20a4407885e28347107c1ce81a28253083c0e6826081e704a4079427d81021042128c49704fa09420e0c1c107e91a362a78aa289bb259c4bf437d80fa1ada1bdc4cf06f9071e1228aa306f5029647983a111e902860528001014107160e281c7002908be11784dc8807100c1fa829a88130aac204453185f614c223ec11900c5092612e89ac81d3092423e80e889a30b0434644098906122420484d08d770124522454b90560a4444f445188a223343a5891e88a3152c22888da862b0c5447b45cf8042173a27dc14509f5178e18486ba8baf14442eb4579889615e202dc05b1561175e21c85d68bb3045c2f141038036040a2cbc25b12b5122613884888363125c12941a7834e06c400a430584ba0c1226cc337069d0ed608f81e685ff0dc408583b48577116c26c4289863e23fa141c28305121bbc28486ec8513143c28e86f685071bcc37a850b0dd508de09981f1123d03862358409046d02e614480b9008e03820d5c1ab147105e60bc85d884570a0c11582fe84f709ec15d82fe85170a2c2174561830a14bc346412794c6049c2b0859686370a1c18d442987ca10a21ebc3d7002915ae03d856a8ea71d4c526475d88261054457437d86e20444559837c8e9b151c50f474383f210ba391c18f140d041e0fc8a94806307e401840b18e6a1cdc28b8710813302c408380990b671dfc191877c89f70f1c52e40998132041c41b831d108912de1c18a6a8133004404c40bb9442287a04cc5b309f6041c05d8107003a026418c84b7109e0ea416f45c191c229bc18942df80c20b7c51744fb820e047c27d8323106913ee07e810702260d3427d801d0b661c8c0fc80610a8e15042b985ab12fe0f643a1832307521704199846110a51d0e42788231052073c50a47238b8211a452d45b3820e0c8c41744fb820e04844268121020e0c8c42040b1864a041c1948844815b02c4056403980660d2c01c44dd8ab616ca25dc3eb02650d1e2098346885b21bc1918876869b0d3440d41a187d6083c0d0426184c229321a6c32310390d1e21d84fa84df09bc030403189160f941a683470062065c21684dd08f50b8e17184ba8bcb0a1c2f2448989060aac11b40c3891229e2033c06702a1030606180c08da3177c21546bd93ce0f94245838914e1166e19d859a8d77016c20b85388d73005c21885430a9e190604787a68b4300f42d045e98b8a17a439145c98b7a14fa2d0c75d06521d3203fc07f12a50f461e885c90b420f7231dc63b0542190235bc14112c51ad601a830c85b3141435d42d1803a0b4216bc2d905ae1042168c121128a278c05240e985a203a2208c03700f110061d4887487f70b5428a85030d6d0b5635a86b90a121af214dc29b07f60ff420886d085370fec3a184010da906fe16a829a807f00fc03c41bb837e06ea3d3c01906822ae23d2c8bd063a22fa3d0c4ad11c2121421347778af6282c107800f03d506ee0dd80148ee7006c021414b933608e40a544d5828e13522adc26704b2077a1c7c38f0ab51da646984d98646237a26ac1fd14d111ae26a846b09b11d96288873e8e8b143428886d48b8717143a285c30e391d8e12d826b01c51d3e0e681d30265171627685c48e9711644dc454b88b224aa228c45908a1103600c854a84ef09dc206474980b6253238fc543052a153c4fc80428bb70ee42db43b5876a176a2f3c4130bcd098e0c881cf04c50fa623c83e884c7111c13146fd88462552365c2f111d519562098a2c8c7b11e4238834e8c6b00cc186462d824a079a2f5c35108a61ca22f4c5c30e8a175e2e185d68b8b17a43a285c30b8917a628485110a0a1c7a2ebc51b0e95170e28f850d0b85171628485030e35170e28b874882bf0eb4521413382be225a06bc07b147502ce014809302660d2c06b8039816600e22e0c4df13bd04ae09589e8849b09342d8459b87b21b4a2c1c1fd06d101be0a081fd00dd15e61078a5305e225222b5c14712bd157e20984411369155e1de8459149616ac4cd82390bd5124e4bf849314d5148e226833289ef005c03244a5826a) (q (ReplayFast.packedGroup 6 0xeac28340b181d2140405840e9816e13c428080e902cb0edc28340e9816e13c403a84190886243c3e9836d074a05940f9823701d2014a0b2c5010da210bc11d873f07c614542f2873c816f02dc1d584cb0dd502de28080b701630e2c537842b075602c416d82f8816f01d43eb8913073e0db405b812583e607c4029889b01d3007c09240b78a021b44217823b07c61794141409b912202ec3e6407580ea14041e780750a0205ec2ef8165013613c433181810d2a14841e4409b80ea05ec04d84b70a020f2403a409b862e0a0203ac3af02ca141c278850102f6177c03a809b016e196418185e910bd02de28084e5095a06dc16086ea81370ebc0b2850709e213cc277849b0cae0c5c280817b0bbe01d404d80e90102140453280b70e6a06dc1ef817f03ca1cc44d5868f0d92101c3cf80cd102d03a61d7807502ca05ec28085df062e195c28384ef09e2026c279849b08ea020405bc50114ca1cd40db817502fe165c0f286bf0d1e0fcc36480b704f21ccc1ff81b907de1dd412a409b8a021394256829f0e6a06dc16182bd056605d40bf86af0e061c2435f868f013609cc23f80e882f70ebc0b2828d09e2141c03a8317050e14041e785010f42061427e82e105b6099c12c842706160fd433283e502f60784154829b11c90a360b283af0a0208cc14683ce8617140428b846f0bad0a361d78165050e08cc18b85010616061427e82e105b6096421385170cca05ec15488e6850f05941d78501050e0a341e782a18a021cdc28383cd0a06199c39a428d902a05941d7850104660514185818509fa0b8416d8259084e0b244c28970850f05941d78501079208ca140c909064e1e420c2c5c3030a1472119c5010e6e141c1e6850309f21cd20b2c0750a020aea03ac233075e14041d1807509e20f3c2834075874608cc03a8501050e177c1e783af0cae059414084e30a0212b20b2c3af0cae095c2808165050306dc11686ea82cb11d423b84c3093e0a0424284b10a4e11ec381828d0e2212f43478709054221840b288ec850f08cc1d183af0a020f3c2808507079a13b428c828709960c6a1d1c23300ea0ebc280844908b6118c43c82ef0f8e0e8c2ef84d10a0b140431982810b1e149c09986c30dfe067438684250dc1134614181b70a02134428743a3875e140428282db074514161d785010476199c282873f0a2a1cf2282c5050a121cea333c5e507c6109a119c28b09e20ebc119466587ca29f2185c50114de238418545078a021ce416d85df074508ce22485010466141c2ef866303021a5442c852189c60e0c256872706ca1d1a283c449046614043d0850705b6021428b45078cc606142e142338a0208cc29084ca879b14041e6428b86460a2a265c5010cae08b41e6c507074711bc05842f9847608b432e85050cb508ee11d87650e290a2e18b890880eb0a2c17c850103e61b441d783a3079e01d21d1c28b05f214041e683af03e61baa18dc5e509620f8c217416582ca0e8a145ca8b05150be618b845b08922422145c501075e0f2428081f30da20be4042851081eb083c2fb899c80eb139c280838b0a320c6c283406d826e01b44c3807501e908ce28084cb0e720b9c2ef8a6101620a2c11945e98bd2218232cc30306ee1c42324c0270601171610b820f0b8a298438e85970c91192e4588893086f083c21b4649842e083c4d186fa8c7f09041b988408c731ee452687b282b7020427e8a6102b61042180c2d70601171637d82db0df110de20b84371499132e39c82db0e2110de2ee8436824b132c09245218bbe1ce2289c3fd0de5118636287450dad0aee15d84610c722332285c69f0dba0a9436f41b7836e171428585210a261d1a285c5c5036e1c7428587188c73112c490439f92260e9448d42a9873e0aa2153c63f0cc20a9c31c44618886117446842bb88c20aec22488dc8c8f146c330463394de122a28dc645055618e2287c51b0a1e197c28586628a37197432c85090cad129e2238aa88477146c3194031847600c2070c48301c1068622381a087f7129c1fd44e9814e1ffa092c1250e8111d6238847509d118ee0aa886285531c6c35382a90e0d147e1d583c11195146639a85190e6d145e28b863b0a36147c332463b8c8e145432443bb8c760e941dd88ca8c7723541d788c88a3b197c33185030cc1141e39c87370a0e1c42288c6430cae144432e450f8a3a143c33342a38c8a18fc15186608baf191437786608a33140c39c450d8bae143428f85110ccd143632f850d0cc5145e330865f0a2e19121a2c249068902c605885190e76147c38a45198a36146428a87128c67141428c871686c719fc37983630dd117a617687108baf191432385090c950e7e1cf870505421c2a1d3c3a70c760a8c15586328b8b06dc4b487350a1a1c422e1c5c50bd2170c2eb85150e41219e19388ac90b314041e4485786521de2112c2250ef1214e202878e90a312a43d083c90e690c9620283250f1d213e3e984a90fb12136012892e908704cc19188868d1b0c8c45642bb88be0aea17fc32312090936047824d05fd173e45880a711650ed6129849707c61a220d2c245076a173c34685428147008412281a51586028a1c8ca67072120f600f801d0fcd20be18b882e906b0f94083410d813204343ef4599803a24a2157c24500ca166415740f382ae03ca417c31f0f11) (ReplayFast.packedGroup 6 0xec418b80390f1e1e1c3c183db146500e618b895507b228cc4334005807e03a4000859b0007000c0aa8317076225541ec8a3310ce1e1a001c31708b20ea451785ab047201f424a896312a6195c4aa817d07b206cc210893b0a36229a000c03f03ae000c072803f08b203a418b800502aa0ec45408a7701760b7c2d58889000200742ac80ed0fca02cc40f4005807e000c07280e902aa116454085ab0a8211f42ac83b105be0004076801d14ee0c5c12b8029006e001422c8a810b56150423e855907620b7c00080ed0af6007418b875d007228c413783d91356201201cc7ed104a00e445340058ec2200441c80eb11c5000e074803f01ca000c22c83170f9e0ea452a85a9010217ec32b87cd078e082c3e2400382c6116418b8095075202ec51782df0b56001400e854100c6000c43d4095875228bc2d582df003a00140b184590a82018c00180fd005205c40b280d513560d2c04a80af06a606cc05c4171875228bc2d582df003a00140b184590a82018c0018317115628bc2d5854100c60b7c002801d02c61164001816501aa0c5c527810f104a02ac4534165862e1fb2072c03f01830c5c19240bf878e051417d80bf072629640c640ad8dee00740b88562807f00fc04bc8f9063a247a022c097037500fe09c874b005202b4074803f13d204ec0958087028605044a98053008a02943d588f3106e0cc445440a594ce0d5c36981a901810116029804502ea1b4c072848f02ca07941a888f711e6029420f883682eb014c1ec848d02ca0d4447980a506f620da0b2c0530e5e133c4878893100e073c12286c703561c02022ca6706a6011436940bf878e138429840b98dce19fc1ad86e8808b11cc1f4403f92fe03a4056803f008a00a41f380b9017e03541838a6b02f20d3c19b817502ca1f4a0bcc3e7060e0cb414d892311ee0f1c1a8872d06ce1ca20bac34f02f20cdc0b2c29b038a100a05cc02903a101160148045017e25fc18881af0382012637886f30dd20ff418a4045805225fc18881af038205d402285130de100fe4bf80e9092611e423883d306a600fc02483070536059447b4049805207440564045830223da01fc49307aa11e401480ad034e26140bd80d3008a012449f80b9144e025c0ab803e834f124c01480ad02f6035431e830c82f700a4188849308f20d4c0bd417984e6243a056c0ad0273101409c40ad8e9602b203bc03712a600bc4aa8077134e01344c181af04d624fa05ec2d702f102b6056802f01d209fc533807b12c6254c05e865307120e140a680690cae014c1cb83950c52198c14e82e5054e09ec1514185863a18ea0afc35f0d2502f61e58657075a0e8443440ad815a02f42298139903a23da05ec0e9015a02f4045813906960d0c06e8353030904e6056808b0c5e04e431586b5103104e60f189b712f102f6112840511ee0c2402b80bd06421e043c98abd03e502f602b886d121e294c1b689f50a7d02b607480ad14d6031c3a58a6706960cec05e831d0c761ffc1d68a13003a044c065853f0a861514499854f0aca281404f815f0dee20dc0468153027102f643688f710160eb41a881130e520e1435540ad81d202f40564125921e0c7447940bd8796299c05e83a1024a1f4c2f587c2824b299c05e83a106da0cec1e5812508a61ca411683510c7504962ed886c817b243c22981e0815b0f2c01480e9017a02b41d081a7024a1f4c3e1845306a21c9439480bf06a60d5c347847304ba0d942598734824b015c09286eb0e4a0814125899f06ae0d6439441a781d202b41d083cb034e1f4c229877e834f03a402b80ad07420f2c10186eb024b114c43688f7116a094452940ad806e0f2c487886908a604941d686eb017e0d5c19c80ad133e069c10440bd879609541d0826706da06e41398453017a1a22139c0a7101502f61ec86090179099e3e987a308a60d0439242558796243c434880708a604941d680cb017e1a3a128c4150b9108ee1b683a1099e0de211bc1150d2108b61b685da8417110420985fd141d07ce3bc85bd0f1907c618f863a83cb0d4444341e1879604920d2c11f0349074601b8081009906e62e787ee830b18741b0865283030d440bfc68b06d61cb20bdc20306c505d6533830c82cb0d4410186e8824b21a447983ad159502a6054825100a103a604280b7862e0bfa058c3cb0802195a044c0c90c39021648b831d11e9020e28080830576021427880e8810b0214041807507562484468850105760a84273805305da1c44293820a810b140404182bb00ea02142788507074a14041dd82bb01121b4437a40898a02022402982ed0b8a22c2044c1f90c9502162808083057601d41cf89210a022142041c08300ff07d403f40838a0202c42ef80750106022427883ab09ce014c28085df0cba141c221808510da0bbc28280b70e2d02263eb83ab09ce014c261808910e20bbc08c812503e2109444d89ab003e0abc40741258506149c37040898112149c28780b7845a0a0a041c501016e13c4041844302c9020e05b84f10a0202c42ef84c300ea243c3e983a50cba020c042886c8107182c08d8083116902de28080b10bbe01d43eb8913073e0db40928913098602dc438811b0e82007c214889a816f022429382828113248428081b70a2218cc2c7808911361b0c0e8879a816302c40fa842a816302dc27880b101d3)))) (q (q (ReplayFast.packedGroup 6 0x366060812b000a0ef40aa87bd0f82148c17585ad0b1616fc3dc4077818200440958049000a055403b8a7701b101de0608011000a01da06cc0c1000a05543de87c10aae1f2a024c31701820124008812b018200440028a7702a9012606080290092036409d812c81b303040088005077a04fc03d8963149204d443f888f10f6207c291837101b104fe0608011000a0ef43de87cb0f921ee4061c5230b5a0bd4226820f086a28cc1fc80c2827701ec4784049833603040088005009201de03d80768093030400283bd0f7a0124291412f84c622aa096c9cb0f6504ae2268445118d042600880c08207004400240f187b225fc06040ed928e08d2075c465015d03663bb85aa81ab24ec4b78481098210d40c980d387a20fb2061c44d132a148a05fc30306ee1a1205ec10313aa076205dc2530692086205bc2450cf900ae0158a99125e070c16e40b386e228aa051c5551541025e550855513dd012e01b822b017a012a04ac1db134101d619683f707ae0c4c1358980808b042403a4005800a11944e5804480eb2adc1b980b6808b02540028469078e119426f8935010201d401b808100520744027830d1282034c1a1804480eb0f1c06a813f00ea269204ac00508ca061c01b808100520744027897f061a272c49f83e309b206ea043c01d034901f652685330e9901d6294852a807313c421b4027839e15d2002c027000a103c18b802780fa001603a8081006e009c00280390a0218cc0ad82bb010e143440a830080eb001404a803900ea140415d80810052140418b80870782222c0a185c10176028a04ac0050072140415d8095012e205402982ed010200dc3248644812f001404a8029007214042e082bb010200dc0ad850f0a3a143427385970306278402540958072140415d808781020edc3d640498b5615ec31c4005810e01240024087812e012604380490129021e03e804981020124261803908ae00a428085c102b61472024c039005214042e0808102b6012422b80870cc101260248081006e009c01c850102b600a42e083010a19028e18b865f09521f22043c62f05821432024c2010092021c05f80870092036401c80870092115418b8a1f0a8216ac52a88c4810f012401c8087089e2332043c0490f7e220450f8087009222043df801f12fe0f644c287f500520c3419d81a500a6051446080390a02151c29f85d50b3e108420d84c3065e028c1c888cb0a3e0d441cd85030e59021e02487bf1102232401c8a1f0a8e175420e88d08093021c024803907820c5c4bf83d9071e1f32043c0490072021c1e0831712fe0f641c78890810f115c1e080ba8093021c014830d0072115c4bf89510a02030c26e83d304060122043c03908ae1404014830d0146299c04340a380521702043c17f06c2057a042c44708a100e604280af0072021c4f4814101fa050c09d812b0832028c3d280b30aba235446c87f7105a22841b989c6816f0a4421f40b38f4a02cc05b840f01d603c43f040eb8632228a05bc831049a2292059c7f906321fca051c0af010a00e404389e90282050c09d812f076a028c04d844d01660c5c4718261111102ce40087e90fe2068440940a3827604bc4f48141076a03f409580a301d602cc18b888510660e7445340b3889a0c5c059868d016e0cac3038245103d03ae07587fb06321ff2075c3170fda1f74059832b016d028e4f48141025603ac051831711cd03ae09d8317100902de20b820f00b61d24445881f00161262059c37106da20ea051c317107e0934457409b862e240a042c0af007227a40a080fd028604ec097812b00a6021446888cb1102227c41587f50a9618fc4964085815e00e44f4814100a6021c0a1813b025e04ac1da809b010a221c454826311ed0216042890f11620684449408581460c7445a80851089028e40587e703421fba04dc913101e212445c889b03d20982042c08f14ad00e601c81d7018e00e60578039010a026c075876881370c5c17f898506460c5c401890b121200741e384df0752113453f8935013102160578039012a02dc18b80850752026c22f83330b56028c2fb87ed014e22aa051c805014e240a04dc8ff014e200a042c3a9010a117c05d83330b56026c2fb89cb062e21ea04dc3330b56150418b87671206026c527803111cd021618b89090a4616ac2fb88ac807302bc042898500721fd43b4801d078e137c059838b126a014c19d882b0132274c04783e5110209145424039815e02144c280ed063a1ffc47e83c709be02cc1c5803900a60cec04c883713a6023c1ec83e50146221a076c0af124603ae05987b10816274a042c085030e0494139831d09d103a619686ed07e10396467832311b5036618b887e817f0c5c3de40b98876089a059c081017d02be00080a580fa025618b840e80fb20a4460403f878e1694096815701b206240c582fd12d900e60968157151e09f44eb8934800300fc0008005862e000e1918906800300fc0748003000200143d3814302aa116454085af0ad20c5c1d8807b1422035c32b83850da60f641c788e702da20fa002c003000200fc00284590071001600080e9007e000c1008459000a00e61e5840100f6195a002c02f13d204ec0438953014a03f422c83170bfa194c1d48a2f0cae16ac0b9899b0c520e6450588ab14461fb2001c0e9007e0004001800502aa) (q (ReplayFast.packedGroup 6 0x4e40a0807d031104e64cb85470a660ca4099410d800a04e40868164824700140b2410d80a6093c08682a9057a004c19881c0821b014c127800504ca043409283350402039400980cd0682006420981ab00b20dc4144410d80a60ccc267855f0ba61604086829d044a004c1a0812306410436029855f0ba616042e8854f0b9a251c086801304320ddc12a410d821a07241a0821706f3071400584aa866709bc15380130386023c52b827284cb099415383330b4a0a42199c265024a014c2af85cd0b8e0a32127c053049e0af41998359844e029c0f94333866216940e04331866205e2196c201014e0782138c26f014e09c2127c053065a0cd40728017049e10e421e80ae865b014c002832d04fa104c220898c865b014c4cb85470baa157c195431989fe09ca09cc9cb027107662a6857b1412027a09cc005032e014c18c81d9027204b40aa801304ca06ec097808f14ae04ea0ecc00502ca014c002837903b20a740ad822500260cb42d941d980a60bf40098207066607642be854f0c820d621bcc00504ca030218cc053000a0c641bc8165000a18b42a38533149a0bba1bcc005027205540a0837902ad0c66002831886f3005c1b689d900c2003c25f4373820a07221b5c36b015d059e1df816686d70dcc1b54127822a049a1bbc34104750dce21c8457015d0dbe18f81730d7206ca19ac00502b50cbe002824c834b0ca40d24231839e169a0dac1f102bd065e1b281e882b32714055856282970f644bc40ab9336133c0ac814a812705c40e78842808f024c0198231049602ac1f08197008e06d218bc453031905a61a081170772032c51582d1128a05a41b78545033615942c0833502de10241c042578796186c1d683b904ad081e18f818282cf0bc4263853681f7059c07d41ef862e0a020b4c27b04de044c00e80cb0772251451585470a861514139832f0a66153c2b281910bb205a410381ee86d7113c0d4436785660c740ba401593e200521b2c32905650d8e1318192846f08dc1434361820a046c1484359863e05ca1a9c31f10850d3e4ed8253092e1b4a1a4c37101d90ce620986ca860316ec4bb4133860204ca19bc157149a0602000c4390bc20002199c32903ad0436073864102190cb60478a570311085e091821681ab110406a404b857e012a10bc0191431000610b800086570ca41404327865206a2192c225014e0932191c281065209f2006ca230b6216d40068a868513133c091837f0b6216d41aa800d8a9e003404f416582ca0ca4144432194ea16ca063c0c702110c6e27f8188863320bc0c14185830a064a18bc31d04f108de18e8172826f04dc029823704a6124424b8a9e862b033c06582248617032c11b4301949a05fa05bc0cb016d0bfe0bf831d03050bf618f809085f3098c14642ef904605b2086c1c9156e08d2001c00302190b96001881885c3000c41e42df8006206a120c00304810b76001884e85af000c4d942c380062a4a160c0030edd0af600189248567000c49042af80061d42155c0030ee1014e00180528553000c3eb42a780061f52151c00310e10a86001876c853b000c3bc429b80061eba148c0030f510a3600187ba8517000c3ec42878006202a141c0030eb10a06001891e84fb000c3cc427b8006226213cc00311f109ce00188b684e3000c48c426f80062032135c00311a1099e001875a84c3000c488425d8006245212bc0031219095600187d084a3000c435424d80061e5211ac0030fdd08ae0018808844f000c407422580061dea10cc0030f45082e00188108413000c3f1420180061fd20f9c003123507a6001879a83cb000c49341e18006232a0edc00310b9075e001884483a3000c43941c980061f7a0e2c003104d070e00188468383000c42441bb800620820dcc003109506ce00188368357000c41541a9800623320d3c0030f2d069600189168327000c436418d8006248a0c5c0030ed506260018788830f000c44f4183800622a20c0c003116505fe00188b482fb000c45d417b8006216a0bcc003117105d600188fa82e7000c3ff4171800623da0b6c003118105ae001875e82cb000c3c9416180061e720afc0030f01056e001878a82af000c44a4155800622020a1c003113905060018784827f000c42a413b800621f209cc003112504be00187e6825b000c3da412b8006226a092c0030f7d042600187d281e3000c3ab40e18006098c42d40d9800604e2063c003000a215a061c003018d030600182248163000c092409b8ae60e3203bc52f08d101261a081c880070a2c18b8049130a000c4e580c10092000c084807701360ed40028155025600a41e1807b14221cac02580c30846109432387a511ca02c444240c38212000c060841900920dd43448389070a109c31b865b0c8611a413882ab0a0203843d288e50163098c453409b93960304014858300ef01dc346816b003e01842a38533149a103a03bc7b30f7a1f2413187b88007000c08480f1018200143be81548093012404d804901620c5c0608011118623fc06180770f8a01ec4ae812f1111030e0608011000a219203bc0c1002201dc46140b1862e01240608011000a0554461890111fe0f0c06188aa80ef148c2d585f71155012618b8161062e01240608011000a0554095807714ee036203bc0c100ee0044095807b018200144a986fd0161) (ReplayFast.packedGroup 6 0x31e01280630a8e15142ea8581127a0f64068824b0066031c0e240d180e6031e4c78aa081830d841dc82c105420a9c0e182730af2294c1b8820f0a8e14fc2a285b70a66297c2c0833d067e12ac1498a91032a11b2042c44104420b3c474407186e228a42db8547067617540ae893c80bf00c4015803d002e0a8c141842d0ad60a6c0bd820f00e2043c1a68047027e080c12883cb07420db4301805e80e315ac14d802509fe04fc1258033818e018a015c031002e06d41dc8085028e258c01680330796030413e81e9031205041268413041e06441b687490c0a01c401540c180020d940608352806700cc08281c30b6607040e281bb088204a2019c033032e016e1dc805b04fa06240a085b3082611041a48a4c80b7016c1a98441018304a4103405b84f6070c13c805b04e502ae33886970ec61aea042c017036a0ee4045808502620f2c312811b018102160188033002e06d4042824b01560a9c02c82a88157065c055827d0312294c063c07d0a8d02ae2c88547063e09e403e8182810b065c060805706c2022c01883b9079609042fc80850b22031c29f408580ae09f40a0824d082601de11481e680ab04a409f4031814a005c03b8031010a030a018c03100aa0ee418a80dd0796272c17281e30cf102160fe872a80ef0d9c01880551396046c170807700ca151c299831d026501de0c184ff108501ce03981c480cf022c12b4055802e015414d81fd0e5606d202ac0310412012605382508063005c26a8049055203c4084803105f204b2024c067002e012408d805501a205e415980310256007c11883d90d120cec18081f280ab272c0128055061901ce27f81ba80cf005c26a8067055203c414e8031027204b2033c0170092135404586350676019c02a822d03e5019e0fc803104da097c15780e3019e184202aca530a8e14cc19d822d066d012600b82a3050600c409f80e10325005e00b8049024a01540ed826b01ca104c02983b90d95012602a801700a6019c03983b905d60124042807b004601da042c053062a0c8c175811d077202ac4de4049854e0aa410c855f13120122039c42d01a608242e983410b0208ec128406780aa005c029803300ce0ee41758073010a01ec03bca1112a6119402583cb00ee1c42042c053002e015403383b900e6047404283b906720c8a042c1e902b20af203bc0850e960af2039c2a70552104c220898b04a9019e029829b054610b426781b500f6291c31d834d0612286a02ac0a5002e014c07983b905d601cc033807700f61cac011805512ba012c1e5834f01d21bfc3878091048a04ac25d88428123089c0978173050e068411a407780a60bac08e83b90552054410c83410196043431e83f10212024422383eb00ed043633783450d41019e03980f301ba0c544e58053023a0b940f186770cd2019c30740778d621a9403b86ac80e7014c07982eb0772005c0398025021a0aa4084828d04c62744096410d80f61cac50883cb0096190a039c19700a603cc00b80c100e606240d3844704c616140a081110b6501ce02989c50652158c2bd89cb026500ae039802a81e703cc1048341002e0a6c0da807b04a20f2c1d0863b0c9e1932079c0170536014c0da82a300f6291c0bd857f0699034e151855f0859005e00b832d00a6017400b81510586018c2a2856501e6034c1dc82eb0dee089c0b98029050e03a422383eb0d4a1ac4356869d0ac2189a069c0630a8e0bd406940f381160374306831502be02560668208802f029402982c300c6151c2998017006e0254426818f06ce12ac17f409580a60b0c031854705ea034c175809481a70a8c31d817b094e064a04ac05d029e0ee402982c300c615142b2816f0796090435185db04920d6c1ab86a8802f014c16180630a7e005c0f4885306120624543824c802f0c9c00b80650a8a15944e281f080df048c086806f012a00141be829c812b0df417e405988260a44048828d00b20dc4184807d09e9016e1b8830900b501f610784410baa162c299893d043e12ac1ec872280df01bc086800500fa0c9400b809502ca09aa04ac359012a066c00b829f06de039c13884130882265c4c98547099a13142ea8533127a081c10781eb01ea24c448e8195059a17d41ee859d0b2902561968017012a04ac1138997039a03341a081210e3d025604a80d3041e081a069c9970a8e175449e82f50b16104c00b84411326133418f891d043e072c0e680d30bcd025613d826f02420c6203ec5a5000a02540ad81e9027a01f40c4827d04961fac2d98441041e03d403182e70a8e14fc2ea8a5f156a195204ac365064e169400b813d00fa092c02b809506e210c42a385490a6603cc0b684130a7105b613c85e304e503ce007830904f213040c14095802e070c0e284130882265c10780f51326151c17384c30a662874164407d800a01f40a0815b03d216943f5831a80fb0d9400b813d00ba01f40aa80e5132e151c2998203030e2b2414780f303560dc408785ff012901f62d2813d000a01f2063c35508260caa03ec46505ca078c0428699021e070c0dd834703ad01be086807d00de031a09cc28d0066073400d8a4d0afa15bc4a18a1480fb00140cb89cb00fa055419a801f0272059610080cd068204840c3800d03c104e609c85a5035504e60aa801f06e2043c0c380650a92178c0b6407d800a))) (q (q (ReplayFast.packedGroup 6 0x5c02980350226005201ac227050e08d41318835025d00561b380cb002a007c0b18035094609b412f816b0316037c1f58672806b036400b8053006a003406284e714d60d0c0148015047a007c01b8163079e01241f28a0301520a5c1068525059101264bf80d88017036400a8035002200cc00f826b0402032c0898011003a29ac19d818700ca151c2a185330a9e027c046800b00bd00d606c80110066017400f8a6b0676058c02a80350356080404780cb003a279404f403581b2058c019805d003e015411b80cb003a29ac19d80650a8e150c299854f13de027c1bc81c0802b03644bf80d914d6007c01980fd001a0e1401a803702c600a44e583df00a20124533835d0eaa0b84535833b006e024406580650a8606642a78014806b25fc1ec8011006a061c1398179046a104c4ff403580220f6401a81ef0e96016201ac0e504d606a405c82008067036400b8053001a1e9c061401f81b229ac1a5800c802f005c000800d003e05040ad80330d7a27ac14e82250232016c12640338002056c17581e9003e050401a827d088200cc18983d90096161c11c8421099203aa025c15b03d22ab40c440338002056c0f4827d05d6003419d834b062a089408a81890066161c5564033841e104c2bd86b703b1000600f8a6b0022003401980010096018c1a580c30232019c056823680cf0f140754063939600ca025c9cb00020044092811914d60cec072834b0402007406585990a8e150c2a285330a9e159404f89ef0142023400581ab030e018c4a7400194d6284403d895d070a0e24024801108ca02bc00083c5046500ce0088155027600cc06b81bb025603bc0ab403380220554535812d02320d2c097805b02ad007e006816300ce29ac008801f12b2035c508802300f60e24035804b053e066c53581b1074e0a644b58410803f29ac1a58011053e066c53581b103fe01c4019806f02320cec00f8201030e091406580b501420f6404d8552803f0a7c0cd81b103fe01c400f8119067601942a38543016a15cc2a783d9038e0242037c29f02c609bc03780e4806704640194071853e058c10c812500df091405b82eb068a1b6a019ca6b0676007c03285470baa15cc29989bb003e021c019823480cf005c033898503360a7c0b1831501ba089409b8245011607fc0ee406783d216cc00b815b031203bc1264063851e03ea02fc2b501f1001e12281150042073406480070142067c2a880090a76010a003c0c90ae215cc2a8853d013a001c3b9405b875a02b201cc44b0071016620a821280a300a41888487060e014202bc45d089e039202ac05505360264104405580aa0a4407f821880ab026408081c880930044052404782f618ec0c9813f03420a8a013c453004d00f61a08096806710540c881a28063112c54e402b839e064a002c00503d1003600680258022036200bc0110422214a006c00d0161003e0e68668801b01bc00b800d03b60ee400782010682045c0658025005606ac09a8a1101ba0f2c338402b811e255c0f0402583b604941a0801d022e0c040f0400f806203941358017001e06ac1e5802503c204c40ed83b90826099c2d0812505de015c08d80470c0201dc0aa400f801e00962b582ee801f076c1dc812505de0dc4082823f0b6d00360378017001a00cc00781351421003e0378025001e0d64154400f80de00c40128017001a0614019802b0882104c01480e70772010414f800f0682045c0658167007a0a341078049025a01541c08a23098a016405085530baa162c17a841b043e09d421a81d50109016610784410826090c03e856702de0ba4244858d0b2612bc2fa824703da17743db40558b7216d43ed807c8093083c2208413004229340ec857d128e161c2a785cd043e02840ce841a807b00c40128185006600ac007801d1426029c2a385430a66153c2ec800b09820602007c413043208d402b811b00c6151c29f85330956003c507822a805700ac1374033802e00c40068185077200cc03d8a1112a60b1c2328001079608cc0574033804a06141dc80330552089c05981c0806700c4012800d030a00f40148049077201541a080cb00b20714148807305a2090c019405981960d0401483b906e22a8451585b50fb6016202ac049043201c40e4403d877209bc0e180b3054d00360128031002e037400683b9062a0c8c033803d026a12944b1805503d2089c09581cd022e0f2c0554055862a0374220805b022e0154097405b88ca19d202ac225025208d201ec025001a0ee401e81e9044e07041a080a30c8100f600b8031004a003419184410092037418a8067005e00f40fb805a8093045c1b9403d88ca19fa015c169054d00360188025002e0a8c216815f088200ac0bd800d069a129402a400d804a0a8c0af817b04120064066834102160034128402b8412012414d40258062005c015805f077215ac01282a9023605e401e81c100020f2c063403d82360af403185450b02151c2ea83b915420cec01e812b0e96052c49d403d803e05742bb4025806200ac00b856b00be0ee401e8037004a213400083cb031e030420980c7023603c41468255008e083c1b682030c061d22063c13108ca1aba060c2ab054e09cc023811b09fe09ea012c56b0772009414f83610182031c068824b00b30ee41b0805901a30a441b8828d0882104c09680ed1499) (ReplayFast.packedGroup 6 0x7e40208089027d006e02b801f05160aa4054829b010e02dc146844b041e0324318861d00e6022c0204015802e000c14f8051002a20540104015802e005400b801b05b6000c0a284e705ee12d402e881500ae296c1588abf01320242010c05705160954154828d007204b200dc0210006005c02b829f00a2139c52d842703f223841ec85c300360042010c003028a005c00f84e712e60b2c27e82c903f2109c12c897080370a2c0f2817d02861d3c0588752802f000c27d8021002e000c14f80510536028c00e817b102a006c09f4017802e000c005829f00a2019c00f80cf000e008c0fc86108043005c001829f00a21d0c010800b00ce008e02b800b003e016406780070092187410d861300e606f4031402180061d0c00cc019027d006e1518057041e105c4be857d0ade0f640158a14802f000c17d80170032205409f4019854605ec1b18056802f000c17d829f00a2002c03382f30a02007c273841906ea033c00386210c3a11ac2f885ed0b9612bc00b80c500aa183415f8610802f14b4292861f0c4609dc169860f012a184a001c9cb0002000c035842a8007000c26f801700e2005404181a5001d005e00184df09b6299400a84a1036d000e26f8003002b005400840038006136c26f84a1070e0e0c271801f0002014c245825300d6005c0df809b0a15005e02b805305da006437286d90d361b8c219811f0155000e26f82e3070e0e0c02983cf0002122c04d80030052003c002831309e2109437a40038136299402b804d0e9e005c23086d50d320ae40bb82dd01ee000a00cc05300ae0bb4154803104a9004e01189988013002400c809f014604fc010817b0026015c0138192803300bc0048057001a259452880a302f60a8c0298251008a0d3403481f100f5004e004805704e602b4216837d0026259402981c304c2023c52b82bc80130024195800a8013002428080a6801300bc0058057005a00f404b80a10e9e002c02b8457004a006401a85870b1215ec14a804300120c3c1ec801b027612ac0954097807a00b40508085012d0286067800a812f015c22b800b02c6007c04b81f70dc619fc046c08d050a010204bc05708ae058c005801f000e028201ec02d02fa1054005803d00ee063201ec02f00ae00f41118587047225d201ec31700ad00b6005805702c6007c1788097014a032401e802d02860734042818d009a114c003867a807b002c0528019029a04d412e803d037101660058163003e001c02c40b9835e017a05bc067010f002c14d407384b6096403940418082036a033c041010d018e0208066809b01040314033809a00ca027c04f006500a601480328047008c0194081810200ca03dc07b006500de01b8032816b293406a401b839a006a025c01f0095009600f80248123007c048403d819600f2059c13300ad02860b180a08127024c02b403f820600fa02ac01f00a9027e000809e8007007c001404d806e0132027c037009d026e280809a8163007c17040af803e0a1a056c01f04dd02ae00f82268153007c10c40a5803e082a051c01f0411027600f817280ef074c02b405b803e010402d406f801610b202bc05700ee01bc19480a280af002c194806e808f10e405282810872015c04e401b8036088a012c025008d005e012801680af009402b40a7804a03aa052c02506d5001601280048147009419a40a1804a02fa04fc0250b35027601280ae8137009415d4097804a0b7a04ac025135102360128304811700941344087804a022a042c02508d101fe012846480fb00942334077804a076a039c025042901c6012830280df00940d4406d804a0812035c02503fd019e01281de80c700940f1401b8036161c2c4856d14d9017e012820280bb0fec16a82d90d65016e18a809480b3033c30c40498c3a186410e860e807b0ee401e403588ae2a5a019c1a7063a214a00bc501057611a4360401586520632008c1610016040c0e8400f865e0044126400780820372000c00d0002001c37e806c800f003435e8051053e00340078149017609fc19d80010872259403f8035002e010406e8033002a011c0248006808f012c1004035801a003c0a4896500a20a8c104813f02f60d3451f8250800300344b2807f00a200d40fd805900820004023405980a20a7c0068059001e052401a81fb017609fc19d896500fe037402d8047002e00cc00a805d000f001c1354047808e076a02ec07f001a0164007814904fe00d40fd805112ca016c06e829f01760cec01980490029016e04882008093005c00380bd030d00d6006805904fe003c1c4842a801f00bc1868a1113ce00344b28051053e0d2c0d880dd001e057c104813f019a0914093866a801f2844006896506960374028829f13ce06c419d896300fe005c024831505ae00cc01a800f0029016600680d701b10146017805303fa0da4006404b825e08d409482268093002c02080dd053e08040aa8115069e1b3201ac00b0082037414f8a39045e156c01a82eb04020c2c0aa40358016033c14f866d0d020ab415286870b461a0a019c00b037607240648245000e19f40fa81aa802b002c097840d02ad002e019801f01b200440058015006a044c0244035802a00cc00580d90022007c01a8049844e09bc220823501ea0bc4075403581b217bc06580110a8a159436780ea802b00cc005800d003e)) (q (ReplayFast.packedGroup 4 0x6b4307400b800a000c03b8193000601dc0578003000a002400f800700b6019c306807702260422004c001001100164b2805700060bf418f8003000209e40ba89970a8e175417a8533065202d40c140038052000c00080470102004c186830f009e00cc4a884eb000a02e4374835f0de50016000807e80070004004800b010e028c00e80610016064c2a385d5000201bc005817b082a00a402b8943007500060008003063e05c2001c329000300dc0088081001e000c0028085007e005402b80010186005c0588091013201942a38533063a02ca00bc0030022003c01b8081000a021401f801506a200a400f807500ae122c53384fb0ca2014c1f580af02fe01140eb401580ae00040618003087202740d98099002a0f940c18107008a014a00ac09d00ae210c04981e7093a151c0a9858b139e01e2008c00b0309000e0018057002e005400c8011014a07940be8021088e063200cc01500ae006405180ab0016112c011804a8033000c14f8051002e005402b801f003205ec0bc800b05e2032422580670c8a023430e401980060a7c0288017002a006c02b80190546002c1788113019213dc2a2856502de0ecc0f9401980ae000c00a844b003200840054019802a0064011c8150005008602b820f003e0a7c0288067025218c431780730116) (ReplayFast.packedGroup 2 0xd000a000c00f800700b60024033861100060024002806700b6000400f800700ae0dd4005800f033601b414f82c7057e0adc16286210c32185c30a84830972122429a85f309a6135c280845700fa1872007c00100bd002e004800100be0014001800900ce016c00f80070016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15301 : (runProg 6 (evenMask 217) (s15301,get4 s15301 0) p15301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h71 h85 h98 h102 h103 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u103 (R u101 (R u71 Z1988 71) 101) 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15301 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7259 u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1143 u85 85),(R u36 Z2657 36),Z4163⟩,⟨⟨(R u71 Z384 71),(R Z7504 u104 104),(R u71 Z384 71),(R u71 Z384 71)⟩,(R u91 Z1424 91),(R u57 Z2951 57),Z4980⟩,⟨⟨Z673,(R Z7784 u99 99),Z673,Z673⟩,Z1654,Z3264,Z5628⟩,⟨Z821,(R Z2355 u38 38),Z3524,(R Z6785 u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7312 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1225 u8 8) u22 22),(R (R Z2779 u22 22) u38 38),(R Z4749 u8 8)⟩,⟨⟨Z482,(R Z7572 u85 85),Z482,Z482⟩,Z1501,(R u121 (R u91 Z3038 91) 121),Z5139⟩,⟨⟨Z689,(R (R (R Z7813 u104 104) u116 116) u119 119),Z689,Z689⟩,(R u36 Z1828 36),Z3283,Z5751⟩,⟨(R Z906 u22 22),(R u44 Z2436 44),Z3663,(R Z6908 u99 99)⟩⟩,⟨⟨⟨Z141,(R Z7371 u104 104),Z141,Z141⟩,(R u121 (R u91 Z1296 91) 121),Z2863,(R Z4847 u8 8)⟩,⟨⟨(R u91 Z554 91),(R (R Z7652 u99 99) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1541,(R (R Z3155 u109 109) u117 117),(R Z5323 u22 22)⟩,⟨Z711,(R u44 Z2130 44),Z3373,Z5857⟩,⟨(R u91 Z971 91),(R u44 Z2452 44),Z3756,(R Z6983 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z7442 u119 119),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,(R u91 Z1383 91),Z2879,(R Z4899 u8 8)⟩,⟨⟨(R Z615 u108 108),(R (R Z7697 u99 99) u104 104),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u91 Z1592 91),Z3200,(R Z5457 u22 22)⟩,⟨(R Z773 u111 111),(R u44 (R u36 Z2232 36) 44),Z3456,(R Z6580 u99 99)⟩,⟨(R Z1037 u116 116),(R u98 Z2577 98),Z3833,(R Z7193 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7267 u104 104) u111 111),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1147,(R u36 Z2663 36),Z4659⟩,⟨⟨Z396,(R Z7533 u99 99),Z396,Z396⟩,(R u91 Z1428 91),(R u121 Z2975 121),Z5029⟩,⟨⟨Z677,(R (R (R Z7792 u99 99) u116 116) u119 119),Z677,Z677⟩,(R u37 (R u1 Z1672 1) 37),Z3269,Z5689⟩,⟨Z825,Z2374,Z3547,(R (R Z6810 u85 85) u104 104)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z7327 u85 85) u111 111),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1234,(R (R Z2802 u102 102) u117 117),(R Z4780 u8 8)⟩,⟨⟨Z501,(R (R (R Z7597 u85 85) u99 99) u104 104),Z501,Z501⟩,Z1510,(R u44 Z3069 44),Z5165⟩,⟨⟨Z698,(R Z7836 u111 111),Z698,Z698⟩,(R u44 (R u36 Z1838 36) 44),Z3304,Z5819⟩,⟨Z916,(R u44 Z2440 44),Z3689,(R Z6924 u104 104)⟩⟩,⟨⟨⟨Z184,(R (R Z7375 u104 104) u119 119),Z184,Z184⟩,Z1330,Z2867,(R Z4857 u8 8)⟩,⟨⟨Z576,(R Z7661 u104 104),Z576,Z576⟩,Z1549,Z3173,Z5399⟩,⟨Z715,(R u98 Z2160 98),Z3380,Z5871⟩,⟨Z989,(R (R (R Z2482 u104 104) u108 108) u111 111),Z3786,(R (R Z7005 u99 99) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7462 u104 104),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u91 Z1388 91),(R (R (R Z2910 u104 104) u116 116) u119 119),Z4905⟩,⟨⟨Z621,(R (R Z7708 u104 104) u116 116),Z621,Z621⟩,Z1614,Z3207,(R Z5484 u22 22)⟩,⟨(R Z799 u8 8),(R u44 (R u36 Z2241 36) 44),Z3475,(R (R Z6612 u104 104) u111 111)⟩,⟨(R Z1063 u22 22),(R Z2589 u116 116),Z3866,Z7209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7271 u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1180 71),(R u36 Z2667 36),(R (R Z4736 u8 8) u22 22)⟩,⟨⟨(R u65 Z434 65),(R (R Z7537 u99 99) u119 119),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1455,(R u121 Z2979 121),Z5039⟩,⟨⟨Z681,(R Z7805 u104 104),Z681,Z681⟩,(R (R u98 (R Z1762 u97 97) 98) u100 100),Z3273,Z5734⟩,⟨(R u1 Z836 1),(R (R Z2380 u102 102) u109 109),Z3577,(R (R Z6854 u99 99) u119 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7341 u119 119),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1248,Z2808,(R Z4822 u8 8)⟩,⟨⟨Z509,(R (R Z7606 u85 85) u104 104),Z509,Z509⟩,Z1528,(R Z3101 u108 108),Z5183⟩,⟨Z703,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3316,Z5839⟩,⟨Z926,Z2444,Z3742,(R Z6942 u116 116)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z7392 u116 116),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1357,Z2871,(R Z4878 u8 8)⟩,⟨⟨Z593,(R (R Z7665 u104 104) u119 119),Z593,Z593⟩,(R u27 Z1565 27),Z3180,Z5408⟩,⟨Z723,(R u44 Z2175 44),Z3417,(R Z6000 u104 104)⟩,⟨Z1005,(R u57 Z2490 57),Z3813,(R (R Z7011 u104 104) u111 111)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7466 u104 104) u119 119),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u27 Z1395 27),(R u121 Z2932 121),Z4914⟩,⟨⟨Z643,(R Z7729 u116 116),Z643,Z643⟩,Z1626,Z3219,(R Z5499 u22 22)⟩,⟨Z804,(R u37 Z2285 37),Z3493,(R Z6620 u104 104)⟩,⟨Z1134,(R (R (R Z2641 u99 99) u116 116) u119 119),Z3876,(R Z7221 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7298 u99 99),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1208,Z2753,(R Z4740 u8 8)⟩,⟨⟨Z459,(R Z7543 u104 104),Z459,Z459⟩,(R Z1494 u85 85),(R u57 (R u27 Z3003 27) 57),Z5084⟩,⟨⟨Z685,(R (R Z7809 u104 104) u111 111),Z685,Z685⟩,(R u36 Z1824 36),Z3278,Z5747⟩,⟨(R Z878 u85 85),Z2395,Z3602,(R Z6860 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7364 u99 99),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 (R u27 Z1267 27) 57),Z2859,(R Z4834 u8 8)⟩,⟨⟨(R u91 Z541 91),(R (R (R Z7610 u85 85) u104 104) u119 119),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1535,(R u57 Z3112 57),Z5190⟩,⟨Z707,(R u121 Z2106 121),Z3353,Z5849⟩,⟨(R u27 Z945 27),(R u44 Z2448 44),Z3747,(R (R Z6962 u85 85) u99 99)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7414 u85 85) u99 99),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1379 91),Z2875,(R Z4886 u8 8)⟩,⟨⟨Z608,(R Z7676 u119 119),Z608,Z608⟩,(R u91 Z1585 91),Z3184,(R Z5420 u22 22)⟩,⟨(R u71 Z755 71),(R u44 (R u36 Z2225 36) 44),Z3443,(R Z6320 u104 104)⟩,⟨Z1027,Z2541,Z3823,(R Z7015 u104 104)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R (R Z7484 u116 116) u119 119),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R u27 Z1404 27),(R u121 Z2942 121),Z4945⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7773 u99 99) u104 104),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1646,(R (R Z3258 u111 111) u119 119),Z5538⟩,⟨Z815,(R Z2350 u38 38),Z3517,(R Z6723 u104 104)⟩,⟨Z1139,Z2651,(R Z4023 u8 8),(R Z7234 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7261 u99 99) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1144 u85 85),(R u36 Z2659 36),(R Z4343 u22 22)⟩,⟨⟨(R u71 Z385 71),Z7506,(R u71 Z385 71),(R u71 Z385 71)⟩,(R u91 Z1425 91),(R u57 Z2953 57),Z4991⟩,⟨⟨Z674,(R (R Z7785 u99 99) u119 119),Z674,Z674⟩,Z1656,Z3265,Z5634⟩,⟨Z822,Z2367,Z3525,(R Z6797 u99 99)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7315 u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1227 u8 8) u22 22),Z2792,(R Z4750 u8 8)⟩,⟨⟨Z484,(R (R Z7574 u85 85) u116 116),Z484,Z484⟩,Z1504,(R u121 (R u91 Z3040 91) 121),Z5141⟩,⟨⟨Z690,(R (R Z7814 u104 104) u116 116),Z690,Z690⟩,(R u44 (R u36 Z1835 36) 44),Z3284,Z5752⟩,⟨(R Z908 u22 22),Z2437,Z3666,(R Z6909 u104 104)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z7372 u104 104) u111 111),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1307,Z2864,(R Z4852 u8 8)⟩,⟨⟨(R u91 Z558 91),(R Z7654 u99 99),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1542,Z3158,Z5366⟩,⟨Z712,(R u98 Z2148 98),Z3375,Z5863⟩,⟨(R u91 Z973 91),(R u44 Z2453 44),Z3763,(R (R Z7001 u99 99) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z7453 u99 99) u104 104),(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,(R u91 Z1384 91),Z2900,(R Z4900 u8 8)⟩,⟨⟨(R Z616 u108 108),(R Z7699 u99 99),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u91 Z1597 91),Z3201,(R Z5460 u22 22)⟩,⟨Z777,(R u44 Z2233 44),Z3470,(R (R Z6586 u99 99) u116 116)⟩,⟨(R Z1038 u116 116),(R u98 Z2584 98),Z3854,(R Z7194 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7268 u104 104) u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1148,(R u36 Z2664 36),Z4671⟩,⟨⟨(R Z405 u104 104),(R (R Z7534 u99 99) u111 111),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u91 Z1429 91),(R u121 Z2976 121),Z5032⟩,⟨⟨Z678,(R (R Z7793 u99 99) u116 116),Z678,Z678⟩,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z3270,Z5703⟩,⟨Z827,(R (R Z2376 u102 102) u109 109),Z3550,(R Z6821 u104 104)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7335 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1238,(R (R Z2803 u102 102) u117 117),(R Z4795 u8 8)⟩,⟨⟨Z506,(R (R Z7599 u85 85) u99 99),Z506,Z506⟩,Z1513,Z3074,Z5168⟩,⟨⟨Z699,(R (R Z7849 u116 116) u119 119),Z699,Z699⟩,(R u37 Z1882 37),Z3305,Z5820⟩,⟨Z920,(R u44 Z2441 44),Z3690,(R Z6928 u116 116)⟩⟩,⟨⟨⟨Z188,(R Z7376 u104 104),Z188,Z188⟩,Z1350,Z2868,(R Z4858 u8 8)⟩,⟨⟨(R u44 Z578 44),(R (R Z7662 u104 104) u111 111),(R u44 Z578 44),(R u44 Z578 44)⟩,Z1550,Z3174,Z5402⟩,⟨Z716,(R u98 Z2161 98),Z3412,Z5872⟩,⟨Z995,(R (R (R Z2483 u104 104) u108 108) u111 111),Z3789,(R Z7006 u99 99)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z7463 u104 104) u111 111),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u91 Z1390 91),(R u57 Z2915 57),Z4908⟩,⟨⟨Z628,(R Z7711 u104 104),Z628,Z628⟩,Z1620,Z3209,(R Z5490 u22 22)⟩,⟨Z800,(R u44 (R u36 Z2243 36) 44),Z3488,(R (R Z6616 u104 104) u116 116)⟩,⟨(R Z1065 u22 22),Z2600,Z3868,(R Z7211 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7279 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1182 71),(R u37 Z2703 37),(R Z4737 u8 8)⟩,⟨⟨(R u65 Z437 65),(R Z7540 u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1467,(R u121 Z2980 121),Z5051⟩,⟨⟨Z682,(R (R Z7806 u104 104) u119 119),Z682,Z682⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z3274,Z5735⟩,⟨(R u1 Z842 1),(R Z2381 u102 102),Z3589,(R Z6857 u104 104)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z7344 u99 99),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,Z1249,Z2815,(R Z4826 u8 8)⟩,⟨⟨Z510,(R (R (R Z7607 u85 85) u104 104) u111 111),Z510,Z510⟩,Z1530,(R (R Z3102 u108 108) u116 116),Z5187⟩,⟨Z704,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3326,Z5843⟩,⟨Z927,Z2445,Z3743,(R Z6950 u99 99)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z7394 u116 116),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1358,Z2872,(R Z4879 u8 8)⟩,⟨⟨Z596,(R Z7666 u104 104),Z596,Z596⟩,(R u27 Z1571 27),Z3181,Z5409⟩,⟨Z724,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3418,(R Z6014 u116 116)⟩,⟨Z1008,(R u121 Z2516 121),Z3814,(R (R Z7012 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z7467 u104 104),(R u71 Z334 71),(R u71 Z334 71)⟩,(R u27 Z1397 27),(R u121 Z2933 121),Z4916⟩,⟨⟨(R Z665 u69 69),(R (R Z7770 u99 99) u104 104),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1636,Z3221,(R Z5503 u22 22)⟩,⟨Z807,(R u37 Z2291 37),Z3495,(R (R Z6624 u104 104) u119 119)⟩,⟨Z1136,(R (R Z2642 u116 116) u119 119),Z3879,(R Z7229 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7299 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1210,(R (R Z2776 u22 22) u38 38),(R Z4744 u8 8)⟩,⟨⟨Z471,(R (R Z7544 u104 104) u119 119),Z471,Z471⟩,(R Z1495 u85 85),(R u57 (R u27 Z3012 27) 57),(R Z5091 u22 22)⟩,⟨⟨Z686,(R (R (R Z7810 u104 104) u111 111) u119 119),Z686,Z686⟩,(R u36 Z1825 36),Z3279,Z5748⟩,⟨Z883,(R Z2403 u39 39),Z3603,(R (R Z6861 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7365 u99 99) u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2860,(R Z4836 u8 8)⟩,⟨⟨(R u91 Z544 91),(R (R Z7611 u85 85) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1537,(R u121 Z3132 121),Z5191⟩,⟨Z708,Z2117,Z3355,Z5850⟩,⟨(R u91 Z964 91),Z2449,Z3749,(R (R Z6963 u85 85) u104 104)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z7415 u85 85) u104 104),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R u91 Z1380 91),Z2876,(R Z4887 u8 8)⟩,⟨⟨Z612,(R Z7682 u116 116),Z612,Z612⟩,(R u91 Z1586 91),Z3192,(R Z5432 u22 22)⟩,⟨(R u71 Z758 71),(R u44 Z2227 44),Z3446,(R Z6464 u104 104)⟩,⟨Z1029,Z2554,Z3824,(R (R Z7027 u111 111) u116 116)⟩⟩,⟨⟨⟨(R u71 Z380 71),(R (R Z7492 u85 85) u99 99),(R u71 Z380 71),(R u71 Z380 71)⟩,(R u91 Z1421 91),(R u121 Z2945 121),Z4948⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z7774 u99 99) u104 104) u119 119),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1648,(R Z3260 u111 111),Z5583⟩,⟨Z818,(R Z2351 u38 38),Z3519,(R Z6756 u104 104)⟩,⟨Z1140,(R u36 Z2653 36),(R Z4033 u8 8),(R Z7239 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7263 u99 99) u119 119),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1145 u85 85),(R u36 Z2661 36),Z4395⟩,⟨⟨(R u71 Z387 71),(R Z7513 u99 99),(R u71 Z387 71),(R u71 Z387 71)⟩,(R u91 Z1426 91),(R u121 Z2973 121),Z5008⟩,⟨⟨Z675,(R (R (R Z7787 u99 99) u111 111) u116 116),Z675,Z675⟩,Z1657,Z3266,Z5648⟩,⟨Z823,Z2368,Z3545,(R Z6798 u104 104)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7323 u85 85) u99 99),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1228,Z2797,(R Z4761 u8 8)⟩,⟨⟨Z485,(R (R Z7576 u85 85) u119 119),Z485,Z485⟩,Z1506,(R u121 (R u91 Z3041 91) 121),Z5143⟩,⟨⟨Z691,(R (R Z7815 u104 104) u119 119),Z691,Z691⟩,(R u44 (R u36 Z1836 36) 44),Z3300,Z5798⟩,⟨(R Z909 u22 22),Z2438,Z3668,(R Z6913 u116 116)⟩⟩,⟨⟨⟨Z175,(R (R Z7373 u104 104) u116 116),Z175,Z175⟩,Z1324,Z2865,(R Z4855 u8 8)⟩,⟨⟨Z560,(R (R Z7655 u99 99) u111 111),Z560,Z560⟩,Z1543,Z3166,Z5369⟩,⟨Z713,Z2150,Z3376,Z5869⟩,⟨(R u91 Z977 91),(R u44 Z2454 44),Z3776,(R Z7003 u99 99)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z7455 u99 99),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u91 Z1385 91),(R (R (R Z2908 u104 104) u116 116) u119 119),(R Z4901 u8 8)⟩,⟨⟨(R Z617 u108 108),(R (R Z7701 u99 99) u116 116),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u91 Z1598 91),Z3202,(R Z5463 u22 22)⟩,⟨Z789,(R u44 Z2239 44),Z3472,(R (R Z6588 u99 99) u116 116)⟩,⟨(R Z1040 u116 116),(R u98 Z2586 98),Z3860,(R Z7206 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7269 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1150,Z2665,(R Z4733 u8 8)⟩,⟨⟨Z406,(R (R Z7535 u99 99) u116 116),Z406,Z406⟩,(R u91 Z1430 91),(R u121 Z2977 121),Z5033⟩,⟨⟨Z679,(R (R Z7803 u104 104) u111 111),Z679,Z679⟩,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z3271,Z5732⟩,⟨Z829,(R (R Z2377 u102 102) u109 109),Z3563,(R (R Z6848 u99 99) u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7337,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1241,(R (R Z2804 u102 102) u117 117),(R (R Z4800 u8 8) u22 22)⟩,⟨⟨Z507,(R (R (R Z7601 u85 85) u99 99) u116 116),Z507,Z507⟩,Z1519,(R (R Z3099 u108 108) u116 116),Z5173⟩,⟨Z701,(R u37 Z1883 37),Z3309,Z5832⟩,⟨Z921,(R u44 Z2442 44),Z3694,(R Z6937 u99 99)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z7384 u116 116),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1354,Z2869,(R Z4869 u8 8)⟩,⟨⟨(R u44 Z580 44),(R (R Z7663 u104 104) u116 116),(R u44 Z580 44),(R u44 Z580 44)⟩,(R u27 Z1554 27),Z3175,Z5404⟩,⟨Z717,(R u98 Z2163 98),Z3413,Z5982⟩,⟨Z1001,(R (R Z2485 u104 104) u111 111),Z3810,(R (R Z7007 u99 99) u119 119)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z7464 u104 104) u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u91 Z1392 91),(R u57 Z2929 57),Z4910⟩,⟨⟨Z640,(R Z7721 u119 119),Z640,Z640⟩,Z1621,Z3211,(R Z5491 u22 22)⟩,⟨(R Z801 u8 8),(R u37 Z2278 37),Z3489,(R Z6617 u104 104)⟩,⟨(R Z1066 u22 22),Z2618,Z3873,(R (R Z7218 u85 85) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z7287 u116 116),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R (R Z1196 u85 85) u119 119),(R u37 Z2710 37),(R Z4738 u8 8)⟩,⟨⟨(R u65 Z441 65),(R (R Z7541 u104 104) u111 111),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1470,(R u121 Z2981 121),Z5053⟩,⟨⟨Z683,(R Z7807 u104 104),Z683,Z683⟩,(R u36 Z1773 36),Z3275,Z5736⟩,⟨(R u1 Z849 1),Z2388,Z3593,(R (R Z6858 u104 104) u111 111)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z7349 u116 116),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1252,(R Z2829 u39 39),(R Z4827 u8 8)⟩,⟨⟨Z511,(R (R (R Z7608 u85 85) u104 104) u116 116),Z511,Z511⟩,Z1533,(R (R Z3103 u108 108) u116 116),Z5188⟩,⟨Z705,(R u121 Z2093 121),Z3339,Z5847⟩,⟨Z933,(R u44 Z2446 44),Z3745,(R Z6951 u104 104)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z7403 u104 104),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u27 Z1377 27),Z2873,(R Z4884 u8 8)⟩,⟨⟨Z602,(R Z7673 u111 111),Z602,Z602⟩,(R u91 Z1580 91),Z3182,Z5412⟩,⟨Z728,(R (R Z2219 u108 108) u111 111),Z3420,(R Z6016 u116 116)⟩,⟨Z1013,(R u121 Z2523 121),Z3816,(R Z7013 u104 104)⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),(R Z7474 u111 111),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,(R u27 Z1399 27),(R u121 Z2939 121),Z4917⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7771 u99 99) u104 104) u111 111),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1640,Z3233,(R Z5505 u22 22)⟩,⟨Z811,Z2329,Z3496,(R (R Z6693 u116 116) u119 119)⟩,⟨Z1137,(R (R Z2644 u99 99) u116 116),Z3880,(R Z7230 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7303 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1219,(R (R Z2777 u22 22) u38 38),(R Z4747 u8 8)⟩,⟨⟨Z480,(R Z7545 u104 104),Z480,Z480⟩,(R Z1499 u85 85),(R u57 (R u27 Z3014 27) 57),(R Z5097 u22 22)⟩,⟨⟨Z687,(R (R Z7811 u104 104) u111 111),Z687,Z687⟩,(R u44 (R u36 Z1826 36) 44),Z3281,Z5749⟩,⟨Z898,(R Z2404 u39 39),Z3613,(R Z6862 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7366 u99 99) u116 116),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 (R u91 Z1293 91) 121),Z2861,(R Z4838 u8 8)⟩,⟨⟨(R u91 Z546 91),(R Z7634 u99 99),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1539,(R u121 Z3138 121),Z5192⟩,⟨Z709,(R u44 Z2118 44),Z3357,Z5851⟩,⟨(R u91 Z967 91),Z2450,Z3750,(R Z6973 u99 99)⟩⟩,⟨⟨⟨Z247,(R Z7426 u104 104),Z247,Z247⟩,(R u91 Z1381 91),Z2877,(R Z4888 u8 8)⟩,⟨⟨(R Z613 u108 108),(R (R Z7683 u116 116) u119 119),(R Z613 u108 108),(R Z613 u108 108)⟩,(R u91 Z1590 91),Z3193,(R Z5439 u22 22)⟩,⟨(R u71 Z761 71),(R u44 (R u36 Z2228 36) 44),Z3447,(R Z6478 u116 116)⟩,⟨Z1032,(R Z2565 u34 34),Z3825,(R Z7179 u99 99)⟩⟩,⟨⟨⟨(R u71 Z381 71),(R (R Z7493 u85 85) u104 104),(R u71 Z381 71),(R u71 Z381 71)⟩,(R u91 Z1422 91),(R u57 Z2947 57),(R Z4953 u22 22)⟩,⟨⟨Z671,(R (R Z7775 u99 99) u104 104),Z671,Z671⟩,Z1651,(R (R Z3262 u111 111) u119 119),Z5594⟩,⟨Z819,(R Z2353 u38 38),Z3521,(R Z6771 u104 104)⟩,⟨Z1141,(R u36 Z2655 36),(R Z4035 u8 8),(R Z7244 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7266 u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1146 u85 85),Z2662,Z4455⟩,⟨⟨Z390,(R (R Z7531 u99 99) u104 104),Z390,Z390⟩,(R u91 Z1427 91),(R u121 Z2974 121),Z5010⟩,⟨⟨Z676,(R (R Z7791 u99 99) u116 116),Z676,Z676⟩,Z1658,Z3268,Z5659⟩,⟨Z824,Z2371,Z3546,(R (R Z6809 u85 85) u99 99)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7324 u85 85) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1232,(R (R Z2800 u102 102) u117 117),(R Z4763 u8 8)⟩,⟨⟨Z498,(R (R Z7579 u85 85) u99 99),Z498,Z498⟩,Z1507,Z3052,Z5144⟩,⟨⟨Z694,(R (R Z7817 u104 104) u119 119),Z694,Z694⟩,(R u36 Z1837 36),Z3303,Z5813⟩,⟨Z914,Z2439,Z3670,(R Z6923 u99 99)⟩⟩,⟨⟨⟨Z181,(R Z7374 u104 104),Z181,Z181⟩,Z1329,Z2866,(R Z4856 u8 8)⟩,⟨⟨Z565,(R (R Z7656 u99 99) u116 116),Z565,Z565⟩,Z1546,Z3172,Z5393⟩,⟨Z714,(R u98 Z2152 98),Z3378,Z5870⟩,⟨(R u91 Z982 91),Z2477,Z3778,(R (R Z7004 u99 99) u111 111)⟩⟩,⟨⟨⟨Z287,(R (R Z7457 u99 99) u116 116),Z287,Z287⟩,(R u91 Z1387 91),(R (R Z2909 u104 104) u119 119),(R Z4902 u8 8)⟩,⟨⟨Z618,(R (R Z7703 u99 99) u119 119),Z618,Z618⟩,Z1606,Z3204,(R Z5477 u22 22)⟩,⟨(R Z798 u8 8),(R u44 (R u36 Z2240 36) 44),Z3473,(R (R Z6596 u99 99) u119 119)⟩,⟨(R Z1041 u116 116),(R u98 Z2587 98),Z3861,(R Z7207 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7270 u104 104) u119 119),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1152,(R u36 Z2666 36),(R Z4735 u8 8)⟩,⟨⟨(R u1 Z411 1),(R Z7536 u99 99),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1447,(R u121 Z2978 121),Z5038⟩,⟨⟨Z680,(R (R Z7804 u104 104) u116 116),Z680,Z680⟩,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z3272,Z5733⟩,⟨Z830,(R (R Z2379 u102 102) u109 109),Z3570,(R (R Z6852 u99 99) u116 116)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z7339 u116 116),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1244,(R Z2805 u102 102),(R (R Z4809 u8 8) u22 22)⟩,⟨⟨Z508,(R (R (R Z7603 u85 85) u99 99) u119 119),Z508,Z508⟩,(R Z1526 u22 22),(R Z3100 u116 116),Z5174⟩,⟨Z702,(R u37 Z1885 37),Z3310,Z5833⟩,⟨Z922,Z2443,Z3696,(R Z6938 u104 104)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z7388 u111 111) u116 116),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1355,Z2870,(R Z4876 u8 8)⟩,⟨⟨(R u44 Z583 44),(R Z7664 u104 104),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u27 Z1560 27),Z3178,Z5405⟩,⟨Z721,(R Z2166 u108 108),Z3415,(R Z5994 u99 99)⟩,⟨Z1002,(R (R (R Z2486 u104 104) u108 108) u111 111),Z3811,(R Z7008 u99 99)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7465 u104 104),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1393 91),(R u121 Z2931 121),Z4912⟩,⟨⟨Z642,(R (R Z7728 u116 116) u119 119),Z642,Z642⟩,Z1622,Z3214,(R Z5493 u22 22)⟩,⟨(R Z803 u8 8),(R u37 Z2284 37),Z3491,(R Z6619 u104 104)⟩,⟨(R Z1067 u22 22),Z2619,Z3875,(R (R Z7219 u85 85) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7288 u116 116) u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,(R u37 Z2716 37),(R Z4739 u8 8)⟩,⟨⟨Z455,(R (R Z7542 u104 104) u116 116),Z455,Z455⟩,Z1483,(R u121 Z2982 121),Z5081⟩,⟨⟨Z684,(R (R (R Z7808 u104 104) u111 111) u116 116),Z684,Z684⟩,(R u44 (R u36 Z1823 36) 44),Z3277,Z5737⟩,⟨(R u65 Z866 65),Z2389,Z3595,(R (R Z6859 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7362 u99 99) u104 104),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 (R u27 Z1258 27) 57),(R Z2830 u39 39),(R Z4831 u8 8)⟩,⟨⟨(R u27 Z518 27),(R (R Z7609 u85 85) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1534,(R u57 Z3106 57),Z5189⟩,⟨Z706,(R u121 Z2100 121),Z3341,Z5848⟩,⟨Z934,(R u44 Z2447 44),Z3746,(R Z6955 u116 116)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z7407 u116 116),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1378 91),Z2874,(R Z4885 u8 8)⟩,⟨⟨Z605,Z7675,Z605,Z605⟩,(R u91 Z1584 91),Z3183,Z5414⟩,⟨(R u71 Z752 71),(R (R (R Z2221 u99 99) u108 108) u111 111),Z3441,(R Z6072 u104 104)⟩,⟨Z1021,(R u121 Z2529 121),Z3817,(R (R Z7014 u104 104) u119 119)⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),(R Z7483 u116 116),(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R u27 Z1403 27),(R u121 Z2940 121),(R Z4937 u22 22)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7772 u99 99) u104 104) u116 116),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1644,Z3234,(R Z5507 u22 22)⟩,⟨Z813,Z2339,Z3508,(R (R Z6696 u116 116) u119 119)⟩,⟨Z1138,(R (R (R Z2645 u99 99) u116 116) u119 119),Z3881,Z7232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7311 u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1224 u8 8) u22 22),(R (R Z2778 u22 22) u38 38),(R Z4748 u8 8)⟩,⟨⟨Z481,(R (R Z7570 u85 85) u104 104),Z481,Z481⟩,Z1500,(R u121 (R u91 Z3029 91) 121),(R Z5098 u22 22)⟩,⟨⟨Z688,(R (R Z7812 u104 104) u116 116),Z688,Z688⟩,(R u44 (R u36 Z1827 36) 44),Z3282,Z5750⟩,⟨(R Z904 u22 22),(R Z2406 u39 39),Z3661,(R (R Z6879 u116 116) u119 119)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7368 u99 99) u119 119),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 (R u91 Z1295 91) 121),Z2862,(R Z4845 u8 8)⟩,⟨⟨(R u91 Z548 91),(R Z7639 u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1540,(R u121 Z3144 121),Z5294⟩,⟨Z710,(R u44 Z2129 44),Z3372,Z5852⟩,⟨(R u91 Z970 91),Z2451,Z3752,(R Z6974 u104 104)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z7432 u119 119),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1382 91),Z2878,(R Z4898 u8 8)⟩,⟨⟨(R Z614 u108 108),(R Z7684 u116 116),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u91 Z1591 91),Z3198,(R Z5450 u22 22)⟩,⟨(R u71 Z764 71),(R u44 (R u36 Z2231 36) 44),Z3449,(R (R Z6572 u99 99) u104 104)⟩,⟨Z1036,(R u98 Z2573 98),Z3830,(R Z7180 u104 104)⟩⟩,⟨⟨⟨(R u71 Z382 71),(R Z7503 u99 99),(R u71 Z382 71),(R u71 Z382 71)⟩,(R u91 Z1423 91),(R u57 Z2950 57),(R Z4962 u22 22)⟩,⟨⟨Z672,(R (R Z7783 u99 99) u116 116),Z672,Z672⟩,Z1653,(R (R Z3263 u111 111) u119 119),Z5601⟩,⟨Z820,(R Z2354 u38 38),Z3522,(R Z6775 u116 116)⟩,⟨(R Z1142 u85 85),Z2656,(R Z4131 u22 22),(R (R Z7257 u99 99) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15301 ok15301)
