import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s27998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 125357412778084) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592315) (lf 107761266884616) (lf 4362592315) (lf 4362592315)) (lf 105785658223678075989245982)) (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 1080989264559079524) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 7674566188674247294990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16175128777)) (node (node (lf 1237015) (lf 1144021517937393688) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 783712105122873372) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465167) (lf 96767358402586) (lf 5436465167) (lf 5436465167)) (lf 16980549861)) (node (node (lf 846764701413228684) (lf 1008913530592428078) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953526453) (lf 7084360464600666636328) (lf 12953526453) (lf 12953526453)) (lf 15101255893) (lf 3326211))) (node (node (node (lf 1335443) (lf 3375433) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 963856091828633628) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 8117504215927661133832) (lf 17114325179) (lf 17114325179)) (lf 1585320401457348688)) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416524425) (lf 774702706844860440) (lf 12416524425) (lf 12416524425)) (node (lf 1477220814650114056) (lf 120955809267726) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 1925347)) (node (node (lf 31338296188937) (lf 878294296917508126) (lf 31338296188937) (lf 31338296188937)) (node (lf 132503030849681) (lf 954848890963263516) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716473473078771784) (lf 107762877497376) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17114833147)) (node (node (lf 52231030431759) (lf 1144021519816441908) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325083) (lf 9298167914032467279916) (lf 12819325083) (lf 12819325083)) (lf 1794139) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 1026915282704957484) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575601) (lf 1146892) (lf 12953575601) (lf 12953575601)) (lf 15101206689)) (node (node (lf 927837191354318991) (lf 107213659177000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686309) (lf 7895918118056491204636) (lf 11879686309) (lf 11879686309)) (node (lf 13490495625) (lf 108862657576996) (lf 13490495625) (lf 13490495625)) (lf 13503584177087937364014)) (node (node (lf 85232590831888008332066826) (lf 878296496611885096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11363716799950966136868) (lf 1080949680529866780) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8855446076609772716176) (lf 108862657576996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16980599005)) (node (node (lf 122606218076303) (lf 1026927930309902400) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 7379562422871689527354) (lf 68723839311925) (lf 68723839311925)) (lf 14698569883) (lf 3522847))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745435815) (lf 1026930675867746376) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 103363488743436) (lf 811075) (lf 811075)) (lf 125909316706469)) (node (node (lf 114909770817677) (lf 13087408248) (lf 114909770817677) (lf 114909770817677)) (node (lf 11142112670088899641358) (lf 9371702679952213475356) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925327) (lf 108864805060676) (lf 1925327) (lf 1925327)) (lf 2007251)) (node (node (lf 51131384569883) (lf 878304193461829676) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515671) (lf 8264979101420431556638) (lf 1515671) (lf 1515671)) (node (lf 14832804037) (lf 107764756545596) (lf 14832804037) (lf 14832804037)) (lf 17114833121)) (node (node (lf 35736342732825) (lf 1026937276360065108) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 1008916275747618888) (lf 106115557138605) (lf 106115557138605)) (lf 139103053717661) (lf 3375413)))) (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 1135033563021803622) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341807) (lf 84671522357256) (lf 4228341807) (lf 4228341807)) (lf 140202699579551)) (node (node (lf 7379454317793767399558) (lf 3252619) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 138548129792120) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 8191147080333092323342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175112361)) (node (node (lf 5838659603) (lf 878297595318222876) (lf 5838659603) (lf 5838659603)) (node (lf 11215908654132681343016) (lf 7822257242551085383708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 778319) (lf 107762474844186) (lf 778319) (lf 778319)) (lf 16443547829)) (node (node (lf 990895282853224588) (lf 107214061633582) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953526425) (lf 8265042157312772997160) (lf 12953526425) (lf 12953526425)) (lf 15101255833) (lf 3178761))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 24741763391523) (lf 85771571626012) (lf 24741763391523) (lf 24741763391523)) (node (lf 1581121) (lf 122054918258696) (lf 1581121) (lf 1581121)) (lf 15101321437)) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 12550791331) (lf 864774699392434200) (lf 12550791331) (lf 12550791331)) (node (lf 13490512069) (lf 103364428267546) (lf 13490512069) (lf 13490512069)) (lf 7584178223)) (node (node (lf 88520954929289) (lf 878304192522305566) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766673) (lf 9371909845535072895004) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513271053890756680) (lf 114359947362336) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 17114816747)) (node (node (lf 86441664369572614550798350) (lf 963877535123947578) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (lf 6241869851) (lf 3391763))) (node (node (node (lf 4764803079) (lf 3490135) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 1008901983707070510) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 8117261023746805940236) (lf 12953559225) (lf 12953559225)) (lf 15504023779)) (node (node (lf 97316511015053) (lf 107214867136570) (lf 97316511015053) (lf 97316511015053)) (node (lf 11611185293) (lf 711654511084814364) (lf 11611185293) (lf 11611185293)) (node (lf 14027399305) (lf 107763951239216) (lf 14027399305) (lf 14027399305)) (lf 1974481)) (node (node (lf 102815008776339) (lf 878307491728326696) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524836) (lf 1144000075715772444) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698586323) (lf 103365904662576) (lf 14698586323) (lf 14698586323)) (lf 16980549821)) (node (node (lf 8191075032088930599054) (lf 1135014321366990912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810925) (lf 954865383637680186) (lf 68723570810925) (lf 68723570810925)) (lf 68725987057755) (lf 3326241))) (node (node (node (lf 9740205143286557491204) (lf 3375461) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 1135017066924834888) (lf 15503515811) (lf 15503515811)) (node (lf 1859779) (lf 108861046964236) (lf 1859779) (lf 1859779)) (lf 134705543946405)) (node (node (lf 114910844559497) (lf 878288798956634136) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524477583) (lf 8264916049926136627228) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398220994) (lf 114362497499206) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 137455329886418)) (node (node (lf 51131384569869) (lf 963877534184423468) (lf 51131384569869) (lf 51131384569869)) (node (lf 104465954029718) (lf 864777997927317534) (lf 104465954029718) (lf 104465954029718)) (node (lf 1098999269653364932) (lf 120959433146436) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114603713)) (node (node (lf 10625612834976808796184) (lf 1144030866671910996) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472877) (lf 1080987063925211232) (lf 139101174472877) (lf 139101174472877)) (lf 9298167940976811278492) (lf 3506485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 138551552344184) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341871) (lf 7231916385199915925512) (lf 8523341871) (lf 8523341871)) (lf 9371954918371161129118)) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 11342766217) (lf 7379409281792660979736) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 8117450176030667472910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131956832239784)) (node (node (lf 14429659287) (lf 900827138327379996) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333661736) (lf 837755300651417628) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14966989007) (lf 114359544709146) (lf 14966989007) (lf 14966989007)) (lf 206716307144760)) (node (node (lf 52229017165851) (lf 900827139937992756) (lf 52229017165851) (lf 52229017165851)) (node (lf 1414197357364871227) (lf 810742498980167724) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 14295834777) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 55528357437477) (lf 837756401773658142) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238779568176) (lf 87970325725196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15101321377)) (node (node (lf 9961593105863866925062) (lf 3506559) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128655344124076) (lf 1008889887468552216) (lf 128655344124076) (lf 128655344124076)) (node (lf 114912455614601) (lf 96767761055776) (lf 114912455614601) (lf 114912455614601)) (lf 7583948847)) (node (node (lf 10805780617) (lf 963877533244899358) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607889) (lf 1008892086491807772) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 7305703376888051138596) (lf 123709085524113) (lf 123709085524113)) (lf 9372081034554964132026)) (node (node (lf 122606352326811) (lf 1080971125435793466) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311931) (lf 1008901982096457774) (lf 68723839311931) (lf 68723839311931)) (lf 8255135771) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3277149) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1008908580776837178) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288670369) (lf 8191075021639542636556) (lf 106115288670369) (lf 106115288670369)) (lf 55531981545509)) (node (node (lf 114908697059465) (lf 116561319952468) (lf 114908697059465) (lf 114908697059465)) (node (lf 103915728511117) (lf 6420223628153316507676) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 122057602613296) (lf 876635) (lf 876635)) (lf 1007733)) (node (node (lf 981886983818403986) (lf 1008913530189774888) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134153036538020) (lf 8264898036627138740254) (lf 134153036538020) (lf 134153036538020)) (node (lf 8043744303020015894674) (lf 7674737344151785357360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 1008916280780783688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187765) (lf 8486403099391829803072) (lf 106115557187765) (lf 106115557187765)) (lf 68725987057693) (lf 3408169))) (node (node (node (lf 84122371432583) (lf 3359079) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486285992611741450374) (lf 116557897203796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 87970459942926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 6912794663)) (node (node (lf 7674638247921714299016) (lf 878307490654584856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 855780697969049742) (lf 9297933718055750565916) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738501) (lf 122059750096976) (lf 14832738501) (lf 14832738501)) (lf 8121131093)) (node (node (lf 121506840682651) (lf 107213927415852) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639449) (lf 954849990474891294) (lf 3825639449) (lf 3825639449)) (node (lf 1540278906820018198) (lf 8191345269503022563398) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16175079617)) (node (node (lf 10625756967207516209176) (lf 1135024766928781398) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 78074452492296) (lf 139100905971869) (lf 139100905971869)) (lf 69825498701911) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 783712106733486108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575583) (lf 96766150443016) (lf 12953575583) (lf 12953575583)) (lf 53332690051153)) (node (node (lf 1206988891270258698) (lf 3187075) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416524453) (lf 9297870665461944008728) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 108861181181966) (lf 44535120453701) (lf 44535120453701)) (lf 131956697792680)) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 8855337961075482624028) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972559) (lf 7305703374689027883040) (lf 14966972559) (lf 14966972559)) (lf 8389615723)) (node (node (lf 52229017165839) (lf 1035935128759353396) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819341499) (lf 9298113870836938735660) (lf 12819341499) (lf 12819341499)) (lf 123159665344664) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 900812294115098664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806208974138999439392) (lf 108861046964236) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15101304993)) (node (node (lf 113811198828687) (lf 109964249595915) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538393350181) (lf 6641539521041959993372) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 120957017227296) (lf 14027399365) (lf 14027399365)) (lf 6912860207)) (node (node (lf 1269787) (lf 1080971123556745246) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 8855464061865049227292) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8265082710607389065360) (lf 7674728330355460833316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1711436586065756220)) (node (node (lf 122606352326799) (lf 900827140743299136) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860077) (lf 8412580087702768582708) (lf 68723570860077) (lf 68723570860077)) (lf 14832853147) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3277151) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 1135009370343440442) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 7674638245168773726220) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13134604253569890156580)) (node (node (lf 88520417976457) (lf 126456924602470) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228259887) (lf 8412471988117571960860) (lf 4228259887) (lf 4228259887)) (node (lf 1794253) (lf 114361826410556) (lf 1794253) (lf 1794253)) (lf 811091)) (node (node (lf 33537319477275) (lf 1135014319756378152) (lf 33537319477275) (lf 33537319477275)) (node (lf 516119) (lf 774706005379743774) (lf 516119) (lf 516119)) (node (lf 12544308438262509879364) (lf 8117504237917893689392) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17114816703)) (node (node (lf 53328528793629) (lf 109964249989192) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399665309) (lf 1008911877701107776) (lf 103916399665309) (lf 103916399665309)) (lf 12839492374438441861148) (lf 3359023))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (node (lf 26940786663433) (lf 1080981567977685078) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 1163278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 127008761233574)) (node (node (lf 1204243) (lf 1026927927625547800) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 7822203199355556839452) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695823) (lf 6936696432321592819738) (lf 1695823) (lf 1695823)) (lf 8389566517)) (node (node (lf 103914654638221) (lf 878304193596047406) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120705081) (lf 1026907584512950302) (lf 8120705081) (lf 8120705081)) (node (lf 14967038151) (lf 120960238452816) (lf 14967038151) (lf 14967038151)) (lf 139654084690112)) (node (node (lf 88521357598865) (lf 123158389522528) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401697948) (lf 8190993954647226564616) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 69825364418591) (lf 3391803))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 1135032463510175844) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 114358336749576) (lf 4362592303) (lf 4362592303)) (lf 140202833862815)) (node (node (lf 7379382255801213173892) (lf 3391859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 125353990226020) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 87970459942926) (lf 1630279) (lf 1630279)) (lf 16175128745)) (node (node (lf 1677910035) (lf 878288799225069596) (lf 1677910035) (lf 1677910035)) (node (lf 62125695672361) (lf 9297942725255005323292) (lf 62125695672361) (lf 62125695672361)) (node (lf 6375989319) (lf 7305757414586021543962) (lf 6375989319) (lf 6375989319)) (lf 16980549845)) (node (node (lf 990879889489084556) (lf 1026927929101942830) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622761) (lf 7822257249148155150376) (lf 12416622761) (lf 12416622761)) (lf 14430150857) (lf 3514795))) (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 1368227) (lf 1008892088102420508) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 114358336749576) (lf 12819226783) (lf 12819226783)) (lf 1585320401457348640)) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6789194545579406164104) (lf 7379481339386699038744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154248) (lf 122055320911886) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2056427)) (node (node (lf 1261038684137005078) (lf 878296495940796446) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 106114751766697) (lf 9298113862040845713436) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513262256791076936) (lf 7674737335355692335136) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980599019)) (node (node (lf 86440483642843358226989070) (lf 878307492936286266) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16845889723) (lf 9371954890327439704108) (lf 16845889723) (lf 16845889723)) (lf 6376104027) (lf 3260687))) (node (node (node (lf 882795696314450053) (lf 3539285) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 99517413531813) (lf 94567664648236) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575585) (lf 5903651734897633214476) (lf 12953575585) (lf 12953575585)) (lf 1843361)) (node (node (lf 927837191354310790) (lf 107213927612460) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685025453) (lf 8264852999531353325596) (lf 12685025453) (lf 12685025453)) (node (lf 13490495625) (lf 114360215797796) (lf 13490495625) (lf 13490495625)) (lf 1974385)) (node (node (lf 85232590957989897477251082) (lf 878297596123529256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1387172460931514421) (lf 9298239962830412316700) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5839167571) (lf 114360215797796) (lf 5839167571) (lf 5839167571)) (lf 16980598973)) (node (node (lf 122606218043535) (lf 1035935129564659776) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 8265006138411358617658) (lf 68723839311917) (lf 68723839311917)) (lf 16846119067) (lf 3178785))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 1035937875122503752) (lf 11342766215) (lf 11342766215)) (node (lf 1614019) (lf 7674728317161321299980) (lf 1614019) (lf 1614019)) (lf 16443547845)) (node (node (lf 114910844559501) (lf 138551552508028) (lf 114910844559501) (lf 114910844559501)) (node (lf 11879702695) (lf 6420241642551826022428) (lf 11879702695) (lf 11879702695)) (node (lf 1794243) (lf 114362363281476) (lf 1794243) (lf 1794243)) (lf 2056419)) (node (node (lf 33537319477261) (lf 878307491996762156) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564839) (lf 837756400163045406) (lf 1564839) (lf 1564839)) (node (lf 16443482325) (lf 8117459208518689669180) (lf 16443482325) (lf 16443482325)) (lf 17114833089)) (node (node (lf 53328528777241) (lf 1035944475614822484) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138589) (lf 1080973869785677896) (lf 106115557138589) (lf 106115557138589)) (lf 9298167940976811344076) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3506497) (lf 286727) (lf 286727)) (node (lf 106113677861009) (lf 1144040762276560998) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 87970057289736) (lf 4228341791) (lf 4228341791)) (lf 9371954918371161194702)) (node (node (lf 7379454317793767399556) (lf 3375481) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768159698950) (lf 96766553096206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369576617)) (node (node (lf 2080563207) (lf 878300893853155356) (lf 2080563207) (lf 2080563207)) (node (lf 11216124826914795126824) (lf 8264979100320919928860) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6375989263) (lf 8117459189826991996954) (lf 6375989263) (lf 6375989263)) (lf 16443416757)) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 8855337967672552390696) (lf 12416524441) (lf 12416524441)) (lf 14430052505) (lf 3211529))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 55528088969251) (lf 1134992877669023772) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356260913) (lf 78074720927756) (lf 35738356260913) (lf 35738356260913)) (lf 123710025212113)) (node (node (lf 25840603750407) (lf 3383707) (lf 25840603750407) (lf 25840603750407)) (node (lf 15772115119) (lf 8265042148516679974936) (lf 15772115119) (lf 15772115119)) (node (lf 110514274869385) (lf 107762474844186) (lf 110514274869385) (lf 110514274869385)) (lf 8523751527)) (node (node (lf 10805780631) (lf 878307491057238046) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833297) (lf 8412724189696705167388) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724066449) (lf 120957017227296) (lf 114912724066449) (lf 114912724066449)) (lf 17114816731)) (node (node (lf 86441664369572614550765582) (lf 1008913531397734458) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 864786794020339758) (lf 35738222026805) (lf 35738222026805)) (lf 8255168603) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3539287) (lf 1543626759) (lf 1543626759)) (node (lf 125906229436549) (lf 900818891184865332) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115557105825) (lf 84671790792716) (lf 106115557105825) (lf 106115557105825)) (lf 15504007331)) (node (node (lf 114908697059469) (lf 107215269789760) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992653) (lf 9297870667660967264284) (lf 12684992653) (lf 12684992653)) (node (lf 1646729) (lf 108863462883376) (lf 1646729) (lf 1646729)) (lf 1974449)) (node (node (lf 837756402579759250) (lf 900827139132686376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098981675520925860) (lf 9372080982320913285148) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14295916691) (lf 7674728336952530599984) (lf 14295916691) (lf 14295916691)) (lf 16980353213)) (node (node (lf 8191210140627843104918) (lf 1144021520621748288) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 1008908579166224442) (lf 68723570810909) (lf 68723570810909)) (lf 53332555816989) (lf 3227941))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745419399) (lf 1144024266179592264) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 114358605185036) (lf 1613893) (lf 1613893)) (lf 1099004218327990436)) (node (node (lf 114910844690577) (lf 878296495538143256) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015240155279) (lf 8412490002516081475612) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432133) (lf 120959567364166) (lf 14027432133) (lf 14027432133)) (lf 2007157)) (node (node (lf 10478164998020239958042) (lf 1008913530458210348) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515577) (lf 8265042151815214858270) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 122058944790596) (lf 1761367) (lf 1761367)) (lf 16980517089)) (node (node (lf 10625756950164884652056) (lf 1008923977362178134) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472861) (lf 9298240000213807661152) (lf 139101174472861) (lf 139101174472861)) (lf 9298154428528259072156) (lf 3522869)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 139651063988344) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341855) (lf 7305703361494888349704) (lf 8523341855) (lf 8523341855)) (lf 9371954918370892693662)) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 101716705222821) (lf 8264852997332330070040) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 107761669537806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080990369708572840)) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 9297996768450533867548) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 120956614574106) (lf 14027448463) (lf 14027448463)) (lf 25233924152)) (node (node (lf 18144022421519) (lf 954870335466537012) (lf 18144022421519) (lf 18144022421519)) (node (lf 11585104751533025091610) (lf 7379562415175108132908) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15101141145) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 86871083253790) (lf 55528894308389) (lf 55528894308389)) (node (lf 11806208975238779568160) (lf 90169349013516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15101321377)) (node (node (lf 9961593105864873598986) (lf 3539327) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128655344107682) (lf 6198817663272125448220) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646791) (lf 103364830920736) (lf 1646791) (lf 1646791)) (lf 7181492271)) (node (node (lf 12416458905) (lf 1008913529518686238) (lf 12416458905) (lf 12416458905)) (node (lf 7084346957107568115856) (lf 9298167905236374257692) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 132505178546321) (lf 7674638258362913259556) (lf 132505178546321) (lf 132505178546321)) (lf 2072701)) (node (node (lf 88521357582479) (lf 107214866939962) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064504365) (lf 1080959576134516782) (lf 33539064504365) (lf 33539064504365)) (lf 14967087323) (lf 3162395))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 1026922979286351930) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953526449) (lf 87970325725196) (lf 12953526449) (lf 12953526449)) (lf 64328208785445)) (node (node (lf 97317584773263) (lf 117660831580246) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915460010125) (lf 7379454319987958022172) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063621130) (lf 1441840) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 958563)) (node (node (lf 981886983952621714) (lf 1026927928699289640) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516153) (lf 756691606870229022) (lf 516153) (lf 516153)) (node (lf 1744981) (lf 8117459201921619902512) (lf 1744981) (lf 1744981)) (lf 8523833439)) (node (node (lf 1318945) (lf 1026930679290298440) (lf 1318945) (lf 1318945)) (node (lf 106115557187757) (lf 8855337980866691924032) (lf 106115557187757) (lf 106115557187757)) (lf 68725718556701) (lf 3424553))) (node (node (node (lf 110511187370119) (lf 3424615) (lf 110511187370119) (lf 110511187370119)) (node (lf 1384489) (lf 1135023663994601556) (lf 1384489) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 107761669537806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1612345298024710182)) (node (node (lf 7674638256168252850316) (lf 900827138058944536) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450033) (lf 9371720694350722990108) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 1704016) (lf 13758931085) (lf 13758931085)) (lf 8121131061)) (node (node (lf 103914386186381) (lf 1135014320024813612) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 8412724190796216795166) (lf 8120639541) (lf 8120639541)) (node (lf 1540282755446259734) (lf 120959567364166) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 139654890127584)) (node (node (lf 88521357631641) (lf 1144031966183538774) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 5682236760618164142088) (lf 139100905906333) (lf 139100905906333)) (lf 53332690001951) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 8265006124671490523280) (lf 837755302262030364) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114341567) (lf 103363220307976) (lf 17114341567) (lf 17114341567)) (lf 53332690051105)) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11342749833) (lf 8264898033328603856920) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 8117504219226196017166) (lf 40136939708425) (lf 40136939708425)) (lf 1925227)) (node (node (lf 7895918115861830975622) (lf 107212853674012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524493969) (lf 9371846795140289593372) (lf 97318524493969) (lf 97318524493969)) (node (lf 1712209) (lf 96767761055776) (lf 1712209) (lf 1712209)) (lf 8389615707)) (node (node (lf 52228882915351) (lf 1080971125033140276) (lf 52228882915351) (lf 52228882915351)) (node (lf 105016045559963) (lf 8265105209906579554348) (lf 105016045559963) (lf 105016045559963)) (lf 117661972889752) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044227608580) (lf 1134999474738790440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115691421873) (lf 114358605185036) (lf 106115691421873) (lf 106115691421873)) (lf 15101305041)) (node (node (lf 783713206245908614) (lf 107212585435160) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941055082509) (lf 7084261378811794538524) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 122056528871456) (lf 14027399365) (lf 14027399365)) (lf 13503584177088205996110)) (node (node (lf 17044376608787) (lf 107212987891742) (lf 17044376608787) (lf 17044376608787)) (node (lf 8855301943827497287824) (lf 1026906485001322524) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8855378520966094717072) (lf 107763145932836) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 14020088513050675216444)) (node (node (lf 122608365609119) (lf 954870336271843392) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860061) (lf 8855337974269622157364) (lf 68723570860061) (lf 68723570860061)) (lf 14967070931) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 3154452519) (lf 1144016569598197818) (lf 3154452519) (lf 3154452519)) (node (lf 1597507) (lf 96766418878476) (lf 1597507) (lf 1597507)) (lf 1603345245796859940)) (node (node (lf 97316510998665) (lf 131951059927051) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719375) (lf 8855193845887406506012) (lf 3288719375) (lf 3288719375)) (node (lf 1925325) (lf 120958896275516) (lf 1925325) (lf 1925325)) (lf 1666398940121808978)) (node (node (lf 51129505521691) (lf 1144021519011135528) (lf 51129505521691) (lf 51129505521691)) (node (lf 1396149973103722518) (lf 9371720695450234617886) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1531287651155091538) (lf 114361021104176) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114587327)) (node (node (lf 35736342749209) (lf 1135017070347386952) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 9371954901322555981888) (lf 103916399599773) (lf 103916399599773)) (lf 123709890928797) (lf 3178801))) (node (node (node (lf 110511187435657) (lf 3441009) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061861) (lf 1035951069262037088) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 84671925010446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175128805)) (node (node (lf 1234031379621265427) (lf 1080971123154092056) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 35737416622121) (lf 7895990175650529263644) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465223) (lf 8117288053041151606810) (lf 5436465223) (lf 5436465223)) (lf 7852564565)) (node (node (lf 121506840682637) (lf 878307492130979886) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825541145) (lf 1134993975838441502) (lf 3825541145) (lf 3825541145)) (node (lf 14967038103) (lf 122059750096976) (lf 14967038103) (lf 14967038103)) (lf 138554573062336)) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 78074452492296) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 105785658228184424664186958) (lf 3440955))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 1144039662764933220) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 120955406614536) (lf 4362592287) (lf 4362592287)) (lf 140202699612375)) (node (node (lf 7379454313395251101828) (lf 3473779) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724715757726105608) (lf 1135032460087623780) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 56630687899719) (lf 6936714440123032567822) (lf 56630687899719) (lf 56630687899719)) (lf 15503794345)) (node (node (lf 2080579607) (lf 878294296783290396) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 9371729701549977747484) (lf 62126769446957) (lf 62126769446957)) (node (lf 647239) (lf 8117414153830718210074) (lf 647239) (lf 647239)) (lf 16980549813)) (node (node (lf 990895282853224602) (lf 1035935128356700206) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416622745) (lf 7379562412976084877352) (lf 12416622745) (lf 12416622745)) (lf 14430150809) (lf 3547567))) (node (node (node (lf 1597603) (lf 3457353) (lf 1597603) (lf 1597603)) (node (lf 1859747) (lf 1026906486611935260) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 8191345235418162102280) (lf 17114325167) (lf 17114325167)) (lf 1585320401457250336)) (node (node (lf 918828892453732493) (lf 3473789) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550791341) (lf 7379562404179991855128) (lf 12550791341) (lf 12550791341)) (node (lf 1477224663142137864) (lf 87971265249306) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 7584178279)) (node (node (lf 1261038683667218440) (lf 878297595452440606) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 97318390276241) (lf 9371900838335818137628) (lf 97318390276241) (lf 97318390276241)) (node (lf 1513271052884099144) (lf 8117459193125526880288) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980599003)) (node (node (lf 86441664234464075638292494) (lf 900827140340645946) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16845856923) (lf 7379508373079091216430) (lf 16845856923) (lf 16845856923)) (lf 6241869907) (lf 3293455))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 1135001673762045996) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557171377) (lf 6936669403027247153164) (lf 106115557171377) (lf 106115557171377)) (lf 15101206689)) (node (node (lf 79724190736521) (lf 107214061830190) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686285) (lf 8412426952121298173980) (lf 11879686285) (lf 11879686285)) (node (lf 1712329) (lf 1343524) (lf 1712329) (lf 1712329)) (lf 7583965233)) (node (node (lf 102815008792731) (lf 878300894658461736) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387172460663054372) (lf 9372026939125384740892) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 5704933395) (lf 120957285662756) (lf 5704933395) (lf 5704933395)) (lf 139105067049149)) (node (node (lf 122608365592719) (lf 1080971125838446656) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311901) (lf 864793391090106426) (lf 68723839311901) (lf 68723839311901)) (lf 1810525) (lf 3211553))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 1080973871396290632) (lf 15503532199) (lf 15503532199)) (node (lf 1630403) (lf 107761535320076) (lf 1630403) (lf 1630403)) (lf 16443547813)) (node (node (lf 97317584773257) (lf 139651064135806) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819243183) (lf 6862963500321660567580) (lf 12819243183) (lf 12819243183)) (node (lf 1925315) (lf 120959433146436) (lf 1925315) (lf 1925315)) (lf 2056403)) (node (node (lf 51129505521677) (lf 900827139401121836) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 7379562407478526738462) (lf 1564823) (lf 1564823)) (node (lf 16443416773) (lf 7674737355146901635140) (lf 16443416773) (lf 16443416773)) (lf 17114734817)) (node (node (lf 53330676293661) (lf 116561319755860) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 8855464099248444571744) (lf 139101174472885) (lf 139101174472885)) (lf 8265136760400524181660) (lf 3424565)))) (node (node (node (node (lf 548871) (lf 3522881) (lf 548871) (lf 548871)) (node (lf 123705863905425) (lf 131954482544752) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341883) (lf 6936714436824497684488) (lf 8523341883) (lf 8523341883)) (lf 8265145767599913156766)) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 11342766245) (lf 6641539518842936737816) (lf 11342766245) (lf 11342766245)) (node (lf 127008023109831) (lf 7231970431693979353102) (lf 127008023109831) (lf 127008023109831)) (lf 16174882985)) (node (node (lf 5838725143) (lf 878304192388087836) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333678124) (lf 8412553052910864777244) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 647183) (lf 108861986488346) (lf 647183) (lf 647183)) (lf 1135041811574325428)) (node (node (lf 18144022454295) (lf 878304193998700596) (lf 18144022454295) (lf 18144022454295)) (node (lf 864792845361676440) (lf 1008898683561574440) (lf 864792845361676440) (lf 864792845361676440)) (lf 15101239497) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404707) (lf 1144000076923781148) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738222010417) (lf 78074720927756) (lf 35738222010417) (lf 35738222010417)) (lf 15101321425)) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 102266259734690) (lf 8855337958876459368472) (lf 102266259734690) (lf 102266259734690)) (node (lf 14027399367) (lf 120956614574106) (lf 14027399367) (lf 14027399367)) (lf 7584145455)) (node (node (lf 10268893321) (lf 900827138461597726) (lf 10268893321) (lf 10268893321)) (node (lf 106114751733905) (lf 8486511165991677591580) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 122056528871456) (lf 123709085556881) (lf 123709085556881)) (lf 17114816699)) (node (node (lf 88521357615247) (lf 1026927929907249210) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 8855337970971087274030) (lf 35738222026797) (lf 35738222026797)) (lf 6376087579) (lf 3408153))) (node (node (node (lf 4764852231) (lf 3178845) (lf 4764852231) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 900822189719748666) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 6936696424625011425292) (lf 12953559217) (lf 12953559217)) (lf 8634112179769926238370)) (node (node (lf 88520417992841) (lf 109960827043851) (lf 88520417992841) (lf 88520417992841)) (node (lf 103915728511141) (lf 9371657643955939688476) (lf 103915728511141) (lf 103915728511141)) (node (lf 745551) (lf 114361021104176) (lf 745551) (lf 745551)) (lf 16174948529)) (node (node (lf 981871590655615122) (lf 954870334661230632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134153036562613) (lf 7379454321087469649950) (lf 134153036562613) (lf 134153036562613)) (node (lf 14698602707) (lf 8117450194722365145136) (lf 14698602707) (lf 14698602707)) (lf 139104664395965)) (node (node (lf 8191210140627843104910) (lf 954873085252239432) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570745373) (lf 8265042170506912530496) (lf 68723570745373) (lf 68723570745373)) (lf 68725987057749) (lf 3309861))) (node (node (node (lf 9740205152083657170950) (lf 3457381) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15503581351) (lf 1008922874427998292) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 120955675049996) (lf 55531042054213) (lf 55531042054213)) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 878297595049787416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11745419407) (lf 8855211860285916020764) (lf 11745419407) (lf 11745419407)) (node (lf 14832771277) (lf 1622086) (lf 14832771277) (lf 14832771277)) (lf 8389599349)) (node (node (lf 88521223397517) (lf 1026927928967725100) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 8855337962174994251806) (lf 4362543157) (lf 4362543157)) (node (lf 52232641470535) (lf 8191291226307494019142) (lf 52232641470535) (lf 52232641470535)) (lf 16980517057)) (node (node (lf 87046201075363972919820312) (lf 1026938375871692886) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103915996946589) (lf 76974940848136) (lf 103915996946589) (lf 103915996946589)) (lf 9298167940976408625308) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 1144052856904466556) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575611) (lf 8117360100739585015816) (lf 12953575611) (lf 12953575611)) (lf 9371950412022486253726)) (node (node (lf 1206980094170578948) (lf 3506553) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318121808009) (lf 8412426949922274918424) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 8117459183229922230286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 126459139653800)) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783085) (lf 9371783744745506291740) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 122056126218266) (lf 14966972615) (lf 14966972615)) (lf 2056315)) (node (node (lf 52229017165847) (lf 1008913530995081268) (lf 52229017165847) (lf 52229017165847)) (node (lf 1414197357230645274) (lf 8855337969871575646252) (lf 1414197357230645274) (lf 1414197357230645274)) (lf 123159665344712) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 1134993977180651550) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779502624) (lf 103363488743436) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15101305041)) (node (node (lf 96216999387271) (lf 107214463729675) (lf 96216999387271) (lf 96216999387271)) (node (lf 128655344124066) (lf 6346391615862070296604) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512009) (lf 107762877497376) (lf 13490512009) (lf 13490512009)) (lf 8523702319)) (node (node (lf 12416393353) (lf 1026927928028200990) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497320616) (lf 9371954881531346681884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 132506252353681) (lf 96768029491236) (lf 132506252353681) (lf 132506252353681)) (lf 68727731888189)) (node (node (lf 122606352326807) (lf 1135014320964337722) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570860085) (lf 9297996781644673400884) (lf 68723570860085) (lf 68723570860085)) (lf 14832853203) (lf 3195163))) (node (node (node (lf 13355786375) (lf 3162463) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 1080966174814896186) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526433) (lf 7674584201973245181964) (lf 12953526433) (lf 12953526433)) (lf 1603345245797105700)) (node (node (lf 114909770817679) (lf 123158389719136) (lf 114909770817679) (lf 114909770817679)) (node (lf 846773498580074636) (lf 7822176177757792567324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 107764756545596) (lf 1695949) (lf 1695949)) (lf 1007715)) (node (node (lf 1286173) (lf 1080971124227833896) (lf 1286173) (lf 1286173)) (node (lf 466967) (lf 7895981169550786134046) (lf 466967) (lf 466967)) (node (lf 51132995625029) (lf 8191246178216592326704) (lf 51132995625029) (lf 51132995625029)) (lf 1720444884831944766)) (node (node (lf 18144022470681) (lf 1035937878545055816) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187741) (lf 900825486644019264) (lf 106115557187741) (lf 106115557187741)) (lf 12839492374438441861204) (lf 3457321))) (node (node (node (lf 84122371432581) (lf 3260783) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663461) (lf 1008923973939626070) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910645915652) (lf 114358739402766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15504007367)) (node (node (lf 7674638256168252850312) (lf 954870333587488792) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 26941189365801) (lf 6862972507520915324956) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738445) (lf 1802332) (lf 14832738445) (lf 14832738445)) (lf 8389566565)) (node (node (lf 121506572230797) (lf 1144021519279570988) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543145) (lf 8855446048566051340318) (lf 4362543145) (lf 4362543145)) (node (lf 14967038163) (lf 122059079008326) (lf 14967038163) (lf 14967038163)) (lf 139654890127552)) (node (node (lf 88521357631633) (lf 1026943873429831776) (lf 88521357631633) (lf 88521357631633)) (node (lf 7084401006900703232156) (lf 7231763262812585050120) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 69825498701855) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 900805697045331996) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 107761266884616) (lf 12819325103) (lf 12819325103)) (lf 53332689952801)) (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589993) (lf 6641602569237720039448) (lf 12416589993) (lf 12416589993)) (node (lf 44535120453641) (lf 114358739402766) (lf 44535120453641) (lf 44535120453641)) (lf 876643)) (node (node (lf 1253401) (lf 1135014318951071772) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8265096193911231774748) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412361) (lf 8117414157129253093408) (lf 53331750412361) (lf 53331750412361)) (lf 8389615675)) (node (node (lf 52228882915343) (lf 107214464286772) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107355) (lf 9371909854331165917228) (lf 12685107355) (lf 12685107355)) (lf 123159665246360) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063587) (lf 837764098355052588) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421857) (lf 120955675049996) (lf 106115691421857) (lf 106115691421857)) (lf 15101304993)) (node (node (lf 927828394321764486) (lf 107212853870620) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538393350157) (lf 7379409283991684235292) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912455598217) (lf 1310752) (lf 114912455598217) (lf 114912455598217)) (lf 13503521123394619293742)) (node (node (lf 32437673631771) (lf 1135014319085289502) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827363070096) (lf 9298185919634883772444) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609906966672) (lf 8117459195324550135844) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1711436586065559612)) (node (node (lf 87421577519247) (lf 963877535526600768) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 8855446060660679245876) (lf 35738221977645) (lf 35738221977645)) (lf 16846151899) (lf 3440927))) (node (node (node (lf 13355901063) (lf 3342687) (lf 13355901063) (lf 13355901063)) (node (lf 6912548903) (lf 900825488254632000) (lf 6912548903) (lf 6912548903)) (node (lf 565315) (lf 7305757406889440149516) (lf 565315) (lf 565315)) (lf 15369789637)) (node (node (lf 114908697043081) (lf 131951059927107) (lf 114908697043081) (lf 114908697043081)) (node (lf 3154436111) (lf 756690507358601244) (lf 3154436111) (lf 3154436111)) (node (lf 1695939) (lf 122058407919676) (lf 1695939) (lf 1695939)) (lf 2056437)) (node (node (lf 33537051025421) (lf 878297596391964716) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564857) (lf 8264952079822667284510) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 120958090969136) (lf 14832804051) (lf 14832804051)) (lf 140204511576254)) (node (node (lf 53328528793625) (lf 1144024269602144328) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 1144019866925072448) (lf 139100906021037) (lf 139100906021037)) (lf 139103322218653) (lf 3211569))) (node (node (node (lf 110512261177481) (lf 3457393) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786647049) (lf 1080987065535823968) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 7231844330904412749838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15504023753)) (node (node (lf 14161240211) (lf 107212585238552) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688745) (lf 8264925057125391384604) (lf 62125695688745) (lf 62125695688745)) (node (lf 6376005711) (lf 87971265249306) (lf 6376005711) (lf 6376005711)) (lf 7852564533)) (node (node (lf 121508719763613) (lf 900827139535339566) (lf 121508719763613) (lf 121508719763613)) (node (lf 8120639529) (lf 7379472340983537303592) (lf 8120639529) (lf 8120639529)) (node (lf 14430036119) (lf 122060555403356) (lf 14430036119) (lf 14430036119)) (lf 3162371)) (node (node (lf 106113677910161) (lf 1144037463741677664) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808193998979228) (lf 84671522357256) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 105784551419033653416149022) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 90119) (lf 90119)) (node (lf 123705863938193) (lf 126456924405862) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 1114120) (lf 8523358271) (lf 8523358271)) (lf 140202699579599)) (node (node (lf 7379454317793297612932) (lf 3506547) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920724719606218145800) (lf 1080990364070707302) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 98530627489893313900199942) (lf 90169483231246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175112393)) (node (node (lf 5838675991) (lf 878296495806578716) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 7379508363183486566428) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302181903) (lf 8191237158922709663770) (lf 5302181903) (lf 5302181903)) (lf 16443547861)) (node (node (lf 990895282651873420) (lf 1080971124630487086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953526441) (lf 864783495485456424) (lf 12953526441) (lf 12953526441)) (lf 15101255881) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 3490121) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 1080949682140479516) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 120955406614536) (lf 17114325151) (lf 17114325151)) (lf 1585320401323032608)) (node (node (lf 918828892453707908) (lf 3539325) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15772115117) (lf 8265006119719660945432) (lf 15772115117) (lf 15772115117)) (node (lf 13490512069) (lf 96767358402586) (lf 13490512069) (lf 13490512069)) (lf 8523751531)) (node (node (lf 10330428900450345598984) (lf 878300893987373086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030833321) (lf 8265105201110486532124) (lf 132503030833321) (lf 132503030833321)) (node (lf 1513271053890756686) (lf 108862389141536) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980598971)) (node (node (lf 86441664369572614550798358) (lf 954870335869190202) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004373065261210) (lf 7379562416274619760686) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8255152219) (lf 3326223))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 900815592649981998) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557171361) (lf 7231817308207136849932) (lf 106115557171361) (lf 106115557171361)) (lf 6913040483)) (node (node (lf 88520417992845) (lf 107214464483380) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684992677) (lf 8855148809891132719132) (lf 12684992677) (lf 12684992677)) (node (lf 14027399305) (lf 103365904662576) (lf 14027399305) (lf 14027399305)) (lf 202317723467824)) (node (node (lf 102814874558611) (lf 878304193193394216) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 1134992876326813724) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 122056797306916) (lf 14430150867) (lf 14430150867)) (lf 16980549853)) (node (node (lf 7010483411371519295630) (lf 107215269593152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33538661785629) (lf 8855337977568157040698) (lf 33538661785629) (lf 33538661785629)) (lf 53332555817045) (lf 3277089))) (node (node (node (lf 9740061028098481635332) (lf 3539297) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745419427) (lf 109960827437128) (lf 11745419427) (lf 11745419427)) (node (lf 1728707) (lf 8117459182130410602508) (lf 1728707) (lf 1728707)) (lf 15369543845)) (node (node (lf 114909770817673) (lf 878287699444989976) (lf 114909770817673) (lf 114909770817673)) (node (lf 11879702671) (lf 7822194192156302082076) (lf 11879702671) (lf 11879702671)) (node (lf 1925339) (lf 1605700) (lf 1925339) (lf 1925339)) (lf 1859795)) (node (node (lf 51131384602653) (lf 954870334929666092) (lf 51131384602653) (lf 51131384602653)) (node (lf 1368215) (lf 8265006123018195828766) (lf 1368215) (lf 1368215)) (node (lf 134705007206597) (lf 114362363281476) (lf 134705007206597) (lf 134705007206597)) (lf 17114734785)) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557073053) (lf 1035951067651424352) (lf 106115557073053) (lf 106115557073053)) (lf 9298167940976811344028) (lf 3473717)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 1135039060579942512) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228243487) (lf 90169080578056) (lf 4228243487) (lf 4228243487)) (lf 9371954918371161194654)) (node (node (lf 122891) (lf 3424633) (lf 122891) (lf 122891)) (node (lf 11879653543) (lf 7084261376612771282968) (lf 11879653543) (lf 11879653543)) (node (lf 7896134315035445444742) (lf 7305757407988951777294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131956832239816)) (node (node (lf 10671562903) (lf 878307490923020316) (lf 10671562903) (lf 10671562903)) (node (lf 11216124835161333678120) (lf 8855274910680699322396) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448519) (lf 8117504225823265783834) (lf 14027448519) (lf 14027448519)) (lf 25233924212)) (node (node (lf 18144022454287) (lf 878307492533633076) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 7379481350381815316524) (lf 1531963) (lf 1531963)) (lf 15101239449) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 29140078370853) (lf 756691608480841758) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221944865) (lf 84671790792716) (lf 35738221944865) (lf 35738221944865)) (lf 1843423)) (node (node (lf 9961593097067773902854) (lf 3441023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128654538801314) (lf 8855446045267516456984) (lf 128654538801314) (lf 128654538801314)) (node (lf 14027399367) (lf 1261594) (lf 14027399367) (lf 14027399367)) (lf 8523751471)) (node (node (lf 101715631349897) (lf 954870333990141982) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030800529) (lf 8855446047466539712540) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178579089) (lf 7231916400593078714404) (lf 132505178579089) (lf 132505178579089)) (lf 16846119099)) (node (node (lf 105014166282395) (lf 1035935129162006586) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 900815591039369262) (lf 35738222026781) (lf 35738222026781)) (lf 6107586587) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3195229) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 954865385248292922) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559201) (lf 8117288045344570212364) (lf 12953559201) (lf 12953559201)) (lf 1876069)) (node (node (lf 97316511015049) (lf 109964250185800) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390243469) (lf 6346436651858344083484) (lf 97318390243469) (lf 97318390243469)) (node (lf 876623) (lf 120958090969136) (lf 876623) (lf 876623)) (lf 16174948529)) (node (node (lf 981886983952629915) (lf 963877533915988008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 134152768102564) (lf 7822176178857304195102) (lf 134152768102564) (lf 134152768102564)) (node (lf 14430134419) (lf 107763951239216) (lf 14430134419) (lf 14430134419)) (lf 1139548161054572732)) (node (node (lf 8191210140627843072142) (lf 963880284506996808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 95507501207548606221221916) (lf 8412616123096857378880) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 53332555767837) (lf 3375401))) (node (node (node (lf 9740205152083657170948) (lf 3539301) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15503515783) (lf 1026937272937513044) (lf 15503515783) (lf 15503515783)) (node (lf 11953868501719538221060) (lf 122055186694156) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 6913024071)) (node (node (lf 7674566190327676371080) (lf 878300893584719896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819226767) (lf 774704905868115996) (lf 12819226767) (lf 12819226767)) (node (lf 14027432077) (lf 120960238452816) (lf 14027432077) (lf 14027432077)) (lf 8121131109)) (node (node (lf 103914654638235) (lf 1080971124496269356) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 900806794946347038) (lf 3825639465) (lf 3825639465)) (node (lf 1540282755446358038) (lf 114362497499206) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980385985)) (node (node (lf 10625756967207516225564) (lf 117660831383638) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971885) (lf 76974940848136) (lf 139100905971885) (lf 139100905971885)) (lf 1826911) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 711654512695427100) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575599) (lf 8191147077034557440008) (lf 12953575599) (lf 12953575599)) (lf 1843297)) (node (node (lf 1206988890263601156) (lf 3539321) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879653541) (lf 711652312061558808) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 8191246159524894654478) (lf 1646665) (lf 1646665)) (lf 131956832010408)) (node (node (lf 14429708439) (lf 1026927927893983260) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526737) (lf 7379562406379015110684) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893165199) (lf 90170691190816) (lf 13893165199) (lf 13893165199)) (lf 8523849851)) (node (node (lf 34636831121423) (lf 1026927929504596020) (lf 34636831121423) (lf 34636831121423)) (node (lf 1414197357364863002) (lf 8265096202707324796972) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1008923978503880856) (lf 3260685))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 837761899331797032) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806208975238511067168) (lf 107761535320076) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1843421)) (node (node (lf 96217938927759) (lf 107215269134347) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 6420178592157042720796) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 114359947362336) (lf 13490512009) (lf 13490512009)) (lf 8523669551)) (node (node (lf 828750302635278472) (lf 1035935127282958366) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855234388183685070992) (lf 8486529180390187106332) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609906966728) (lf 103365099356196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1711436586065756252)) (node (node (lf 105014166282383) (lf 1144021520219095098) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 7379562419573154644020) (lf 33539064438813) (lf 33539064438813)) (lf 16846135515) (lf 3277083))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 102264246042682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953460897) (lf 90169349013516) (lf 12953460897) (lf 12953460897)) (lf 1603336999258325028)) (node (node (lf 114910844559503) (lf 125357412974692) (lf 114910844559503) (lf 114910844559503)) (node (lf 1433647) (lf 8264898035527627112476) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 108864268189756) (lf 1679555) (lf 1679555)) (lf 1007699)) (node (node (lf 18143888236557) (lf 107213658980392) (lf 18143888236557) (lf 18143888236557)) (node (lf 516135) (lf 8264916051025648255006) (lf 516135) (lf 516135)) (node (lf 64327672045637) (lf 108863462883376) (lf 64327672045637) (lf 64327672045637)) (lf 17114816735)) (node (node (lf 35736342749213) (lf 1080973874818842696) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 9298059838636526469184) (lf 103916399665325) (lf 103916399665325)) (lf 12839366271999406669852) (lf 3506473))) (node (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 22542605918217) (lf 1026938372449140822) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 120955809267726) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959)) (node (node (lf 7674638256168252833928) (lf 1008913529116033048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 7379481341585722294300) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989720716) (lf 1818718) (lf 990906280989720716) (lf 990906280989720716)) (lf 8389566549)) (node (node (lf 121508719730843) (lf 878300895061114926) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543129) (lf 1008893186003435550) (lf 4362543129) (lf 4362543129)) (node (lf 14430134471) (lf 8191345275000580702288) (lf 14430134471) (lf 14430134471)) (lf 139654889996480)) (node (node (lf 106113677910173) (lf 1035951072684589152) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 8117206978352254140424) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52232909938719) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 954848892573876252) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 108860778528776) (lf 12819325087) (lf 12819325087)) (lf 53332555735073)) (node (node (lf 774704907479523460) (lf 3391869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653513) (lf 8264916047727113371672) (lf 11879653513) (lf 11879653513)) (node (lf 44535120437257) (lf 8191345238716696985614) (lf 44535120437257) (lf 44535120437257)) (lf 1007723)) (node (node (lf 18143619768329) (lf 1144021518205829148) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783057) (lf 8412670146501176623132) (lf 106114751783057) (lf 106114751783057)) (node (lf 62128917192777) (lf 103364830920736) (lf 62128917192777) (lf 62128917192777)) (lf 8523833403)) (node (node (lf 52228882882575) (lf 1135014320561684532) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845873339) (lf 1008900882584829996) (lf 16845873339) (lf 16845873339)) (lf 123159531028632) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499043) (lf 864785696119324716) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953575613) (lf 122055186694156) (lf 12953575613) (lf 12953575613)) (lf 1843409)) (node (node (lf 927837190414786694) (lf 107212988088350) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538124849165) (lf 7822131141761518780444) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646789) (lf 107763145932836) (lf 1646789) (lf 1646789)) (lf 13503584177088205799470)) (node (node (lf 85231410240267290920763402) (lf 1144021518340046878) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482805) (lf 9371972895929856196636) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 8191246171619522560036) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1711436585662906428)) (node (node (lf 105014032031887) (lf 1008913531800387648) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 1008905280631341108) (lf 35738221977629) (lf 35738221977629)) (lf 14967070875) (lf 3490079))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 6912598055) (lf 1008916277358231624) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 8117414146134136815628) (lf 581699) (lf 581699)) (lf 15369789605)) (node (node (lf 97317584773261) (lf 131954482741360) (lf 97317584773261) (lf 97317584773261)) (node (lf 4228243471) (lf 9297915703657241051164) (lf 4228243471) (lf 4228243471)) (node (lf 1794255) (lf 1540156) (lf 1794255) (lf 1794255)) (lf 2007267)) (node (node (lf 51129237069837) (lf 878300894926897196) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515687) (lf 810734802398773278) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 122057602613296) (lf 14295916741) (lf 14295916741)) (lf 17114833137)) (node (node (lf 53330676293663) (lf 1008922877850550356) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 8855446071655795523656) (lf 139100906021021) (lf 139100906021021)) (lf 121510330736797) (lf 3309873))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 1135030261064368224) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 7305631307199385174030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15504023721)) (node (node (lf 115459056910483) (lf 1135014318682636312) (lf 115459056910483) (lf 115459056910483)) (node (lf 62126769446959) (lf 8412499009715336232988) (lf 62126769446959) (lf 62126769446959)) (node (lf 663631) (lf 90170288537626) (lf 663631) (lf 663631)) (lf 7852433461)) (node (node (lf 121508719730829) (lf 954870335063883822) (lf 121508719730829) (lf 121508719730829)) (node (lf 8120639513) (lf 7379481348182792060968) (lf 8120639513) (lf 8120639513)) (lf 999917328870719638) (lf 3195139)) (node (node (lf 123705863954577) (lf 1035953271707844708) (lf 123705863954577) (lf 123705863954577)) (node (lf 1564735) (lf 96766150443016) (lf 1564735) (lf 1564735)) (lf 105785658228184424664121374) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p27998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b4272ec0391cb939d62788e749deb14547084ef389aa137c2f2487985d20da242dc85b10f13bc632e86630dd13bbe16082e7043e0ab46e584e10d4631240604ee981be13d4774408b81ca132c0454eed8e4e0aca773c0511dcd3bae06f84f502f63ba616280a49dc302347704ee581b23b92773c05306d1398606f84f51cc1368e72d806906f6368a6e0c4f101be3702772c4f502f63b8e01b80a09dbb12640198edd0a493b860158ee08f1f20043c74ee19dba3b6a76fc56b023a165a76ec8310f26025276dc49d0a49022e098829f01130224009808a9db3118c2788561008211ea76bc0491cb5095e14c8368849f095c00b824e9dab1c043a74ed3837a0da2768c5b50dd120ee282883a9d9f0a841b447f586b6203c3fa47b591361ed2746c6a11d1938961b4805905da030a68ec6990d2e192433c4d0588c613c4261803b1c4933e623184eb08f5311667c8c4d188a056c62f4cf999f2055c0b28d0499f334740af8cf89d9b1e2c3c9c89b0f253b2e31d85369d9318b429b4ec788c6010423e4ec583fa1de2761c01b01793b063228ea89d7f0bbc1b44ebd88323af40e74c49883e0e9a621cc4302c605640b38c4898873afc0b4816118853afe627815d19f525764a0896305f6257275ec36108b13aee217830c9d731a8c3744eb785923ad610f82b290e722444394eb3987605a46774eb18a8e1ba2441c8830db53abe2828cec9d5b007412847bf90ca1efa755ce9f0dd101be2eb884f106101b6037800100d93aa6262853e9c2b1b2470a4ea78f2e3a963e381f0904722444114ea3911e2182750c21f04a53a7e23486a109d13a763518e9b8d421ba274cc6c90a6d3a5e02780c5017d3a560278037018a02123e4c8010f913a4e21781ee9d23118c01d84c108f935b600e82b4907713fc2848d6c8f5b1eb441d4e8f8b7e053a746c22505693a2e36f86e30e9d240e48181fd121d39c601e8e709d1311a43744e878592372a742c21f05593a0e10f824c9cfb05b473e80a09d030e2422c4e7f9c8e086273ec4d9029939ee00a81509cf3139c15a4e6f807a087c73747ff90ee1ffa3cdc8010f3539de08e80689ceb15842f24e73803a02fa738c2c9014d1f1e43b87c69cab0ad472a82b0909f226c4274e6f85920932736c0c11cd7030c02780f69cd3013c06280bc9ccf118c279803f0cce11f2732c04f019a02f2731c4f5018e39860bd80a09cbf00ac04b4e5d843e009a10dc17d0435396e015806a9cb30e740a74e57889e1dda3dbc8770f6d395610f82d49ca7087c15a4e518076021a727c7430e921ba2726c05509561242725c2c71c93087c1284e47888611541b447df90b61f7a710c0331c4139160d981b706d1390e27980a68c27010423f460f8c26137c3074e4189c2139c3064e3f8076130423f4e3d870a0d3271dc0690f3b1e7444c87889c73204c4184e37812e148c71ac79b100220e23c6c8890f19380e1c380869153380c4544e339bca0d0a718c13d072538be0ad83929c5b22ac4544e2b8b5a06740a04e299c3e025a713c79f1027226c4094e258ac211ea711c7b30f21388604a846f1c3f1e6c40088169c3b207444487a09c37215444c882e901b203440788a68fcb22443f247f791561fda70cc701070e0f94123834a9c2f04342a185709bd337a41a1488191020d0a70ac4c50a6d384e09880829c2315e43064e0f82620852706c55d0dd137ae1b98dea9c171bc46cb8711108b380c4224da385060d6c6d187ce8fd7096c70047858f0a1faa704c8a1107504966fb81249c0f0f946fc4e058e0a0d32701c8ab111538061be8df49bff37c414347d590fe1f526fec5cf027a32b26fdc807111f22444474df98e0a37ba6fbc783112937d61438df38e2237c63ea887f112537be1c0834c9bdb0df4379822f1bd71c441a08de98fc622320e6c427038d07260e48365039932a6654815f19b5379e3c2880c9103379c09147ad91421eb23c3c78711021b6a6f3c7e30f59379640287e391421f8a3f6c7870fda0d6a6f1c8070fa722443e94871915621c23d5c12306b6368c3d5487d90fe21f26f0c1651949377e39086e89bbb1c241a74ddb8996376609880868f5f057c0ab8cb88f071e0c3d74dd78e5a1ba26e6c6471b99375638e83909ba7132c0424dd184620a0a6e7c8ab1089373624286729b97087c1574dc9843a09c26e3c5b902992e061bc837317013716381874e9b870d6c6d188029b8305ec6dfc03f014136f62bc848e902b222440a4d91807e3642248c465092136ee01f84f3014536e616780a29b6f00c415d8097061636d63c9889b0fb921463cb87cd90ee21421cdc85b0f9906be1cd81af029536ce16d80b0847300c411c8097811a025a6d8c03504fa126c6d7c04900d502c604780b09b5b0b9c05f4dab803a005c6d4c29f0109369e2b78da58db6211c45088829033226440c4da391561fb26d0c2950109367e02680b09b3b0a6c0424d9b8f221f2e44c879c825304a41b447b391321eca2a0c4ef014508e611c879511121f2a29fc53f09aa15026ccc5cd0dee1cea431c86510c5365e2a1856e9b2b09941b44d9388421cb41d34d9189e611f26c7c40503be10da6c6c26d0cf12ee61b983791771362e2bf81110b3d362632386549b0f027410081889b0b0c9404e82d49b070db411a83bd0681360614e828f06d135fe1b683ab0861) (q (ReplayFast.packedGroup 6 0x1f9a3e8c2830fa21952804c049005e11743c5881b106201a42438523023e18740f1809511121e5442388150df611c27f0c5b31fc1401e2dc85e48fa320ac3e8500589ce1792801c7111bf610c2800cfff1c6a3f927ffc02b1ffb059404a4ffb8efe148a7fcc13302560da27fbcf230f113fd628c81b901793fce0dc82168903010433384809fe3115c0d882169fdf115c19e4fed9e4620ba7f5c7a710713fa63f7882e9fcf20bc3e58e2a9fcb187c291477f8f1e20e207dc01101f61dfa7f1c81d10653f8628c860c9fbf20dc2924fdd9c6a025a79dc1b91e751f6e3e587da9fb7142c0cc80b29fb3006c0434fc58b7e073a713c02f0a0e126c7158e2708e13b863848fc48fe33b843f84fd78e4e0e9a7e9c0c91fa53f5613983369fa70b147e94f2f9e5e11c27e9c2e7014602fc26d801d055d3eb62de8fac9fa31fd444b4fcf8b7a13a27e6c04d0a0e02ba7e5c57d091d3f262d385a5005e126c2438069020e11bc23884870912155c3238da69f8f132c0444fc584920d2a734ce6908463a5a7e1c2db01653f0604e82ae9f7f015423284b510793e8e01b8fa29b6714346d94fbd86e61c427ddc4e90c6e17a42f287030e461ba27dcc05b1f6f1194259883c94f7154c2374a7594be29d42428a7a9f6b20b439c4fb38d463cda7d8c12f1f023ebe3d388529f5b1a8c2744fab831e38aa7d4c561094e11ea7d3c4f31ce13e9616280a69f47036c16280a29f4300fc2798561097e11ea7cfc6290bc53e560278f949d9f0a447674f9d826a04b41b44f9b8a121fba43cc0bd10f202fa7b3cf6701353e6623689c09d7f0bb475f41c3838607141b44879884621e27cbc039009e033c6d0412f8c3604ba7cac0cf1b593e4e3c587931cb93e4612080269f1f199c3094f8d832216b40a04f8b8c6e178a769c05700b20da2334c04109b2170c2e08669090116c60df8ed28b5f16bc2d8855b0db7210436d483f8a86191c2ad865510d620fa423c5430ade156c70488469f0f15e428a85bf1f0d3e263fa884b0ade365c2d285d69f0f18bc30647b78b52063c3db81409f0b007412941eb9f0207ac3d1c7c70f453e0e02f83689f03142c0cc80ae9eff15d42a84f7d809a141c0c781571ef702bc6cd80949dfb087c77e4f79808e01a27bbcf6701293dd615782b304c23dce20e82f09ee319dc2494f6f8576025a112c2250c993d967b28d9e9edb0b8c1574f6b8a1606740594f698e4e3122732c1b90a3239927b3ce1f08e13d963cf8f638f26025a7b0c64f08e13d7e2e183a502a13d76139806a9e9f142c7a74f5b844219d43264f59804209427a9c2bb04fa3d4c76b4f57856e025a7aac1ad01853d4e7668e5e9e5b3cb472f4f518caa048c3d8886e9e9f06740574f4d8ad6165a793c03b1e4d3d2e385834c9e93190c3bd4f478f22026a7a2c6431e871dec3bc8f418e421d7279fc4210e5a1d723f9c65510d61fca79ec0bd00ae0da2789c50d1e253cee28c86109e730e0c1a64f378abe1594374412f8b46175a094c12f02513cd640b8f338f360252798c79101293cbe40c88109e5b00cc24d8ed7046211c2795c41d074d3ca601e82cf013d3c9e255805501053c96321859e9e471f2c05747b78f6e1e8c0574f218e0e15a278fc6e70cd53c7623e847b1e37157c383865d0dd13c662c2848e9dff3bfc2384f17807a3c5a78ac0df1e293c5e164809e9b7f13cc6df4f15858a36ea789c0471b653c46321859c9e1f15ac2ca4f0d8c6218323fcc4330ff22012785c66d1e1315ac2454f05802e0aba334c6610cd21ba2770c85b0d793b6e26180889cbb00ac04a4e2b808e02ba710c0470161385627082ae9c23145c02d80c29bd704c42ce4dbd8536021a6d1c2db1b3d21960ce88651aff002405748ab89661242450c51700b602f244fc0470f221f2c05848998a2a226244dc05508ca397244cc5b31c2122460158da291130234710488789f63b82442c4fb1db5220e3798dea90ff0b04782486d8c7e3852432c0911c5520f628a8dbc88df1174237447388ba11ca23ac45d08e911c622e84708917117c245413f812204fa0a1c0910285122622f8488828302440a040b3811e02ca056c08f015902be04780ae890f117c243480f880235fa04ac08d0129026604680988137023404d47fd901e1ff23e0c80f0f811ec640787b08f5322443d44801912220f23c0c8010f011e9e40087a689a7226c269401191360042424c865109121064328840904f219441347b990ca1ee2435c87f10d9209643f882490ab228444140fb914203ea416c8a1113d20ae450886a8ff322843fc47d991561f623ddc8ab0f752076444881c8fdf22643f7477d91321df2414c89910a91b6e44386da8fe7221436d44d39056134a3f8c82d09a51fbe41484d286b71fcc1ad47a98fe20d6a3bfc7ef06b503ee3d480fa80231dfc00847818f0200423bec77d0021367e283808f1b3d3c1e01d847c9c7f118c71f461388c6184a5c0c37d1701125623284948aa3119c2a8447b88c611ea6c1c6fd1b05124e2328492891f1194247464d88d2193223cc46308f11206231848088ff118c23f447d88c611f26c8c4631b213c1606982e7035a03042708dca9e07154c2f2487781a621d602d85171b59216643a887710b13c061608dca9dff204c3c54efd8582094277dc6cb0ef13be614b82509def18e473a4ed18b6e) (ReplayFast.packedGroup 6 0x19a8b5c8d5004d39f60d6816d1cfa028400d84d50179150606e8540a2d30c446da8098a25b1d6c0dd861090b31b0442c85fa90bb44b42fe47a78f4e21728b3c165013104fe0c7815701661e7c3c987b5012a000c09f4d619ac20af4632509f8596427a75dc2b91d7545960bf9146a2c705d40535161857a05a404c515f81061a340404f6f80623dba6e4c28d0cee37228aec5b92089456e3a686e89cb316e40bb8e58a2b318d482e515786d23afc1cc82aca2ab09f415d8310a2a709f41855151868e0a64126510b8572442a8a7cf1305b61f6a858c50b21611f6e3ed830aa28f00f48a3514d8596029a8a5c4ef01c202828a4c61f0a4d451e16980a6a28b0e2c15151438d361af28a0c7410dd1449e024849d224d44fe28b805b1142123c0c5856b0bf944f61b382a2a24f449c442513b870a0d2224ac05b106e125442d84d10d7544e602a8084a26f136c15950d99c42096c02380af005601a4082840f21b13fa627280268a433fa42904e15858a3852833c46520cd44d60258193015d3fde7fb80689d5b004c756513380723bf2898c50f096244be02a8490a25b21743d380aea2570ab40108150a25314040238525224f1dfc03547c5893a22143bf8ed68a8300dc2a047c382a60084156421b9c8a02ea0a0c44b043502b60c781ef0f8a1f0c3da87cb016602b42668009028144961c18348a2470b2c890c179013d447e0b38e92a23b0b1c6e5428b8516087412644958a2e20dc417885b105217fc2fd818b0ad6030c24a82d70cda1b0288dc1b90af2030c24a860f05ae19b43a886c0a233186488bc4fd0a4d402627d9008a22b00ec23f511388161fd2888c25d221f191c339510d873a0ac2834c50720d13f4e3ca878d0f222064024850500d23b7c2434ec789d63b1a782c4ff0a491fce34f87f29c2b03241738f050146004c00b8e15017d3c1617384d509b63c147e9510b885e0c42884c4ef01c636e2883c5a902b6050282fc16301353a5e017849f08dd39a674b8e6920bd4416019846ea15312fc2b090a8a0d320643e5804d20b202bc2b59068a207011c82982311cb53b2e2768ecaa203087c1ce82b2a1ff012424450fd8c5614e2781c1551e0543ee05e821900ae016472350f99ff2086287bc63f0a7d43d636f8568a1e718fc2cf4f338bb23ccc42950f1818e43be0dc88a0a1db1194253883c9c47388c04a485190a20262875c4a91d8d43a61b88122a1cf04346cb4ee389de3b8a7b8c05f1ee13e0e02e8f82a1cb13cc23d500782ea401a871c4c51ab5438603c838b026d437e4328790a1bb16cc28a860aa1b7127c02385010f221e543e5878d016202bc0359093020a103c12d90d986f61eaa86bc15d10c9435602385011ff73fec03450d39b161652868c049093601a2867c505090d43366f98282a1973a8416a5039868a1f8c81c50c98a86156a81cc88d20713d5e3c98f56a18f0c7c15750c582ae411a861c05b0a2e123a860c589091d42fe1988698a17b20ac44650bb894e11e285cc49f0a453e160098f84a16f13fc36285249fa310047e850b58a0e4162859c5010a4542c60ce8e2aa15f00f4856c2c9014542ae15f809aa15313c423c50a7943a287c2368a24a14b144c05e50a389ea05ec05250a18de21c4284fc4f502fe029a84ec21d09c600e40298026a137011c7fb806a98c334dc63050999a6e316a84bc7470ef542560be83fa9dff00bc77f9093893e00bc03450918066025a813c501016138ee0238e3b01612e460be874b0bcd21963d987cb0a16219254ec66505a9049e54e8b9106fe409c093502986fe40a27bbc0331eed423e08a8026a11b087c01c8252a1171c2c6eb87769a931c2c1a74d379a6e352415f8d349a6f0af415d8d3698c33184844c2b918ad421e76887470ac6179a842c7470e0e179a6f1c40305f6096c6f150838ac63b42840c501016541fe2808524a0fb1bcc7de507b8fee227283cc4cb0b3941de0198e2908dd41d627d8524a0e7011c035507189ce13640538017056541be0239012a0db01248094fdf861a3abc3ef8fdea0d73b9c0434f23808e3c8c3c8506983161832833c05b1079419601b80d90105214642885d6a0c7168c27e84d28fb31f643e745ed809a12222f3c5e709b217b2830c0331ff9417e041808504c23e7282ec5130a71416e173844b067141660268486a0af16fc0d8860ca0ab38d429350538056011c71080af1cb601a4207810505ea096c448505189323f92827c4db09b20e740a88021056541360248486a09738e4237504982be411e0198094854f004c00d85b902ea13a40a882a7014d378e1ba8de2a08b0e740a850438dde1c3a820c0651c01099e013826706d1378e1438de3086d1c9608281dd024d1c8e391872509d140fe0fc80b7039d40f624c8522a077118c27884e8a0731bcc3885037882a0e9a81ac6f70ba61cea819c1cb03a207d4818c05b0a2e02fa817c6f706ee40b61e08342a05701542478589010540a63788123204f37dc3885025880e10ca811c405086540861f88e3ca03f1bc4801501d828a312280dc40520330de438890179bf610ca80ac6430b31404e28085251fd602c2808c0df01493be6020821f0cce3be2777c6190a4121fe43f8eeea01f3f8c442500d8582087c27385b90b6e372c15982e5074d402e213875c9b7300f46dc4fc98092168c7e447e78faa))) (q (q (ReplayFast.packedGroup 6 0x14642d9862909d2401c27f869b195e16bc2694f618e8e178a51fc15903e11b6e2a186db21911e1e1398753807a0b2472446bf885e28fa338c299068e454412780291ec119be01790b71062204c238846f0df620cc3c6882f103220dc42d86c509fe475487f904d0cde19c432a8121023e150c434886f0fea1fcc6e7878705b21afc3a9856ea4830fb41294dbd8072132c6de44f989f233ca734c41907ce1162535cdf10509298e121838307da0d2227cccd30292310401b80c5009e132c74a80831cd20a4427c84d51f3a028c15b86c504e6149453288370d061f7c531830b05ae02ec21386b714d548fe36288dea47b37c4389523b89961a5291cc2ed05de472a91bc10f06d1472e26591caa467064491952358c121dda919c1591d2548c621284170eed3b0e28c81c11d86054a916c6150b1218428ffc2571eb1458e27a81751ce116862d086370e821d1c7069006a0e313d48b14149829233ca146c5b309ea18a428c803d043e0b248b28e7101460a347f08611234615d46c980ff1d6e139415680b5004d0a36164821f016e3a1c15686a32039095e14682569f77154c08e859a8293052473dc49919d905260a48cf28bfb06442d685fc82e70b2c1ce8173209e41c473d80a68b4313d40ba83fb8c6e420a048c09123fd052624f922d17de306424f8517092e016c24886750cda123c2b5846518163edc2be857709fe1b14614861d222e20dc41787df10b620a40a48c0f0b4217f40c581910186302416b8ebf1d76306c1658e4f089205cc1ce83fa8b4316842d685a318123eec61341499852302c0a482d71d7e1af4268869b0bfa48c40c88c088293016c23282c9007a087c0a48026a4630b2401e821f1d6e0a641d282510cca1ba2917c41f03953eee27a81751f7548b624b85171cd23102736c05b0a2e123c2bb857d1cd2124433b80390536226c04380ff026a16c475f8e6c82933844156841f0292072a734c04f018a00dc73440f9832203e4883522ba10617943a68ed0a10717a484185e6a453058c65b4de18f5e37846564f9184963e427acc0151eb13d760228f5d1d59489e0b18cb890f3016443c4cb9997205a46594e1f8136387c237522581a60bac0db80ba88a3114414e833ca44700cc910cfdd0a49487e30186090b3148760b2812ea43714148265219a3da46b290bc4fd23ff16b43f7406d823a09cc0364293852647fa90ac4990a49484e24c90749c731b1471c52118c7e14da907c62d0c210c3e16b830ea41b1c2471e4f2b85663cac15751178c3a445a71cc4ff0a4d14a62378e390a51482e010814aa41320c488c5207a0aa0252902c51903720302901c019004a0932900c519018547fe1a3824ea3fb1c241a54f3d9c8a3cf28fdc11706d147e63be87889f2b144c7ca51f7806612648f69074a36b46d44174e1b88e238e48df44cf899e386a80fc379203d3c7625f8f1c8f6f056c3db45738de615ca8cfc6ff233d466e37a919a854f13d4153505189f6414277fc49f1dfd406e376901aa05712d481550598a0e41628cac6f5232944b6319912ca3eb1bbc388505f8056417a43fc0d310fd40fe211903ea30b0dcc8c2428b80720a2a73ec0c71cf947ce203917c8bdb141c2f65173881a45ca880c2c722012e4631e8b909df30b0477c4f7f8b763dfa8b2c4f522c947c61f18deea1cb00fc87242258d4208926a4c3851a9140863829020a3df14948f6ce3908e147ae2658698a3d3107c08781cea3cf105c17851e5853602228f1c5a30bf9478635a85fea3bf1abc2ff4e1b8b46186435486b52232386c2ff51dd8d5202c26d0c0391b4120f6232883ca30300e48c04f03a20a3c0c82351db807644542c280869c8700fc72151d989563c1a8ebc0411f5147560249092a3a713ec24e90fea2b313b48ac4f9f8b663e7a0d7c16f035d4746161839905ca0ab28e7c399056136860748da0a39b0b6c6db51cb9f3a021a8b3d1491c6a459a709c04f019a384a8e4c1b71d9d36a601d84c31b51471e287848ea38b009415751c38a2a13a2771c0dd1dc547060a684df017946fe27e86190a4546b627e91aca37b011c7c04e8988ce3a228ddc4bf1ccd46e6016827d224d46de02d90ec9f67118c2748e9f1f6512ee25d91b69fab0b5c7ea51b78cce3b1a8dac45f0b46140c3f751b38b7205c477b50ef81a643ba8d8c03b095611ea7d4c4f11f513f9e2808fe71fc946be4088817102a1f2c3c78833016201ac17e8524a00f13d480351ad8c3a148a8d5c6cd1d95416624d9058a35300fc2b090e490bb0664285861b0b4621728d3c5790b2d46962808fe49f7b154c8824f9b8c8214fa422c5a31f3507ae0cc81ea8ae7041c7de88450ae5468e2bd860ca3271c7439d4c458dea464a621cc43188946862f990e6a33f173c864519d8e1638f28cdc3c30e714666377919786fa1c428cac3c9046a0d028c9c71d07721ce28c8c37f2141463e1be8712a2df10348b74dd58fee3752801c6f3200546360328286a3171bb4388518984b60a0a8c3c6f9068546163798340a3071c141a55181852a09428bfc71d072545f638b87549e473c8c72e40ad82b602b28bdc7110e7645e6416888c9ed73fac7b550198dda40628bbce4f0eed45d63a585e8a2e71c7c3aa4f938056011c7c9806aa2e30e0c3848247069d45be38f85f50ea91ffe3ff87969bdf1c2c6f7516d8f1a) (ReplayFast.packedGroup 6 0x84e91280c1003a138415a416f82de084a149c2cd052543361be90cca4d7034c1739204a4d30d8c33c526781a621fc22582e70665499628587eea4c70b3419a5261803a005c041525f80aa124a92ec65f044b19d41125133852a44ca448c89101293fde0238ff68bab168c2ea525b9ff21672829c78b0f3e414a92cc2c3066541a62d99068a48f112c92352579cbe3b347bc524d8896493292ac5012441494e0d8816f073a3a3a448c50d008e1e443ca87cb0f1a02bc058889100d149467c1883ca49f154c5c84a7b902629ec5c8504ba096149289cc4b722714936166833ca497151c2b45249a4661c0434c524785860ce2921c609201548ce34c86970c9219aa8abc18b04292246082840f05ba2242322c6cb0c8a03ac754512189ba135c29e4fdd8cca197c3744e0d8ac638327a8c6c921ed3ae636486989d331d6c3bc463b89da18ec74c4e8d856a3a3475c4ed78996367273ec6430ef139ee24d8ed69cdb0fa410a4e238a0602422d8c5b11c2118060ab8e230c0136c62bf859a8d7b18bc2bd90788b571a7c2d587ee8d7716e40a9460182ae3e32003ccf319a61b1400344d18e0219aa10dc5470afd001e003860109a2125c24c8859009e39f406681310112086c28b848f2466228210dc273019a013c6a08db705220a8416b821a89a3001c3008499093e125c04986bb01ee307c605903100b6145c7dc849109fe0b5c614866d0c3a445c41b882f10b620a435e84d1227d1aee00386010932125c35d82bb19da39b466246bb89fe001c01980970f2620c429386bb14bb187465e46bb8d761b067df8cf68d7739ec300c60119a501b62cf806d0d3119c60fc859e8cdf3f7483a46018d8a001c890866f0ce2297428b805b24860aec69b84ff216e20dc417885b10523d446a388ab096619b433a848f0ad615dc6d886c10d760b5c2688e11031618026d8c7510c86113c8bb4a5d89fe1b140e98db12446297415d8d409b63307c60790751c6a3dba338c0071b62490c85b82bd056e20c44098cdf043e145c02d88ab096619c433b848f0afa455a922c6a3055d490e01991229b6319bc89086c509fe074c6038ced14bb36c4292466f800e00cc337912305763312337c6c52242001c04980f70cde228481884230a2e016c0199123056e22ac2598677091e29942be86830cf628e4127830114ba45061c08368a247450404b466f980e32f467682270cdd44860279123019a04c48908517096a123c4508089246715f48e45123a246334a8e0c64f0d3145063c98831216d448e00390b710621e4c7b78cc5224212d4736512199a633b400391210d8a41d441887931ede3312890c039043e0a6c3628f57806647dc83a864f10623d5c1284d9d80723672878c03d224105c60b88214a14745042b44e7d8072384a731d1c11cf9395e28480909837190c72b4007800e33ca2ecc5190372030a0a4d101073a05bc273814e800f001c6208149092e127c2ec8c1b006e306260dce13183117662ec803710b3127c60345d9893e125c70984ff1cc639f424c80c71812307c61386c50b52016c28b90f1114240c4455848f1852062c0d982d70cda19dc2b5861910b2478c891875110ae306c42781610c86391c91985d88293001c6208149248539de2a98e9682930524669430f8ad6062c8f14149818e39dc009803d1fea33dc36284fd018e14944188837105e20cc40987df10521e3474b8553214633d430c85a302920c3a851c0c7214618e40bd8ef3056e02fc16b830b04fa33128e0c013002a031c0d6816d238139de06381d31cee13f43628525105e20a492286190b4636c40a48ceca48b398c67a4e778d8a00bc67b80c7037243c43188ff5240a491427f804505ae0adc2928fdf106610a410c878d1ced39fe3218e7ea487001c9218c40a2430b4c8905245818e028c26a91231cfa06e43188ff5003a028c26c84db0c220acc3968f2aa487301c01b84cb1c25446e767812901113d4628b86312235212e42587b18f62048a6d8c8331ea21e346d84f51805e20c440984711d2e1bec419878d105e2064024904d0912475403581070c8e0a047a848ab8a2e22aa07cc56b01f11fce74b904d0aa615ac80a469d8d3a1fca777c4fd1ddd48ce3998776a23f0ff415283f89ebb1c241a64da7a33a0d3438285e68f0f1d2c3bd4007800e33ca2fec45d10323f243f745af9092439a27cc5570aaa369a0a4c4b3227d001e27c81491882001c66940f98c6e1662003c007197900263278786800f301c07c8007216e00bc418883710661f7c3c68f5d198a09f403580090d8a09f48858fb90f6a33dc67a8cdf02e648cc657400781f2301c85b8837105e1f7c4148f5d00b6145c662827d000e13f430e84b30d8a123c885856b19be17f40b98cae800f00bc419878d1062204c74b8cc504fa01ac00384710ca23d7423286fb08ba16bc67b4f5d90661e34187ccc51b6233b2146c2210c9903e6603828d216e1b1407c802f1062204c238864f10721f2441b87df044e337c67a842f0c3e447c3378753031633b4139830f1c2103e60178831102611c432788330f1a1ed401e822705a63d7467a866f19da11947db8cf7043e05cc01380f9195d48ce0ad8f8c851b42dc603883110263a5c2a988390f920a348b28cf70c3a48ca146c629200e0a32919ccdf19ee48cc31b9007195d16be2a984f50b8a)) (q (ReplayFast.packedGroup 6 0x1a62084ccc519e60424620422d80921264418882f1066204c40c878d08e2474c035864f0cda09cc34841099f8a32f47cb82e1011a126401a845f009240243c98813012e3cb474b84710f121e34329822d103220cc3be921b235a04244234fc5998a339c7cb8cf31f8a32f2425c84b0add3f160168fd318821274016850520020afc67a84bf09e21584854847b0cba337c00a80171f8a42cc67b9053195d3f4e620849d0a0a400404b87931062148c30b84bf1fa6158467a50b385ce0b0c1ce82aca157223c8215085802a3dfa829c61d032140f626d86a3002e3c72739c39d221a0ab42708e72a01b393c3bd4fd58c5e1dea7e2cf9f1efe1d127cbc0cf180d3e5633682730d2d3dde161910c9ec713148ac489186fa0a0a0bbc5b902ee2242797c2c124cd3c0e01d84c11c25180624b913e832316b40c88157011a14243008095001e1e443c98829242e20c42ff86a7222d3a6e01890aa9c6b3e740414cbf92be08cc4b64cad8466220a0f6c44b160d033e067804f1b5207b46734ca9806232fa0f6ce1503da3102628c81508e92c6e30f861918a12c1e173925882df06b40b74ad3995205740b48cac8fb3055c65742e19c6a41420e5c10f039507b6265808b05ce07b4067804f017e146427080bb053e022409681351b563e5c03182f301520cdc15a83491a3e3cfc20f8369039609640a28b0716362bdc569836f08220b843ec828683db3e540f647458e8a456a0f6c2e7019e125c0f6804f1b5602fc270833785860aba0f6c0cf10ea0b9c0f680cf092e022c7cb846b009e02fc05d84e10a321b2c19b4dc7a0aa025a19bc29f011204b46d5833b08820ad431b91eb03960514842923283db033c24b808b1f2e013c17380bf0176138428c86cb1b8e062c24b829f011204746d5803308d60cdc19d82b708520ad479f92490ee6185c04d87970f8e07b465b84991a4d371e9148cb9244e059424c8d629b43054c0c34d7f9f8a054268fccbd02c6337a53dc4ed0b5e18ac3c888111e0529860c78d7f220d297e52f816302d234aa52fc69d1a3d12c602a84b1238d292e6c68696947313ec81e469d82ca336a2fec4fb217213ec019808d106220bc419879310261e34796847108de17f41adc6fb0aaa1a7209dc13b053e0d6c3668a39099200cc04b8795102a470251cc6cd053e03a415b8337067a105c2648089071228e40748ee71b423314118822f14c23774525435b827631e41ad829f006632f46798501251633d453d883114be3d8a53dc033235a41fc67b86c309963efc34b869919da19b43278f2f0bd9297e15b8033106220bc3c987cb012a05540b1815719be32bc2dc8e59251a22461ce912a86b7022c09dcc07027631e40198a7b1122495c72f90770f221e543e588190f1a154c08e8047197a0d6c7c08ced19ee12cc8d34891856e0bcc65e889102ca297c67a489180663ddc7c982311121297e36680470066058c0ab8cdf195e16e46e3806903c60784262863514be3b2c5e6831f09c244326e3c4ed0f161e243c988130f963c0c7c0862b19ed29ee04980ef14f64a746794a7b997a33cc7ea850123f23974113927c8e9b1b34940413b8c8a04ec63c8cf303a6301c01990db012d04ee63c813b180e33cc01985010e9a3ddc04a8f930f2608c4829474d8e9a112c444ccdf02d233d23a6c15500661d34238846f0a0200cc67a92990b9e440c3bf90b2827704ec67980330a0222247bb80950f221e543e5878d1d352226603804702aa140415b803319be0afc0ae8cc520a632bc14b900d102611c43278f5902a2371c1d0818b036202bc3e5882f20fe42cc361861708ae3d0a09dc45d111233cc09d8c068e9b011c4088817102a1f2c3c7883322ad04ee28082b7089600cc046874d195e04ec53d4e9ba206301a3a6c5b902fa1d32444d24f11111d361ce909502a21d143a6802101fa3a6c159509b9dda3caa834cd8d0d2116be288862b20d10d6e019907306f6011c283905921fe3f346cf810704ba103c84d835b1f0216ba84dc37b008e3884057825b213541d683a84fb23a61a942fe52a189ce17aa193c327063a0aba94fc7cb10324a1a94ece5f006649fc86d509b820a103c3d547ad84460ad23c0c55b0f5a048a114c4b300d904ee023845d213611c440888170f961e3c0579073027608a43c0509b846208b484d529b896e123a94cc79f0f96204c417846f0b9e42ca93ec79320a547e6280803324e24a5c85c4fd58a020adc019927d24e21b0c8598fd508e24a5c04a8f930f2608c48fc529783b2078c7fb4fd59022205c3e5878f1fa94a5630b8522a52741fc3618fd4a2af3de428090b3015e047430b91569fab41cc7ea8e20a3f3350c2809053181d29ee53d9052a137011c84d806b027647e2948c1991f9947068e08470a45348a466c528f8a32070405e50f78d9e43da3c3c44d0f0d4a360c582d701654a2e8d28e359c6a4182944c17722b94a1e6cf86ad0bd94a0628792809ea313147a85285898a18b429f5283820e211a8d3c62d234d14ee36684c50a753ae62628eb8a50312bc765527f812e1e4c41887910f96140492b8e2b03ba42ca93ed27120fd49ce3659272a4f71b2c348527985ce384293bce2d0ea949d63658698a4e7113419a52718a0220c441788330f261f2c3c68e5d1c5607547bc526f8d96113419c526d821e04da71dc50d1c75) (ReplayFast.packedGroup 6 0x17e459a4ac18bea17cc59447ff95862b042f88acc879f016485242e980b20ba405d40298406082c107838f08520cfc68f8f1700520adc6208cdf11120f3c3ff80988cd309ac51185cd143d09ae5158a730b9e29fa014c415070a0d3438491ff03f6080c1c2834d0e1210548a086dd206e3d641058f170dc2381c1078d1f03a6087c8ce811d029a137c273909d0b7e19a46e58f3f05ae09841368ebf04d6094401491fb0b2a125c5aa8c2519be310415e88891a9e322c7c98c18984b337463782bd1abd2d565aa8cdd184a327c0b48c3e993f2ba457885cd15cd30966128e3b193d47ee2c584910afd3d6614482e31eb2372c273814ca3030e141a681370e12460289ec261016e47ea86cc38b21c201e489e4f93805e142c7c990d90129452e01e914aa1b31e543c687910f9643628efc15f25bd3b6e0988eda9f8f04c47e348538262015425a9064906b20d442948578332168c280861f0f3e20c442b80b323be452296dc49925b54bbe289886ca5db15e477a81bb25d92176023885c94f716cc53d4ffb8d4a43fa425c4fb005e126c0248a391ff620c44178833102620643c6846f209a01ac2aa810706f6212a970c5b925c13a9e7ff81651d4d4bb67b8925aa5d700dc06280a2a5d306647e1515d8a02204440a87cb103220cc7e690b50be6148a86ec2431bd120f6164915c839b0984178405d8c5216cc2bc883d1dea437402e81cca00b1d6c21186109f6b136c802423b8de641f411bcfb51119001611d8005046d1cbe3978f2aa5cf34540cc8c7aa5cb1b74371866aa5c3119497052e38d1e0a3c33c52e18a1e13a28d2c36306ba0a8a530c50114c2469296fc4fb0066023492c90dfa1be3b7296ecfcd1fd628e2432c15710ca1e4486252db809a3e0296cc80325af1fdc96552d58b7e3bd28c1c0491ff5437e94f87909f9f13642e14089811202140298f9c8b87118c7e78f1c8b83170c2e08ef0a0f749640af90dea03f41ec1c94dd184b60bd46e84f418dc61b942bf83670cf137a61c191828e7b098480f46d18e7a1b4439f4ba3884a3d0221ac43906a610d25cec21108b12e6e3798b5b9bd241f25aacb5517362d5c2fc8ba296ab2e745aa85f116b52e762f985f517394b4e02a84ab00763c9c04285850cfe497a7c0d1ad1fd63e02968cf811fd6445a967c6c5224d36be016827d1b5d3e361da8f8c8fcf0ddc3f352cd83a60422879c4c521e5388e22f8e229cd307dc73442a7803e0a9a95bc0cb256d4b2e206871ea1fb13b487e4ca9806632a2455c05b1155462e1be918aa07f043c81f44958a121252804c2e1201145b625c8ed884731444436400b84fa00ac7b782390f2a002c8b652c9835a034c4504da988ae3d22072c0e51b514a4e27d92931b453b7e2b08ede9fdb14040238fed21714b1e0718f50801b142c04787cb0fde00347c052c5895a419a961c4ab00aa0a6c3338e511e33476488a84d51e314b0602a8d9ca57f036409884cb23c94af62618e6694c320c4530882ea577132c34b52b9831e2b0a0d3c7bd034d4ade0648006a56b14943bf8f78a56712fc34b52b18e664abe22b86cb1e913a1e16b8e869ff713ec24e8ffa8a830b242a052ad8a1e21b2955c55308f13f0e2868fc2a35312e48d4463b8a1e12be257863a9f3715fc2ce40e781ce13243648f9a9d6b0b1c75a52a99c3a42d2920d24104a14a9e1b78284a54b005400d8084a5470aec6a251fb88460bc280fc42323f53cd6203901e904f209c44a4c518066314404d47db80663cd423a40b18fb602c2426d21d02ca3ec44298001106b1e6c7fe41ef833218642d185d7109a214c3e687cb0f9220d405981ef05fe446294ece15000d4a6600380f0a52f034c08451c38b7e11948e152938d8a1f2c417914894c31ed43e58a60a51b0154248867f01094a2e019845d011a16a4945507f8f3e206c418907ea5171fbc3c89258a0ff4a1c83f527f892e46a287ec51121f949f687680131f5149c60af8e5ca403013c90047b9831e3f320b5c34302d61ee43f447e783b6408a142c3410fce0a12933c0bf084602f238fc71f072149660af8094a4af057415e809aa20f00ac24e9107056e49fa2a7c49d09f6400208ac54f022a03fa92ac2c5202114f6289853ca49f00c492a500fa01e474a914c4bf0b3d489e02d85170921485e24f90b71fd63c4a8fcc27d1b6d471e2a991c18262132c79251a7819e001a23ec4bf08f908b6017822ca0270b6c809515d8146456e26d8eb6a2b3366c8235157893204ea883c0930a02146c031802b093a03bc93891070a464a5c72e512b9cf2054a883c02b0a021e443ca87930f961e3441892929e5b1e4c409878f1e593e563c8879510321e3425f84891f2a396a0c8c61d00560642761c5bf1d85440e1b683ab1c66203a7c6c6f92325395e09c81829a1702740c447b382ae342a007c1570f66395c0078f8ca1b71c2437450b39b0234727e9c4b324e93f161738eef858605da6d3d06310623bba084ce150211347e1c28da698a331443ca4109821233ca282c4bf24e904266208505019e042460382970066126465e82e120121e4c4098e5d012e11c40aa82b70c9e3d6467a87d922ba347a282c50502123be461b4f9790662212282c1091f8a14140678ef9180114162828f9719cd141624e850520023be46724fc582123be465a4f978cce42a23bec667097e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3c5c1840b027a0eec38e901f232506361c291ff00e60d8c22c82030416467450f838523fe01cc1b184590406083c0ca873303f6082c0e980291eb206343b38a23072e28a42e6870f112a218c3138a27142e147c2f98a1d0b1628821cbc7331eb2074c2e68a29055b1c3c7518622831b28a43998f59031906568ff80730052065211fc90d1226247c48d86f119f906561c2836308b2082c0fd8203041e46745158763032a2b1a0cdc911004d065650f86f1145101ce7038072831b394c5168a1a80e7467401490a522821064039883d047e209c1c28a6b1dc228640c68b0d158a2cfc58f8b3b165617d47ac8cfc831b4674039883d047e209c0c686ef0df62c820c6d19d005247fc852914107fe1064039883d047e209c5358a19260a0e147708ab5156e2b440c6824305a906368ce8195031a0ab40cd8ac8855b46741cb8b09055a2c8a1cbc19b16222d1c38e916f0b9a22b4416873683371c3c67e888b162638b48be418d96922c9458a8b4b159a2b84387837d0b9a1c7412d888b112a1fdc3f688630c4606341cb4195a33a179c95087ff0b162acc12d85590bea2d24592870f06fa173444587ed032a066c67d4559a33a2afc5648abd0b9a1c3c2368893111a21ac70485590db244ec113865895672b842fa8ab295a300a48529141083201cc41e823f104e28641058ac79436394c5148a2d99fa28b255bcb1d16162ccc59a86fb0d5e2cbc35b8b2d0d062ada156cb21055a2b5255bcac316622b5c1568b34956b2be455b8af5160a2bfc57e86fb0bea33f45804a19870a29ac770883d047e209c039914108320ffc98290a523fe00a48ce8771156a2b1c57c8ab7160a2c0457f86fb14322b448cb888b1c5a45f42fc858915f5286612191a500f22862563c3851dc22b1c59f86af16712b1e1ff8ab50dea2b645a08b0f158e2d141568adb0486469403c8a26855b1c741564ad9956a1bd41ff86af16922b3456c8ae104b60df48cb888b0fda04342c48b2895b3090c8d2807914592ad65a58b030d5e2d0a535c83d047e209c039914108324c1485291ff00522b6466f8ae3156a29ac3b88adf1d0a426256fcae715e529ae8ce92f10df6179c5358adf0b9a357256fcb1316964a8467e8b46956b00a49828073107a08fc41391ff19be2b8c8ce92f1156a0af417c82f515ca1dc42f38a6b18da173456f8a2b041601e436480f695cb2d0c1dc8b0e956b2b648ce802900e620f411f8827214a4c1466f92f10df62b8c8a0841907fe2ad45798ae515d21dc4573c6af15d92b9657985f51d1d2b6641e823f104e01cc98290a523fe00a459e8cc7070a4be457f8b3f15d60be417a8b3915b21adc3418b36959f2bc45738af315ca2bbc56786f725ae222c8cb4b3d907a08fc4138073260a00a41c292f916792b8e57a8b0307722b8a7acc6f10dee2d1a747caf115e62bbc8be8d7f91521c3a413c203030108fe41384f5047e080c71e8f590e1244ec01c8e8e9a3f0df46e8423f904e08fc1078d1e847f209c9828073107a35fc27a823ea6030df485042ad84b60df48cb888b0fee38b43f68397033645f211ec23d04860ab2950cb33159617d45a5515b964e410a535cb0b26022cca413c83d1c8e06146bf8073260a00a489d915b047f0e1409b8063069a1bac89d803d044e209c05380a1047e01c498189091236241412d870f06fa29aa41ed141083200a48ce883d09b6139c0a781530406408471e80150e1244ec7c581891d1f209c3a94e7980420ad2413c24321c2028a250c8270941394e5118a170bea28b267ec70f164f22a48b9483da60a00a4729913a80e7450420c930500520554039814f2276139c729407380e647fc107876f02aa4c14014919d1afe20f467e84e509b62c9c0538013002e4c0a67ec029260a0ac4593d13b070a3b8403987710486164c34c483d82aa310c9508e5482b3056466f816702c233f20acccdf1a5605646894073a3fe20f48a08419260a42940148385069a44ec09b80390e121b848ce807300f601c48708595164e362c7088e791d7203ca73cc385069a1c243a9913a964f055468f913b1d1e4c1c6bf8ad3014e08fc01384dd09c61842039d13b070a04dc01c81551a3e01cc747930701422b4a039d13b070a04dc01c8155069a1b848ce8b270142027c26b84d9047e053c6bf930300e601548694b2782aa2c9c97b483d82aa450420c93050052082c41e8b278296053c0108e78907b055468f913b15a600f441e426b82aa2c9c135530789aa13643085305882e4502981c385004e44ec01c81368c97192c25986789aff0e146bf530187722ba297fc90904b6241297ec2e304463fa415a4f59870a3d628ffd1ff25f70e1422b92f4a5f33a148fe52f782aa347c569421d843a094271dc4d709c61792569cad31c7630d297ac4cb026d4bce12d90cc9be7096c448837d0de237ca8ffc6cb23fd4a8626d92a0a5e32b9c58483b916454b7e2fc90e6a3ff38f43848699088236028c0c2c11d09382e08685f91c15429620d9140a13b105c13691409f2728347c84c25984a071a7acc203026d38fe71f81368d77062435d81809c772b4c6178161187935fe1a686e101fd30966bf814a967b2cf458683b915d500a6014913a96ab174c2e889de964f174c2e88a6c958322443768df10e1d00a61c284150052116410f82c123011ffe3ff8ac1164e) (ReplayFast.packedGroup 6 0x29fe08891fa94ef10640e742a78806406202ec05d1f6e14541534a738c32168c2904a7180aa12dc043466f8cde1f1415b82731c9129be24e8f5294db011c280802f093e46ba535c49f103241d2534c82f237d299e1d082e5225506a638e81a894b70e1c13082a294b3199c25f861294af095414c8f4a8d471384436439f8d460e7c75a4a559e720952529c2c925d52946122868e8f5f1b143d7479d808e41cc3ce8db2949f13bc9564a4d89863b62522c08f24c9290e0918df720f929062e88a3d87961b5a51dc6ed22f528de1bc81d783ae408a51ac1e1203128ce1bc81e5202e4282211c423246d28c637c83c1068128be0f3843290870db437f919f077e210c3c28342945b436411388829163081c68548498bf2104c96f917d109222c2515c145016e072208cc119211d28a608281dd21d121061ef8fd68fd3152c0a380fe8daf1bdc1a187e90f0a2104453855b0dae1cea513c0c91b71289614f9138825304a40298051223504a60418085052204a2510c49b0275287e24d90fe943b12b42484a1b8a223b2250cc5a30c323cca488c58d0ef5227e44f8e5e915b0b6c28680b0907b127c894482788661fee40387b3911e1c4a3d7c04d0a0e0b6c05846698ba21cea2acc37317350f960bc8dbe872b103c08287ec870b127c413423d808e3bfa09bc6cd1d5100860108385107a04da014c4db0d463c72010c13107ca0e14014823d00420e5422683e107a2091c76b84cb1d0a427434b86c91d7e03ca1f2c385005210fc773439580420e146ee802907c20f8c01b80a709b60f4475a4267806638a423a424b88ce118c26b85e90ad1090612582410e123e447f4826704d71cc4744423d870a3774010421d88c619aa107d179072d07ee8c5837d1bfd056e8bc86d0827b1bc4387407f9a4a1ecc633407581ea22b407640719bc201c461e402180520e1409e802907c2008403a870b0b2201fa09ec44f026d01d60108d4900520e1410590e1026e01d472540a582b64ae204fccb502b632aa03bc0d1234d01c6618815b185d0086010807703f600a4038820f07c20f8c1e883e5027a027c13580a4827b04f46364071804201dc01483e107c60e1409b8c41006e027a010c385041604dc038807500ee00a462083e107c6029c26d84d707a20ac41598021047906368bc919280ef01dc0fd802907c20f8c1e883e507520e140c6820b043a438471f869906621a643b38acf01260e542ac81650a6a0d3c65a439581263394364834f81ee469c079421d80ee06341058029070a438409b8075217e392c66282bb19a506361c2821d041e04dc01483e307c20d3c10e820f0c2e01dc214811d222a0634654839502ca32f21cad0a7012a1e5c7528d20869f087410781fb00520f8c1e883e507520d3c5128a8314de294c54286ed0e3a16243d78a77072a1fec40090c8869f00a41e883e100ee07ec3348a67069e29c2334c02907520f941e883e100ee07ec3779043111a20b4334834f14d2464c5264669949e464c539434f88da0d3a10ec02907c60f9409e821c869f35a423f847904d7005c89b421d83f633d203fc385031a0d3a03bd2fb070a01dc105807b026d01de014807700fe10f48a0407f870a4bd203bc02907ca0f8c2c9813d122207ec1f083d1075220f403b809f00fe19a45208a45148609ac37a88a3111e1c3a03fc07700520f841c2821d00fe04da488c83d00520f940fd83e3070a244450bc063026d24464888a1721c501de1c28077026d285e2c9851b000e132c60a80f5027924462c984bf1822353403d813c915b13bc053483d889e00a2413c50125691ffe0038d4e8ab3327c3ff855917411ffe2e985d1172d19a69518c6c8ab3173c5cc426b948a28f452186ed2325099e2718026847b105c13341fb8c6e00a41f183e50bce35241f183e507a207ec2f484db1d6907ee2738eb4832b045407f854b0b29063614d8ead1b3904f6135866880e7127c9114029805201cc09e8261047a44ea09ece070279052e46f88c505fa230209ec38523fe01cc1b184590406083c8ce85e7041600a40ca813d14b20e148ff807306c61164105802914ae06341c291ff00e60d8c22c820b005228dc1c291ff00e60d8c22c820b041e00a4528802923fe0e14039836308b2074c10581fb0ba628c4980889510c6189c31185f5199e0e148ff807306c61164105802914b61d9c3628a54827b06541c291ff00e60d8c22c818d03f6082c0a585d30dee0eec38e83971146227444787f7035204f48ff838500e60d8c22c81fb041628ca0d4c40b1c6104f698090a106a60e4c09e8a2e82970e148ff807306c61164105820f029629fa0a7c5ef0351052e1c291ff00e60d8c22c81fb041628d40c68195070a47fc039836308b2082c2058a3b005247fc1c2807306c6116410581fb0406083c8ce85e703a6096489d834d0dd61c240a58f1725ed052e2e7814b029e006c26f80bd150a2a248cc82ad06fa222c3f6819f18ed06561c291ff00e60d8c22c820b233a29cc1c291ff00e60d8c22c820f233a082c536818d070a47fc039836308b207ec014919d0ba206545b88bc9081604f41dd871d07261ff4453834d0dd60e5a0cac18d0ba20e148ff807306c611640fd8029233a1bb42ac81948db3223c38845598416156232cc5f5082645f22acc5d10dda465c446882d149e0e5e1dd9192832b)) (q (ReplayFast.packedGroup 6 0x114e6c68c148677230436588df11c2462c44b8de7111a1f8c234846708ca1da4465833b15fe363446486970d22375c2c9858d0e1222ec468902f118d0c5647188c10d96237c470918b0dda0bcc0128019003e008c8b5877b089a114c6e988bb190a233c79990cd044e0c5433e88d70466231c1a5870b11a2173439f431591c61b2c3bd88e10dda0bcc4608f33219a0c5446288df17431ab446c4315844e1b2c460846908c6119418a8d8d11861a441178ba10cd53cce234846504b609744628d8d11b1321647088c105e6125c8208c8504b623126e9c8e30d961dec22b8453004a008c00c801f22d6230446f88e12316222c6e78dd31e66233c28f918b112621f417986c69e6716442c588d111a6468493688be9e2f11a423186eb0dea1bb43358a009ba7006400f8dd294ef043c53b49f38be627ca776c9890d5e284a773c6ed232e1c5c20985f924ee222a76ec8971bce2bfa76cc3c10762263276bc9b32206267257fc37508020ec457f4ed388020ec42184ec9928a0f044a44eb58c7e4482118c22704613ab637a87389d0f074c7434eab8936402273cc08d1cf109ae20d826a9d5300bc8684ac782fa2b1a055c40f01553a9637f8342945707d4515437186e20d0a0dac63103693a8e01984709d27197c7ad4a1d8cce43aa287c50f143906a61dd81a88c9709a432548998c5222626e4c31b22792b6602f8dc8897b12f456c431d863a3492266c4cd1f9117f624c85fc9d1f12647ab4e878152441a73cc4fb1db916ae28485aa9ca7001c07a4e4989ca009471fc329055d32162348465149525066428953128a08d44a04dd59baa277a4c2c25b04ba2612652c19d194901fe26b846308ca358c03f914725c938c623184670bb6371a0dac4e309ba06d48d14e299c52082410888bc9c53009400c801f00462454102916a9c1317142b44dff87a20902135c4e509c610541354df793ce11b450149e993ba281423689e89307260c236897e9bc324d4236892e96070ddc581839504b6236434188c09bb72754341894a9bab11b44fa4dcb88c6119c6e3c70b0ad136761658d929a9b138c01190449a4b10940e64cfd87e600945e4423188d2118c1178231133e280c67dc7090cd5304601280190e023042042c019003e0214105808699cb118c6734cbf89ca4712655c4d7003232aa65ccad3117932d608288809957029c10280a299531c0c2b44c9f88d211946c64c85997e08bc11889969903006400f8dda98ff375c1594c7d882a0ad263bc7211d1128c61b68a3098cf173448a4c5f92e228441e189c6989b138c01181f31b4130f60cc8f7a986b138c26e922c98631b14910450382ce140a617c2650cf1305646c86ab11c930463828252981b132c07b4bc987be0aca5dac70b06a12e8638488c69737263c1da89a297333e644dd4b97972e0eb41d88972972f258c1dc89c897072dc44b183b3131d2dc61d683ab12bd2cc62728b30969f2d3c4b083c913692d3e1d983b512e52d2e89d88c69693135c00c80a307ce02825a3c4d7003245325a2c8cb11c60f044634b439d0e367a5a0c6c524292cfe24c8507011a437c8234b3d9ff20e3259dc1310996419259cc9c9133e0eac4da4b37921e268c1dd89c8824b041c1bf81250e212cd602a929a966713c42b090ba9663009415945038a0601340cc80af0f471e8c7494b2d805e127c70d4b0b9b463fac85b428b86be0d34145469d96161a740b181671879154600980150aee154426f848e965739e40a84b29807613040444ad187162b4239fc88d105a224c43586c30ef61cfc39b838107521b5459486548cd31bb438b86689653089c1a44b2586ba0d7c05b82f0964710640fb845896430de48fa8b1f9bf62bb258ec417063e2c4258ac30705060d5c21b4b1386fe2e6a588c20b1d012c3e606906f19092c361e283bf17692c2e65c8c308f4f1c9c3a7469d96161a743d38c5e961732e46264b0981ae4a5a582ce3308692c0e08284050fd92c061bd91f491030dc437c83cb1101296e18c8a5a95ff0c1c2184439860a10e4406c80d0da12bf66ea888a947b174c51e4afb86f21c4a57cc5e11b892bd60a2841f10812bce1f790dc95e3090c8924aef84063a02191c38706461162576c40308612bae1c083e108b12ba674083a911052b9e1bc84371bf647d2572c25d050d0bd617a918895c7130472841a39d9e132c835410b9da6030a055c0ab0216068a570c905121608cc48b409f80e24adc04f8ce4850b1bf41198284872b097c1ca4adf820a444a42bc03520951e9e0b38c348d4f00c415f80968bff3eb475540b38b461404047861f10ae418c35486a701661e9c2ff4adb857a337a369c2451b95196e217816322d1195e32b86d30cb52b6601d8cf895af210415a453989be136429c4ad59ed6446229ec0d50a792b461308422959f06e410a4acd889e3d22564c5011b8d2b1e31e9174841b08340434ac5a0aa3dba3a2cfc703664722326d083245615743a245b59de242a22b3c4f10b6a16dc77884790ace1932005c2bb00152afe31c85b325d9193626f84e71da219d4326801d09212af622582cd01a60cf255bc36106ba073a0b5c5cf02d52956164821f14aa1d4a55ac415082e0ad2544c46318fa119463f84d709ba12645444ab39dda1ba2544c86d19011e7613e802d0f392a1627d849d1fc92a0e12d82fd1121) (ReplayFast.packedGroup 6 0x9400c801f00461d9c3b888e522d6196445f873f22e6232415288c3119e0f341d483c9117a2c8c1c088c6919f1c5c376837d0e2222344168ded1b3219a446388d123e222f23fec0250032007c01182fb11961d9c3b888e522d62384208837d0dda1c444458e2d0cb245f439f88be8e6f17bc2fa85f1127a38044f845c98b92134a1a4c6c919b1082604086c911c604fc4608081004a006400f802311c20df4389888b1126223444b8e2d0faa20b46f38f33050e2b04104916b0e6e1d9c4728659117e0d2446491730e7f17bc2f88e0111a50d2647180810ece23941898349198e19a46424349844e04fc23183a9069225bc69292e520390d261c083488e6f00940118019003e45ac113813f118223841be88e30626232c3bb8d8f117e3b4c464873f168a0f0c39b88c28e7f331c21a8aed03ca231445e82a507b2230c11788c68e6f135c00c872d07ae407405082d48413238c04086c306261dc43b288cb11ca101c21883c30762230c4648d5b1a620a9446286b7201d020609f80811182238c46f88cb06ea1dd43bd88e10c5e1c4c44b8de715fe1cfa0a5c249071d0206467814b07a2008c27183e302a22d240408313089e22f468d8c5b02ae34020a5c8cf04120e040408349069a052c11386eb118a4bcc4704209919e0e0404088cf027e11a423288c111c623847998d8d15821a4411391fc829704fc4604081827e230447188cf027e1ff41c0831309c6135c00c801f11be052c181841711862bac1f08ee111ae0a9466f86f511920eec38e88bd1c5247c47348aef0412234445f80811176178c2e6837b184e1cdc13c8adf114d233e09f88c111c2233c47188c71742237c18188c302960a9469b4e358e3a08ea5d0c8cf027e230446f83031186052c46388e3076a0a9446448cf827e0c4c5d08e35044e230447188e1118e323411788cf11763b241d48d25168a0ed4577841511913b264708559118d233e09f88c111c6462c4458f3311860df44639041119e19f42ac88d9118e238c1d48d25076a232423192e5203a0a9445f839511893ad6972875c9c6b04fc46088e311c23ccc5604d6780663d9a69ac6f31e71349647188c7079622f267dcec912b12ce65cd8b38974304fc012801904a60c4c69a813f12df2304463823311ad20ae2fa88be8ffb230446f830711951fe64b783c9133510e620087f907210e3e234846319f50c66234846721b504fe6b383a91d6a0c644718d2517420b5c18984e509ae118c012801908ca1ff405188df1196230c18282b3073a355c6a78c5b1ab634041c78007093213ec64588e1027e477c1bc84388ffb359c1d48d251056238c5d082a51196232438e83910ffa229c78b87389acf359c66f8d251056238c5d0831309ae00641c18b9b054a028c5688d8992c60f044af4b9b9db22e6a6b3c01f17420984189882b05460c6469280190eea10942658e3495132a244654d3784761c744644ad199be34dc84490989057238c113882b048a091c47088c3118e0f24441482b91c62e84234846515a234946c682271176232c46b88d906ee1bd46c4882b111a47d44704d2586323ad45d082610626118c8f380071a9e48fc6b34ad197420984189801f09ba349456880bd23cd305660a88de9a4b2e8400f84dd15a202f418c8775062634945d04eb586323ad25d0c319118a237c5d08f5788d2119461746d98db2201a7a5c19f20513ce61b990389c03119c23281170afd374e27184dd03621842672c37f0e21323e1bf8377138d323637c86ed133932161ea88bc969709848f3440d938e0e444d94319863210343b388e4881b0c6420684150d060c4c5a581cd11b21adc4624b4b8d920c4c0038ce4881b0c641c386890d061dc43b388e5081a28245088a03136a27ec821888b1c5a1adc8b9916f131617c449e873d13e110363448319070e1dc43b3840d11c92bf62318465191a1264647440d8e2e1a0c0128019003e008c46c88e111ae23248b5840d2086222c71686b70eaa196446285f1117e1cf4469431986261b2418c832789ca118c0128ce7000e3dd218cc319003e13744658327017e0a944718f1715110e4638e840107620e42544c8e111920de4388840107622bf2193c8cb06321a2434686830626009400c801f0046321447188d9119e238446b8f1706f21c4444588710fee0c9c462825f08061adc88788e505b612143b288d322d634bc45f81df20322a241d483c116960862193c261063a0bc420e88e5064e2322642c68d119e0c4c69888cb0d0623641898319090a238c47088d31e2e0de46428d2f0e22469445f8897039a379c46286b71b1e23943b288d49a670de421b8807111e1c4437686ef140534c62328d569a5f119c23281170afe18bc91a4c858d060064233801f09ba457c1488a7f1f3a16243ad87768d0b118c2328d331a621264697432787624b2a18cc2270d121a0c47188d911c2235c46586ed062b0de43238711217a1952189c31505e6238c193828f11c21bb4387889310fa0c4c18c867f11b2233c14b88df08d21b1c28f8c150d5a2354462862f084a1d7436e821c863311a423286790d1d0c4e18a88e311c21bb4387888d105a0c9c46f868b0d0a235c46c86ad118a3054189831911861dec622862f0e7f3cfc464432789ca0094193433b80c6380218ac8e308d2119436588df062a0cec47286af118a))) (q (q (ReplayFast.packedGroup 6 0x14d43b48761117e273435a89d90ec2276c376876913720de4388888d105a11a423387071bae269438e83b10e7122fe47989b913b627648c8888d0fc640bc4c891710d6b3d5c347453593b2142434c850913ae252c29a89b90ede1da44ed89dd0dda462c38b888d105a1abc4be863f0d6922f620985f922f91ad620b8081063e276c35a87389173118c16492328d6b02041088019003e0ea458880871ca514d64a5837d0a12275c2348467060e14d44ed87010ec227742038713112e379c21886e90e820ea438086b51322052c3d38965075a269235ac3a90e020eac3d389a48a6b10a41be89d708d2119c399918b0eea223444b87e31bce2bfc4d2872d1bae0c643838991139a0f047524509810214d4460894b13b20df43b8876b0eca18dc4dc89db13ba101c37687111116224c44b8e2d0faa379c8f9850913a622fc45e450993b2252c1be864f11861a5428486c31172116c64f897d05f61ad46ad8a731ab923164ec894b13a6259468f897d193e1a52461c08106420cac4be8dd112c923064ec82731bb602043b8876b0eca26e44ed89dd06f21bb4388888b111a225c71687e31bce47cc35b897d1b9224b42fc89cf0b12160447989cd0fce40bc1d483c313222bc44b248bf8ed6276c3b8876513722774180871712ca052c4c883c1047522f621883c3078225940a5899091771ff44f248b392360efc4ce47fd93b211b450040a191e611b447c40818ffa19b405080810ec21dac60a48af86f20eac80147fd8ffa0204050876b11bd1ff646c80a101021d84234846511ca1abc6c688c48e930ef44b040a1810202843a087471d110f361d592ca82a726c44db86af12f1028e3a4899a8143020400c84d702a6028c05083f3079a138c0128467003e13740118465119645ac45788e10ebe22cc46387fd20fa1c9c57a82a511162be445f8611118a373c46891a11606234c45d858b1b1522ce0a988af0102135c00c80a101461d7c47283cd11960fcc47080250046007c8b5870520421cfc3a788bb11a21c544d79190915f00940118019003e45ac1e68081115e231c3828c770ef122be1e688cb1166020400c84d7014602841f98313115d054e0a980250046006400f916b079a0bcc04088b3118e1c1463b8efa91670f3446588e106f2020483e88971bce363c40788bf11922bd445e81e5077e10d23a4c9a108d2119435789770d5636344cc43138756337a0a9c3cd02a6232a0b5c7a70565054e0b580810e920fcc66f816b0e92054c5a281d3062622bc04083f311921c9c57a8ed5117e235c2028ae711c122be46488df054a0bfc462431387562bbc0a9808102d61d241f9874f0e42237c040816b0e920fcc16a822707562d140e980250032007c011916b11ca0c4c463917320422bcc45788b3117623043e98de706ee2c523a4c153010211a423388c31c9e1d2438287a716911d260a98b4503a605ac4618467079a02042348e4f198e2dc401280190ef231dc3808255062a2b444b68749080a2b9a3a4c96115ea248a18ac99d077a25c20a9cb4502d602043af874902a61a0c18a897493c320ac83e87110de2264a4bac3cd0102138c233801f09ba1ff457a82190c2220ac53f88e111ca22fc4688ba111a51ff60128019003e008c3fe916a862b0f3404083f1204237a410c824715ea009400c801f004645ac47088e511920c4c8ad88d682a70c540408b4502d60f34272802502a6408410c8af50565054e0b58b450e920c544f0802500320934040875f079a1394233801f09ba282c0c389e31ba61b740a9901d04320abc64f8a7f15a225a64b8897512ce248c4b48ba186f2382a505c02509ca2f224f1c16b168a2784040875f030e374c3d3815382d6061c5a284e3004631340a98e010b312786415808091ab11a410e431581022d140b583f3062a1c043d38687189a1cfc7928b44862b02040b583f305aa1d243af831518221d3c38a873f11c20de446a89e123ea26bc47249e1940a254c4f09301135f101c4458e2d06261d5236cc2a513010c560408af30d0605ac1f982d5044e1d243af8b45079a0c54393901d054a371410c88e1003e137423384e30c2229fc46988e506f21b644f186b712fd1b6670589370d6e249218ac1d30db20de418a8997135a28141d590251bca461236cc99d142626cc1b683ab25b2409218ac1d306f21bbc18a8a0b133226bc1d586d920490c5637783149187230c18288de9693331c46183ad11912d160b580810312139467e4b2387e62f2211ac9c1131e3ce4113823505aa258a577c0810e0a231a471c46908ce393c47186e88e930f34465416b82d600940118019003e45ac3a483cd119622f41d4808118ee23944708407146625bc46847498e9202020b5c3cd0102009400c801f004632e409c8f5f119622f48b581e515de231c1b683bf1d121bac381816b11a12bbe0408ac188d2119c38286e895132b4c489496f88c6119c2b448e389c6008c393874102a2310a3fec8e5118e0c4c4648b270ff9233e3818c7690571c0c39f47fda0fa238239fc46308ce17842b444539b9e365a1e6c0810eda1d8c46f88e50d5e231446f846908ca114a189c73f1055082620c810f184904fe1be825d1be9020609f88c10412020447187fd118a0c4c465830111860a9447086ed15110c4e47088e30dda04fc460837d0e22222c71680810626) (ReplayFast.packedGroup 6 0x40fc2ce41b588ca17bc3128499093e346460981b51d9e320220bcc5f063b262415289b2833701d44038873111e1f4c389819b00ea28042348465063a281c3418d8d12ae1b2c36489891bc6127c6ad431d882e126c888831c882f2b9418ec95701020cbc3648007063a262412f910f0932356a0cdc75f100e223c3898a111016218c3e984650cf6281c0cd841715ca1a244ab4417893e126c3648d2283370204344895704ba463414388fd093e080431385d1123501d620b89d100ea26e429a875513b20de438f88270ebe276c45e87fb004a006400f80231da610d46c789a507520f14496872d203a066a45ec9db137227641bc808109ca009400c801f0046074c0f281df033624b4213810f0e26225c6f38ed3134a1cb4415c145203a071c1ed873d816e0aba38fc9b913a227641bc80250032007c01187770e3e07940ef81e7033624b4479902115ea26444f089a51bf6203a38fc9dd080e27641bc846908ce10dc403888f2142273438f8e4f0d96331a38fc73d0e3d1d5620b80750a6a1d544dc89d113b20de43af89db104e20ac389888b112e1fdc6f388bf117a24b481183a9078246744c848bd882e01d44dc85350eaa27643af89db104e0de4389888b0fee043c04081f9117922fe04081d303be24b408788bda1c2252c18082fb12ca25f41528391134920ae4ec89db13720de44e889cd0b9a428444a88631056077c49688499a5e1652415c9d108ce119431185ef21a5209e2cf89b90ebe276c2348467104e0f041d88991134a1c2c6eb482793a227644dc875f13b61bb44798ce5112e379c44987d503ce0de4040846908ce406c1538433125a25f420089a51b92375c152870711891d564dc89d113ba101c4ec877706f21d5441588f303ce209a415c9d113ba138c234846709ba20ac4e685850c16273c2f88e4f19b920ae1bc8407004a006400f8023214228cc44588970336379c81281df125a2bd496b89a48eab27744ec837909c6119c26e84650e3e1cf44e690a11116373c3aa902113220eac4d28af50c2224b46c592df139d1d561d484e309ae009400c801f0046066c2f283bf075e26444d287050f4d1cf61d480250032007c011882b233a066c1df89908e3f11a4012801908ce007c011859f0e061ba439389a5075e1cfc0cd453580ea105c3bc853500ea105c3bd453580ea26e420b89d113ae27641bc8469004a0064233801f004631dc72787010e0a274c4c8907d111a225c3f18de71b06259418989a5054a25f417f8b211b1e0efc4968af5033501d603a876300ea1db429a43eb8102135c00c83eb07d2113c334c0a7069d14d64ee89d70a6a11a423286ab1b1a275229ac9dd13ae1abc4be41a983520202208c31f1c7d01d6040807503530c7c3344075882e01d426e84d70ece14dc0d4897d08ca11a46c6841104c21a5a208c00723cd06a64ed807513b21bb43b3841b0102104458888f319ca222c3fb81a908b20e1c284c5090d2d06a604084e3004a006400f802303fa0814496819b029a06a46c989a48a1311a4232835f0cf110464ed807513b21bb43b389d709ba105c26b8537083627441d4844f082223cc6728535111a25944168cbd05f2356c30f86d0882310444ed807513b21d9c4eb84dd082e135c29b841b13a2138c232811d0b0a044428489cd0bc600844a585cd13220bf412d8d531ab22ba411981fb00923bfa208c9db00ea27643b389d709ba105c26b8537010211a4232841113aa36344be859d041614244a582fd04b607ec0318e530cd33924040441180ea105c3b384dd09ae14dc20885090b3914d61d48aeb16262642284c081065a01e41058e52882319b403a87670d2d01d64ed841713a202042718019003e13744ee8509129614d430589cf0be210444ea89d90ee61bb4198870f111638b435b88bd22fa45cc4be892d07fe26940fe903f164a28ac05b8459010e0f4c03a44118a6a27744e889cf0be2276c38b89d906fa327c389897d1116104493b453593b6277438b89d10a6a27544ec837d193e1c4c4be888b082238b43aa86590bde3804496453593b627744e88081004a006400f802313b21dcc37683310e1e222c4468e2d105a1adc32c897d125a48c40fe8e01164a11642f783a922e619a44d283d5033514264ed89dd082e274413983870a12275c6ed89d90dda14d438f888b1c5a1adc32c897d0e7a24b238fd07d19ca26444798111004114d64ec86ed139e35fc04086b7117a25f46e4892c8a13105c3618772882f142429a89d9117e277420b837906fe0dcc4dc88f313221dbc2c7802113b62734088810f139e2124496441793b2275c4ee80810e3e26e419682110ede0e1c4ed86ed0e2e1c44446882d0d5e25f420b845907521ce238fc9d913ae277421487750e26222c44b87f71bce1c7c46089a50e4e230c5608990918723044d289dd077a2594152897d1eae1adc4ea48c187560eb44c88af312c91c7e203843105fe0c144be8965054a1c7c4d248bf8a6a27643b0876913b626e437683790e22225c6f388c1117e02040128019003e008c10381ff033624b41e281d6918302041798325063625944be83c315d922fe45f850913ae14d44ec876113b61da44dc86ed06f21c4444686b5112e379c416889310fa020403c8465118225941e18305086a1b446ab86c7183208b482848c18102091486c48bf8a12)) (q (ReplayFast.packedGroup 6 0x75c12141c7922611b448b407f836a01d40cd875f09c6135c233801f09ba19ec18c87150eae1cb40e385e904f20de4376839314fe01fc389888d105a366439d85d11b96244a03fc6ed06f2008c27181510e2a27dc4d5891513d6100424287112032222c0e987f71c5e01fa1c9c393135623dc48a840114690e4e37683790e262234416873b0ba22434473840103ce406213cc02309c605444fc891b136607942e88401072623f464782788727281c48d808108ce007c26e846514fe27bc242807f1ae207e42f9893a838f066c18c872d0e1206d409f81c7072638f48b883ed12ae0c044b84393936610044fc88fd191e079c13cc433100608d63fb840c838f0c6438a83790dda071c388888d105a1cec2e28dcb0b3d071e18c87570e2a19ec233801f09ba29fc0e387b31145071e376873b0b8a372c2ca41b580ea066c3af813f142227ec1bc87131116224c44688970fee20943f18de7036a19ec504823504f226d4200843303a607940ef81e7123a24f447f84271a5e27c42428393133e0c6438a8757038d0e4e1798081230a089c86c8959060209f44b984a3013a146c1a7427986f21d7c23484670e5a375c18c8707133e3a944f342358ebe0bcc04084e5075208d44da872d0632267c1de83bf12e62474152809d13160b5417d86d312b108d61d58b970296267a0dac0750ebe28444fd83790e26225c6f3888d0fc6222c3fb846908ce1194501846d13ce06d44cf870b1bae1ba44da87150eae1d640e383a9233a0d340e5c3611f35071e2008393086604e40e981df03ce24f40e588fe836b0de43af82f31b0625cc0da9185046625640e38433080610044c582a51369071e04081d303ce28b447f41b586f2020400f84dd075210bc1df83ab123a26d439682a5203a262c49e80c305f625643418a09072a23fc16d820118e1066e03a819b1392233c29a8b98833726fc03a89c7027e020439986ed0336270423690431376223444a88970fc620b43c181b51346071c622870b082e258c1d48b37086a38f40fa88f115e224ac647872515be09e44a441b5938211b44dd86ed116e1b0c234845b08ce375c385898f06e646544b182a512f606d48c2823312920c4439c86d10d061f7438c89c30d7217220dac98f0dda0ea41e5808112c6243c04e82f30469066e4df86ed0e660bcc040846908ce1c3c446882d0b421cb46eb83190e0e263c4dd83730b9a290448786d107520f243428962827f01d427184d708d2119c232819b137e271c0da867b138614d44e486ed0e1e223441685a11bae1c1c4dd85e30b9a1a2436589491aa6126c09f4685813a2a722d0c9c90dda268c0e3841702962e5a20bc71d1b32464c4dd85c51b9506d60cd89bf00ea271c040846908ce270423686ef1376233c4e49043111a22544168783036a1c2c3428dd7134631144b1832b0b420ea459b919d03ea298c478892b129201946478724836b26fc23689bb119e410c44a8863111a20b43f189c90102263c0e3841706e646542108f3f12c60cac0da4685919e27244e386ef137e020423484670e16375c4d18c4512c60cac21a85a1a326331c2e883ed121d10d6040802307522cdc8ce809d0d7634bc2ce4417919e27244df808109c613744c78373232a258c19581c70e5a108479f841707520f2c1d3890f028a24ac30681dd0b0a23c220bc373232a258c66383db0da2174448741c7931e268c5cd8e34833701d423484670ebe066c4fc89fb06f21bb40e389f50e2211b4446889713be1f8c6f38ed31356375c38589950782465457686d912d5071e4fc875f13f61bb41bc8711111a225c3f18de71da626ac3968319132a0f048c3419b80ea1d7c0cd81d3010211a423281df03ce105c49d88fd084e34bc08789ef086a19ec50384850d961b24003834f1aa2071c2d0861f1aa510d620b819b03be24ec0f388fd021e079448d81d30102438404084e508d2009423286cb0d921a541a78d8d1f81105e0cd81e703be079403a875f03a60204234846706f21c4c44988970faa379c20b84350e3e109c3fd87570dd21c2c38386cb0d92001c1a780f500c6020401280190b3a3e7403c825904a60a1c3428905013a2502413c0810032007c36586c90d12001c07a81cf021e021a3fdc4270d961b2400381cf0eab043c2ce471f86f21d7c27184dd127a18347698f3f125110d6697858511d1105e03a83790e26225c6f3889510c62234416888b10e2066c0ef875f08ce119420b867b086a1c242ca8d2f1b1624f44978937124e17bc2e683c10c4210c46cc849906ae1b54339443588d2119c23286e90eae434a20bc0750ebe066c0ef8243909237820cdc075033627e41bc8243082e277c3788711112e379c21a45358e0231da21ac435086e1d7c201840113f626044d583c3054a25aa20bc9f906f211a423388cf0e0e27ec6eb86ed13561c446fd8ed2848727e41bc89f508da1bbc4ef88cf1a661c441ab84050806222c499898110e234bc64f89eb1b9a27da0cdc75f03360dd41bc8c8f06da255c50888fd133a0ffc4d9871d076210d4402882d1b3227946a48243048e25c46228a0087ff11a4233872d1bae0c6438588ba83371d7c0cd84351b1e10dc1d4840308020ffc4c5892512f20f14396901d12110ffe03a875f033610d421b84030802105c389889510c60ffc6c78081064206d479f89291a5e) (ReplayFast.packedGroup 6 0x19946a1415b8102006400f8329162223bc0ad890b036b08140c6c09d0646021c07b415b8ba2078c313414f829e0f9c1e9890b131a17441cb414f889e11341d4808109ae00641a780a70e720f5438e898c8157137403f84d7027e1da429b808100320c643ab80ab07021c24232834b048e053c68e8f4106ce00842ce413f821e01fc03a81b5027e263c18c872d1346056c0a78b970319056e232815a827f06d408781cb133a043c0da813f039701fc23281cb02b7056c77041cb86321cb403f8075029e06341e183b112c1056e1af83831a3904fe08783790dda1c44449887d036a01fc03a808108d2119c4cd8237027e0f145cd890b1bae0a9433289771b0a0bfc4a2825b02b607ea09fc99b06f21bb4388888b0fee020409f8325198e0bfc4bb82a5039508de4af83c319bd06d608781b5131e01fc4cd8075133a32341bc8711112e379c446882d112621f44458871075211a4233813f0cfe266411b86d50e3a26346eb870713261b442e9890b07b6257c18284310d8e0d5c24c8672846f0ea40cd41cb8722263209fc99d133611a423289450d2e0c1c6c6813f12ed06d61d4807f00ea06340a7419b8dda0de411b8710831b11a42328d8d1eae06344e28a0d130e255417d813e831b0c647ab846508d23634396818d12f626244bc89431dba462a0c6cf57031a0bfc17e8948831b119423483190cf209647ab872d031a271c4a4918b03f6224c24f887d0d8d063609f89b312ae0dd457f880710121f4c43e828702b7127c363413f8dda0de458f8710821f01fc2348465141e28444cf810f13920de409f83a9029e36347ab898b12b20bfc5768dfb231d04fe09f814f8e1211a410e82470d2d04fe18c89c90e5a26d4507846908ca363433c8f5713160d7c17f8ee1066a2e5c663410f86321cb44da870900fe283c508846908ca0e0408783a906963b84113824712e6256434b83b70606363448e898b23e237cc4f3410f80fe283c03a808109ae006426e876913f614dc28f8cd90157113422783e107c619a203fc7670eca066c0da807f07820ec4055899d07fe26ca055c075036a066c03f83c107620f1408783c3027e10bc215842d07521b0c0ad8ed912be105c39684211b264074152888b0272249c4bb87bb05f602ac456814f0eb9056e376846908ce11940c687111116373c0ad870b233a1ba41a687570395063623183190e5a4b94124896082b71bb403a846708ca37541c9872d203a37840ad846d0b9a0ab48d085ef1b1627b20adc967054a25fc17d8a631299043e2348467121624343968dd706321c2c0e3407f836a01d40cd807f021e06340ad831c846b1c1c125415b833601d40da807f021e06341bc8c8d0d86116c389888b111a2254438882d10c6056c45a890b03ca174480c82a70c4e1cec1ab84990a3a1b5438c871b0ce61fc20adc075033604fc0da807f021e06341bc8713112e379c44687e309c61d7c17980811462089c0ad85d10b9a244c1258707122e2b846c1890704761c7448682a51212100c153827903a64364473415b82b61c4a0c6c4e309ae1d7c2f4846513f2246c4ce81e50ba20db440681d7086624ec2018d2f131227bc64f8a07090a447c6b1410f836a01fc646819b027e0bcc040846908ce063411a89f9133a0db412189b30e5a375c2108707140210d41a4810f100e200c3f28a311b0608cc4b889570da20f6c15286830b8a40744c48a071b0e24ec1ca88fc886b066c0408405080624ec4c48c9f1b921a52087c08109ca0094219827903a6077c47e893b021e20aa121c4010e3a090c500873906930db404088a3114e1f946f38a31086609e4113823303a623f486c8956848711a423184670e0e1ba4972822714621e144538e09232508d60da807f191a066c1bc8711031a06d403f8c8d08d2118c233888d105a08d438386e90e2a382439d4235912e379c446882d112621ac0cd8379031a154c0da807f191a01d409f808104860d2421a89970e721b5438e8655131a08d44a0895f05ee25dc6e4840d124d08d639683db054a40744bb8235124d10d644687e306f20d0a1a4c82d0fc60554040846513ea26546c1896b013a1ce438e871b135621441ed8c5d09320d22121c82d0da108d60ef82a6831b06d403f8c8d00ea066c3af813f08d2119c11a846d04861c346ea87fd1772375c2e68713031a0e4a121c13f033606d403f82350102090c45187e5111e105c817907d11fa080417980810d121b244ab830112e202741a7441795f62672121c19b036a01fc09f824304690c762ac8994848732343448243132a25142e6830105f6464c4af8977054a2632121c55913f2255c2e6830105f63e3418e8970846b32343af82f30102006400f89e506f21c44446882d046a1a24364894d0602259c04e834f253208040434235991a11a4233870d0dd21c5439c407f836a01d40cd807f048608d46ea843513ca0de437687111116225c3fb8de707220e4c3968416886b01d43fe86f106f21c44445888d112e1fdc4168de7072236641c98715082f0f6480e8de1081b077c8114393934e11b44d6423588d2119c3858dd70dd2372c38a85c5046a0de451d42359b96171450086f50e7608d444e4279991e28ba121c07f0ebe138c26b85e904861ff46e589e48487066c3af807f036a0de43768711112e379c1bc84e309ae17a403a8dcb038e))))) (q (q (q (ReplayFast.packedGroup 6 0x72c2c280790c161a5453b867906ce0964010825304760a141258a0113da280c4a98ee712690a164cf899d132a25144938f170cb222a48cb424b8dfa092c4ac895712a224846bf865884970dbc142423b942628144d08cad12b508d611a89fd13e624fa11ac235126617c449842358bea17e44f541cb80ea01fc04280ab0eee1dcc36180810662001c0f782a700ea01fc055877701021dcc19880850d86001c0f784e5004a2d2c63e81ca83df020427184d709ba008c23281fd089e0814308814d19ba331c66c85e909322bf46b18d0305b62b520e5c07f01561ddc04087730662001c5a583870d06021405084e309ae00640e3834f08b2018c0e580a715d6092c375859d1d9e045c080823b03de284447e891b133a22040f189f883df1c3c44588951c5a1e0c0f78234847726244768b1312ed072e03187730d06118c233817f0ad21bac2ce8ecf022e072c387888b112a38b43c1823503de262c4c08659124908d64fe8901046a24fa0f7c6b7141227dc32c89368397281c50986b7131102ae05581ca83c30f5405341cb8142163c03f80a10c861dd436581c701020d3c0038085054e0a4466f8b471c6202741568f7307ed021603f80a100ea020404281e104761dd414382a7065e185c2a984650c6e18bc41d800708ca072c0f78d79193a356c6b785031af507be23284991aae35cc6ba8c9902ce07ba156c08109ca00947e042a78032007c0439275038d0a1e0f0858f014108ee0f080ab8ee202aa0f0c07f010a1dcc04087770662071c1d484e5004a078458e8c7d16210786271877301021ddc198801908ce007c26e8465010e0e1c22c8365083218447cd41c79ca60202042c07f0c861dcc3bb846508ce190c27184dd00fe02040fe8611041616742bf8367010a020422a833108d2119494c867919561a5416482a2810b020410583310752007c04290651b7a0b5419340a18142190c15340a180ea01fc4f480ab04761b2c6fb88bb0102006400f82870d92001c1a780f501422e643b88dd52086222c4468e2d105a19646f08419038e0ea47408e0308b1071e38b8eac814301d423686ed0e2e0204271802306f2101c388888b111a225c716882d1bce47cc8cd85ef12ce02740e383c503ae10cc6f081e1039202848f48150850f02ac364807f047622ec03a8df70dda02ac4f486cb0e1e224c3ea8007010203d444587f7055a254c1be806308ca11a434a867904b20a1c64f898305b631e2156c683052227fc35b898305e2479c20e8b9907220e4a11dc0ab0ed608ec153c07f08ce119413cd0d30102138c26e86710c2108ee45d807501561db45cc83790ed6375403f89e909c6119c26e84650b3e16546c585ef0c2208ec0f281c720422bd44f08b27072508ee23281cb9a4e12643648d2881571ad434c40a1814223d203fc0ab00fe1ad40e5423586fe1c920e5c0ab00fe1a620a2c145093612646114145983e127c6b7410f9d9e1a62055c53508d2118c23380ab067e043c3b48145039608d44f287071bae0fe42ed8568846b02ac11b8144839705141d480ab021e1da40e58559138d072e03f80ab028a1bfc1d4836d03962d6c50641cb8156043c0a28235075208ec2ac836d0dfe0ea413c88fd1c6602040e584311312101449d8603207d09e61b686ff067e020481787e30dae2c1476b88050ba6076c0e5891b127626243018a2a847702ac0878769028a08d404082f305fe0c1c182823712e226244ab8261048a090c47e823b1bca40ba121c079228908ee2a983a911fa1f9c49d8d2f0b3508de1d48558846b0ea42ac8a1083970bfc576414580fe01d4055810f0ed211a423381450396283c50889c906e6156483e83ab077e222c44b89b5123a373c6f3872d1bae0a9480e8707131624f44f382ff080610dc0ed88ff046a439c2c489f0846b17bc79f41cb8ed2072c4e383c10c7e07ee66c849908ca335a0e5c6f9067e020400f84dd0ab20f041e58b9b121e1cb4152901d040e0274061897b0c7e03cc07782f3064a018c3f58cfa828b01fc055810f0ed2051466f81b5867e0f246c4415b9b1a0aba0a7c31b055d05160408a0f142227244b98379060a0ef46f69003198e2564201831b1315043e055807f00ea135c26e85370ef6043c5078a1113f6147c379837320fa223444a87e30f06053c4fd841b010213940128cd902b625cc5a783c70e5a40dc48e8145055e24f458e8a2911fd056e04083291622056c0c6c13f0b3d056e04083291622006400f81b4821f01fc3bd841b09ba135c29b80ab0102006400f810f13f20dcc83e888d0fc6056c0e583291622461c1e589151c5206320e5c96b0792337a0add07d111a1f8c1b986f9029d043e05586f900fe056c50683730e2622343f1814f00fe056c50680ab06e61c4c44a87830ef60cfc08781cb0ff2337a0e5c075093e01fc20d808106522c4447d8725127207f422c83230a11056e03f84dd09ae14dc03a851f19e5053e1d48342827f138c11a410f80fe1dec20d84dd09ae14dc05580810032007c66c83cb076a0f240878329162204fc0da890c827f11a42338dd70e0e167a087c08109ca00945a789070e5a40741578923163a28a447540ab80fe01d426b846908ce1374087813f08361da429b80ab133632344ca899d0a3e1c3c449888d112a21f44168863029e33640ad895f07721b1c4c682b91bae) (q (ReplayFast.packedGroup 6 0x1d843908ac1004231dc37587030e021d1c04084cb027a028c72980c905e60c9418b869d15c2241448492f31235028e04080a301e9052e1df83ab121904f6011808109c6045c2c581f9029a364c0a5813d133a27bc4fc89c71086246a09ec13d1116225c6e78de702a60634485898f124e0ebc51b418d89c6008c0a68313125626fc6fe890e82a724a44d591a11351052e4c989a7062626ea08bc46708ca166410a8117243e15fa055c46908ce393a051c2c501dd01fe265802080f302044818e290bea247a03bc36703a101d6272802518fd01c604084e5004a1c9c1a783170569008604084d70032007c01080770d9601c434486c900ea052c03f808700f24084334407f804201dc365807100ea052c38086c90ed6020426b80192532029c810873f0b3d01e603b80210d12320203ac07500ee0084365807108d21c043b5807f08ce1194374874112de09e203ac07700421b2c03887010d12235436480811cde0d3a038c4d709ba21b403f8021014602ac03c808109ae006400f834f1ca6021c0388075082a2c441e981e080eb01e400c801f010e01fc04087770b1e01d404e818d1392271c4dd898f02a6243a0c6c079031a0dd40da899d13ca284451e891a836b01e40c6837500fe1c4c446882d036a26844cf899312161c5c1e29034836b0dd4389888d0fc606d44f3891d077e3a920dac6f306ea1c4c44687e3205906364ab8959128a25344828153970228f203ac0790032007c043807f0eee16242c7862f004202ac03b84d708d2118c012824d014e19ac33d86eb00ea054c125841f104d054e0318153140e25c44ce831504ba08bc95341538c5e020400c801f02a6107451591cb12d20964180820c80eb27244e38949131e258c11781b5110501c6040807f0042028c0558e5300f2006400f8087069e001c272802500e201d41594153930a0834180895c80eb01fc01080ab00ee01d404084e3004602740a881530eee18bc2c785890392092c12381fb06ea1c4c44588970fee379c0c6890b123e0f34486418d831a0ebc586418d8ab2075c493415388ce008c2328771041204fc61a90d2815702043218777041608140c640718146008403f8b31183602041a7809d05a601c41fc40a3804201fc00f8023071e0904010838f02961c2403c807f0102007c051877704d60f441c08b1108b236f465592988147020426b8019003e190c0e38e53014e021c1ec8e3c80f301dc344802080ef01fc0408019003e01dc0a980790d2e028c3ba8773042202ac04381ee8397241448783071231028e051802509ca0084380846908ce2aca03cc2530542020403c815300ee008403f846708ca08ec3b981cb048a18bc38383651b6108ee010846904760a1623184d084a708ec010815300ee01fc040846908c6469426882458eea1dcc1c38b9c8477054c0518077004201fc332829b0532072c11d87790c8607ba11dc08109ae13743b78537000e4a6465580f4839702043ba877304d62e720a9c0a3004201fc234846503961a5c10780210476054c179846900fe072c1c782270d2e020400f802308ca0c7c33c8259048a3bb47c9424586fa48f4448423b80fe00840e580a312b61a5c4aa808104760c7c3578942847711a4232820f9b1a0cd20e5c08108d2118c19687750e020a5c3354153814601fc04084e508c6009400c8273049a4924863877481470084234846308ce072c38086e90e8215a401081cb0e0211a4231807f041e08ec232866b048a1a5c04083170cf2096423382f30dd21c9c113814b00ee028c4a3894906262512051c0a3138e26ec6f9897a81470dd414187d3100e054c40780a283f722cc0fd424b84962532123c9c7137626f44e58247125508ee26b84dd10da08ea125c957129e256c49082479702382a11dc07f041e1de4010846903961c04231866b048a22e40e3420f804211a40e5870108c619ac122807708ca3474040832908d2119c1af83630dd22c4422c874112de3c920e5c07700fe020427280250eea1dcc10881cb156a0c8a0e5c08100ee01fc3ba87730652072c2328d1c83970d7c1b18b9c815711a423292691d0101de010807f01561dd43b981cb00ee02041088245089a10fc575807187a6008c27183e702a211a423180710cd501de3ba844d075202041078665197e2d2c03b8a5a841f11a410e8227048e19fc1078883142628343558a06841f26844cd86ab1331072e03f80ab0eea113421f87730102084401084e509c611a4233802303960f9c57583d302a21cc437480718dd61c1c10784e309ae17ac48d8b4700e1083e1e983e7046e264c4cf898d121604f42e9820e839701fc05587750ee6020410883a90042138c26b84690032072c1c7821d0e0e2cc41ea85eb014e08ec6a68071123624146f6890a847725c42ac895e841b0cec0f7c0810c7e394a0e5c01f004637fc90140ab804211a423184650e0219ac0558297059a292c93940ab80fe072c3bc80210e0211a4231866b09ae13744368643000e020426b834f01ea451c169829b0155072e26b84dd0ede113429b83ea838f020400c801f069e083494c40ab87e2480a050c2db00663d92010c0210d92137401084d72421008605080210e0611a423184672145021636581c68043021403f80a100ea02042718469004a006426e846501561dcc3bb86c30662001c0f781c700c6) (ReplayFast.packedGroup 6 0x78c695410199be0eec04084e309ba364c0ac89a9135607f42e8860d125217cc6be40ab8102081400c832907ce027419190ca80ff0004508800100e2008403f868d0b22256447f80ab0d0e280c580888d0fc6372c000895914061bbc1be899f04660d12055c00100f201c427184d70bd247c44cf907d00e200842c1800113e22254431807109c601e426b85e923e2267c37985c513f6008403f859111fe1a344ac837d0d86125c2a98767142a1cdc2b9862109f6215c81c407f804201e403880010102138c26b846908ce008c23287730836160c2c889f111fe0dfc08387131126225c03f87d50bd2158c10291f11bae267c4da810112b2052c19483e7013a116435d8e0d06be1d5c33c8ebd141202dc12e898b08121fd203fc00100e2224c03f8dcb133d01fe3ea8001004201c42c189f10b2223fc083837f00f227ec040807f123a081408080ab029700044ac808112e608c417a80a3063e262a080c081000201e44fd80710042164447f858313e2041c03f891d040a0cb4051407f86fe078c521407180e21da403f81a90002138c26b85e3015e01ec010849709ae13742328ceb199e21b42658cef031a3012057c0210352020410280a281570f9c68540a38102135c26e886d015502162cc921f1c0101fe3b3807080f701ec4f3891d0b9e27ea03dcb5518ce244a038c07100f302040108531042201e2038c02100020204038807f00f6082c042877280ff119c23284e309ba020403f81fd0c22000426b85e3004608142cc857f0202053422781d302c2246c4739029122501fe040800100e21dcc19880aa80e3000404085330ee5000600084c50041000603880a3015e1de400084e5004a2c8c000808109ca009403f8125010a02740b6909a815f00040408205004201e60d480aa800301c4051808109ca009403c87790822000401080810157132c7294079800201fc0424001804202ac000858b0032052c26b80a700e2028c27184dd00f202bc3088cf6815f028c03884d7003202ac053814b000200842c5858300f211a42338e011ba6393c7b48161047d01e601184e30bde38040a68215085201e41f481608003008404080ab01b2031c03880a3092e056c0e3823509fa062c0fc816b0d8614942cc8831105e154c40987cb20963a5c00080af17f5071e0ad807109c6028c26e860b0042020405580d901be125c0e386c30102036461484651aea00bc27d8885209620cc2a9878d202a04748ea41c780e2138c05184dd0c16357c614807109c6028c26e860b08ca35d40108497031b08b485b416b9d8a02020adc081014601c427184dd0c1635ec11a81f90296118c2338ca92029052e038814b1c75053e2328fdf182e35548368c8882971d042348e0c824b049404040ab8156008409ec081099604963659298815701c4051815b08ae1de2038c64300e204f405583ef0e0a0d4426b8e7109c6008c038813d004202ac1f787050b1a2b0439381510e822bcc3b58351044e1dbc04088e3069e2a2448d890503960c5c37892ff219901c609e80ab0102081c04e8071158102ae01080a3027a052c092876b004600642c68e0709ae029c38284e301560d341c18ac10e4e1d040a88a8915a6247c48381cb123624341d68f34824b04f40a580210032135c05385930b1a381c4e381250b0e26f2092c8f1020e02044dd86f12322150c81481251116074c0318dcf01ee03bc0848570829704f438285dd07e21394012816a827b020409e814b0bba0fcc458414b80fe1dbc3b5813d0102081c27280250296053c729415388ca33cc6038523045a33b20a5c46308d2480c2688465010211a4348820f1ca504f601085930ede054c09e87270b1a244c485890f11ce1bfc0a583710fc6223483e891a827b054c09e87430e8205866578cdf02c233d20a9c1530102006400f8023031a01fc32192fd1ca50636321846908ca19e43b58153027a1dbc0c6863703a2075c1fa81c683af02041928e5283a31a4476a8701010211a423183f51ca619ac18b9262831b11a423286790042020403e818d0e023a220e3c4e5004a3caa0c6c76b0d21054e09e80210102007c26e876b031a054c0e380c31d121c0432180f500fa47aa0e3c46908ce107472783a6831b04f404084e508d200942338643031a0c5c7278f2a831b139401282af066e071a0adc02102b602020a9c08109ca135c0128019189207fc1ee80a702a504f601180210102138c0a681ff02a2063415283dd038e0744729807d09ae39c409e876b23d507461a78080838f020427284d700320cac1928f011f4a04f40da86370d3906d6485891912362414570890920fa37c4541418d89c6008c0a88727010205340ff84e508d20094232876b031a3a2438082af063641a20c6c4d70032029c2718023029a0204272802502a71cf407940a381461c8456080210102135c012801902a601f43458255015606d41798007253203d48d280a702da32ac420818d19bd06d6055801901461c8456080250042054c3458255010201f426b81b5000e331c94c80f5234a029c0b68cab108206320dac08109ca00940a7418d9706268c3a4898c82b7132c94c415381461c845609203027a1d7c2728469004a11940ad8690827b11a414240a38042125c04084e5004a007c26e80a3013a01fc94c8317056a2bd406180c982763102051c0ab0ec6))) (q (q (ReplayFast.packedGroup 6 0x1f2c89a8819009a4b44047861f08be126410780350a5242d432884f90b4e1a7c290408399ea064c11e8cbd0c3e31e426190e509e63a4401b80c5009e3a54041867f040908f60c98ce70a36469c63c41ff990e469c69d4089853e126427d85230a4a185c36184cb011207562208e98832f00dc062804f1d2a020c33f86890b0a2a1c532848514f1064e65e8cf503fe301c6628a85105e1f2c6cf881923a6097c24e84fb209a20cc3c68831109e3f9c0c98197009a3e0430f802d20e63de413f81d51f1107fe65e8cf5180e146c66281ff19a608ee0848c78846b10bc51f423182122fea117ce2703ba08f2110cfcd108e1e8440e9058843b04246504211802a3f62107c49920a200d48f6420d805e126427d8831105e20cc40988190f1a3a5c238904d23aa194c9414209831218bc51142079f6215ac7dd42058b1e161453a41ff950a1dfc0514121893201248c191d300d60484323825d0d8a1f42055c519009e146c13982a105220c2c0e182d7015602f208cc29f06420b8c68e4001800204620fdc0010e4507d60008fac83df000427440278002009a0f0c6c52025075e1fd90870e8238342f241cb8d8a072c90941d19fd646fa0e5c159105d01d60ce8074838f1cbc15941b5a09a12fc2b08f4c836320643c681a9a09a01a425f8ede834f206c796881e83372c6c627416b8be64132086c08f005a13ec24e845f106220bc3e58819253e367c7e691d3209a449c16e86b305be043413f84d3108a05aa0c6c08f09f6117c418882f1066204c3e588190f1a367c8e984cd0d661fba0b5c7a90b52069a0b0c29704a21a44325927482b713ec24e91ef2096484c80791270c8e1bec419825d0f1a1f441bd8ea882b31f2c6d141538b561b6a0a8c66d2565048e3c18122827f00b409f414f88e2052e94f8810827f09f4967413d805e13ec24e9213224e47bc825900f105e20cc37d864710321e3432a904d1d5221bc083837b0f61049627d849d242647bc825900f105e20cc37d864710321e3432a921b1d5221a408384528237167c080859c822f094412782210e161ba2080c7071d6102ce06383e48007013428387b700063df2057cfeb25d102ae73580f2814f0004134826f004d028e24e8dae813b2ca47ce8f1101e5021600085110b7e17fa040c4ab218501f690582b480f70ad41eb82ae80f30d7c68e407782ca30f2011c37f0e250006231800119cd008624e8c00803f01349688019833202ca000c0810046000403e80208003008400c8001003e1dec24b80190102119430b85310c5e20ec0a940758c324b72011c01900ea1a4433680210002007c3bd8617092e020403b807b00f201fc02684cb00462c245fd40798042006403c84cb184501fe27d8a391fc6122203dc02108ca132c60f407788ca33b400c8001003e1dec01080790c2e125c679802589f608b4291401980421b2c00c80238c86028a00cc001003e0204010853308ca009441d80190d96001c24b86c30eee3cfc05184cb024a008c29288330f1a01dc00084e309ae178c0408465023a080403d807f192a3aa45fb407f984e01c601783848047007c000877709c6135c2f18021092e01c403d81170046326a038c081013a05e403f8cd88047000427184d70bc60204011811d040201ec0a88d771842343c017819d1fed0096000801f004201c431787770eae1b2c040853309ca009405184cb024a02740b681791e5501c600c86cb0042028c0008021003e0204319877700e207e4042407189c61374306858b04290066000801f0d9602040108533000e1a3424b86c300ea139427184d7004a006426e84650aa61644051858d0b06132c3bb81250ea601dc3068757036207d474480a70e160b2c6ce8071056a336416b8eaf10ae2c3a03bc08109ca138c01280231e7e0acc15a809d084a0bc410a815100ed01d603a8687004101d603a8001003e2444010407589ae1374436807480f3000400f8081004214c43bd40758002007c234846700421a2c33e877b0eea164c2c380790e120c646eb871500ea02ac05789c712ae283447e89ef1366281c1ba810715fe100412e8dc2815f0084345801f015e25244a383b1033502be37682490e12465c446882d0e720ea41a840ab8002007c4e489e711fe256450889f1141226d41bc86f119ca041c12e8fd080eb11a4000801f0eea119c03c870900e901fe00f8001172e268c4da83c312c101e6000801f0eea01e479f8001003e3f5203cc0710002007c3bd808109ca009466f83f707f20274103834f062e0cda038c01f00022ce200fc07100fe008404085330b221a3424b876706621b0c03c842909c6135c0128019003e13740118681000e02bc05580a7056e160c26580a30c1607f42218455046a046c1b4827105ae053c6bd40ab80fe02040108533027901fe03c807100020204272802500421dcc20d807f040a47c408080ab218e028a080c0710042020403f91f1040a0404194809d0102135c26e886d181904063838469004a006410e868b049901fe0388079000204fc27180790002135c2f48071004216442c1807f0ee60404227844d0145040666f81010296364c48683b51b96242a0a5c41b0102138c2348467004605440a68dd703fa1c2c48583c9120e0a9419181b48203337c04084e308d2119c01183cb020205440a68dd703fa1c2c4ca85d111de) (ReplayFast.packedGroup 6 0x11541c68ae305e20d4400e807a82db29bc60340c5876210e2055c0ab1ca204d4096804f018a064a0a6c61f02ca481a08fc01f186d03fe00f8c4081fb1a6c0f740df97f629bc64340918e962b3203ec01f186501d603e83a51e6e00ec23d911509b201d47784089906220cc3c9878d1cbe0c0c72d40259e6e167a00fc483003e13d4044809101be00f46dc8e6101b6009206fc09301be007c049817b0105037e04180891dd2007a048c089003e00fc04882cf20e249fc07f4091803e02246e082588113007c04980891dca020c8b284f522c6294c10f82c9006e0a6c1288e6f0cca0d34145835d05e249141d38e8481130a1400f80ff02ea13d473880ff012602247318082811331e400f80ff02ea13d4738801f04d2007c27a80ff02ea39c4137407581fa0532030c0891941008606f816d1e51007e049801f00424afc08f40218042047c049801f0906037c794816d00c10086049801f032e008410d81d3032e146c03a8e63049602445fd421b832e088467341cd839a0bc4737875306be3d720cbc11f1cce125c122411f8126047c00f81971e2a022c0104129843604a20cbc1970126047c00f80210906036401b849716763f1c094813104c6014410dcf251cfe3c440dd821a8043126401041978126007c1508247032e3c0c6454197848e0a8408f8499032d091e6698093003e0a8406c8dbb056e091c76d42a1823e0a1624e8c06848b047c07f8093003e05b47d3411f81fe024c00f8e63023e31e209fc0cf190d047e049801f050a33d407f816d01be36fc138811f09f6063429191bf0c2e3fc467b411f83a613ec69d810d0a4646fc30b8ff11ad503fe657813f00ea09140e98093010613d407f8a2718f213d40e98093010636e406d87b90f3e1e84409878d03a6024c04182270b8a339c08f8c0681ff03fc28d824b01fe01d412281d30126020c27a851b01521ee43d087cb103a20bc2f6866d215e03d46a7921305361b0c95d424b8ffe322a122ccbd00ea05ec07f84f524aa334a07fc0ff027f3e8403a40ff80ea0a8409f80ff09ea092c1798244849700f403182f30a36092a150c0ff04b104fe58580ff00ea13d412c82c918f24bac60340ff80ea3e8403a817b09ea39c4179851b045e31e403a8ee5180e1e7466240758126007c03a8f15027d01d603a8ce680c3037c6dc84db21e20b3c01e8e15043e3c0479582e30dca1b7452a82971cde38f41a6836108a203fc343802723ca0182143c44f1cf909067fc90fa827f04fc03a8240827f0a1403a813f19a6065e6738c7909e6130c74886c5032d04fe6698cc5027e301a142c04d03c2334a137cc07198a1e746694075812601d400f425381162fc203accf504de094c65780df00ea385463c40758092074c03a884b19ee185c22b86cb045a39f4909929f0f1220448498e97023a154c90f821884f31e7c40d8831250e484a129c26f03a6094c669426f84de09c60458c0684df334c28d8007039631e2135ce71190d09a677282598126020a129c02f0d8a449c13e813c849f0ae466f40a399162fec0518c86849b46d48df424784e61eba048c49d0d8a42dc41788330f961e346d180a3027a324a012d165007a13d427d824d059e0a5c5138db920e2009410f8efd1cde199432f920d069a0d841af835d00c219e4013811501fe1b942a583a723020b5c1908d9f0d2e1f2c24b882f252a1662012c4f5144e31cc27a8a27048e00f416790711b720a5c8b284fb08be087c77e8e6f0cca48341a6836106be0d740308027022a03fc372854b1e560e9c34d91810642166430b8629147200945fc882f01222fca126c03d09ea146c122824b81ea42b2123c499093a2fd2122c51b045f001c67341218072199c14d8120823f01fc0178e97045e1bec08f41218986091a044c0071ad1007e0418245188246ec044812108be32f41258d6b003e324a125c49918f201340b0cf8119ed04860448cbd1afa328496d8d68811304840448cbd180e339c828882f0f96058406d8db909b62d0c63c416198f24a4c6694089824200f46508d69184e072c6ae80db011236e441784db0f962d0a090c5ef044e32f40b0861f0242339a0b0c5ef007a089c65e8ca11ad2072c09081251aba08bc36182cf0c9e0582124c02f2431091e88a80871c96467475042458106310411f8241a376339a11fc51b047d048651c88330f1a20bc40c883110261264017807f024a3a5c23885570241047e30e84991ef2077408f8fcd108e4aa2041c083188108f6265829f249108360038c78824b00bc0924197832e4392041c083048a090465e84f5198a08f47d185c5041a301a11ec2410443072c669420d829e194c24c804d1f02083451c9213253e1e2440891d51d2e047c0ee8220829f00d424c814f0479090612082459f42339a120c51b253a31e211fc109000d08f627d8499006a47ba107c5b30a3207ba07cc49909f628e48c18831105e047440988191d2e41342a980f880ff012424e84fb005e28e403f8831105e204c40c8e9708e2121c37d883e840b0b0c1ce87c283870e74161910d056604646d540c5809e033c0624193832a3afc01392010446070a041c0831881031605581c124724802041ccf5032632f404180c5252613cc7d18cd2818b32f467a8083198a0314673804d0c3e1264828807f105e1f2c3568d9e818b339c27d9149105e)) (q (ReplayFast.packedGroup 6 0x156a053c0a7014601f401a8015010600b4024849d023e037c36584571cfa1d5c0a340df893a1e243c6929f1f2d029e0518035002a020c00f926b1855028e03e80150106074c05180a701be007c63740df811e127427d845f02061f2c40c80df1b3e3f3487f904d147217dc41886b309a5040e24e802d22ba11c474b86fb011e012422f8789105e475403591bf04fe08ac13c8011020615143c040a78146005400f810d014e30fa0a3c4bf00d2051c03540a780fa00540534147823a09cc7928f1b0a09029e24e80a7003e4a7c5348c6c821b043400f8015187d04360518015010601f4016803508ae051c31c8049093a007c27d90d50a46047441787cb103206d40864147802a020c31c807d005a012424e84fb01be1e24034811d028e15849144147802a047a086cfcd1e9e062c0b88c4681bf1f2c40c816b1f99029e047849d09f6117c8078885105e1f2c40c8d9f1f9a413435985f30bee1482051c07d002a020c05180a7093a00b400f84fb18de31b48df8619106220bc8c18813103204743f940a380fa127401a80150106007c27d8c65185a31bc06980a318da46fc4178819097e43fc17388cd148e1acc12640a3806a005404186cb0145029e01a86cb014e00d400a80a30105029e00a801f185501f601a80150106007c0458bec802b00546624075893213ec3c8879510321e3440a90ff1cf647548828ea304ba0dec32386fb0fa1005601a8015093204ec28d92cd002a32f403a807d0d4e00d400a84990276424415b80de80fb069c24c84fb0092121c04687910f2a1e4c3c68815106239ec8ea91051d4609fc0838a6b0a86194c3c0407584e200d200accc5006a01f400a803109f601d424e8e87021a33d203ac151097e00d403e804d002a00c427d848300ea0adc15f8271197a3df405381650c3e3ff47bd92070f221e5c0c581990d861f2c3e38d9f05ae051c66f8c09185216fc1024147853e00ec66f8335085210ec22281f1023a41aa053c2bf097e309c01d8cdf1a2600a40e1407582a200d403e801502ee068c01a8075003e146c0e980a901de00c404b87910f964a447be8fcd0316367c16b8c290c3e05940e9801f181216fc31782050312288a03ac4fb22ce1b0c14f8031012e1e443e58f7d1f9a062c6cf82d710320134054807525663c2c25f91eb0c5e197430785950eae3cda03ac4fb22ce1b0c14f84bf007600a40c5848325ce47ac9598d1d0cba029c3d6814700e9068e6138031012e1e443e58f7d1f9a367c16b86cb00760a7c25f802903a6062c00f84831a26070c8f581890cba01d20bbc03504e232f20a8c07d002a00c401a84fb02a212747438d69021b04342928523093a023427d845f20fe1e4c04a85cb09a61aa43528d9f1c3a43fa0a8c03500fa00546b4804d006213ec60e808b197a05947fe8f7b0f22066440c8d6b099618bc0d840df81a6337c22582e7160e0ce413986c30f8901f601a8ce7002a01f463c815101be1b0c2a78cbd01a605dc3538e5f19be0adc82d41778092127427d8f9481bf153c65e80d3093a037a0a8c51b02a21b0c10e80d324d6115c6d481191cfa48940db872100260bac06084d51e39054624e803109f6146c9109127057e09cc10e8cdf01a607b203ec035002a146c03e81d3047501f603e8cbc8233115c7a2407d8116094c613926b0116034c018845f18520b9c03e86a7012e496466f8bfd056e39ca03ec619011a1e443c988451062446435486431491005603e803502a20afc65e803103463a1c7be811909e234142b084bf19be302423d8015251104660188f7d1d0e0afc24182b719be3074684829f09964a240bb81192549068e28d823a82a300c404b879110321f2c03e8035003e068c0d4804d1f9a062c25f84f10ac211ec00b80152152197427d86cb0c6e1e1c2cf859503ae06042b5811114ce122c6c0815083533414018809709f6086c71b861704261e543c68791103201240d4421b9a0a1274109c51b0461068e01880970f22206403e8cbd006a13ec0d1804d1d0e3074265863703630a7c36591eb257648cc33687071e1e122a0d1c07d006a146c0848c92832f1b84869407d806a00c40cb8ce700fa09c20cbc49d04e1037e01884fb2442449c15f827303da337a051d26b0c72034c22b8e7d1e8610942138421042501f6024863909f642a4331865d1da23bdc0aa8e5d0f2206c43ca407b88be037a01accd3006a028c03e4035803e028c36291b917da01ec05180830d8a00d427d8499238e412a0c9d0910f2620c424c90b6814713ec03d81cb168220cc3c681930a36001c051419380f6146c0e584fb093200cc2358c31057607fa0b6d063241101ee03d8cd281bf1fbc40c8ffa80f701ec67340ab826604ac712407b81fe331403d8d0500f63dbc3c98831057613ec0188c31092e1e4453784f11c72185c3e58da30d8a007c28d8561215211ec331865d01be005400980171da239d42f180ab197a03dc88b8c290e964a3c0c040ab8ac246cc0be8c0905aa426c34d8e9d1c463dfc614407b9ede1e4c4188e390c2e0aec27d80311862125c36287910f96368c3cc87df003e05b401d807b19423c0c0278cbd222e02ac6be407ba2ce446465e803b1c2604c46518f250d7a159403d84430eb606ec3bc8777260e383c7488f1d0d1216f43a183a30422368203dc03b005204c40d18ecf06be) (ReplayFast.packedGroup 6 0x83640c848a840b287426d8e9309aa199c2548613244e04ac2b2855f0cee1df414c82048247145c86192270b02161432481230235069e27981a6839746c426a803b09564a3423f40b38952364433184f3143a031c0598dbf06a2072a102c6430dd2081408641f78d1e30bc34c411f8abe000478840698c86470401d812105220154682857d00d2391c7a481f71e3a371426a811e840b391c0fb41fb8afa01a20fbc7590ef107b65f490430e2641f45f2836b1bba2ef20f1cf370c25078625b92c0838f113c0e3412b896604ac2be8f108397145c02d9031114222ac93382ed1c8a07dc33f8b3c838f393c7a441c380720a6c09041b58c6e12dc53892bb2466492409a812d0cee425c3b9841b06d106c625b8696835301542c0858f092619fc538410189e6145c25490e51b22016c2488675218604042c28663024707ec2c087730e52048c0f741a79d224b4c8d8411f89662cd489785770cee19d4727877b087e112408f40a3a15215847d4865d0cc6028c2a886e8834714347d5419f805e127c8f7419381e629f20c6c745114105de13e914e82e314343e591dd148905ae5ba8beb155e32d4597415b8b3e492c6f5413d8aea04f20a9c49f04910176259805c827b146409e40a38b6e028a0a8c4e7038d022627d8088829712cc55f4149857a196a02ed06700b9051e254856682830d9c43c413f86f6463209ec1b91e1904962218455026241aa091c72b0dd215342a4859a800300042bf412180aa12d46ec411f896a04367c18fcb06d104267598cd8820f00cc70f40f98e06377a016c0f9005903fe317877281f7016c8188f5501ed019e139806680ef011c03b40f9833a18647f6402d893e11740168047011e18648df8fed106220cc0cf81a110261e3474b847120e6155413f8277045603ea06fc497237d029e30091be813b0afc04e406f8c32168c0379118813b0aec663408989fa140464b407f8c9e11ca03ac199194901a676791ca803f0fcc7364011803e004477c8cd30d8a004400f866701fe052c015849d008219ba00fcce7003e127407f8069015204ec1108069803e01d4179813d01fe00440348cdf22ae058c43f8cbc80eb01a400f80ff0a3601fc3c98075212101fe24e80ff0022089c27d878b10363aac73d91d5209a43fc083837b04ba01fc14181230fad01fe27d80ff093a20c4292878b1cf60c0c0c9407599be0af4125406981fe007c0158011044e01d4179915702b61b0c034881710261e3c7558e7b197a09cc55e4069803e0bcc09e815501fe00ac008822702b61b0c166806922ae1274751864f052601fc51c8617047e034c225924d0282085c19c8289084501fe07f801f0056004411382f302b61b0c09e806922ae171403f8cbd16120a5c926407581fe01a400f8049093a171428d824b024a064c181808901f239ec51c81550e961e2c30b85e710263ef200fc10d00ea03fc0549157009a126400f81e1183101d607f801f0022146c03a915700fa08c203ac51b028d01a60348075013a35a424e80a901fe04ec0e58cce813b01d404e8ce680eb04fc034801f180203fc59f80750f963f340c5801f0932477c5fe82e1197a05a4008814919bd01d624c80ff102220bc88285cf147101a6008812100ea01a4648807d00ea01a4648851b02120482034c07518e603fc09082f3023e01a424e84fb200232f403a815101a6057c0aa8523237e185c053844b01be085c0d68d0682a3048408f849d09f603fc8008cbd00920044419878d1cb609cc797406981fe00ac024849d011a004411384fb1cba221c3c887950f2620643c68831209a43fc72d8069237e09741bd810705061f3c6e7856f0b4a01ea08fc10d00eb048417980ff0022089c019811f02b61b0c09e9157029e034c03a9091052e0adc7f7414f820632f203fc011044e20cc3c6807f03c6475209ec0ff0022089c03a9046823f04fc0a5809d823e03fc27d809d0022089c170813d093202342e585cf220a01ec408414b803e301a0a3c00717f504860908ce6824b012407f803309320234008822709f6117c292904b23ee403c41786fb0c8e20640928153219d04fe00f8c048243146c106411f8bfa03fa086c01f183903e607f90470f2a1e3473c84990022089c0248e5b060601d204ec0ff208e1e443c988310f2a20543c6808d14d5013e88e8d92803f00440278ef9003d013e07f801f019e455c673401f99a6004414d801f149a03e4673401f80220434333829b007203fc00f8e4b1111007e27d801101fe04342618667222a0a6c01c801f0a36087c725908d04a20484385834d056e0114027805306ba1a5404c866d0f22027440c8f08821b339c008829b19a603e636280f88207059467a40fd853600e426581311b7a41ac0298447068e2cf207cc011007203fc10f8e8e814f05a466a40a38e823e2a041c6190ba901f614b8f2e806b364c30a4015827e303a008c01f00220054619401180fa005404180350146004405340df81a63fca008c01f093a11ac2f781d309f6146c22f926b185a023c06f91d5023a004463684f71096063490986c30296115c73e8e970aa6171c13c901509a6181c30280fc8023127400f926b185a053c016804901be01ac11582730ca6193c2f781d30b8a023c024849d09f6117c36580f924f608b4311866d2426218487f814b1002206c74b80110a8a)))) (q (q (q (ReplayFast.packedGroup 6 0x12c028803900d20a6c0908011193101a60088097058e01a4676409795b600cc04b87910f9604c40e38dbc80d318f425b817d00d22e44227874b166a44bc2a3909507fa19d4845404b8096469c673404b99ce01440258ee51881012e6798051036a18f40418055096e012c0be80691722113c3a5848f225e151c34186770eee3efc2b18e0f02423cfc213801705e23a32025c1b50d8601446798ee505aa3184041804b0066025c3c887cb0f321f7c8e085630aba154c74e82670c9e08947688c87238218f4098907905b63f0c186830b031610a41398e0f2476177c24681ee809700cc03181312382158c2a9835104ce194c63c80970f221f2c0e991cd1b6608cc025812680a301440ad80cd0342040409441a1800e056e6738cf5188231e40ad803905360484041812882b704a40da86c30106068422784b70262190c8e090791f7e056c2a9854719521c2c3bb8f3f07f205540378cf6834300cc6308ac90c321b020bacc950022072c69e412982ea014659d805101b23f1c14884cb0262214c01b812882eb338c63591a7036a47042a981310d86018c0ba848300aa3efc6de8c9d1af6350c7b782bb239a1e4483b827b04ea1f2c2518db31f86208402581a10fd905d68d391c10c8604c483c854702ea3c84321813120f20a6c6de91c10a8e371c7c24175993a35bc0ba8d4283af3dbc66141cb8576493c24b808785b61b147b78db70f2209cc3e58087038f01146d941b599e605b40088fbf19d9063604c87910f9632746d18d6e819b03340c641a99b6a0c220bac2bb014105b60308cd282d73c9c02a84ab039501d60088cca80d3135426f8ac680c301a40308ce680e718dc0eb4061800e31e403a806119e633dc603849f008e3e040d4406199e633dc030807500e61b140bd84f51ce218f460384fd005e127c0958525209609f441785530f96401c8588cfe80e733dc0308cf300ea4a6436284fd002201cc259885914c901ce60f8c6900e6024456d412b805e20f203accf319ee13f4003806100d201d40958c830022187464c8e39106e20e43ef87c902da13d401b8175044e070c8b2811d19be08d40b54175806e004464c86c503fe427c66f910b04e606d20b6c0070022326436284b7185a0d3c56292c103fd05ae63d817504d504ae0038011193201540988dbd025501d6679800700c233dc0b6816b03f613d40e3863700ea075a0fdc16d00c233cc0b58011069e00e414d913919d901d6362817500ea072452e8b7482db33dc034806119e605b465e80af8c3a02ba0b6c083025712dc31e8131238204ac2b1923305223b3c72381930bc205b20e3c4cb0536197c34c41c3853629c20b5c29b0072048431e8001807204c46de84cb003a0002030c06900c2339a087cf131fd638e2030c06919ee05ac0308d79021e485c613410f821e086c0578d2a821f00440878d728353485c605416b800e31e40b58cf719e632f430c80af815e38e20cfccbd1ffa31020b5ccf719e6186427e800702d600440d48bfb033e32620d4c08303a6186432184b3180e00bc24f8a6d1fda43542378f4b17c1067e596849f2172193c418883310261e3473b819e82d705ac67981a90386020a0d4ccf719e601a40d4810f896a04c43218f11025647042bb810e8353004430c84fd18d235043628ac4821f32a40c98f21021d069e3a98e6f02e648320cfc64304510026017819f093e002489440018b3e00042ce416b90a605aa0c9c77b08361dca0b5c0d9006e190c09884cb238241e493080018a8e0002080c01119c102ce285807680d301a46798083802233b2034ccf719e601a401f8083034e03647d492bd09e600fc10d86c50351020e034803f1f5233cc3628cf719e601a425490e50106154c08080f51b7e05540378cf4810712a48728d910cba399c05986c5180e157c2a981930c3201bc88c8155106236fc42780830e66190c0e98f49089e082c0fe8def02d62ef20c9cca11a8a071c078c04704fa093c456406980d2028e25480a280d333dc67984fd01e200ec25580690436081463686c51c72064c4178081244e20a433b822105de01540fd420599ee33cc03480f10d8a086c27e82048437186430e8d2a840b4b0c5628cc480d301a4078416d8ef23d0c213821481e333cc67b84fd043612a407880f702da31b42d18205105e38e2102c7cb105244fc118416d81e212a4679821b0d8a05b203bc02b00ed05b607b8cf319ee13f42938ac510621e4c427816d19be458411d416d875205b46138d2b020639720b6c16d1a2e3ffc60740f181e21b1467940f199e6086c67b84fd0a4e20c441b882f0f261f7c414822d19be08ec0788cdf095213f48b0822117de0b5c1028ad122a6315a116ccf319ee086c11f80f181e208b20b6c8dd11b605b423580410cce2a0423f86570aa621ac04188a50e323ab211fc4fd047e31b41028ac51a8908fe25490c30ad613f4293882f1052168c2fd8751050d08ee6368c27057a397a118cc5317de46f4616422d8c8629f210dccf303db33dc30c8cf4835346c48ec84ab0906018c23581a903d9066e0088c38832703cc79380f30076066c10d819284572b1466041cb83964b4c2c2822b23b107b65ef84a103d908ae26a848e814713c4051419b8c3a066a110d0c3061e384210ec77b17461de2034c1310c8601a483c421b8b1e40ac109c4d52361) (ReplayFast.packedGroup 6 0x320c30f8ca080d300247dc8c9280bb3ee4616402d9ac23194015912280430bcc28d86c300c1002660380090a360bcc003921718f1006e130810a8013334c00d8e150036002401a849f004200b4008805d1aea31a40c891ad1a1a20c43c9904702c6044a02ec0350012006c010802d00ba127c67b91ad10621e4c823816319be3f143ec405d98de054c24f802f235a20c4409846f0aa620cc3c6864f0d9612cc31b806c805b32f406982e70d96046401681b709c20302016c2e708ae1b2c08c8e7d244a3cfc6b64021802233b47dc801b98f2008401a801b008e127c0b0401b80360b14004801b197a13d40bd90108043002400d80111dd60174676401b806a127c06440098036385463c8cf5003600d40108069006a011c24f8161008e140424f845d1a5a00b40918009010d01a601a801b19ea008424f8011197a33b45308fe700d232ba010c07100ea127c0108cf7012e32ba03ac075010f011c280808f005e127c22e8d471c36048c825835b1b4d01d60168cf680e300440438cec803701c401a807501be127c27f9001197a004424f80cd24d635d48df88310f26411c93881691a1a006c66f40cd893e016c87792c9244a033441887930202411a066c0cd1e09037e0088d7309fe04947dc8d2b01be42e441887930206411a092c01110ee35ca03ac071006a31b4008849f18d213fc0928c530c3e3f94417882900b63edc259807518dd0496008887718d101c601a849f00e204ec0cd4071806a127c09d8c2b006a31b403884ff005e127c0928b1b217220c441988130f1a11c4839864f04e63f4a092c03518da01c424f8c5314c23f9c0348c4a80e3074c0438c2b008e127c22e807118de048e2d191bf02e220ba038c04709fe127c292812b00e220bc1bd87cb1c56409c207810505ba1eaa07ec0fd207504862b084f11e3a42142da411f82ae3972089cfc519bd00d601a8ce682131b2c73e40fd966615dc3318e9c806b020c01a80fc81df396494482e501dd03f60518cf481df044c0e740df843635f206cc4bf1de211e2053d0e50cc619ec091409783a242c201ac03519a501de3e58076806b00d46034077833200342679080806b339c01a8e1519ce00d40418c4101b2129c861856b236e49e40c58077016e025c07e4077997a05947ff80770f2233dc41480a681b346dc06c861919ed036602d9225259213fc620802b0202481c066c6c30231025e06f8cf680ef20c441787931052397406c8c6e806b31e401a80831e2a01dc16884a921ca154c7218155008e00fc2798cbd1f6233dc044c51503ea3c7203bcf15095243942a984f3008e00fc2e282c51f4a05540c280771f62025c67b4077895243942a9803f09e63c7401483a523860ac469682d70c32168c8138faf0bad00d663c80470106042404480cd005613fc2e2869d1cba3dec3c887970f261f3441884ff0f96388416b818b19be01dc28a8f8721da15e4009801d0052170c15a84d9006901de27f87cb1c4200ac24180ef00ee33da077c11f1a590336615851b01de129c2e28cdf18a6187c0b380cd041231ba066c04710ba081c0f540899882042404180cd0056026466f80891945047e88c86af0d5220a40b4808d09fe18642d18a190bf621142eb86f70e6a150c70b84611b4903360158099019a3be46a3808919bd033602384a90056171466f86a7019a1e52084cc410a3604240778083095200ac27f811f1906187c7ff81650f2e481c3e686c3089a0b0c19c833d05ca0b8c14e8d8124a23e0c086857d19461354249812f0cfe4aaa08fc4ff01fa1e443e58e2105ae0b0c937410981060264365844b05864abc73e811917463cfc8e8903d056104060af8cae813312a487685790c62017c04c81bb24b5006e22580d3035a05bc1748ff9244a006c0d740df8c3213f43c88793105220c406f822081fb00ac0cf40a789fa18642d180a681b313f430c91e2819b1e3495786cb08ae39f43908dc50e9e3c94331811d00ce141204cc5150c6243b42bc8ef5002639047e740978b7e14547d940878d96021a006c5a30019021e2598fb70af2021a044c16925622862043c05f0c623c440ea8ff880eb0b9c110406983163e1a028c1670c360142029c2bd18d501460cc87a325d1012e0258d050003012c000806900ea0144029819a80eb012c000805100d230ea028c08700a2014c03a4087999a014602880530105014602880531add0146028804b000200ec0988631010e0a6c6de866701fa007421e81bb2482383a043c0511cca31d40eb81590f210146029804b098600ec09880511b7a3e3c00e811e80a3012c7818053000201a40da86c319e602240088ccb18d2004401d81310982014404b86191a7e021c64b4097802208aa034c0d907c900060008f03009500060008053809600ec0da80450241000600080751ab5011634186891c9a13548ec4001809600ec0da84c10002048434186891c9a13547834001836a012c0228001033630ea022c4c101b236443448eda8003012c0da86c300d21304098864320f200446828adb0076025c14d8dbd0cce0004092804500a648ec33c8e8b0eee182410a815501321e443e58db31931025e008803b1a82072c64c406980962b6c0498d0502120632028c01102e9012e6698ce700d2012c0288097053600e40908ee50335025e03480511dca30ea034c00719e6)) (q (ReplayFast.packedGroup 6 0x331202ecc07008e020402e8caf1e261e7c3c98e5f056e411c0aa8f6f198a440482786a2808f301c0158047019233740488f131b36495a048c0c901223342064c091008e301c01590b10f3e1e4c66f925719a5024602381390102301c28680a900ce07240488cdd197605740c78f22812304e40498181005642c483d879f0f2602446598cdb218a18d466a84b90ac23bcc8d54091a1621e7c3da85ad033a00ac0ae80c902860ee41d983ad15962ae46fc8aba80cf191404040478102301c01580470a1a02443c887950f961e3471090b11c56068c16b818b023e32ec161864101d6112c19980670431047e60380910f221f2c8588f1319a1024604080910c8a32f408f8c06824704ec090c49723550246603802b24b233d404880a9012603b408ccf51010102460488080822b0afc82f400d9ffa00343c84113969a2e240ef8b84821f13ac25c8a1a801b20a43e5850d001903a607484c721ed003630d85a3033200348f08fda82070b948e7402189da14440104101823a43ca07ec49b14f503ee7638041073e198479b8cf881eb45646d140f3857a417a078c42f029203bc18486b1251503be18486a90621019e08e806681cb418465e40df9e42167a06dc17b229503363708f1e8193435c7a340b1994e219466840af81de3bba053c51103e902463648090802b18dc00a40a584463db204cc5bb0279025e1af8140804b12fc012408f94ae0942045c27d008e143416d82bb0f3a02c424b86c30a6d014e5d68b7f060e2e9a000c00100a502260008cd8810f0004363408380021892040c00119e501de00084a480eb00046a5407180023592037c00119c501b60008cf080d300046014061800230ea02ac001196d012e0008ccc807f00046884039800233a201bc0011a7100d60008cc28063000462a40198002318a008c00118b1001663a8001800a146c00091a718f2020c00c8011000a02bc3604019800a146c00882f3009632f2008c0010062001400c80350a3600446ab81d3006e0d3c0f04037800a00c40088d57007e0062018c005003200c4002851b0002469c01b915719d900de00280190022132c62080db258233b200cccd3006e00d4002851b0002469c63c800501063efc28d8001234e04ec24b80390066074c22e8501053e1b048298caf00aa33d400c814c80730004002851b234e31e40008cdf02c6411c3c988310f22001428d91a70276125c0418fbf0d8201dc88b803919e900de66980050022310401b80db144a33b201accbd000a022c002851b006900060008ce680731b0c03040318072070c14a82c122663a0c018920c80c3001414f800124ea18dc11e877303263ad202aceef251239641718211156e108a022c6a1220100fe01b81c3096e015414d889b0ea639bc0d3920d022a3dc459a91cb09c20e6475b4035809632c2018c0390386087c8e88f9d05c62b62016c25f0f5100562b18f6080030014682801119da00b400a851b006a00b400080150a3600fa014cc7905b6334a00accf5002a000465e401580d2059430f8005019e00b427f80550956018c961829f1ca204740148ca3002a00c47fe814d14321e5c36187330f8e1f340f8812f0852154c8d884d521821dea014c0050956015414f8e51005a4b0c03481650c3e033c27f8061000201b403780290392060c05292e7158500a600284ab00aa0a7c72886c3036219dc096813506d201140b5803b0b8200a417283a105622cac7bb8d8680df00142c4858f04262cd2036c14d00623312034c00500c23102000c00500aa146c0728000807f01a401f80f280d305ac00240618956036c6c892d321c9011602a84ab1e3100fe0b68005095643946c88055008a19ec728858524bd00d60b680050956489c04080550d0619ec8ed402d9f7e0012010c1f50241001600280828013031c7fa4005980e0014034803f1f520014034803f09e612a423d8e67005a022400480350042154c179851b00c236ec72180f502aa05e463c80f11a8a01bc6a34061856e31e40108f13229e1f2c13e882f1a8a44646a3402d800a01a425484f31b22029c9134005801200d40028ce71882028c030802d008e36cc3e5882f19ea008488c8cf6805b00b415d84a924fa00ac0238db30f3e1e4c0388d4524ba01b2038cffd013232f2030c05d00c20084637804705e636cc3e5882f223231b48eb8ad102ee315a030c05d24fa31b4087861f0132314a02ecadb005b397c3c887cb1e25001663c8069095200b428b90c3000a0174030807118d90186004803518de1b1427f90c3244e19d433682f30a36168c30c9119092a20bc3a88829227e03dc22785770c8645da02ec02d00d20174002c4a9244e19d486185171f7201b403884a9244e33140048035004219dc28b83a905e6146c13e8f6f057647e43cc82d705b21f7c1cd90311c2203ec030915501ee06dc0d98e4503fa40cc0fc868303a60dac1c68433067e201c002888f23ea2b740808cf480db0e7c33381e280d30024673402d801200d4036806909fe0084016849700ea028c6494075a186145c0048ce700e3051c07e402d85e600b403891d7095230b456882d518ae489c5ca827d0d062df2034c06d24fa01a2036c06d001200d4620802109fe2b6c72f8793106207b4293407180562b6c910406d801200d4034805d15b6002401a8e5f0f2620c471c8099236e) (ReplayFast.packedGroup 6 0x1240208bd880932ac4082840500ce1efc405902307522ed45df83ab077a2f2c1528b9e800306e428c80190af6010c723800080870d7c1b18e248003006401b85850c662b3c2f781d30106217c3dd80230372146487d80c70af60024732800100ce104c205840517562f745e280b50c0a1fa4013c2a90556009c0f784770085000600c80370b0a18cc2f781d30106219c6f381b90a3243ec063926b004a00241ac81051552103421b83a90002013a011c1b90c66146400c80370b0a43ec063857b0b0649ac0048e6503a617bc16b840f0bb20164723802306aa0414024871315622aa404188671bce103421b83a905ee013e16a8aa08093103c44a889710c6379c0418aa7204610dc1d482f7005b0b5454f4023881e01243de87c10f7e223c3e988671016020c0168023231e096c5588bd917c20bec09f402d911e0a8c1b5871317b200b421b8be705fe1a0c5f44023971a008c54d4049881e019a01bc03724d600941174037813218cc28c84bf0b3e00dc06c85bd00ba3cea01bc133097e02640dc86330a321364983912d0eae3fe40858ef104c209b434a40199f7206e43198519009243ec06380251cca01a493580091e22125c25f800700ea00640388f53006d01260dc86330c1e1d6c28c80aa804b06e4319851901aa481487d8025200a1094027860e804b035431981b9079e14641204009837218cc28c8009004a035487d804f225a0122027c58b0a71012606a81b9079e3fe2012c04f0012161401281b90c66399428c90fb018e034c94c806e8083110c22a8e24804b06e43198091260e1d5c28c84d9225a136c33391bb009e00242c2857b0af2399403480410a8e15ac0128257051a1df408b866d0ece0adc56781550072012403080390056026c757820d0f21013e52c926b045d00260dc863324d6013c7fa80d51cca002428c860d09b24a64053404f8c6606e428c860d09b2183c3ad80a5003a16f47208fe120ae025402782b4812b016400e8013016a025479591511e79025616380950a7a1d9c0c38216814f024403740a58026031c85640a189d64bba04ececd01c902560038ce70123199c020847c811f0bbc05c82ed21f1001628c85110009022e5528bcd03ba2d92042c63f008d01fe37390f480d720d490e40118752027415c80108007000c0d24067800606aa02fc00318f100c615e803080a30b0c052810306d100160018004809b131402840478d921de201ecfa100dd000e0238cf5000618ec0404003809a334c02f808119da000c0738c06800732f416d80810c6a000c01e8da30f4a1f7c60380dd1dc6131c0bf853f19be1b0c75d405f99da01346698081007a000c8d48ce709361e72026c04719ea020400180e30c6a04da01ec081198a000c01e910909de02a402f82c9043e013431a907102a2019c262806b0ea639bc332920d069a046c1ae81cd248901ae2628635043e3dd414c84e11d961a2412a808f1c0a178a033c6e30d423caa026c047000601345278d7280bf000c023916519e901360018541180e000c277823919ee1b240019109008e12ec02f8d691aba3c4c262863f0099017e25d80032212036c31a84c500ce339c026c7a1103a0134283849b09124164336856b00bd019e8de8d9f05b6346a02fc02f0f3e1e84409878d1ef201ac08e859704e6154c03f8692808f020400192c70102000c2778239008e33da028c6c90d2d011e66980810c7e011c0cc82db0006186c2f781d301520144165817303922d5c02f80ad195d017e18286c916e90146023805119bd01762de872903dd011e0018cbd010203847a840458af61d548d1403380be19dc287402988ae0422010ce8b0d964b8c93a4015893611c2001c0031881003624d8c68800702040068003008e144400a8021005200cc66480fd095e332a019c02b0006011c00680210b6618ac28884ed0a1a02a401980a71d3e07bc7068fb502aa3c8c04a818b0f22226467081210b5d00ce28881228053000c023800d0042144400a80a917fe048c60040158006301c179800d0006011c04980a90102131401090fd19ce03b407e814b19d900360408015001a000c02385110c5a339c27584bb180e334c0458cc4802b33d4006850d0006011c0548c070052334c710889f0f3e2b6c3c980e52092494c657400d99ea00340018c06801b14340018047015202043168067197a0594791818b031e32bc96a8ced14421b3c0878ce68007020407480030102039c022801500661b0465e800d19e9005628680030102039c02291310cda3efc258857709da4a04361801505b61b0465e886525d232bc3d292e110b6450a00ac08109da32c405885b925c2005474e40458006017466984ed0c6a33b405080f5197a0aec56d81550fb23314022864c80bb000c6698ced029e03d2001cce7010212f42b2855f09d63414073805d197a1b0467a8cf719da000c0428cae80bb02040738cbd00ba339c25e8553109a33d202ecd0519cd011e02e8081008e1914669404780ba011c0408c070a1a02446538cd1196202cc0cc8f23199e05540b1863509da16e42f4874b198d02460488081180e02a467b8cbd198a02cc67a916d19ce28843a68cec812333dc6038081008e024432280a9195e32f405991bd19ea1e7c0578793022a337a048ccd300bb301c040805d1e261e7c3c98ce70972397c7b78adb01f6))) (q (q (ReplayFast.packedGroup 6 0x434c2cf81110a9a285c00f83890e96022401a80430d7d00a604886291f3e3ed43a58028806301dc01e4007812e001a016c67500e1005e016808109da005a016c635000e01bc278803b0ac2012c23d40298062060200bc0410092019a008c03f197a005c296852b0a5e00a45ef8bd303be079c0f28b6d155a2c640168011175a100c5f1877b15ea40845e388af177500a601f8029008214bc276852b0a5a005c02c8011005a044c140830704fa0c0c5e68b651726076458b806b17ae0a940c48bc107520fb42058bb70df20d043f087f71cae45fa00bc03f197a005c297852d0ef2014c016852b09b2010401f80610716285c0028ba280c301840458a9103be2aaa030c11d0116079c0ed8b6a80a714bc296877a802f14b429584ed0a5e136c26c8029007e006400b8bd3175a1dec02982f700b1014e5ca8053044e2e545798bbb1a6a2f8a029c04307ba0fcc595807d1631005e296852f0ef614ac0298bd5174e1ab45e8867f179e005c5c982f9010e42ac43d401780a614ac01484db09da2f545798bb700c208dc3d3801680c3014c2958ba70d5a2f4413286df0cf214bc29680610ef1014e296852b09da14bc01f801900a6018c02c8305171e294434780cd00f6037a031c0530a562ebc132852d09da14bc014803f0ef601641828b8f15e62e940318af700d70fcc0c44063877e220c589822701062a8a030c7210a5601b4921806880a70bfc02c401180a601840088bd280c30bf417f8b8480a3018c030404b8982301a024c4c9180d00ee01d8c06808301046034047857a03c2022c3a9011d00160028044804300840864035806a012a001c59f0d320e2c347859502223652000c00510da136400484c50d9201d4000875701fe011c3a180030091005632780148073014400c804a806300c4002806b055600e204dc03f1ea102662778094812f13b404ac01d10d9023e2178adb035203ca01ac24f0069017e047805e8013002402f4017802e3952048c20f00bd02362d8805e8107005c121407d813e017a03dc01721b101de7b1805e80eb4b1402f4071a44e017a036d0c300bd001e02f8017000d01ae761805e80d3384402f4067a0ba017a032c1bf00bd018600b80f680bb02ec02f405b8186017a02cc01719a5015e00b8d5c80a3005c6a7404f802e357a025c0170095012600b84588087005c16a404181a2017a01fc0d500bd00e6060805e806f02f402f40318382017a016c0b700bd00a6065805e8043145c02f401d8a26017a00dc05b00bd0066050805e802f005c322801c802f017c00e887700be005c00e807d0069005e365801b003a005c01480210111005e02f82e7097e00740698019002d00a602f82e701a6491a010c01b003a12fc1d48029255e1c8476a80208037006401f805f00360074000883b0072117c0678c07005a16b40188089057e0574046806f028a041c1738e9b1ace1e4437d86511032388c2d5807b143e4134359856d10aa2234365870f176500c602f801d0896034c1738b07051e0a7472280c10176138402b8050805b0074000806c803b0074040400f82ae003a013cd210936349a00ec6cd0039006e00d86cd00be009c00d80d71d81009e00d8027003b017c06b8513250a14ec26d805f01ae144c00c82e71b5a030400e8057245e0ad2013c6cd0037006c03040178c7213c42b090a908f619743318013002e3b4405f92251cea178c2708ad6804b00ac035401f8ac213c47c540198032020200dce1500bd0066366805f01ae21d402f80d70a26006c00c801e804735a46288c6c803f017c06b8513012e1314859401b80be015c0de80bc8033017c06b851305d606fc060400f801e3cc2008c2fb1715002628881c50eb6483a001c35f070e3472000c05f0032009400481b90c66399428c81d30bde15ec93580370b0a160c87d80c70002000c00887131126223444a8897104a1f8c4318de701062dac5498023000e01dc0328b51234a1a245b98027159e2d9c00d838316ba360c5ab82d507520f6c00f401b80360da2011c019006e16140dc80010c6617bc0e985191cca0024012857b24d6160c00180110e262254431808315262dac44b8de711262094003807700ca2d448d28023004f115452d810a804718cc0dc81d3159e2d9c73e877b0eae2be41d483df003f10cc2008b60802317bc28c81b91cca18cc0048025003215ec93580370b0a160c000800321f6031c0e98b77152e020c43088670fca208c6f380431c8e2b3c5b4801105460e0c5af801f1cfa1dec3ab87030bc21d3c1d483df086610045b1401f83a61a245bc8d8316b20b5400f83db16f603145b1401196de2d4c032800700ed000e0e9836b0006020c430888f00222a5c021837b06ee391c1518b8680230df483e90430e1e0dfc1bc8a950dda2a2c5468a8f1c322a62001ca9306fe2dda000c1b90c66146400c80370b0a15ec0e985ef00020dac1a9835500ce1f0443380830006110c712400380062f641bf8aa680070ddc1bc8ab08003008c0dc86330a32006401b858521f6031c2bd926b004a002473281d30bde0004389888b112a225c3dd88631bce020c0208003154e10148118437075200b40088030800715ec2c185190bde041403380030826102c202813917522f6c5e18195016a18140134001804606e43198519003200dc2c2857b0012074c2f780011762) (ReplayFast.packedGroup 4 0x344c012c069011a01941c38f42801b0014006811d03d2062c02d8b1d043900860408017013632f400fc081000a009430d855302023a9a00ec081006612b400f843f0892008200cc01119cd005e62080990101004600c8080801b00740404005810200a4214801701321b24016863f1ea2025404280110ef61c84002800d20160874034400d800e00a400b8099005a10a40428f51012a004431f86c90ef60014262801903a6003403f80f90a8e16747a1836506ba285a006c029002e02640168429010a3d4404a80110c7e1b243bd80050e42131401384db0032074c879859521a6044437390e1249201346c6911c800b025426c84c51ea218fc364801903a601d43ad80050062193c006855321e6438403c8a16801b00bc0e98475102e1e6c0064031800e131400c800300fe07da016c01919cd00a665e809b0101009e003874f1b8a065a00fc06d0aee18fc364802d2019005e0208f508027027473d400d8026009c7ff800c8027001c009400d801a3192009cd73093635a2003c0070032005c02a80070ac213c425f847b002618dc2cf90a90cba01cc10081f3040600dc02f805c800f001c00f84ed00dd007e04a806e802f025c00f8017000e074c0378fa100a1007e0038039006201dc03780a3097e15842788481002e074c31b80290b2a)) (q (ReplayFast.packedGroup 3 0x3ae440a80148003020400380190136005c0028d271ae6059431f86c9012a136400f8d75001200042a987db0c9e00c2000c0070102001400b809b1a4e35cc04a84d9003e35d400484c50c7e0004364805921e61654001811d0aea193c7ee800b1a81001600e8007010200cc66f80170032026c52f8075095a006c002804f1a5a35f4823863f0d923d443cc87970fbe1f1c00690f30aa61f6c327869904e6011402382d7004a3452002c08100220014003803319be005c00c809b14be01d4256801b0056024c01080571a562b6c823863f0d923d443cc87970fbe1f1c00690f30aa6008c327869904e603bc022800f05ae) (ReplayFast.packedGroup 1 0x232000402080808003001c00b8001003233d4040809b0056004c07282730f2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27998 : (runProg 6 (evenMask 217) (s27998,get4 s27998 0) p27998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h10 h38 h54 h55 h74 h85 h108 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6221 u10 10) u54 54) u74 74) u118 118)
  have u89 := (R (R (R (R Z6222 u10 10) u54 54) u74 74) u118 118)
  have u59 := (R (R (R (R Z6223 u10 10) u54 54) u74 74) u118 118)
  have u123 := (R (R (R (R Z6224 u10 10) u54 54) u74 74) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s27998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z814,(R Z4684 u124 124),Z814,Z814⟩,⟨(R u27 Z1554 27),(R (R Z6754 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2408⟩,⟨⟨Z188,Z3833,Z188,Z188⟩,⟨Z1006,(R Z4890 u8 8),Z1006,Z1006⟩,⟨Z1763,Z7074,Z1763,Z1763⟩,(R u116 Z2679 116)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,⟨Z1212,(R Z5112 u124 124),Z1212,Z1212⟩,⟨(R u37 Z1962 37),(R (R Z7340 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z718 u74 74),Z4396,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1421 91),Z5341,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2250 108),Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z866 65),(R Z4760 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),Z6857,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u116 Z1035 116),(R Z4963 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z7160 u54 54) u118 118),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z582,Z4192,Z582,Z582⟩,⟨Z1237,(R Z5162 u124 124),Z1237,Z1237⟩,⟨(R Z2032 u38 38),(R (R Z7450 u54 54) u118 118),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z744,Z4468,Z744,Z744⟩,⟨(R u85 Z1487 85),Z5492,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2276,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z918,(R Z4807 u8 8),Z918,Z918⟩,⟨(R u128 Z1641 128),(R (R (R (R Z6914 u10 10) u54 54) u74 74) u118 118),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u108 Z2479 108)⟩,⟨⟨(R Z350 u69 69),(R Z3988 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1122 85),Z5065,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u108 Z1859 108),(R (R Z7206 u10 10) u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u55 Z2831 55)⟩,⟨⟨Z640,Z4256,Z640,Z640⟩,⟨(R Z1329 u25 25),(R Z5187 u124 124),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2063,(R (R Z7536 u54 54) u118 118),Z2063,Z2063⟩,(R u128 Z3187 128)⟩,⟨⟨Z765,Z4532,Z765,Z765⟩,⟨Z1513,Z5653,Z1513,Z1513⟩,(R u101 Z2320 101),Z3467⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,⟨(R u91 Z967 91),(R Z4862 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6989 u54 54) u118 118),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2577⟩,⟨⟨Z394,(R (R Z4040 u8 8) u124 124),Z394,Z394⟩,⟨(R Z1169 u21 21),Z5087,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1896 101),(R (R Z7248 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z681,Z4324,Z681,Z681⟩,⟨(R u91 Z1381 91),Z5251,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2154 108),(R (R Z7694 u54 54) u118 118),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3293 128)⟩,⟨⟨Z789,Z4600,Z789,Z789⟩,⟨Z1537,(R Z5771 u124 124),Z1537,Z1537⟩,Z2374,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,Z4704,Z819,Z819⟩,⟨(R u27 Z1564 27),(R (R Z6776 u54 54) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2427⟩,⟨⟨Z192,Z3854,Z192,Z192⟩,⟨Z1016,(R (R Z4901 u8 8) u124 124),Z1016,Z1016⟩,⟨Z1788,Z7113,Z1788,Z1788⟩,(R u116 Z2686 116)⟩,⟨⟨(R u27 Z528 27),Z4136,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1222 u8 8),Z5129,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R (R Z7359 u54 54) u118 118),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z723 u74 74),(R Z4412 u124 124),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1426 91),Z5375,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2256 108),Z3351⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨Z884,(R (R Z4765 u8 8) u124 124),Z884,Z884⟩,⟨Z1606,(R (R Z6875 u54 54) u118 118),Z1606,Z1606⟩,(R u108 Z2462 108)⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R u85 Z1079 85),(R Z5009 u124 124),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u116 Z1847 116),(R (R Z7177 u10 10) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u55 Z2810 55)⟩,⟨⟨Z596,Z4208,Z596,Z596⟩,⟨Z1241,Z5171,Z1241,Z1241⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7465 u54 54) u118 118),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z748,Z4484,Z748,Z748⟩,⟨Z1500,Z5535,Z1500,Z1500⟩,(R u37 Z2285 37),Z3403⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,(R Z4819 u8 8),Z927,Z927⟩,⟨(R u128 Z1645 128),Z6926,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2516 121)⟩,⟨⟨Z382,(R Z4004 u8 8),Z382,Z382⟩,⟨(R u85 Z1127 85),(R Z5070 u124 124),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u116 Z1863 116),(R (R Z7228 u10 10) u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z656,Z4272,Z656,Z656⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5191 u124 124),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u121 Z2096 121),(R (R Z7640 u54 54) u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u128 Z3197 128)⟩,⟨⟨Z772,Z4548,Z772,Z772⟩,⟨Z1518,(R Z5677 u124 124),Z1518,Z1518⟩,Z2332,Z3475⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3775,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z977 91),(R Z4866 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7006 u54 54) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2587⟩,⟨⟨Z398,Z4056,Z398,Z398⟩,⟨Z1180,Z5095,Z1180,Z1180⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7257 u10 10) u74 74),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z691,Z4340,Z691,Z691⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5265 u124 124),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2168 u74 74),(R (R Z7756 u54 54) u118 118),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z798 u8 8),Z4620,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1541,(R Z5847 u124 124),Z1541,Z1541⟩,Z2379,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z823,(R Z4724 u124 124),Z823,Z823⟩,⟨(R u27 Z1571 27),Z6819,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2432⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3861,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1025 116),Z4927,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1814,Z7131,Z1814,Z1814⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R u91 Z548 91),Z4152,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1227 u8 8),(R Z5135 u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z1986 101),(R (R Z7374 u54 54) u118 118),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z728,Z4432,Z728,Z728⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z5440 u124 124),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u108 Z2264 108),Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z896,(R Z4772 u8 8),Z896,Z896⟩,⟨(R Z1628 u64 64),(R (R Z6902 u10 10) u74 74),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u108 Z2468 108)⟩,⟨⟨(R Z323 u8 8),Z3885,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5039 u124 124),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1851,(R (R Z7190 u10 10) u74 74),Z1851,Z1851⟩,(R u55 Z2816 55)⟩,⟨⟨(R u108 Z609 108),Z4224,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1247,(R Z5175 u124 124),Z1247,Z1247⟩,⟨Z2055,Z7503,Z2055,Z2055⟩,Z3155⟩,⟨⟨Z754,Z4500,Z754,Z754⟩,⟨Z1504,(R Z5569 u124 124),Z1504,Z1504⟩,(R u37 Z2296 37),Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R Z4842 u8 8),Z932,Z932⟩,⟨Z1649,Z6941,Z1649,Z1649⟩,Z2551⟩,⟨⟨Z386,(R Z4016 u8 8),Z386,Z386⟩,⟨Z1135,Z5074,Z1135,Z1135⟩,⟨(R u37 Z1885 37),(R (R Z7233 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R Z669 u69 69),Z4288,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5201,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2112,Z7652,Z2112,Z2112⟩,Z3211⟩,⟨⟨Z776,Z4564,Z776,Z776⟩,⟨Z1527,Z5712,Z1527,Z1527⟩,Z2345,Z3509⟩⟩,⟨⟨⟨Z172,Z3784,Z172,Z172⟩,⟨Z985,(R (R Z4873 u8 8) u124 124),Z985,Z985⟩,⟨(R Z1735 u38 38),(R (R Z7038 u10 10) u74 74),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u55 Z2613 55)⟩,⟨⟨Z402,Z4080,Z402,Z402⟩,⟨(R Z1199 u119 119),Z5100,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1936 101),(R (R Z7267 u10 10) u74 74),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z701,(R Z4360 u124 124),Z701,Z701⟩,⟨(R u27 Z1397 27),(R Z5282 u124 124),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z7782,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u128 Z3310 128)⟩,⟨⟨(R Z803 u8 8),Z4644,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,(R (R Z6731 u10 10) u74 74),Z1545,Z1545⟩,Z2388,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z828,(R Z4754 u8 8),Z828,Z828⟩,⟨(R u91 Z1585 91),(R (R Z6826 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2437⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3866,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1030 116),Z4935,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1819,(R (R Z7142 u54 54) u118 118),Z1819,Z1819⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨(R u91 Z558 91),Z4176,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5153,Z1232,Z1232⟩,⟨(R u101 Z1999 101),Z7425,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z733,Z4452,Z733,Z733⟩,⟨(R u85 Z1475 85),Z5479,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R u108 Z2272 108) u124 124),Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R Z4789 u8 8),Z906,Z906⟩,⟨(R Z1632 u64 64),(R (R Z6908 u10 10) u74 74),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u108 Z2474 108)⟩,⟨⟨Z346,Z3934,Z346,Z346⟩,⟨Z1106,Z5060,Z1106,Z1106⟩,⟨(R u108 Z1855 108),(R (R Z7196 u10 10) u74 74),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u55 Z2825 55)⟩,⟨⟨Z618,Z4240,Z618,Z618⟩,⟨Z1251,Z5179,Z1251,Z1251⟩,⟨Z2059,Z7523,Z2059,Z2059⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z759,Z4516,Z759,Z759⟩,⟨Z1509,Z5602,Z1509,Z1509⟩,(R u101 Z2311 101),Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3754,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z4847 u8 8),Z936,Z936⟩,⟨Z1653,Z6974,Z1653,Z1653⟩,(R Z2565 u52 52)⟩,⟨⟨Z390,(R Z4032 u8 8),Z390,Z390⟩,⟨(R u55 Z1157 55),Z5082,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1891 101),(R (R Z7240 u10 10) u74 74),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2926 57)⟩,⟨⟨Z674,Z4308,Z674,Z674⟩,⟨(R u27 Z1372 27),(R Z5219 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2138 u44 44),Z7661,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 Z3241 128)⟩,⟨⟨Z781,(R Z4580 u124 124),Z781,Z781⟩,⟨Z1532,(R Z5735 u124 124),Z1532,Z1532⟩,(R Z2353 u38 38),Z3536⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,⟨Z995,(R Z4879 u8 8),Z995,Z995⟩,⟨Z1759,(R (R (R (R Z7050 u10 10) u54 54) u74 74) u118 118),Z1759,Z1759⟩,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨Z1205,Z5106,Z1205,Z1205⟩,⟨Z1958,Z7296,Z1958,Z1958⟩,(R u57 Z2953 57)⟩,⟨⟨Z711,Z4376,Z711,Z711⟩,⟨(R u27 Z1401 27),(R Z5300 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2201 108),(R (R Z7805 u54 54) u118 118),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z808,(R Z4664 u124 124),Z808,Z808⟩,⟨Z1549,Z6743,Z1549,Z1549⟩,Z2401,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z815,Z4688,Z815,Z815⟩,⟨(R u27 Z1558 27),(R (R Z6756 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2418⟩,⟨⟨Z189,Z3835,Z189,Z189⟩,⟨(R Z1011 u52 52),(R (R Z4891 u8 8) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1765,(R (R Z7079 u54 54) u118 118),Z1765,Z1765⟩,(R u116 Z2680 116)⟩,⟨⟨(R u27 Z515 27),Z4124,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1214,Z5113,Z1214,Z1214⟩,⟨(R u37 Z1969 37),Z7344,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z719 u74 74),Z4400,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1422 91),Z5354,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u108 Z2251 108),Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4761 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z6860 u54 54) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1036,Z4969,Z1036,Z1036⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z7164 u54 54) u118 118),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4196,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1238,Z5163,Z1238,Z1238⟩,⟨(R (R Z2033 u8 8) u38 38),Z7453,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z745,Z4472,Z745,Z745⟩,⟨(R u85 Z1488 85),Z5493,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u37 Z2278 37),Z3386⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3715,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z920,(R (R Z4810 u8 8) u124 124),Z920,Z920⟩,⟨(R u128 Z1642 128),Z6917,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u128 (R u108 Z2480 108) 128)⟩,⟨⟨(R Z352 u69 69),(R Z3992 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1123 85),Z5066,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u116 Z1860 116),(R (R Z7207 u10 10) u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2859⟩,⟨⟨Z642,Z4260,Z642,Z642⟩,⟨(R (R Z1330 u10 10) u25 25),Z5188,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u57 Z2067 57),(R (R Z7543 u54 54) u118 118),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u128 Z3188 128)⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨Z1515,Z5656,Z1515,Z1515⟩,(R u101 Z2322 101),Z3469⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u91 Z970 91),(R Z4863 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6993,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2581 116)⟩,⟨⟨Z395,(R Z4044 u8 8),Z395,Z395⟩,⟨(R u85 Z1175 85),Z5088,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1898 101),(R (R Z7249 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z685,Z4328,Z685,Z685⟩,⟨(R u91 Z1387 91),(R Z5255 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2155 108),Z7699,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z790,Z4604,Z790,Z790⟩,⟨Z1538,(R Z5783 u124 124),Z1538,Z1538⟩,Z2376,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z820,Z4708,Z820,Z820⟩,⟨(R u27 Z1565 27),(R (R Z6790 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2429⟩,⟨⟨Z193,Z3858,Z193,Z193⟩,⟨Z1018,Z4921,Z1018,Z1018⟩,⟨Z1791,(R (R Z7115 u54 54) u118 118),Z1791,Z1791⟩,(R u116 Z2689 116)⟩,⟨⟨(R u27 Z529 27),Z4140,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1224 u8 8),Z5131,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 Z1973 37),Z7364,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5378,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u108 Z2258 108),Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z887,(R Z4766 u8 8),Z887,Z887⟩,⟨Z1608,(R (R Z6884 u10 10) u74 74),Z1608,Z1608⟩,Z2463⟩,⟨⟨Z317,Z3881,Z317,Z317⟩,⟨(R u85 Z1083 85),Z5014,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1848,(R (R Z7178 u10 10) u74 74),Z1848,Z1848⟩,(R u55 Z2811 55)⟩,⟨⟨(R u108 Z598 108),Z4212,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1243,Z5172,Z1243,Z1243⟩,⟨Z2050,(R (R Z7476 u54 54) u118 118),Z2050,Z2050⟩,(R u121 Z3143 121)⟩,⟨⟨Z749,Z4488,Z749,Z749⟩,⟨Z1501,(R Z5539 u124 124),Z1501,Z1501⟩,(R u37 Z2290 37),Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3724,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z929,(R Z4828 u8 8),Z929,Z929⟩,⟨Z1646,(R (R Z6929 u54 54) u118 118),Z1646,Z1646⟩,(R u121 Z2529 121)⟩,⟨⟨Z383,(R Z4008 u8 8),Z383,Z383⟩,⟨(R u85 Z1129 85),Z5071,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7229 u10 10) u74 74),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z665 u69 69),Z4276,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1355 u89 89),Z5192,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u121 Z2100 121),Z7644,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u128 Z3200 128)⟩,⟨⟨Z773,Z4552,Z773,Z773⟩,⟨Z1519,(R Z5690 u124 124),Z1519,Z1519⟩,Z2333,Z3491⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3776,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z979 91),(R Z4867 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,(R (R Z7013 u54 54) u118 118),Z1712,Z1712⟩,(R Z2592 u118 118)⟩,⟨⟨Z399,Z4064,Z399,Z399⟩,⟨Z1182,Z5096,Z1182,Z1182⟩,⟨(R u101 Z1932 101),(R (R Z7259 u10 10) u74 74),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2946⟩,⟨⟨(R Z694 u10 10),Z4344,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1394,Z5270,Z1394,Z1394⟩,⟨Z2170,(R (R Z7760 u54 54) u118 118),Z2170,Z2170⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z799 u8 8),Z4624,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1542,Z5848,Z1542,Z1542⟩,Z2380,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z824,(R Z4728 u124 124),Z824,Z824⟩,⟨(R u27 Z1572 27),Z6820,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2433⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z1026,Z4930,Z1026,Z1026⟩,⟨Z1815,(R (R Z7134 u54 54) u118 118),Z1815,Z1815⟩,(R u116 Z2696 116)⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1228,Z5136,Z1228,Z1228⟩,⟨(R u101 Z1988 101),(R (R Z7385 u54 54) u118 118),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z729,Z4436,Z729,Z729⟩,⟨(R Z1470 u25 25),Z5454,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u108 Z2267 108),Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z898,(R (R Z4781 u8 8) u124 124),Z898,Z898⟩,⟨(R Z1629 u64 64),(R (R Z6903 u10 10) u74 74),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u128 Z2471 128)⟩,⟨⟨(R Z324 u8 8),Z3886,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5057,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z7191 u10 10) u74 74),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u55 Z2819 55)⟩,⟨⟨(R u108 Z610 108),Z4228,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1248,Z5176,Z1248,Z1248⟩,⟨Z2056,Z7504,Z2056,Z2056⟩,Z3158⟩,⟨⟨Z755,(R Z4504 u124 124),Z755,Z755⟩,⟨Z1505,(R Z5581 u124 124),Z1505,Z1505⟩,(R u101 Z2304 101),Z3441⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R Z4843 u8 8),Z933,Z933⟩,⟨(R u128 Z1650 128),(R (R Z6943 u54 54) u118 118),(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2561⟩,⟨⟨Z387,(R Z4020 u8 8),Z387,Z387⟩,⟨Z1138,Z5078,Z1138,Z1138⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7235 u10 10) u54 54) u74 74) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z670 u69 69),Z4292,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1363 27),(R Z5205 u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2117,Z7654,Z2117,Z2117⟩,(R u55 Z3225 55)⟩,⟨⟨Z777,Z4568,Z777,Z777⟩,⟨Z1528,Z5713,Z1528,Z1528⟩,Z2348,Z3510⟩⟩,⟨⟨⟨Z176,Z3787,Z176,Z176⟩,⟨Z989,(R Z4874 u8 8),Z989,Z989⟩,⟨Z1736,(R (R Z7043 u10 10) u74 74),Z1736,Z1736⟩,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,⟨Z1201,Z5101,Z1201,Z1201⟩,⟨(R u101 Z1938 101),(R (R (R (R Z7269 u10 10) u54 54) u74 74) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨(R u27 Z1398 27),Z5292,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7784 u54 54) u118 118),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z804,Z4648,Z804,Z804⟩,⟨Z1546,Z6732,Z1546,Z1546⟩,Z2389,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z829,(R Z4756 u8 8),Z829,Z829⟩,⟨(R u91 Z1586 91),(R (R Z6836 u54 54) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2439⟩,⟨⟨(R Z272 u38 38),Z3868,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u116 Z1031 116),Z4945,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z7146,Z1822,Z1822⟩,Z2700⟩,⟨⟨Z560,(R Z4180 u124 124),Z560,Z560⟩,⟨Z1233,Z5156,Z1233,Z1233⟩,⟨Z2011,(R (R Z7431 u54 54) u118 118),Z2011,Z2011⟩,(R u57 Z3111 57)⟩,⟨⟨Z737,Z4456,Z737,Z737⟩,⟨Z1476,Z5481,Z1476,Z1476⟩,(R (R u108 Z2273 108) u124 124),Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z4797 u8 8),Z909,Z909⟩,⟨Z1634,(R (R Z6909 u10 10) u74 74),Z1634,Z1634⟩,(R u128 Z2475 128)⟩,⟨⟨(R Z347 u69 69),(R Z3976 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1107,Z5062,Z1107,Z1107⟩,⟨(R u116 Z1856 116),(R (R Z7197 u10 10) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u55 Z2827 55)⟩,⟨⟨Z619,(R Z4244 u124 124),Z619,Z619⟩,⟨Z1252,(R Z5180 u124 124),Z1252,Z1252⟩,⟨Z2060,(R (R Z7528 u54 54) u118 118),Z2060,Z2060⟩,(R Z3181 u64 64)⟩,⟨⟨Z760,Z4520,Z760,Z760⟩,⟨Z1510,Z5613,Z1510,Z1510⟩,(R u101 Z2313 101),Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),(R Z4848 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1659,(R (R Z6979 u54 54) u118 118),Z1659,Z1659⟩,(R (R Z2567 u52 52) u54 54)⟩,⟨⟨Z391,(R Z4033 u8 8),Z391,Z391⟩,⟨(R u55 Z1158 55),Z5084,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1892 101),(R (R Z7242 u10 10) u74 74),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z675,Z4312,Z675,Z675⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5221,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7664 u54 54) u118 118),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u128 Z3247 128)⟩,⟨⟨Z783,Z4584,Z783,Z783⟩,⟨Z1534,Z5737,Z1534,Z1534⟩,Z2368,Z3545⟩⟩,⟨⟨⟨Z185,Z3828,Z185,Z185⟩,⟨Z1000,(R Z4884 u8 8),Z1000,Z1000⟩,⟨Z1760,(R (R Z7065 u54 54) u118 118),Z1760,Z1760⟩,(R u116 Z2674 116)⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4108,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1206,Z5107,Z1206,Z1206⟩,⟨(R u37 Z1959 37),Z7301,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z712,Z4380,Z712,Z712⟩,⟨(R u27 Z1402 27),(R Z5310 u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2203 108),(R (R Z7809 u54 54) u118 118),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨Z1550,(R (R Z6745 u54 54) u118 118),Z1550,Z1550⟩,Z2403,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z817,Z4692,Z817,Z817⟩,⟨(R u27 Z1559 27),(R (R Z6758 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2420⟩,⟨⟨Z190,Z3839,Z190,Z190⟩,⟨(R Z1013 u52 52),(R Z4892 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1773,Z7084,Z1773,Z1773⟩,(R u116 Z2683 116)⟩,⟨⟨(R u27 Z518 27),Z4128,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1216,Z5114,Z1216,Z1216⟩,⟨(R u55 (R u37 Z1970 37) 55),Z7347,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z720 u74 74),Z4404,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1423 91),Z5363,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2253 108),Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4762 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),Z6869,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z297 u69 69),Z3877,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1070 85),Z5002,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z7173 u10 10) u74 74),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u55 Z2807 55)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4200,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1239,Z5164,Z1239,Z1239⟩,⟨(R (R Z2034 u8 8) u38 38),Z7455,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z746,Z4476,Z746,Z746⟩,⟨(R u85 Z1493 85),Z5511,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u37 Z2281 37),Z3388⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z922,(R Z4811 u8 8),Z922,Z922⟩,⟨Z1643,Z6921,Z1643,Z1643⟩,(R u128 Z2481 128)⟩,⟨⟨Z380,(R Z3996 u8 8),Z380,Z380⟩,⟨(R u85 Z1124 85),Z5067,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R (R (R Z7212 u10 10) u54 54) u74 74) u118 118),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u55 Z2869 55)⟩,⟨⟨Z647,Z4264,Z647,Z647⟩,⟨(R (R Z1331 u10 10) u25 25),Z5189,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u57 Z2074 57),(R (R Z7554 u54 54) u118 118),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3194⟩,⟨⟨Z770,Z4540,Z770,Z770⟩,⟨Z1516,(R Z5660 u124 124),Z1516,Z1516⟩,Z2329,Z3470⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u91 Z971 91),(R Z4864 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6998 u54 54) u118 118),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u116 Z2582 116)⟩,⟨⟨Z396,(R Z4048 u8 8),Z396,Z396⟩,⟨(R u85 Z1176 85),Z5090,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1899 101),(R (R Z7251 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z686,Z4332,Z686,Z686⟩,⟨(R u91 Z1388 91),Z5258,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2157 108),Z7733,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3298 128)⟩,⟨⟨Z793,(R Z4612 u124 124),Z793,Z793⟩,⟨Z1539,Z5839,Z1539,Z1539⟩,Z2377,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z821,(R Z4712 u124 124),Z821,Z821⟩,⟨(R u27 Z1566 27),Z6795,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2430⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3859,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1019 116),Z4924,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1808,Z7118,Z1808,Z1808⟩,(R u116 Z2692 116)⟩,⟨⟨(R u27 Z531 27),Z4144,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1225 u8 8),Z5132,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z7367 u54 54) u118 118),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,(R Z2998 u124 124)⟩,⟨⟨Z725,Z4424,Z725,Z725⟩,⟨(R Z1446 u124 124),(R Z5400 u124 124),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u108 Z2260 108),Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z890,(R Z4767 u8 8),Z890,Z890⟩,⟨Z1617,(R (R Z6898 u54 54) u118 118),Z1617,Z1617⟩,(R u108 Z2466 108)⟩,⟨⟨(R Z321 u8 8),Z3882,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5017,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z1849 108),(R (R Z7182 u10 10) u74 74),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u55 Z2813 55)⟩,⟨⟨(R u108 Z600 108),Z4216,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1244,Z5173,Z1244,Z1244⟩,⟨Z2052,(R (R Z7480 u54 54) u118 118),Z2052,Z2052⟩,(R u121 Z3144 121)⟩,⟨⟨Z752,Z4492,Z752,Z752⟩,⟨Z1502,Z5547,Z1502,Z1502⟩,(R u37 Z2291 37),Z3433⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z930,(R Z4839 u8 8),Z930,Z930⟩,⟨(R u128 Z1647 128),Z6935,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2537⟩,⟨⟨Z384,(R Z4009 u8 8),Z384,Z384⟩,⟨Z1132,Z5072,Z1132,Z1132⟩,⟨(R u37 Z1879 37),(R (R Z7230 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u116 Z2904 116)⟩,⟨⟨(R Z666 u69 69),Z4280,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5198,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u121 Z2102 121),Z7646,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3203⟩,⟨⟨Z774,Z4556,Z774,Z774⟩,⟨Z1520,Z5710,Z1520,Z1520⟩,Z2341,Z3495⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3780,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z980 91),(R Z4869 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1726,(R (R Z7024 u54 54) u118 118),Z1726,Z1726⟩,Z2594⟩,⟨⟨Z400,Z4068,Z400,Z400⟩,⟨(R u85 Z1186 85),Z5098,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1933 101),(R (R (R (R Z7262 u10 10) u54 54) u74 74) u118 118),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z699,Z4348,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5273,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2181,Z7771,Z2181,Z2181⟩,(R u128 Z3305 128)⟩,⟨⟨Z800,Z4628,Z800,Z800⟩,⟨Z1543,(R (R Z6714 u10 10) u74 74),Z1543,Z1543⟩,Z2381,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z826,Z4732,Z826,Z826⟩,⟨(R u91 Z1580 91),Z6823,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2434⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3863,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1027,Z4931,Z1027,Z1027⟩,⟨Z1817,Z7139,Z1817,Z1817⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨(R u91 Z554 91),Z4164,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1229,Z5137,Z1229,Z1229⟩,⟨(R u101 Z1995 101),(R (R Z7389 u54 54) u118 118),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3105⟩,⟨⟨Z731,Z4444,Z731,Z731⟩,⟨(R (R Z1472 u21 21) u25 25),Z5469,(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,(R (R u108 Z2270 108) u124 124),Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,(R Z4782 u8 8),Z901,Z901⟩,⟨(R Z1630 u64 64),(R (R Z6906 u10 10) u74 74),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u108 Z2472 108)⟩,⟨⟨Z332,Z3922,Z332,Z332⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5058,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z1853 108),(R (R Z7192 u10 10) u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u55 Z2821 55)⟩,⟨⟨(R u108 Z611 108),Z4232,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1249,Z5177,Z1249,Z1249⟩,⟨Z2057,(R (R Z7509 u54 54) u118 118),Z2057,Z2057⟩,Z3168⟩,⟨⟨Z757,Z4508,Z757,Z757⟩,⟨Z1507,Z5596,Z1507,Z1507⟩,(R u101 Z2307 101),Z3443⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3750,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R Z4845 u8 8),Z934,Z934⟩,⟨(R u128 Z1651 128),Z6951,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨Z388,(R Z4024 u8 8),Z388,Z388⟩,⟨(R Z1147 u118 118),Z5079,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1889 101),(R (R Z7238 u10 10) u74 74),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z671,Z4300,Z671,Z671⟩,⟨(R u27 Z1365 27),Z5214,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2122,Z7655,Z2122,Z2122⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z778,Z4572,Z778,Z778⟩,⟨Z1529,(R Z5714 u124 124),Z1529,Z1529⟩,(R Z2350 u38 38),Z3512⟩⟩,⟨⟨⟨Z178,Z3822,Z178,Z178⟩,⟨Z990,(R Z4876 u8 8),Z990,Z990⟩,⟨(R Z1737 u38 38),(R (R Z7045 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2623 116)⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,⟨Z1202,Z5103,Z1202,Z1202⟩,⟨(R u101 Z1940 101),(R (R (R (R Z7280 u10 10) u54 54) u74 74) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨(R u27 Z1399 27),Z5294,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2197 108),(R (R Z7788 u54 54) u118 118),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z805,Z4652,Z805,Z805⟩,⟨Z1547,Z6738,Z1547,Z1547⟩,Z2392,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z859 65),(R Z4758 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R (R Z6845 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2444⟩,⟨⟨Z287,Z3873,Z287,Z287⟩,⟨(R u116 Z1033 116),Z4953,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1825,(R (R Z7149 u54 54) u118 118),Z1825,Z1825⟩,(R u55 (R u37 Z2712 37) 55)⟩,⟨⟨Z565,Z4184,Z565,Z565⟩,⟨Z1234,Z5158,Z1234,Z1234⟩,⟨Z2016,Z7438,Z2016,Z2016⟩,(R u57 Z3112 57)⟩,⟨⟨Z739,(R Z4460 u124 124),Z739,Z739⟩,⟨(R u85 Z1481 85),Z5487,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R u108 Z2274 108) u124 124),Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z911,(R Z4801 u8 8),Z911,Z911⟩,⟨Z1635,(R (R Z6911 u10 10) u74 74),Z1635,Z1635⟩,(R u128 Z2477 128)⟩,⟨⟨(R Z348 u69 69),(R Z3980 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1109,Z5063,Z1109,Z1109⟩,⟨Z1857,(R (R (R (R Z7199 u10 10) u54 54) u74 74) u118 118),Z1857,Z1857⟩,(R u55 Z2829 55)⟩,⟨⟨Z621,Z4248,Z621,Z621⟩,⟨Z1253,Z5181,Z1253,Z1253⟩,⟨Z2061,Z7533,Z2061,Z2061⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z761,Z4524,Z761,Z761⟩,⟨Z1511,Z5634,Z1511,Z1511⟩,(R u101 Z2316 101),Z3463⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3757,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),(R Z4849 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6983,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2570 116)⟩,⟨⟨Z392,(R Z4035 u8 8),Z392,Z392⟩,⟨(R u55 Z1167 55),(R Z5085 u124 124),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1894 101),(R (R Z7243 u10 10) u74 74),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z679,Z4316,Z679,Z679⟩,⟨(R u91 Z1379 91),Z5240,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2144 108),(R (R Z7675 u54 54) u118 118),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨Z784,Z4588,Z784,Z784⟩,⟨Z1535,(R Z5751 u124 124),Z1535,Z1535⟩,Z2371,Z3546⟩⟩,⟨⟨⟨Z186,Z3829,Z186,Z186⟩,⟨Z1001,(R Z4885 u8 8),Z1001,Z1001⟩,⟨Z1761,Z7072,Z1761,Z1761⟩,(R u116 Z2676 116)⟩,⟨⟨(R u65 Z450 65),(R Z4112 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1208,Z5108,Z1208,Z1208⟩,⟨(R u37 Z1960 37),(R (R Z7304 u54 54) u118 118),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z713,Z4384,Z713,Z713⟩,⟨(R u27 Z1403 27),Z5317,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2205 108),(R (R Z7834 u54 54) u118 118),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3317⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨Z1552,(R (R Z6748 u10 10) u74 74),Z1552,Z1552⟩,Z2404,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z818,(R Z4700 u124 124),Z818,Z818⟩,⟨(R u27 Z1560 27),(R (R (R (R Z6761 u10 10) u54 54) u74 74) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2425⟩,⟨⟨Z191,Z3840,Z191,Z191⟩,⟨(R Z1014 u52 52),(R Z4894 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1787,(R (R Z7092 u54 54) u118 118),Z1787,Z1787⟩,(R u116 Z2685 116)⟩,⟨⟨(R u27 Z522 27),Z4132,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,Z5117,Z1219,Z1219⟩,⟨(R u37 Z1971 37),Z7357,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z722 u74 74),Z4408,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1425 91),(R Z5370 u124 124),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u108 Z2254 108),Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3658,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,(R Z4764 u8 8),Z883,Z883⟩,⟨(R u91 Z1598 91),(R (R Z6871 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z298 u69 69),Z3879,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1077 85),Z5005,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z1846 108),(R (R Z7176 u10 10) u74 74),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u55 Z2808 55)⟩,⟨⟨(R Z590 u44 44),Z4204,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1240,Z5165,Z1240,Z1240⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7458 u54 54) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z747,Z4480,Z747,Z747⟩,⟨(R Z1496 u89 89),Z5532,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u37 Z2284 37),Z3390⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,(R Z4816 u8 8),Z924,Z924⟩,⟨Z1644,Z6922,Z1644,Z1644⟩,(R u57 Z2490 57)⟩,⟨⟨Z381,(R Z4000 u8 8),Z381,Z381⟩,⟨(R u85 Z1126 85),Z5069,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u108 Z1862 108),(R (R Z7227 u10 10) u74 74),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z650,Z4268,Z650,Z650⟩,⟨Z1344,(R Z5190 u124 124),Z1344,Z1344⟩,⟨(R u121 Z2093 121),(R (R Z7558 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u128 Z3196 128)⟩,⟨⟨Z771,(R Z4544 u124 124),Z771,Z771⟩,⟨Z1517,Z5668,Z1517,Z1517⟩,Z2330,Z3472⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3764,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z973 91),(R (R Z4865 u8 8) u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7003,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u116 Z2583 116)⟩,⟨⟨Z397,Z4052,Z397,Z397⟩,⟨(R u85 Z1177 85),Z5093,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1901 101),(R (R (R (R Z7254 u10 10) u54 54) u74 74) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z687,Z4336,Z687,Z687⟩,⟨(R u91 Z1390 91),Z5261,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2160,(R (R Z7745 u54 54) u118 118),Z2160,Z2160⟩,(R u128 Z3299 128)⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨Z1540,(R Z5844 u124 124),Z1540,Z1540⟩,Z2378,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z822,Z4716,Z822,Z822⟩,⟨(R u27 Z1570 27),(R (R Z6803 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2431⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3860,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1022 116),Z4926,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1813,Z7119,Z1813,Z1813⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R u91 Z544 91),Z4148,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1226 u8 8),Z5134,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z1985 101),Z7371,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z726,Z4428,Z726,Z726⟩,⟨Z1447,Z5421,Z1447,Z1447⟩,(R u108 Z2262 108),Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z894,(R Z4768 u8 8),Z894,Z894⟩,⟨Z1620,(R (R Z6901 u10 10) u74 74),Z1620,Z1620⟩,(R u128 (R u108 Z2467 108) 128)⟩,⟨⟨(R Z322 u8 8),Z3883,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5038,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u116 Z1850 116),(R (R (R (R Z7185 u10 10) u54 54) u74 74) u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u55 Z2815 55)⟩,⟨⟨Z608,Z4220,Z608,Z608⟩,⟨Z1246,Z5174,Z1246,Z1246⟩,⟨Z2053,Z7502,Z2053,Z2053⟩,(R u121 Z3150 121)⟩,⟨⟨Z753,Z4496,Z753,Z753⟩,⟨Z1503,(R Z5548 u124 124),Z1503,Z1503⟩,(R u37 Z2294 37),Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,(R Z4840 u8 8),Z931,Z931⟩,⟨(R u128 Z1648 128),Z6940,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2541⟩,⟨⟨Z385,(R Z4012 u8 8),Z385,Z385⟩,⟨Z1133,Z5073,Z1133,Z1133⟩,⟨(R u37 Z1880 37),(R (R Z7232 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u128 Z2905 128)⟩,⟨⟨(R Z668 u69 69),Z4284,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5199,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u121 Z2106 121),(R (R Z7649 u54 54) u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3209 u118 118)⟩,⟨⟨Z775,Z4560,Z775,Z775⟩,⟨Z1521,Z5711,Z1521,Z1521⟩,Z2342,Z3508⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3783,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z982 91),(R Z4870 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1734 u38 38),(R (R Z7028 u54 54) u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u55 Z2606 55)⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,⟨(R u85 Z1188 85),(R Z5099 u124 124),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1935 101),(R (R Z7266 u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z700,Z4356,Z700,Z700⟩,⟨(R u27 Z1396 27),(R Z5274 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7773 u54 54) u118 118),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z801 u8 8),(R Z4640 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1544,(R (R Z6728 u54 54) u118 118),Z1544,Z1544⟩,Z2382,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z827,(R Z4751 u8 8),Z827,Z827⟩,⟨(R u91 Z1584 91),Z6824,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2435⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3864,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1028 116),(R Z4934 u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1818,Z7140,Z1818,Z1818⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨(R u91 Z557 91),Z4168,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1230,Z5138,Z1230,Z1230⟩,⟨(R u101 Z1997 101),(R (R Z7408 u54 54) u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z732,Z4448,Z732,Z732⟩,⟨(R (R Z1473 u21 21) u25 25),Z5474,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R u108 Z2271 108),Z3376⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,(R Z4787 u8 8),Z905,Z905⟩,⟨(R Z1631 u64 64),(R (R Z6907 u10 10) u74 74),(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u128 (R u108 Z2473 108) 128)⟩,⟨⟨Z334,Z3930,Z334,Z334⟩,⟨Z1095,Z5059,Z1095,Z1095⟩,⟨(R u116 Z1854 116),(R (R Z7194 u10 10) u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u55 Z2824 55)⟩,⟨⟨(R Z612 u74 74),Z4236,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1250,Z5178,Z1250,Z1250⟩,⟨Z2058,(R (R Z7519 u54 54) u118 118),Z2058,Z2058⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨Z1508,Z5598,Z1508,Z1508⟩,(R u101 Z2310 101),Z3446⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z935,(R (R Z4846 u8 8) u124 124),Z935,Z935⟩,⟨(R u128 Z1652 128),(R (R Z6956 u54 54) u118 118),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R (R Z2564 u52 52) u54 54)⟩,⟨⟨Z389,(R Z4028 u8 8),Z389,Z389⟩,⟨Z1148,Z5081,Z1148,Z1148⟩,⟨(R u101 Z1890 101),(R (R Z7239 u10 10) u74 74),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2924 57)⟩,⟨⟨Z673,(R Z4304 u124 124),Z673,Z673⟩,⟨(R u27 Z1371 27),Z5215,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2134,(R (R Z7657 u54 54) u118 118),Z2134,Z2134⟩,(R u128 Z3240 128)⟩,⟨⟨Z780,Z4576,Z780,Z780⟩,⟨Z1531,Z5715,Z1531,Z1531⟩,(R Z2351 u38 38),Z3514⟩⟩,⟨⟨⟨Z182,Z3823,Z182,Z182⟩,⟨Z992,(R Z4877 u8 8),Z992,Z992⟩,⟨Z1756,(R (R Z7047 u10 10) u74 74),Z1756,Z1756⟩,(R u116 Z2630 116)⟩,⟨⟨Z405,Z4096,Z405,Z405⟩,⟨Z1203,Z5105,Z1203,Z1203⟩,⟨(R Z1957 u118 118),(R (R (R (R Z7284 u10 10) u54 54) u74 74) u118 118),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R u57 Z2952 57)⟩,⟨⟨Z707,Z4372,Z707,Z707⟩,⟨(R u27 Z1400 27),(R Z5295 u124 124),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2198 108),Z7803,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z806,Z4656,Z806,Z806⟩,⟨Z1548,Z6742,Z1548,Z1548⟩,Z2395,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4759 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1591 91),(R (R Z6853 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2450⟩,⟨⟨(R Z294 u69 69),Z3874,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u116 Z1034 116),Z4959,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1831,Z7158,Z1831,Z1831⟩,(R u55 (R u37 Z2714 37) 55)⟩,⟨⟨Z570,Z4188,Z570,Z570⟩,⟨Z1235,Z5159,Z1235,Z1235⟩,⟨Z2028,(R (R Z7441 u54 54) u118 118),Z2028,Z2028⟩,(R u57 Z3118 57)⟩,⟨⟨Z742,Z4464,Z742,Z742⟩,⟨(R u85 Z1482 85),(R Z5491 u124 124),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R (R u108 Z2275 108) u124 124),Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z914,(R Z4802 u8 8),Z914,Z914⟩,⟨(R u128 Z1636 128),(R (R Z6912 u10 10) u74 74),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u128 (R u108 Z2478 108) 128)⟩,⟨⟨(R Z349 u69 69),(R Z3984 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1112,Z5064,Z1112,Z1112⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z7205 u10 10) u74 74),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u55 Z2830 55)⟩,⟨⟨Z639,Z4252,Z639,Z639⟩,⟨Z1307,Z5182,Z1307,Z1307⟩,⟨Z2062,Z7534,Z2062,Z2062⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z764,Z4528,Z764,Z764⟩,⟨Z1512,(R Z5635 u124 124),Z1512,Z1512⟩,(R u101 Z2317 101),Z3465⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),(R Z4861 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6986,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2571 116)⟩,⟨⟨Z393,(R Z4036 u8 8),Z393,Z393⟩,⟨(R u55 Z1168 55),Z5086,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1895 101),(R (R (R (R Z7245 u10 10) u54 54) u74 74) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z680,Z4320,Z680,Z680⟩,⟨(R u91 Z1380 91),(R Z5244 u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),(R (R Z7679 u54 54) u118 118),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3292 128)⟩,⟨⟨Z787,Z4596,Z787,Z787⟩,⟨Z1536,Z5770,Z1536,Z1536⟩,Z2373,Z3550⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,⟨Z1003,(R Z4887 u8 8),Z1003,Z1003⟩,⟨Z1762,Z7073,Z1762,Z1762⟩,(R u116 Z2677 116)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4116,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1210,Z5109,Z1210,Z1210⟩,⟨(R u55 (R u37 Z1961 37) 55),(R (R Z7317 u54 54) u118 118),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,(R u57 Z2956 57)⟩,⟨⟨Z717,Z4388,Z717,Z717⟩,⟨(R u27 Z1404 27),Z5330,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2222 u123 123),Z3319⟩,⟨⟨Z812,Z4676,Z812,Z812⟩,⟨Z1553,(R (R Z6752 u10 10) u74 74),Z1553,Z1553⟩,Z2406,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27998 ok27998)
