import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s13208 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040845519) (lf 3219847) (lf 846754799298052110)) (node (lf 14429708439) (lf 6510338129) (lf 9150593984532266614870) (lf 936830093601931284)) (node (lf 4093992997) (lf 70926084186161) (lf 114361222430762) (lf 7674737335355692335136)) (node (lf 4362575931) (lf 9482770506747171700928) (lf 8117288043145546956808) (lf 7674737344151785357360))) (node (node (lf 9597689991) (lf 6376054855) (lf 6641611576436974796824) (lf 792711606990929934)) (node (lf 1319067) (lf 1153045214564941984) (lf 806229004821676040) (lf 84669643391002)) (node (lf 1071961176731410574) (lf 991351) (lf 1112510066856788028) (lf 936845484885409828)) (node (lf 17114325167) (lf 3162395) (lf 999873890375516168) (lf 7674737350748855124028))) (node (node (lf 9961593105863866925062) (lf 14832853203) (lf 7084306415907579953182) (lf 1071934784022609934)) (node (lf 52229017165839) (lf 8255283307) (lf 1112497969141694478) (lf 9445624763136495632410)) (node (lf 33538661720085) (lf 2072701) (lf 8117206978352254140424) (lf 114356457701412)) (node (lf 117661570228358) (lf 3440961) (lf 8117459179931387346952) (lf 999907976175927366))) (node (node (lf 7748434236364146507923) (lf 105785658228184424664186958) (lf 9298023803242437673012) (lf 81371108556820)) (node (lf 15100813465) (lf 140203907735787) (lf 98417028399136) (lf 87968178274336)) (node (lf 1368215) (lf 140204578824415) (lf 693629112224530440) (lf 103361341259818)) (node (lf 1695823) (lf 3342685) (lf 6493920524759159963662) (lf 1695823)))) (node (node (node (lf 155659) (lf 1513271053890756686) (lf 1080947480969371672) (lf 999877188910350350)) (node (lf 1677893641) (lf 6510321745) (lf 9372026976508780085344) (lf 999880488385232916)) (node (lf 7315267621) (lf 16175194289) (lf 891811144321777712) (lf 8781587015776552484896)) (node (lf 8389107771) (lf 3178761) (lf 74769609555976) (lf 8781541988576371720240))) (node (node (lf 13355901063) (lf 1108007568553951382) (lf 8264952076524132401176) (lf 8781496933888400261134)) (node (lf 1810587) (lf 16040911047) (lf 98415417835528) (lf 7674638252865355120666)) (node (lf 35737416622121) (lf 2089207) (lf 135803645558864) (lf 1153018270220419108)) (node (lf 35738221944865) (lf 3178785) (lf 7674638242969750470664) (lf 936852083834486844))) (node (node (lf 1319055) (lf 14967070875) (lf 8855220868584682405918) (lf 7674566191972782178324)) (node (lf 7010483411371519295630) (lf 68727060930667) (lf 98415821029390) (lf 8781587012478017601562)) (node (lf 103366241173652) (lf 68727329366109) (lf 9445372551661757775880) (lf 1153042459476590628)) (node (lf 663623) (lf 3195211) (lf 8191291192222633558024) (lf 8781641085360360095824))) (node (node (lf 1243022085866012676) (lf 140202833862875) (lf 9298023806540972556346) (lf 7674638249566820237332)) (node (lf 11342766243) (lf 9372026984762366017710) (lf 936847139521822752) (lf 891800691847544864)) (node (lf 4362543157) (lf 70927023841401) (lf 7674539163777948139528) (lf 1071965570347876394)) (node (lf 6375989319) (lf 3342687) (lf 8781316789903305113614) (lf 6375989319)))) (node (node (node (lf 1409359877) (lf 1794259) (lf 6641539518842936737816) (lf 936826793187688462)) (node (lf 720660063086346376) (lf 70925010313249) (lf 9298276037806919712880) (lf 720660605593452570)) (node (lf 26941189349391) (lf 16174948529) (lf 1112503468981616688) (lf 9445732852826087604256)) (node (lf 8389107765) (lf 3244303) (lf 936823494652755976) (lf 8781587024572645507120))) (node (node (lf 9740061028098481635332) (lf 712729) (lf 8265105198911463276568) (lf 9445624756539425865742)) (node (lf 1548437) (lf 2040039) (lf 846775145363636232) (lf 7305757414586021543962)) (node (lf 7583834161) (lf 17249018041) (lf 5460875831733246869512) (lf 103361341259812)) (node (lf 96718788228421268019740704) (lf 3326241) (lf 8781442887394336833544) (lf 999902478617788476))) (node (node (lf 1450121) (lf 1567320846489067610) (lf 8855446048566051340318) (lf 846758097832935444)) (node (lf 1318945) (lf 69826572574827) (lf 1112497969544347668) (lf 1071941381092376602)) (node (lf 1515687) (lf 139104999932092) (lf 6493920521460625080328) (lf 891809487940616234)) (node (lf 180325276237832) (lf 3260753) (lf 990866692060708872) (lf 8781650099156684619868))) (node (node (lf 1253525) (lf 9371954918371161194702) (lf 9371954901322555981888) (lf 7674692292762348781588)) (node (lf 26940786647049) (lf 1974385) (lf 98418102239268) (lf 7305703374689027883040)) (node (lf 12416622745) (lf 70927023808609) (lf 8781343808202534502408) (lf 1071971067906097194)) (node (lf 6375989263) (lf 3285391) (lf 720654008121032718) (lf 6375989263)))) (node (node (node (lf 1006706695) (lf 1728661) (lf 8855148807692109463576) (lf 7305703364793423233038)) (node (lf 1269787) (lf 123710025212113) (lf 806222407751811080) (lf 846761396367818778)) (node (lf 61026049777679) (lf 1728691) (lf 891816092325429308) (lf 114354578341924)) (node (lf 8523341871) (lf 3178773) (lf 846751500763217928) (lf 999895881548021808))) (node (node (lf 352267) (lf 6376104027) (lf 9150593950447406153752) (lf 990869990595592206)) (node (lf 18144022454287) (lf 2039977) (lf 806225706689396750) (lf 8781496940485470027802)) (node (lf 1482931) (lf 16980599003) (lf 6493893499862860808200) (lf 990900775847247908)) (node (lf 680003) (lf 3424567) (lf 8191201120230085984264) (lf 8191291226307494019142))) (node (node (lf 1712305) (lf 1843421) (lf 7084387492795500675124) (lf 1153002877057531924)) (node (lf 10625756967207516225560) (lf 110620845065368920025317422) (lf 98416625745946) (lf 891800691847495712)) (node (lf 1466519) (lf 115457138711704186634747966) (lf 8191020976244990836744) (lf 1153018270220419114)) (node (lf 12175328519692063621130) (lf 3195229) (lf 1071931485487726600) (lf 12175328519692063621130))) (node (node (lf 10671562903) (lf 6510338141) (lf 9298276011418640646208) (lf 8191246162823429537812)) (node (lf 828759099802173576) (lf 70926084202577) (lf 12013371428) (lf 792721502595579936)) (node (lf 94905178124558541550665770) (lf 70926889590849) (lf 6493974564656153624584) (lf 130849266565162)) (node (lf 16040730831) (lf 3408249) (lf 720654012952870926) (lf 16040730831))))) (node (node (node (node (lf 155653) (lf 14966972559) (lf 3416479) (lf 891790796242845710)) (node (lf 1253401) (lf 6510338081) (lf 9150666042126304673878) (lf 8781587009179482718228)) (node (lf 7315218469) (lf 62129722499121) (lf 120958292295722) (lf 891800694397911072)) (node (lf 68723839311931) (lf 9482770506747171569856) (lf 8191075019440519381000) (lf 8117459201921619902512))) (node (node (lf 11208302727) (lf 122609976631495) (lf 9297942723055982067736) (lf 8781442890692871716878)) (node (lf 1269909) (lf 9445746397716005126304) (lf 806232303356608520) (lf 792718200034115610)) (node (lf 8781505959783715618958) (lf 1040503) (lf 103366106382396) (lf 990888681219162148)) (node (lf 17114325151) (lf 3195163) (lf 74774038790152) (lf 891816087560699964))) (node (node (lf 9961593105864873598986) (lf 16846135515) (lf 8855193846986918133790) (lf 1152999578523238414)) (node (lf 52228882915343) (lf 7315742763) (lf 936847138313863182) (lf 8117504225823265783834)) (node (lf 93091568025198314593337380) (lf 68727732019293) (lf 8190993954647226564616) (lf 1071971067906097188)) (node (lf 126457663250566) (lf 3547567) (lf 8191246156226359771144) (lf 1071965570348187718))) (node (node (lf 1220629) (lf 105784551419033653416149022) (lf 8855446060660679245876) (lf 1071938082556952596)) (node (lf 15101075617) (lf 140203907735759) (lf 98417028448288) (lf 1071944679626670112)) (node (lf 2023591) (lf 9445881521099733975230) (lf 6493947543058389352456) (lf 1071960072789655594)) (node (lf 6376005711) (lf 3162463) (lf 7305577264003856629774) (lf 6376005711)))) (node (node (node (lf 548883) (lf 16175079633) (lf 1080950779504255006) (lf 78072573624334)) (node (lf 2214797321) (lf 6510321697) (lf 9298276029010826690656) (lf 8781650059574266019860)) (node (lf 7315365937) (lf 141303419363537) (lf 891809491229130800) (lf 8191345248612301635616)) (node (lf 4362575925) (lf 3227913) (lf 792708304429416456) (lf 8117504237917893689392))) (node (node (lf 13356032135) (lf 1108003719927611542) (lf 9297969744653746339864) (lf 7674737325460087685134)) (node (lf 1319061) (lf 15503777959) (lf 792708304630841352) (lf 8191147086930162090010)) (node (lf 62125695688745) (lf 2023655) (lf 120958292426844) (lf 891816085010481188)) (node (lf 70922862567457) (lf 3211553) (lf 8117360100739585015816) (lf 8781587031169715273788))) (node (node (lf 1450127) (lf 1810525) (lf 8265006123018195828766) (lf 720657311487754260)) (node (lf 8191075032088930599054) (lf 8389533805) (lf 98416223092756) (lf 990876587665358874)) (node (lf 93696104730989123072213014) (lf 68726792364093) (lf 5682263782215928414216) (lf 122053039210532)) (node (lf 5436399625) (lf 3342667) (lf 936823496532164616) (lf 999913473734066256))) (node (node (lf 1243022086067363844) (lf 140202833862871) (lf 8855446067257749012544) (lf 8191147083631627206676)) (node (lf 11342766215) (lf 8855513644349823500462) (lf 936836691409895456) (lf 936836688792338464)) (node (lf 8120639541) (lf 70927023841393) (lf 8117261021547782684680) (lf 990906273405468714)) (node (lf 7449731143) (lf 3514795) (lf 6493947546356924235790) (lf 7449731143)))) (node (node (node (lf 2483101701) (lf 14698602707) (lf 6862900447727854010392) (lf 990869989521440782)) (node (lf 828750302635278484) (lf 6510223393) (lf 9372063014101892137072) (lf 6493974574551758274586)) (node (lf 61026184060971) (lf 111830139851395718072385586) (lf 98418102730800) (lf 1071944679627259936)) (node (lf 4362592303) (lf 3260687) (lf 990866690986508296) (lf 8191345257408394657840))) (node (node (lf 92369178402950) (lf 991329) (lf 8855401009271242670104) (lf 8117504219226196017166)) (node (lf 1810581) (lf 1892521) (lf 936847137911209992) (lf 7674692296060883664922)) (node (lf 62126769446953) (lf 140754200477880) (lf 5682236760618164142088) (lf 1071960072789655588)) (node (lf 9445602264933595480224) (lf 3375413) (lf 7305757404690416893960) (lf 1071960072790048828))) (node (node (lf 1712265) (lf 191323345494106) (lf 9150593953745941037086) (lf 891794094777729044)) (node (lf 1297071879269629976) (lf 62129856929839) (lf 936847138716516372) (lf 87963749089312)) (node (lf 1515671) (lf 140754468700348) (lf 7305577260705321746440) (lf 936845484885409834)) (node (lf 745551) (lf 3293521) (lf 8781641045777941495816) (lf 1071977664976093276))) (node (node (lf 12147957909) (lf 9371954918371161129118) (lf 9150666030031676768320) (lf 846758101054357524)) (node (lf 11879653543) (lf 70926084202605) (lf 108863664209956) (lf 7674638256163890004000)) (node (lf 12953526425) (lf 70927023808577) (lf 9445426594857286320136) (lf 1071977664975962154)) (node (lf 7449731087) (lf 3309935) (lf 720654008523685902) (lf 7449731087)))) (node (node (node (lf 1543626759) (lf 1810581) (lf 8264898033328603856920) (lf 7674638246268285353998)) (node (lf 10404224882845061103626) (lf 141302345490641) (lf 1112467182413004808) (lf 891797393312612378)) (node (lf 131404458762415) (lf 137455463973042) (lf 936852088599216188) (lf 120952453414948)) (node (lf 12953575611) (lf 3195157) (lf 891787497708011528) (lf 8781650074967428808752))) (node (node (lf 1171471) (lf 6241869851) (lf 9150666008041444212760) (lf 8781641049076476379150)) (node (lf 52229017165851) (lf 136355549855912) (lf 98415820439566) (lf 7674737332057157451802)) (node (lf 1532083) (lf 17114816747) (lf 6936615357632695353352) (lf 108858899480612)) (node (lf 811075) (lf 3522875) (lf 846751503984590856) (lf 936857581392625734))) (node (node (lf 14027202697) (lf 16980386013) (lf 8264979113515059462196) (lf 792714901499232276)) (node (lf 1297089473536073752) (lf 110621361578709332567638062) (lf 98416625795098) (lf 936836688792289312)) (node (lf 1564839) (lf 141304358985967) (lf 666607518889443336) (lf 891816085010481194)) (node (lf 1794255) (lf 3244381) (lf 1152996279988355080) (lf 1794255))) (node (node (lf 10268893319) (lf 53332690051153) (lf 9372062987713613070400) (lf 891794097328144404)) (node (lf 3288686629) (lf 70926084202545) (lf 98418102239274) (lf 8781442900588476366880)) (node (lf 855787295844221082) (lf 70926889525313) (lf 6936696422425988169736) (lf 7674692308155511570480)) (node (lf 14966972615) (lf 3449251) (lf 8781370833098833657870) (lf 14966972615))))) (node (node (node (node (lf 155655) (lf 8781650092566125265038) (lf 3383707) (lf 936826793187639310)) (node (lf 18143619751945) (lf 70925010329681) (lf 9150666047623862812768) (lf 990873289130475540)) (node (lf 7315365931) (lf 70926083956785) (lf 12013371434) (lf 8117504229121800667168)) (node (lf 4094124085) (lf 9482770506746634698944) (lf 720650714417987592) (lf 8191246178216592326704))) (node (node (lf 13355786375) (lf 122609976533143) (lf 6862999526919656341528) (lf 7674692289463813898254)) (node (lf 12684845205) (lf 1892455) (lf 1112477078017802248) (lf 936833390257455130)) (node (lf 1450033) (lf 974951) (lf 135802303381564) (lf 999895880608120868)) (node (lf 1581121) (lf 3277083) (lf 1071931485487185928) (lf 8117504244514963456060))) (node (node (lf 927837191354310790) (lf 14967070931) (lf 7084333437505344225310) (lf 8781343814799604269076)) (node (lf 52228882882575) (lf 16846282987) (lf 990890333842407438) (lf 8191291202118238208026)) (node (lf 93091568025198314593337364) (lf 70926889492573) (lf 639585921125171208) (lf 999920069864292388)) (node (lf 126458200121478) (lf 3490121) (lf 891787500258377736) (lf 1153030364848816198))) (node (node (lf 1243006692703223812) (lf 105785658228184424664121374) (lf 9298167918430513791028) (lf 1153002877057581076)) (node (lf 2885984291) (lf 140203773485287) (lf 1112485875721568288) (lf 1153009474127298592)) (node (lf 2023575) (lf 9445881518900173848766) (lf 6936669400828223897608) (lf 936857579513495594)) (node (lf 7449747535) (lf 3211615) (lf 7674512145478718750734) (lf 7449747535)))) (node (node (node (lf 77978150488493595035746308) (lf 131956429430990) (lf 1080969471201927232) (lf 1071934784022020110)) (node (lf 101715094446217) (lf 70925010313297) (lf 9372063005305799114848) (lf 1071938082557493268)) (node (lf 7315365925) (lf 17248952529) (lf 936845484885434416) (lf 990879886200242208)) (node (lf 68723839311925) (lf 3162383) (lf 846751500763168776) (lf 8191291214212866113584))) (node (node (lf 7305658333200028598407) (lf 794711) (lf 8265006119719660945432) (lf 8117459183229922230286)) (node (lf 1548449) (lf 131407143297191) (lf 806241099449761800) (lf 792718204060696602)) (node (lf 62126769446959) (lf 2023639) (lf 1153042462899437660) (lf 936852081955274788)) (node (lf 70922862469153) (lf 3244321) (lf 8191147077034557440008) (lf 990895279363031100))) (node (node (lf 1712271) (lf 1567320846489067610) (lf 8855301933377975222302) (lf 8781370836397368541204)) (node (lf 8191210140627843104910) (lf 1639378441600868458) (lf 98416223141908) (lf 999883786920116250)) (node (lf 1515699) (lf 141304224768189) (lf 666607514057605128) (lf 130849266565156)) (node (lf 581641) (lf 3178833) (lf 8781587002582412951560) (lf 1071971067906326608))) (node (node (lf 12147925139) (lf 140202833862863) (lf 9150593972437638709312) (lf 792714905525813268)) (node (lf 15503515811) (lf 9372026984762365821102) (lf 1112503467907874848) (lf 87968178323488)) (node (lf 4362543129) (lf 70927023841345) (lf 8191047997842755108872) (lf 999913472794427434)) (node (lf 5302181903) (lf 3195245) (lf 7674539167076483022862) (lf 5302181903)))) (node (node (node (lf 2483200005) (lf 14430134419) (lf 7084261376612771282968) (lf 78072573673486)) (node (lf 828750302635278472) (lf 8657838113) (lf 9372081028500401651824) (lf 7674566195271317061658)) (node (lf 61026184060943) (lf 2056403) (lf 1071953475719815216) (lf 103358119886884)) (node (lf 4362592287) (lf 3293455) (lf 74774038741000) (lf 990888682293264432))) (node (node (lf 122891) (lf 794649) (lf 9150548914451132366872) (lf 936826795067047950)) (node (lf 1810621) (lf 2040049) (lf 990890333439754248) (lf 8117414153830718210074)) (node (lf 434227) (lf 8389615675) (lf 5903597689503081414664) (lf 1153024867290284068)) (node (lf 9445602263833815416992) (lf 3391797) (lf 7674692286165279014920) (lf 1153024867290677308))) (node (node (lf 1450145) (lf 191323345518685) (lf 9298167906335885885470) (lf 936830091722522644)) (node (lf 1297089471455674392) (lf 69826572574767) (lf 98416223682580) (lf 792721498568949792)) (node (lf 1564851) (lf 2089087) (lf 7674512142180183867400) (lf 990888681219162154)) (node (lf 647179) (lf 3342673) (lf 9445723832432693313544) (lf 1071978764487721054))) (node (node (lf 1482901) (lf 9371950412022486253726) (lf 9298239982621621616704) (lf 8781496937186935144468)) (node (lf 12416589993) (lf 62129856946257) (lf 114361222430756) (lf 8117360113933724549152)) (node (lf 16711688377) (lf 70927023743041) (lf 720650709586149384) (lf 1153042459476590634)) (node (lf 14027448519) (lf 3539315) (lf 6493974567954688507918) (lf 14027448519)))) (node (node (node (lf 2617368583) (lf 14765670548) (lf 8855193843688383250456) (lf 8117360104038119899150)) (node (lf 10404368998033136959498) (lf 141302345474257) (lf 1112470480947937288) (lf 936833390257405978)) (node (lf 855780697969049742) (lf 8121131061) (lf 1112503469786923068) (lf 846773490995822628)) (node (lf 12953575599) (lf 3227925) (lf 936823494652805128) (lf 1071953475720282160))) (node (node (lf 9961448981879698046982) (lf 6376087579) (lf 9298239960631389061144) (lf 999877189850349582)) (node (lf 18144022421519) (lf 1925227) (lf 98415820488718) (lf 8191246166121964421146)) (node (lf 1466531) (lf 17114816731) (lf 7305550239107557474312) (lf 990906273405468708)) (node (lf 1630279) (lf 3350935) (lf 8781496930589865377800) (lf 8191345269503022563398))) (node (node (lf 936845490254889096) (lf 2072797) (lf 9297996781644673400884) (lf 891794094777778196)) (node (lf 15100813471) (lf 110621361578709332299202606) (lf 891811142845382682) (lf 990879885126041632)) (node (lf 1564823) (lf 141304358887647) (lf 8781316786604770230280) (lf 936852081955274794)) (node (lf 1925327) (lf 3277149) (lf 666610812592488462) (lf 1925327))) (node (node (lf 14429659287) (lf 70925010329693) (lf 9372081002112122585152) (lf 8117504222524730900500)) (node (lf 4094042155) (lf 62129856716849) (lf 103366105989162) (lf 7674692299359418548256)) (node (lf 9224227824150620029082) (lf 70926621089857) (lf 7305631303900850290696) (lf 846773494217146416)) (node (lf 16040714439) (lf 3506553) (lf 78068144439310) (lf 16040714439))))) (node (node (node (node (lf 548871) (lf 1712209) (lf 3441023) (lf 990869989521391630)) (node (lf 2214797333) (lf 53332689952801) (lf 9298240000213807661152) (lf 8781641052375011262484)) (node (lf 4094042149) (lf 16175194321) (lf 891809487940640816) (lf 936836690671697952)) (node (lf 68723570860085) (lf 3326211) (lf 8781370829800298774536) (lf 891809490490933296))) (node (node (lf 13355835527) (lf 1108007568553951430) (lf 7084360455804573614104) (lf 846754802519474190)) (node (lf 1548443) (lf 61029808136231) (lf 98415417786376) (lf 7305703371390492999706)) (node (lf 7583703087) (lf 2040055) (lf 114361222660176) (lf 1071953475719790628)) (node (lf 35738222010401) (lf 3326235) (lf 7305703361494888349704) (lf 8191291220809935880252))) (node (node (lf 1171593) (lf 16846151899) (lf 8264925058224903012382) (lf 6493974571253223391252)) (node (lf 122608365609119) (lf 16779165931) (lf 1112510063769780238) (lf 936833392136814618)) (node (lf 101167217918100) (lf 70926889361469) (lf 8781289765007005958152) (lf 120953527566372)) (node (lf 1035945575865442438) (lf 3162443) (lf 8117504215927661133832) (lf 990906274479308880))) (node (node (lf 1243022086067363858) (lf 105785658228184424395685918) (lf 8265006138411358617658) (lf 7305703368091958116372)) (node (lf 11946737827) (lf 9372026984762366017742) (lf 936836688792412192) (lf 792721498568998944)) (node (lf 9076653869361316282518) (lf 2105473) (lf 7305604282303086018568) (lf 108858899480618)) (node (lf 5436465167) (lf 3318163) (lf 666610817424326670) (lf 5436465167)))) (node (node (node (lf 10872832134) (lf 1761491) (lf 1080987063388209219) (lf 891790796242894862)) (node (lf 6789122479188201341064) (lf 53332555735073) (lf 9372081019704308629600) (lf 720660605190799386)) (node (lf 1433647) (lf 17248952497) (lf 936845487502917680) (lf 999887085454999584)) (node (lf 8389140541) (lf 3211535) (lf 891787497707962376) (lf 936845486764720176))) (node (node (lf 1122313) (lf 991319) (lf 8855301930079440338968) (lf 891790798793261070)) (node (lf 1810593) (lf 1974503) (lf 792708309194244104) (lf 8781442897289941483546)) (node (lf 4362477609) (lf 13872528070710259515448) (lf 1153057309057876060) (lf 999902477677985828)) (node (lf 96718788228421268288241712) (lf 3277089) (lf 792708308456046600) (lf 8781641074365243818044))) (node (node (lf 1319049) (lf 191321466445914) (lf 8265105202209998159902) (lf 792714901499183124)) (node (lf 8191210140627843072142) (lf 1957999) (lf 846775146168942612) (lf 8781650062872800903194)) (node (lf 1564857) (lf 140754468946140) (lf 666607514460258312) (lf 846773490995822634)) (node (lf 663561) (lf 3211601) (lf 8191345235418162102280) (lf 999920070803832924))) (node (node (lf 12147957909) (lf 140202699612375) (lf 9298167925027583557696) (lf 8781442893991406600212)) (node (lf 15503581351) (lf 9372026984762097385646) (lf 12012830756) (lf 1071944679626719264)) (node (lf 12416622761) (lf 70927023808625) (lf 693629116653715464) (lf 114356457701418)) (node (lf 7449862223) (lf 3309933) (lf 693632415188598798) (lf 7449862223)))) (node (node (node (lf 1105927) (lf 1810643) (lf 8264852997332330070040) (lf 1152999578522697742)) (node (lf 828750302635262088) (lf 70925010214945) (lf 9372081032898448162936) (lf 792718200034066458)) (node (lf 61026049810447) (lf 2056371) (lf 1071953476324278320) (lf 108856349114404)) (node (lf 4228341791) (lf 3326223) (lf 792708304429465608) (lf 8781641067768174051376))) (node (node (lf 221195) (lf 991257) (lf 8855446045267516456984) (lf 8781587005880947834894)) (node (lf 1302559) (lf 1974441) (lf 98415418376200) (lf 846761399589240858)) (node (lf 483379) (lf 16980599019) (lf 639585916695986184) (lf 936857579513495588)) (node (lf 581699) (lf 3359031) (lf 8117414143935113560072) (lf 8117504250012521594950))) (node (node (lf 1712289) (lf 15101305051) (lf 8855446057362144362542) (lf 81371108507668)) (node (lf 1297089473536073758) (lf 110621361578709332567834702) (lf 135799619026964) (lf 846764694902702112)) (node (lf 1466535) (lf 70927023726687) (lf 8117233999950018412552) (lf 1071953475719790634)) (node (lf 876635) (lf 3178845) (lf 999873891315466248) (lf 1153052355081388140))) (node (node (lf 10268893331) (lf 1843297) (lf 9372026958916594040896) (lf 7674737328758622568468)) (node (lf 12416524425) (lf 62129856946225) (lf 120958292295716) (lf 8191147090228696973344)) (node (lf 33539064422427) (lf 70926889590897) (lf 720650709988802568) (lf 122053039210538)) (node (lf 14966989007) (lf 3252619) (lf 7674566188674247294990) (lf 14966989007)))) (node (node (node (lf 4764852231) (lf 1761367) (lf 9150341748868272947224) (lf 8191147080333092323342)) (node (lf 10404369013426299748362) (lf 1013431976714698912) (lf 693629112828510216) (lf 999883785980117018)) (node (lf 1071953480082833550) (lf 8389566517) (lf 990895284127760444) (lf 891809487940616228)) (node (lf 17114341567) (lf 3326229) (lf 990866690986557448) (lf 1153018270220910640))) (node (node (lf 9961593097067773902854) (lf 14967087323) (lf 6420223629252828135454) (lf 8781650056275731136526)) (node (lf 34636831121423) (lf 7449976939) (lf 891811142040076302) (lf 891797395863027738)) (node (lf 1466515) (lf 16846250171) (lf 7674485120582419595272) (lf 999913472794427428)) (node (lf 126458200178887) (lf 3375425) (lf 9445579717244617195528) (lf 990900776921169990))) (node (node (lf 1812111379) (lf 1826911) (lf 8265006135112823734324) (lf 936830091722571796)) (node (lf 1581217) (lf 110621361574202983892762670) (lf 936847139119169562) (lf 999887084515000352)) (node (lf 2023615) (lf 141304358887615) (lf 5903651732698609958920) (lf 999902477677985834)) (node (lf 15705260238) (lf 3293533) (lf 666610812995141646) (lf 15705260238))) (node (node (lf 14429642899) (lf 53332690051105) (lf 8855446079352376918102) (lf 8191291198819703324692)) (node (lf 7315267627) (lf 70926084186193) (lf 108863664209962) (lf 846764698124124192)) (node (lf 1548349) (lf 141303956119745) (lf 7674566185375712411656) (lf 9445579739234849751088)) (node (lf 13893165199) (lf 3187075) (lf 792711602964299790) (lf 13893165199))))))
set_option maxRecDepth 524288 in
private def p13208 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x76228ec0390a391ea61eb82508f4f0e9c1f04339810a017c03283990fb61f6440a4337866e0ce40ef435983320d623d0c23f0402077a37ec39707a9003602f823b00191ace05c803e8c4b08ec0ec45b5872e0baa089c217045103963d481130096039228dc01f03da00fa089c11301461fac37e851b0f4e044c31287ab0b6a0a0c06086b3019608f43f287a1004a086c14f80710066105c15c823708a51f963f586fd050603040f8801f0442098c1f4839704f91eae3f586fd0f4b022c409451d8586076228dc6250226203428d80a30d65146e3f586fd0172044c01a851b0a3a1f943d0802503f6086c0e087a5044608ec145831b049e091c1eb81df057a0b141f981f30f551f963f586fd0172044c00f81ed007e0e3c1da821b0f4a08ec3f2480d8fd6189402e81130146014435987eb0dfa16d405c81130436022c3d2823b051603540bc824e8fdb098c10f81c08ef707f41df475d822a010a202c1f308090c861a2829104a90b8e0b583208493017c4064113822601443f6877a82270b8c124802703fe044c0e08671841e0872124c2e30fd61bf433885b5010a044c3d2851b0a3a189400c872d0f4e07ec3ae86b30492077c40c83b7041e1f7240cc62502261e9433885b505c61fac37e808500321cb43d3875d0d66205e12481fb03be025c163475d8fd61bf4042805f05162022396c0c104fe20121e4c3b5077507861dd827d072e0f82089c7eb0dfa146c28e81e10792205c012805103861dec10b82a504820c6c0ef82c5057a1d743d587a905ee044c02386250e5a02e40f9804305b20f9c1ca4817815219c42da80110fd61bf41e4808703c21acc02f821700ca0e643ed87d9101a1e9c40a8625004e07040e1822500c203b40074815803205121e4c72d05c61e8433883c9008e18921e4c05f0fd61bf4043801f03da02e401f838f07360f22101c0b907d5078633887eb0dfa078410181ff03fa07ec31287ab0f4e03040438283102616d4028877b022a0354400804290270064403420384061cb605486b284071e8433887eb0dfa017c04388130ef6080c1cc83c980ca005439642038fd61bf43ed87d9101a1e9c10183c90c49204e0e680510b6903b607680e6902308ec406827f0fb21002407c1ef070d1fa61cf83e0877709fc3f4431387760c4a406c0bb101708f404e4809847602e404e83ef01a90e2611d80b907120272403c0c10506201613e880381aa20061d7839284fb07c413e41458172051401f47ff80be019213ec0c1007d093613e824c8ffb0aac0e242fb87fe0bec01847fb841e08a23f5c7eb0eb90ffe0f983fe8fd71cb407d80550ef51fa611c824e87130e241c9803e8fbf017c04e47dd855206fa203c025001d03963f5877a801b0b0c072800d05d510061eb824e87ff006420243fb804a0ef21f9c7d904760fcc04e43f58296101a04fc7d90476027c1f9c00b070d0fae00c803e87c707fc0138044879308040fd87ab0f420f1e08a83f28337030c0cd83c3800a00fa197c02707790b8e3f487a0818f01e4063421385c6084a0cdc03703350c86190832e86b30c8c1ac409b806e026a04fc037013d027601b809c808700d40214143826a050a01ec035007900fe01a803e877b07f43ef43bb87860eea0a5c3fb029500361de800c874f0ef41d3439f877a0e7a1cbc3bd072d076620081d8878b0fac1e2438787fe0e1a1dcc3ff07c50c4e1fa831283b30f240ec4387878e07620a5c3b9029500361c3800c87e707b401a87dc867b085419e436586520d92030c13f00c1039e09e80e6844f0cb41134229865a08a2120c24304810f9e1f383f28ff30d5c16d47f7869609421ecc08b0516036a120c24106350e161a88384874710041d1417982f20f623fac29b064d1fce148825082fb04ec0be47f1875e034a1d0c3a100ca0ffc1cc47ef841e0c6a3f6c7a90fd703fc3ae47e9839a16d23f3c10b01fa1dba3f2c28b049d1f8e05d8283011603523f0c087002201923adc24f0b870ed41e7439b88020e6a249c217076d1246185820c88e7085c1df4403810e01921fcc30704190fde11a80d2873b0fdc1ce43f1810a051406983ef87420ffc1d443ed87aa0ec61de83b08797073c2e143bf83be0ede162831a83ab06a406b414583aa074c0a243af87e20eba1dac40107b108ae196822a874b03fc3ad438d839e171213ac32d065209d21c5c32d065209c21c4c3f107490d361a6831a81ef04fc09e800e811b03dc046803286c70f9c1f7433d80fe08a219ac32906c50cce10c831a864f0c3410642fb871a0ffc1c442eb87960762170c3f7071506d620083ec83630c9c19941a182a6053c064419b847a030c04e40df81be06ca0a2c05f01390336066814482f70c1418082fb0f99056e0d082ea828b04d40a24149827205220a3c13b02b503360a383f88197032c0ae80cc82f310041d5415b833605ea0a3c403076904de09c814682430cd409b8178823f047c0ad812080fb0cb403e820f0451064e0c981b102960edc1df4097862a0872048c09702a602420d9c1b5029e06ca137c47309220db424940c7812a031c0b34213865a0b840ef821304de0cf4114815d06c50f761f883dc848b091418d4405822a010601a80408767052c1d983b7880a0eda3efc2a903851f7600f80408fb70ffc1c647d987fe0e8207ac025038503ce07a80f302cd) (ReplayFast.packedGroup 6 0x1f6c1e283c303f61adc0e080a30ce10fbe0e785bb07e210440f283ee8823100437f81cf0b760fc441b82fd07dd100602781cf0b750ff63ed816687e307243d143ef87f61eca1f5c1f1006a1f6c1c3800704f90f7614d83c483d706dc0f541d9817207643ae4215879e08541e643d1835a16fa1e2c7b10e5e040c3af437f83e61d72089c7f1072500a6014811286fb06fc1bdc8190ff50dbe1b8826f06d70dc41bd436986d609bc1b8836886d70dbc1ba836b08f10dee1bd849686e30df41b9837086d30dbc1b4847486e30de424a431786d20dc423742c9878a0ff2136c283106509a605d873507de0922128c0c104f608e412783d707c20f743ed83b107a2010c06b812d105508561d187db0785076640087348397124c3d04177853612420bac2fd03ca08220b3c0b90a3505160ba837f036104fe136826903bd04f6148885480ff085403f8060813b0e8c04e409b827a04fc1f840998132013c010408f847e077a010c09b011e02d40a280fb0a06023c0a280fb013602c405380f7002e059c01084db097a079c266805f0712138a0b3c08f028a03ec07b8125040e01742548027039613fa0a2c09b0162029c05a80f709c213dc26c84cb051e08ec127801707ae1f6c3ec81450976008401384a7039613ca04dc1670136101c0e485188137059c258808f01ee0494103809b00b9059e047816701fa14120b3c10b011d026e0138804811f12b44128831011e0c6418b809b080e072425f409b90ba023e04d808f02ce05dc28441678136023c0b3817781460c6410e4167880e137204dc08f0152073c02884a0811f023c028809a82730ed40f38035051e08ec41b81d90592094204dc1e7039e12d4147823b10b6100204cc1cf096d023e0aa8159013203240ab814d011e02cc0b3817100a212da047c09b016a023c05984cc811f018c05c814d02b201440478051027604e427e810d094e021420981850821026e05a80510172079c04d817709620fac1c983af01661cd4267409b8172041425883eb071e0e8c059809b00be133a42fc3cd104d21760e7849890b71f6c3ec83c289bb072426e485982ee022c2094831895a01440e784a2904b012c256480583961462284c1cf0941101e09e813f080d12b628481cf0959142607b8025039214223f9c05f07110aae01381ff10b2070c19e82ab1061064e0c985b68c7f0ac41c045b9875203521fac1cd039215fa1f4c29705f20822187c23b0fe500e61a2830e801b00e400643a7869609520d3c1a707e9098e1248263074e0fa226bc33907ad059e26b84d502cd0f0e05c83c3104913060b08151012512fe25f84c106350d7e0f2863e866b030428d419f833e0bb2114c1f71009056e154871510320b9c0ad8229062a0cd20e2c02503890cc61ab82da861f0afc17982cc83bb0ca40ee4193847216e208dc119032503ce18781fd05520cc440c811b01e50cc618781fd05520ef415d881900560cc40b3811b82360d7c0ee4859804e07023f9c3450fe50b5e191832505ad215e14e832690ab06b406d485383c61f52428c08900c9147628e83e485df0afc177484f8696210a0f5c2bf03d60e1a426c0fb0edd212e04380da909303c439d458384f6160a3bfc2390efd0b0e16182bf0ead211e1478792908b08ec127484381b605e412a484181fe166a1d0c0850492017c1d04263817608f4131483f84fe208c0bc81d48e2308ec11c856c851b09ec146871090530a1c41447f9804e07fc0e143f383de1fe203cc0790125027e01b809e867300dc1f9417180220ce2039c17100e50cf6196833c85b30bdc16c42d585aa09920adc15b05cd20f6146820890770e741d6480f851e093a3dac00507560e6c032477f850608840f482628e6b0a4c41945bf901e16fc39a87b5021201443bf4839803209f21fcc1f907f1203e407883900b21dfa41cc73502121ed21dfc21704ae0efa3f6c1f10fd9203e0e780e483a703040f8827f0472074a402c2990419089e107822685df08e440742e9818220120eec2ef03ba0ba2006c01500190b6e0f982da8037006c00e814a8fcb07d43f241d383a6098a1cbc39707d10fc6013800e81a702e40d4808501a50d960f8836481a70fc4069880107d520de1478208906b06a41ec4833810e0352418c0e7001d011601383d3008a0f9c0eb82d685b70b6c02045c38b860942417c01b017a00fa16dc39507ce0b6a416c1f501e9074e1f48397007d02de15281be807b02e406b83ab07520e8c3ed8043007a074c002809c808b07fc1e983cd07ce0ee41328261016e087c02281c7021e0a9416e482b84f620a60f18208904f079417a8208904b08ec04e482384fe08e43fb47ed84720ee43ed827f04fa030400b87ec9043208434180590cc719bc34680ff0cc52086103882103ce011c2f44821839e15540f2855c8ffb00ac3fe47dd804e07fc0e0471583fa1f72240c15d029e02521b2c0c307d5068e0d1836480f7042c07f81090e2901ce039813680ef01ec03b800e8873079c020419b8fb21f6c0f8819a886b006401e422d845a10e42188233086910e611b8235090108b6116822f046210e240fc1e700850b8e18e82e2903b0cac19482e69037007c00c85a6903300a40e14815805a03da248c1f90921204e15f81e5070d2036181820884cf02dc10f82668fd70f0c04e47e5804a07023d5c23903c6)) (q (ReplayFast.packedGroup 6 0x1dc0678173025107fe01281fe843f011c30280fb0c2107fe19e807d0047003c01180e680f3013c033804700f209bc14280ff0ec901e603c821b03fe1cf203cc067008e089c131821f053e1edc382867d04420a0c0608087089e10c4067807884c717dc31586330bca099c14181e904c602a42f64285803e078408486da84df04243024267844218aa10fc10b016a03920ffc1030ed5071e15c822c833b0ae41b9807d056207120c6c433046e120a095c073025600ca0b1c0b903a9019e0b1818d00ce013c0ce418d80ce058c0e3804f0319071e0338163009e073c0e341d7855207f41bd8714838f03fc2d0409b81361f740c2c0970275019e0b1818500ce1e641f2872480cf1e640ce86f700ce1e4a0c2c185038e1d2c05a831e838f061408580b5078906160b18185038e1d2c07d8776838f071c08486de838f0c0c084810b0e8a18241e280a704861a7a0c2c163008e0aac0c2419d839e16b20c6c1cf0bad00a61de80290e2906160e483ca82c7058c3e5406980d21fa412941638f1a042439f413587a604d41e6410f836606ac235404583fe009c1ab81e3050a0f340b180450772043c15283e304ce071a0b1c1ff004e0be414281ef06ae0f4c1e6804507ce0ee415283f3038e075c10f413587ce0ee409a415f86ce061209dc32d0fdd04d60f782ea81d305a409a4023804603a2099c035027504760b1815f023a04ca0c3c16f0e0103be0ce80ee830b0a5c14682850e1503ae0758287108d05ae0c2816b062e122c1b6846c830b11942df4183830606340c384668307116c0c1845e81df03bc08e82ec830306041378461030a11a20b0c36906de05841b5837708f5119623b8465031611ba23bc191031e117a239c0a100b909861478582843f087c1304471839e169a226c3ab07520e8c3ed87ea86f3079c3c183790d4d112613d82390eb620aa061c0c10185091613a8244888b06b414880d686b70d841ad82a088870b340c7884a88830c1441e443f847209ec2e1882a87db0fb41e840f784ea03da1f4c04b0a750d96147816e863f042408381d884eb08041b2416586960c7c3fb40c982ca057c064827487cb02d40e143d18352212a0d5c32b063a06ac1c44335847216d419a43c38282021c0014371802a0dc2195c1a907a10916100881d048a077a115c0370c4905be115805102dd08ae195822a8767040c373432b8392077638180ff0dd105be0e781c90af904de1ed839d000504ce19581dc825b0c0c17e8712825705bc09b412982521104222812b089904a6094843f025a110a094c129026611221cbc7e5105a0acc03e837280cf014c023878d0c3e0a3c03383890162029c33586ab06eb08ec035c0b9049e1e9c3ef4067821a1c92001c06b0006019a168c6fd0825070e08681c283a708840e9427381820b420e9c01f03a508ae0e486f0810308ac040827284df063c137436b86ea0daa1c2c1f70fe900ae0fe802a82b707f40ad436b85e20daa0cfc1e507d1030e0618142833b06740cf4243851e090a1bcc215106d0d9612383e486bb08ec1e142d38206167a077c2e701de0bb2168c23903ce00d414782d50f560b4c1688043072e0992121c1e7042a08220edc21703b6090c120840706350906196832b037d05ae246848f06f211c20a9c24108e5033e0a9814f019d03360b580cc863f075c166424d84720d1412642eb86ae0fcc16e81d7054a098410f81c4855b016407281cf00a216320e1c109071102761b280c3047a017c04e838e832b1bb407d86e082871a440a1869301f61a3a015c02b055a070a0a1c14300a2157a03bc0770125050e02c81cf0d2904d609a819507660c7c0c6814281d303a4019415580be202209dc2bf03e60baa010c02108f903de1ae8384805b017c23b40218042012c0164095828210aa016c09501ee055c0ac80510059025602a80590a02025405380e5020213d204ac3ef0136130c20384b302aa05340ac813b09be032405c817109a602c404a885901c911f625484f086df0da41b7847c8943128425384f1094e1284254c513020613ea253c4a7021203fc27744a789f203ec28244a186220264250802180aa0082250c4f502061402006c1b703da003224bc715058a1fba075c6f701d61bd224ac78f092721343a0447988f212463aa81030e4511e608480ff0e3503ae13f827b0de503a607580e888ef004442844758172066c2dc445d8fb209b61d4826c87cb0b140ef43c987920b56060823903ce0a3c1c783cf07ca010c16a883688b30f841d880d48713076438e81030e9d04e606088070f6a09b201fc1e701720e2401f800b071e1f6c1e68138882703041bf4117822e0b6a074c0e9001d10460fa81de8803204c42f43f183ee08321b8c0870ffd003600f800c863b1ca43cf81030eb109be0c8818908b101b60368136819b0c7406682e2830306040c7818b08b905861b4826f06e211da0a8c15102c202521b9c02500650da61aa8368862f0dcc18b43a180220e82146c28f05190fbe01084e881330264293404583de011219dc33b03bd07660ec877d0e6203ec3b041d983b2016407243c38512093a0ecc1cf0b7601441e183f1039e16ec10b85250a4609043bd87b303ca086c33984010dfe1df402380a90c4e076435b43c387e2073c2dd87ad004a100437f8051008e1df431383ef03ce0f3c1e682510746) (q (ReplayFast.packedGroup 6 0x55e12c842882a3040c08282ac829716240868598826f02d402a85750af604342c241358042006c0e7821b01bb0374025859300aa04d42e885570b26174c2c085410526043441385b707aa029c1d8856b01721cd209ac0b10b6e04342e8412d80420372090c0b91006080a08dc1e510a5046614082930e1d006e00d80f9839e03ce2d785970206162a073c2f105f2001a022c19f05f2011205fc08b0112191a035c20705e20bfc003401b839e006c02581c90a7a039c2b3823b017e16cc02a80b102de0d940358552817f02fc2e240e78b8a029c2d980bf820a166a00dc1cf0096008400d80dd0a8e176402a8587051e02742de80a7016215c41ba855c813b04142d2401b83ca02740bf8055014e02c4144801b05ea16142a2856f017208ec22681d101a9006e14481e501ce08241e783b501e60a240f282bf04120f4c1f382d707aa0ec41e687db079e0e6c1da80bf0486127c00d854a81e70d7429940bf86ba050a04ec1e5017e0154144809d05ea03e40ec409d81ce03cc04e820881e70fa42bd82430ac9039e2a28585048615ba05fc0e70496028c16788168037079441780870e6a000c06d8321017e05a40d783c10036052c08c843881cf03cc073805502360bd42c2856f0bae0b5405c82730746002c405411b84c2079410483cf076a0984388824e81f3165408085a281cf039c079c53b0a86151417a815881cf02840f280e705ea16141e485d681cf09841258209079e0ed4073857b0326203a073c44904aa0d2c2eb40c3818604b2071c08b0379031e0a880c681c31fa442240dd81c207f412080dc81c30c24100871505520904111849705ce0d8418d40dd861203cc07c40d7908a1fa43ff40cd8e2a075c13a813a818b04dc1d3409d879e0ed40da816480cf0ce41d4404382420d241a18312803b078c00e4041831a08c4073403f822a04d200ec1e706bd001e00e802300ce1e3c02086f9000e086c336826901521ab2003c78f007e010437c87950f1e010c3c380470c4208e414381e1049e112400383d704e61fb40fe879c808707243c740418f1e013c01fc1cf0b5d0076011801d007e0aac0e4804708e100fe02382ab04a216a200ec0410046019c00e803f008617d410d85e104d202a42f54043807e010c06082810152096412e80cb08a20b2c22a40438502008411e84e502de076c10b877b0df6209c1e680a90336050a01fc6f30506186c10d8669010e02a423a86a8803b01040118043039203ac00e829f043e1e0c0ff819d013900760118041008603ac033803f053e007406281cf0a7103161fd819d0c46027617a80cc803b010402e804300820a7c0338239004603ac01a8157007e027406083fb033a145c28a801d0712031406586af08a608dc23a40c5818208e405282c30cde0fac136409d8bea00d414f822f047900fe0e4861902de141c285801d0712029c353803f000a2042021c0410046019c287850d0de61e2c30d827f0472007406080e5053e029c35480cb0336114416587a8803b07c413f8239104600741eb82bf07d50076060823910460f5c1f087db07720fac1d8827d105e010c13282c101ae00741ac8199034d01060118067013a01040e7804f015e16aa020c0670046027413180490082073c04e4041809e12ac257827b0472078c0688539006a075c2d882f502ae10044138007079a038c06e80e10fb610342058409008203140b6811a84c702740e7809d0392013c2d3409d809e0272128c1cd0f010276024861b0b5211cc05586a9013a19a211ec1cf0af108be14086f504720fec37d815785ea055a10fc1cf0b5507fe1fd879682b30d2c21f4157881e1002046c287011904b629a80bb0a6504a60f8823d089a0752088c15902ae2052046c2d102e901b608887788047019c0368023011a04a4096804f039205bc10d867b04d202a435f412d82520234011806700da078c096816f03921efc02382510c5d04b60278129811a008c03681c907190236011806700da023402783fb0252086c140819d03fe0bf4096868d04d202a436841ff84b20332094c3fb008e078c0ad829f033a033417e812d0fa6094432040cd890a04a4117807d08fd023604682ab015e0172046c06700da008c0eb808d05fa0332046c449011907462ad80870b0906f6044864a82b709ec143870c819b073c2ec408d839e1742011c06d0046056c0e480b502160e92041c0ff0e2d008e0118063816a01ea011c083009e0094036830300ce06f40ce829f090a0744031808d0046118c08580cc83a30874107822f08fd06f613d828702e7042436e408380da020c0e481cf1081020e04180af02b701b40338303089211e2094c437046e121207cc49702b501b6036849281cf08bc21d4079818220fa036c06d00f2020c056810b01c9020e155805c80f301b403c8109039a1cda03cc1090b2101de07c82ba80e707340c3406d80ce00bc03c81bd080e011c02783fb004a067403b824b04f20a7c1378083011a008c07382f70e12030441f80e5014a047c3b880cb0222111a011c07300da008a041c24b04f200941fd81bd005e04ac04b813b038a0acc1b9808301ce0bdc38480c101aa05e41dd40e7890a118c0e882c905c501de03b821b02121cf203bc077043d033e41d800280ef0fec027804703fe1ff40e282b306e601dc36d80fb0dd501de060811f01ce) (ReplayFast.packedGroup 6 0x76c0868240822706a408a8113046a00f2031c05300a20a14031826e850f03040d7428582560f9411b4113835202e4089837e84ff080c0d1821f010e0a0c23a427d8116021c29842798c9e1a5c0b8858a8483096411c81710391076e07681b502e2046a0c0c1f506f905ce18882288037006c0c081db00b21bd40b9870c83bb07343c141db8036015c0c04195839a1efa0c0c1db00aa045e11780df81ea03ec0c7401b815e077410d827d003617d42f880fb0be5006e13c827d03ea215c029801b01be065408a82bf05ee04242ba86df0dca006419840df8af20c7437c86f700320d5c17982bf022e1b9a00dc21703ea090442b82290036128418d8337067e02d406f8149030207641c481090dad09f602c827883bb09f413d805304fe07740e68585050304242ba427f8de207342bc427d80b209ee11e8119020605d213cc0b5023205d408080e484e70e5c4168299055e0fc2002c0050fcd09be002849484db00143e64269800a14a2072c00501c9099e002870884cb00142804263800a139a130c00509d5096e00284ec84b300142e54251800a1d02127c0050f750936002876e848700143e5423d800a1c1a11cc0050d0108de002878e846300143c8422f800a1e2a112c0050a21088e00287c6843f00142e44215800a197a104c0050cfd081e0028682840700142aa41ff800a19220fec0050cd107ee00285cc83cf00143e441e5800a1e320f1c0050de5076e002870483a3001435241cf800a17b20e4c0050d8d06f600286c8836b001434e41af800a1b120d3c0050d85068e0028568833f001435d419b800a1aa20ccc0050b39064e0028752831f00143b5418d800a1d920c4c0050ed905d600286ea82df0014308416d800a1dc20b4c0050f710596002867682bf001439b415b800a1eda0acc0050f01055e00285c6829700142bf4141800a16a209ac0050e7d04ae0028720823700142c84119800a1b6a087c0050e3103d6002873c81db001432a40eb800a1d0a073c00509e9033e00285e4811f001431b408d800a17da041c0050c0901fe002863280d700142614069800a18aa022c0050a7d00fe00286348073001430d401b83f6023a007c1410476017c03440058036001400781c90e76003c04681c90f0e03ec3b3400f801e07240468039021200fa01cc1c9011a1c7c012c1030ea100161fd8004801f00141fd801a800f050404380c4800b00e4046801b009e001410d8047000e00942fd86230c1a17a4314829307a205040074025800a023410d8007008a01fc33181e700d6009203fc08d000e07641c4807d81fe1d8a035c08705260504001839d075a04041e88756808b006c046804f000e00ce37d871301fe1bba012c01b009e1b8c393874d0e660a4c1f6880c801f021c0674007839202340038005001e1e1c39d8107016a0762007c0b507ca1c7c085872a800f006c002804f000e009410d812b0072076412e8259001e01f408c803308c606442434039816a0012007c21b004a07ec07a81c101da003c054807e800f0014003801b009e0f9436a801d81fe1b4a003c005016a086c003801d020a01ec32d401d8296001e03d8388800b0564003800503921efc04687830392042439c4005800e001401c816e800b023400381c9000a1e243e180ff0ed100160e4808d051e001c0f2801d0f0e18bc0ba8215079e0f3435f839b0fb6101400080050146100c33d401d83920234003801d0c3207240848602803b0a3c17a8827079e06d41da816503ca085400e403f81061c7a00ec2f50392007405381c30e5500761bc81090d35001e01f8039011a055c00e82070fa61f3c386800702d20112003c03902ae023401f801d0fa61e5438687cf040e18e420980330fb6001c1e6819e807f01ac01c808d02ae007400d82070e1e1be4389815b008e00cc17e8175004600fc2fc406b807202340ab801d003601ac3ce87d5026a011c4148641079a03043ed806d103d01ae0ab808d00d601f610380e680d7055c01c801d02360a3c046820704120f3c01983b5000e21141b382a3021e112405386cc8073013c00d401d82b2055c00e807d040e023403580eb04120f3c1da81b50066001c01c83670f2e1e4c30e86f505460d5c06084510346122201cc2070066001c01c824d0f3500e610380330072001a046c051003501f6092815902da055c00e82070066001c0af807d02121d14303808d0db905b60ab8159003a04941038033000e057c07f877300fb0d1422083cf076a0952019c01b004a0adc157803300fa07120b4c2af0ff10566023801a82af006c09bc02503f6070411180f50566087403880328037073c09b801b01fe04242c44151812e0874163821103bd04be09783d8826f073c09b41478b2a03ec2d141378b46165407d801a81f3022c07c4027804e0aaa09ac125040e0bc4182802281f30224326406186460c9416e401b803603e2013c02704361fe43ee821701da089400780a900c10116022800681bb1c5419681cb03ad006e0e7801b01ba04d410d81c900aa024402a816f0aa602d42d98149028e163a09ac1c90b810376010801b039e037409a813682970afc17a8293104e0f3c1ea81b50762110a0a3c1410526021c21480a904b610ac0c78189084e051c2124137826e02d40a480550122052c2ca855b03a207640a0829302ad052e05a81510295)))) (q (q (ReplayFast.packedGroup 6 0x11f401d80cd07f2206c15080a3017e0e241d381e107ae1e141fe86aa817f08641fc830703f2047419983b7069a0d6c077863f05cd02f600180bd0e4e040c3ab40bd807611f404b8275013f0c1c08e8332812f000c04b809f0cde00043cd409f83f211f4066821d0422077c15e809f0f0a0004333409f83da09e40e685ac812f000c04f85b10cde05c43578097014e0e2204fc47d060e033440d8245057a027c2d3871f0cce05c40e180a70d4d027e0db81ed045607342c58563014e070a009c05100250076401851a8027004c001805904b209b40e6812d049d004e02c80bd0026055c14580bf023e080c0d180e5000e046a009c12d002604b4062809f039a007204fc0a701ca027c08680ec818b02c407281cd037502fe05880e5020a066205ec00303f6079c145808b000603ac05e81bd0172116442240bd814e043407240b784ea0cca049c11d077d01ee2b681cd0d79018604380bf0aa100d607c80870ab9008e1c283c4803b0a2c0b28375033d004e0e6815a8007004c0298035000606e40a140138372000c0098585006a0a042bc4001810e1cb400080928007008c02980130076041c00180178ba20b4c2c94003803a008c01d8107043a0844107806100260a2c03d8087002e000c2e2801f078e0ba41c985d7075e0e1409e85da80070a2c0438115002607cc15f82f701fe166c00f83c705b60e3c1ca839306460ed41cd83e7075e0954001810902d6035406d82a7017a03a200bc11503e607d40df841103820ac415282af057a005c202838f072a0e4c1da83e7075e09540b582df01b604f41a08355034a0e042ed407b803a004c2ad806381fe153a030c053006a004c2d782bf002600d40f9803b020e162c2d5828b0386052c053856280470074011807b018a018c09b80b701ea037c1e38393075e0e541f3838f07360ed400f8087022a07cc14587f307a2095406a80db0006039405e8061014e0722030c2f702d60184153810901d103d612780ff031902de11c810901d901ee01a8237006a065a011c01d016e03141678115006a06e401d8063053e08741078023040a0542011c17b033a071411682af00f6008c14a845681e700ec02e40b7806a07f40f280350256005600a8093810e04e203dc4c1024605740a78092803b01ec00e8149016e03cc05180b10d96044c0ec40f380f6014c00e807b016e052400981090b2502de02980130516051c029810b057e07cc07f814b0b3202942b0407b803a052406f828b014601ec05880e480f704540d4810b007a0722012c0b9050d007600e8053002600d4079401d804a00d400e4025806a08dc14582bf03e6052c051819a803b086c117401380f600940dc80b70026007437040138026042407140b780f600940dc80b70dc2042c05886d6816f01ec01281b901f60424376407b804a00d40dc86f90daa06e401a83b3004b073404580f503e60524012811507fe004c1ca83e700f60874107812f0e8e1ce40b581f5016d04be03d821d041e022c00983ff07260ebc1c882e1072a0f9c08a81cd003207cc167812f0e7607d40a8412f839a022c0b582a5025e00c4008865303ea06fa03dc08b002600d403d84790e8d01ee045801303e60a2c090807b01461a8203dc0b100f5052601d824b02fd009601a81cd01ea0524167815103ea1c7c0128786829300d40a484910f29052601a808b03e60a2c090814901461a5a0a4c0a30d46040c356414383c6040608c8109047903d601780c5806a00ec0dc805c812b0a2c090403580b200d2032c1cd0f7900d608081b903e600d411e808b00ca025414581210146072204ac21b0445019608081b9006a08f401782390482029c072806504a206e412e823c80cb02a41114035820207cc01a808b00ca02c407280950516048408680a30369025605880e5016604140c74065820200d404a8064812f0d2c145808b018a062c42140958516092c0dc802f0122022c04a80a701ca0d2c04b814910860d440c5842a813f0a2c00381cd02bd02560f9808b0516048401781db02060742032c03b02fe010e04f80f4806b04040dc803b003600d405880e5020a05d201ac1b903fe022401780910496098c1308119012e00d40a180a701ca0d440a4834b012900d60448011057e07cc01a823b00ca040c021428587ba16fa080c059020109e60db80350669052e05c84d7108904060a58051023602c4080422b84560e3c35941bb849e04140c6414b80b206ec0dc80510236052c101811f0516068c080c0e5020206620d1c14b014e05540d1425d8516001c080824c84a70afc179834506420f7c1b182cc837700ec0bf805900a2055a0dcc057037606e20bdc2f102f6008a11ac0ff033106ee00280ad01c906e602a8237032f04ac0818192832308dc0e1812a82d70afc16c4023824a008a099c38302d501961a5825307ae0f6c1c3839d0016019204fc103031d010e15f81f3005a08ec1cc839d073e04cc04f833907b606ec0dc81970086094a0bfc01b00c6041a009c013003203c417d411f8116021c1014107846a02a4068821b01220164083811f016a0e2408481d8823f086c068809100b2041c05a8288820f0b3c08f817f029209740c8810704f20404351427987ca16bc0b8866c832309e414281150846064421042898ca21a640b8858c850b022c043854c846b02a405a80e50436) (ReplayFast.packedGroup 6 0xfbc00080dd00e500060018007002a0064018805d0002004c0d480230516042c368806d0079008e00187d3020a1dca009c0030f5e1ae40ec80b9004a16fc02985bd0f4a008a000c0a3000e005402e80610086000400180350352006400987d30516210c1a383850fad004e030810b000d00060d4800300c6010400980008083000c2e980410fa1018e34380630d19000600087d480c701e434540618062005400381d9000601f202ec0b3000e0054018804301520174001806100c61b44069868c80c7001c0188015008602a4085805c80c3000c04e85d880bb000c2de86b902e202cc33a404181160a0c060883910020362018c0b1016a006400a8003014e00c434388210c8a0a2c05c823b089a03540298034806302d40538019002a00c40fb81508063000c00a80870032001c01d80cb006201040218091082e082c20c80d507521f6c0988127086a00f42b8404380a60062020c28305161f42018c0b901821b3a009c28b010e004a00cc003002a001c13680ff02d900560038125003200c4020805d0086022c01780410062006400a80070076018419580a3016609d41a9806300de0a54237842d00ca07641a286b50a42147c05c844b0342031a037c32b011600bc2df8065051614b4297833280cb11bc216848102fa01bc0c14063800e005400c8031008600ec0928041005e018413a820b012a00ae13a809f029a044401582a900ed010e020803100320054003812500760174059806506a6014c021806307e201c415a8075045a084c099406383f202cc032835304ea097c092820b0432024c04a8161065204fc0318111076d02560d8814d013d024e2ed810b05090196185829b01ed018e09f826b05ca06fa030c30b053602cc07b405d82ee06ca021c29505161752020c0150082022c021821b03ae028c03087c10f9e0174366406183ae001c00a80190062010410d8043078a022c0fc8307041a09dc009806480bb07b404a4043802a01040458031000e0a0c06081f110720e4c1d781cd01b206a40eb80a302421ac2020c0310032001c0298041078a042c2eb4041802a00640eb80530062001c10d804103a616cc03c85c48083030414185b70252028c2b54025861e05e42224019800e049401d805d0032001c012803101ca0fec020828b0086072412780b90476058c0f6844c8087042c07240418352069c0ad80b902ce0e4c1d783f703a900c60588014804b028c00a401d8086088a00cc21b002b001c00a8019003a007c0298091004a198407d8656804b008413a8063011605dc1a783070082009418083450879009633280fb0cb1007e0fc8024803b005400e801f09aa1a2434281d3019a19ea00fc01d0032001c00a805303ae007c0e680ff0cb9007e2ab855903a6154a00ec019002a014c048803b0152032c0fc803b0052044400e808b039a134433c83bf017d0076113849d0ab2154c1df8283018208842274019802a08e40768103042900560038087002a007400f80610126014c0bb8021012e04f41d682e1028e006400881cd109200c204bc5db039a1f12049c061003e005402985d1032a14ac0664061803e001c030824c80f70334127406181f6094200fc01d002a021c003801f00a602440108061051605540098177001a16fc05386c1039a15ca030c021010e05dc020c03b022209d418383f9027601840d68301085e051402040618eea040c3a44021843a0c64066401f802a021c003801f0516055400980e5014e03fc0e8401f81fe063a00ec015000e007400f80210bae1f3c0b886cd014e076441a83ab07360f0c3a540218002075c0ca85d0803f005400e805304460004121401d802a021c003801f003a075c010828b02aa004c1e280a700f500863de81cd0b9d00760438015003e00040eb80c105061e9400e85c0803f0054043805307f6007c14180c1000200740ad401f8312040c09a4015803e07e400a8021004b08fc14c838b03961284114402183f2001c092803b00520c1c08880930419007e00a8007024a03ca00ac053002a09a404c83fb049e072c00f8087100e090a00ac0530076005411f8201015203240104015800e0fec00a80a9004a146c1c7839b00c204d41b881ae80c3009428d838f0746049412483e5036900560b4801502bd00860e580e702060992009c1a9109d00360d683451085001e001800700260034010821b0cdd008600180210b6205c405486ae8043000c0298230801b001c009847d00760034003821b002600840038097016a0182062c09307f1018601d80cb0122018407980c5018202fc14e81ab03661052062c5ad0d5605c433540bf8506030420b409383f2082c04940978152001a010c053000e004c23e82250396004c00381e507f60564010821b03f9008600f8087100d004e003801300b20144059800303f6081c0b880a90379004e003821b00a201640038013015200843d2827e8043087c1048171035d004e00380210076003611f8201015203240e540078026001c1178053000e004c2d580030f2e11f406681dc800f004c00180970462001c0f280f307f6074c0ac4007800608c4079800708fa089405b4007846e07f4001823105160fec0958159000e064c072800d017b029c0cd409780a6004c04b85af00061e7423e80cd039a1e1a04bc003017a025c2d887a50f35025e05e80970516)) (q (ReplayFast.packedGroup 6 0x34001800700160024008802b019a0222005c003001a00bc007400380160054003800907f2001c00480150372004400c801b00b2000c01f80a28007005414d808500ba00b400180448033007c008801500b6006403c401f809e001c0178009013600340c28714800f003400f8007002d007e00e8007801600440e68015003e001c055401f801600440e6801f002a001c07f806a803f007c00a800700bd007e02c8014803b002c009401b801a008200bc01500e2006c057400d801a005c00a83f9000e00540fc821704ae077c16280bf039a014c0084017802a005c125801b00b201dc0544019813203ec034400d802a0a641fc801503ee0a6411f838b001208a4250800c802b006400a801f0011006600e801900dd007601280350052008c0e6801c804b0054009801f804a011c00e4009802e00640098009003e028405781090079007e00481b90026005c008821b012208a400d82b70152038c02080f100cd0026009800902e602ba004c009002d004e00b8011003e005c00981d9003200e402c80a8805b0734055401f802602c405680a7013a01d400980a3010a006401683a1073a018402c83ad015204f41c2803a802f01bc00b805900e5005e02a810900850046008804d00090046008801d00b2027a008c011017200740328057003e01ec041807d012a00cc02880c1002e000c0318177006d00ce008801d00ca00cc03f80b700f60044041807d012a08ec05c801d00ae007c032803300c60334061808d0efe06dc0f4851d009101f605380110172042c040407b80f60046026801080f7007403f803300ca07e41df801d07f2019200ec015003900e607e803880ef010407d8038808f03340234067856a107c11980c680bb073402e40658172002405940178176005a030c01300c1013e0e6808e808b073402f40198032004e0048013008a00d2023c1cd0045011605a804501c9004e009800980da04240058059013e013c033801b01a2094c18e838500ca011c1eb83db00120e743f0406780b202640338065009e006c1c282530639019e0f7800b00b2027c027801b057e01dc03380a5012d01de02c81c300db01b407f807c80db0164043404f809e015c02c8076809f013c084807a809f02b401fc03f020601b200dc059009e006c04380b500f7042c03d404f807a006e02c800b0036024c027810d016a0202027c04f016a04341c4404f85ee03ec07880d10016031410d80910116032414a804e8193073403580c9018e10741598180818f082c06340c984520a64063c2b70835031604582f701a2002c186829d04360e14193809103ea107411381c68127016405080fb012502260e680888017014c00a40098016002417740678fc602ec033404780ee0eec0324045808a043400c40058022011c00a400180020012060c00104f902fe00084be817b000426440b980021512059c0010a8d02be00086388157000431740a980021882051c0010bf10286000861c813f000429c409d8002179a04dc0010971026600085e0812f00042f54095800214ca049c0010c25023e00085e2811b000429e4089800218b2043c0010bfd020e00085408103000429d407f8002126a03ec0010bf901ee000860080f300042ee4077800217d203ac0010bdd01ce000862280e3000431d406f8002023a036c0010be501ae000860e80d300042ef40658002187a031c0010a850186000863c80bf000430c405d800218c202ac0010c8101460008530809f000430b4049800214da022c0010105010e000860c80830004305403f800217c201ec0010c0d00ee00086428073000430a40378002152201ac00100fd00ce000849880630004263402b80021312012c00100d5008e0008068803b00040224019800200fa00bc45d0491005600080830002014401f81090071004e000824b059e0012008c001008a012c12c8235028100360fb829904e6085c006831a801f000400b804700a601fa006c315048e00340408270801b091c19d4005800a01fc009800f016201440538055019e01140e7808d01120044006400f800a00fc00780e48027001401c803f01fe05ba007c10502dd00160258004801b0a2c06b4005822e0124002800d03c608dc145800f03fa021c05e8231006e08ec02f884501ae20441eb801103ca07ac0a0813702b100360248047000a029c0078101001a03fc1458199042a0744070802c801b003412c400f816200160028190801b073404d824e800b0014072400385220032000c0130002000c007805704d9004e0008057002a003c12c80990025005602780008027073403d400f801e015c000400f800202ac00080af003a0054072834b002600040508019042a043c0e88011001d006600a810501c90056056800080270004027800100aa08d40278140800f0aa40c040018006000400387130dc6004c08486fa800f005400080070dda016437080fb0df1001e0008019000e007c0e686e902061b6200fc5770b0a040c2ba4007802a016400c8007007600840eb817704ea0254183802a8033014c00ac00107de03340c383f502ea046402880fb03c5001e0038001000600cc00080070006004e02c8266800f001c000801f07de096c0e54007802600bc01d8007002a00a408880c4802b0164003c0070027000400981f900a6128c25281528027000413d40078002) (q (ReplayFast.packedGroup 2 0x3c003800c8003002c0008003001600140e6800c801f07340024003804e000a004c00904dd003600481588017013400140098096000a003c32f0007000c004800d006200ac00b80b7000d002600a8053001202f40088013019a00b2004c009003a005402c80530022042423e80cd0089002603680148007) (ReplayFast.packedGroup 0 0x160004004810901fe043a000c00b0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13208 : (runProg 6 (evenMask 217) (s13208,get4 s13208 0) p13208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h36 h38 h44 h70 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u70 (R u65 Z68 65) 70) 98)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u72 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86) u102 102)
  have u78 := (R (R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86) u102 102)
  have u14 := (R u78 Z671 78)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u118 := (R u116 (R u114 (R u98 Z2579 98) 114) 116)
  have u122 := (R u116 (R u114 (R u98 Z2581 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have good : Claims4 f s13208 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 Z1998 101),Z3868,(R Z7084 u82 82)⟩,⟨(R u91 Z557 91),(R u44 Z2440 44),Z5820,(R Z7269 u118 118)⟩,⟨(R u22 Z1100 22),Z2874,(R Z6418 u85 85),Z7453⟩,⟨(R u22 Z1502 22),Z3312,Z6787,Z7652⟩⟩,⟨⟨(R u65 Z115 65),(R u44 Z2175 44),Z4966,(R Z7115 u118 118)⟩,⟨(R u78 (R u70 Z699 70) 78),(R Z2484 u108 108),Z5966,(R (R Z7317 u82 82) u118 118)⟩,⟨(R Z1198 u85 85),(R u57 (R u27 Z3003 27) 57),Z6512,(R Z7504 u82 82)⟩,⟨(R u91 Z1597 91),Z3441,(R Z6813 u85 85),Z7697⟩⟩,⟨⟨(R Z323 u8 8),(R u101 Z2307 101),Z5197,(R Z7170 u118 118)⟩,⟨Z733,(R u37 Z2708 37),Z6136,Z7369⟩,⟨Z1324,Z3158,Z6742,(R (R Z7543 u82 82) u118 118)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3616,Z6850,(R Z7788 u118 118)⟩⟩,⟨⟨Z455,Z2403,Z5606,(R (R Z7224 u85 85) u118 118)⟩,⟨(R u72 Z821 72),Z2834,(R Z6294 u82 82),(R (R Z7408 u82 82) u118 118)⟩,⟨(R u91 Z1390 91),Z3251,(R Z6766 u85 85),(R (R Z7585 u85 85) u118 118)⟩,⟨Z1958,Z3749,Z7041,Z1958⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R (R Z2035 u8 8) u38 38),Z4107,(R Z7090 u82 82)⟩,⟨(R u44 Z580 44),(R u44 Z2446 44),Z5849,(R Z7284 u118 118)⟩,⟨(R u22 Z1108 22),(R u116 Z2892 116),Z6458,Z7466⟩,⟨(R u22 Z1509 22),Z3351,(R (R Z6793 u82 82) u85 85),Z7658⟩⟩,⟨⟨(R u65 Z129 65),(R Z2219 u108 108),Z4984,Z7126⟩,⟨(R u78 (R u70 Z706 70) 78),(R u116 Z2626 116),(R Z5978 u85 85),Z7335⟩,⟨Z1206,(R u121 (R u91 Z3038 91) 121),(R Z6620 u118 118),(R Z7511 u82 82)⟩,⟨Z1620,Z3469,Z6821,(R Z7709 u118 118)⟩⟩,⟨⟨(R u72 (R u70 Z381 70) 72),(R u101 Z2317 101),Z5231,Z7194⟩,⟨Z771,Z2755,(R Z6158 u118 118),Z7375⟩,⟨(R (R Z1358 u82 82) u122 122),Z3175,Z6747,(R Z7556 u82 82)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z3663,Z6858,Z7806⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z2411,Z5661,Z7230⟩,⟨(R u91 Z964 91),Z2854,Z6318,(R Z7414 u85 85)⟩,⟨(R u27 Z1395 27),Z3265,Z6771,(R Z7603 u85 85)⟩,⟨(R u37 Z1969 37),Z3757,Z7051,(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 (R u106 Z2096 106) 121),Z4924,(R Z7099 u85 85)⟩,⟨(R Z613 u108 108),Z2451,Z5869,(R Z7294 u85 85)⟩,⟨Z1151,(R u116 Z2904 116),Z6464,Z7482⟩,⟨(R u22 Z1518 22),Z3385,(R Z6798 u82 82),Z7665⟩⟩,⟨⟨(R Z162 u8 8),(R u44 (R u36 Z2232 36) 44),Z5029,Z7144⟩,⟨(R u78 (R u70 Z714 70) 78),(R u116 (R u114 Z2675 114) 116),Z5986,Z7344⟩,⟨(R u22 Z1216 22),(R u116 Z3096 116),Z6731,(R (R Z7519 u82 82) u118 118)⟩,⟨Z1631,Z3475,Z6827,(R Z7724 u118 118)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R (R Z2353 u14 14) u38 38),Z5294,(R Z7204 u82 82)⟩,⟨Z777,Z2808,Z6200,(R Z7395 u118 118)⟩,⟨(R u91 Z1380 91),(R (R Z3209 u118 118) u122 122),Z6752,(R Z7569 u85 85)⟩,⟨(R (R u36 (R Z1841 u34 34) 36) u52 52),Z3692,(R Z6871 u118 118),Z7835⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z2429,Z5737,Z7240⟩,⟨Z1001,Z2859,(R Z6354 u82 82),Z7425⟩,⟨(R u91 Z1423 91),Z3270,Z6777,(R Z7610 u85 85)⟩,⟨(R u37 Z1973 37),Z3823,(R Z7068 u82 82),(R u37 Z1973 37)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u106 (R u98 Z2152 98) 106),Z4933,Z7109⟩,⟨Z618,Z2463,Z5958,(R Z7309 u82 82)⟩,⟨Z1167,(R u121 Z2944 121),Z6498,(R (R Z7493 u82 82) u85 85)⟩,⟨(R u27 Z1571 27),Z3412,(R Z6807 u85 85),(R Z7679 u118 118)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R u37 Z2278 37),Z5039,(R Z7160 u118 118)⟩,⟨Z726,(R u116 (R u114 Z2688 114) 116),Z6102,Z7351⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z3137 121),Z6736,(R Z7533 u82 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3575,Z6834,Z7771⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(R u106 (R u78 Z2368 78) 106),Z5587,(R Z7214 u82 82)⟩,⟨(R Z802 u8 8),Z2829,(R Z6238 u82 82),(R Z7402 u82 82)⟩,⟨(R u91 Z1385 91),Z3233,Z6759,(R Z7577 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z3743,(R Z6881 u118 118),(R (R u37 Z1888 37) u38 38)⟩⟩,⟨⟨(R u91 Z544 91),(R u44 Z2436 44),Z5750,Z7260⟩,⟨(R Z1036 u82 82),Z2867,(R (R Z6390 u82 82) u118 118),(R Z7431 u118 118)⟩,⟨Z1469,Z3277,Z6781,(R (R Z7630 u85 85) u118 118)⟩,⟨(R u101 Z1987 101),Z3859,(R Z7079 u118 118),(R u101 Z1987 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1999 101),Z3875,(R Z7086 u82 82)⟩,⟨Z565,(R u44 Z2442 44),Z5832,Z7270⟩,⟨(R u22 Z1102 22),Z2875,(R Z6426 u85 85),(R Z7458 u118 118)⟩,⟨Z1504,Z3313,Z6788,Z7654⟩⟩,⟨⟨(R u65 Z117 65),Z2207,Z4977,Z7116⟩,⟨(R u78 (R u70 Z702 70) 78),Z2485,Z5970,(R Z7320 u85 85)⟩,⟨Z1199,(R u57 (R u27 Z3012 27) 57),(R Z6522 u118 118),(R Z7506 u82 82)⟩,⟨(R u91 Z1598 91),Z3443,(R (R Z6815 u85 85) u118 118),(R Z7702 u118 118)⟩⟩,⟨⟨(R Z324 u8 8),(R u101 Z2310 101),Z5204,(R Z7171 u118 118)⟩,⟨Z739,(R u37 Z2710 37),Z6138,Z7371⟩,⟨Z1329,Z3166,Z6743,(R Z7544 u82 82)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3620,Z6851,(R Z7794 u118 118)⟩⟩,⟨⟨Z459,Z2404,Z5634,(R Z7225 u85 85)⟩,⟨(R u72 Z823 72),Z2840,(R Z6298 u85 85),(R Z7409 u82 82)⟩,⟨(R u91 Z1391 91),Z3260,Z6767,(R Z7586 u85 85)⟩,⟨(R u37 Z1960 37),Z3750,Z7044,(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u72 Z2057 72),Z4239,(R (R Z7092 u82 82) u118 118)⟩,⟨(R u44 Z583 44),(R u44 Z2448 44),Z5850,Z7285⟩,⟨(R u22 Z1110 22),Z2893,Z6459,Z7474⟩,⟨(R u22 Z1511 22),Z3353,(R Z6794 u82 82),Z7661⟩⟩,⟨⟨(R u65 Z130 65),(R Z2220 u108 108),Z4989,Z7137⟩,⟨(R u78 (R u70 Z708 70) 78),(R u116 Z2630 116),Z5981,Z7338⟩,⟨Z1208,(R u121 (R u91 Z3040 91) 121),(R Z6662 u118 118),(R Z7513 u82 82)⟩,⟨Z1622,Z3470,Z6823,Z7710⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z2329,Z5261,(R Z7199 u118 118)⟩,⟨Z772,(R u22 Z2768 22),(R Z6178 u82 82),(R Z7385 u118 118)⟩,⟨(R u27 Z1377 27),Z3178,Z6748,(R (R Z7558 u82 82) u118 118)⟩,⟨(R u36 Z1825 36),Z3670,(R Z6860 u118 118),(R Z7809 u118 118)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z2414,Z5734,Z7233⟩,⟨(R u91 Z970 91),Z2855,Z6319,(R Z7415 u85 85)⟩,⟨(R u27 Z1398 27),Z3266,Z6773,(R Z7606 u85 85)⟩,⟨(R u37 Z1970 37),Z3763,Z7056,(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2102 121),Z4925,(R Z7101 u85 85)⟩,⟨(R Z614 u108 108),(R u44 Z2453 44),Z5870,Z7295⟩,⟨Z1152,(R u57 Z2929 57),(R Z6482 u118 118),(R Z7486 u118 118)⟩,⟨(R u27 Z1558 27),Z3386,(R Z6800 u82 82),Z7673⟩⟩,⟨⟨(R (R Z191 u66 66) u100 100),(R u44 (R u36 Z2240 36) 44),Z5032,Z7146⟩,⟨(R u78 (R u70 Z715 70) 78),(R u116 (R u114 Z2677 114) 116),Z5998,Z7345⟩,⟨Z1219,(R (R Z3101 u108 108) u122 122),Z6732,(R Z7520 u82 82)⟩,⟨Z1656,Z3563,Z6830,(R Z7730 u118 118)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R (R (R Z2354 u14 14) u38 38) u42 42),Z5295,(R Z7206 u82 82)⟩,⟨(R (R Z798 u8 8) u14 14),Z2810,Z6202,(R (R Z7398 u82 82) u85 85)⟩,⟨(R u91 Z1381 91),(R (R Z3210 u118 118) u122 122),Z6755,(R Z7570 u85 85)⟩,⟨(R u37 Z1879 37),Z3694,Z6872,(R Z7840 u118 118)⟩⟩,⟨⟨(R u106 Z501 106),Z2432,Z5747,(R Z7245 u118 118)⟩,⟨(R u116 Z1022 116),Z2861,(R Z6366 u82 82),Z7426⟩,⟨(R u91 Z1426 91),Z3271,Z6778,(R Z7621 u85 85)⟩,⟨(R u37 Z1974 37),Z3824,(R Z7069 u85 85),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u106 (R u98 Z2161 98) 106),Z4945,Z7110⟩,⟨(R Z639 u14 14),Z2469,Z5960,(R Z7311 u82 82)⟩,⟨Z1183,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z6502,(R (R Z7495 u82 82) u85 85)⟩,⟨(R u91 Z1580 91),Z3413,(R Z6809 u85 85),Z7680⟩⟩,⟨⟨Z300,(R u37 Z2285 37),Z5051,Z7161⟩,⟨Z728,(R u116 (R Z2698 u100 100) 116),(R Z6114 u82 82),Z7362⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z3142 121),Z6737,(R (R Z7536 u82 82) u118 118)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3596,(R Z6836 u118 118),(R Z7773 u118 118)⟩⟩,⟨⟨(R u72 Z398 72),(R u78 Z2371 78),Z5591,(R Z7215 u85 85)⟩,⟨(R (R Z803 u8 8) u14 14),Z2830,(R Z6242 u85 85),(R Z7403 u82 82)⟩,⟨(R u91 Z1387 91),Z3239,(R Z6761 u118 118),(R Z7579 u85 85)⟩,⟨(R u101 Z1895 101),Z3745,(R Z6882 u118 118),(R u101 Z1895 101)⟩⟩,⟨⟨(R u91 Z546 91),Z2437,Z5751,(R Z7262 u118 118)⟩,⟨(R u22 Z1096 22),Z2868,(R Z6402 u85 85),Z7432⟩,⟨(R Z1494 u85 85),Z3279,Z6782,Z7635⟩,⟨(R u101 Z1995 101),Z3861,Z7080,(R u101 Z1995 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2009,Z3881,(R Z7087 u82 82)⟩,⟨Z576,Z2443,Z5847,(R Z7280 u118 118)⟩,⟨(R u22 Z1104 22),Z2879,(R (R Z6438 u85 85) u118 118),Z7462⟩,⟨(R u22 Z1505 22),Z3314,(R Z6790 u118 118),Z7655⟩⟩,⟨⟨(R u65 Z118 65),Z2214,Z4979,Z7120⟩,⟨(R u78 Z703 78),Z2594,Z5972,(R Z7324 u85 85)⟩,⟨Z1201,(R u57 (R u27 Z3014 27) 57),(R Z6524 u118 118),(R Z7507 u82 82)⟩,⟨Z1606,Z3446,(R Z6816 u85 85),Z7706⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z2313 101),Z5224,Z7186⟩,⟨Z742,(R u101 Z2740 101),Z6146,Z7372⟩,⟨Z1330,Z3172,(R Z6745 u118 118),(R Z7552 u82 82)⟩,⟨(R (R Z1815 u97 97) u100 100),Z3658,(R Z6853 u118 118),(R Z7795 u118 118)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z2406,Z5636,(R Z7226 u85 85)⟩,⟨(R u1 Z836 1),Z2843,Z6304,(R Z7410 u82 82)⟩,⟨(R u91 Z1392 91),Z3262,Z6768,(R Z7597 u85 85)⟩,⟨(R u37 Z1961 37),Z3752,Z7045,(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R Z2058 u100 100) u102 102),Z4539,(R Z7093 u82 82)⟩,⟨Z605,Z2449,Z5851,(R Z7290 u118 118)⟩,⟨(R u22 Z1113 22),(R u116 Z2902 116),Z6461,(R Z7476 u118 118)⟩,⟨Z1513,Z3382,(R Z6795 u82 82),Z7662⟩⟩,⟨⟨Z139,(R u44 (R u36 Z2228 36) 44),Z5005,Z7139⟩,⟨(R u78 (R u70 Z711 70) 78),Z2639,Z5982,(R Z7340 u118 118)⟩,⟨Z1210,(R u121 (R u91 Z3041 91) 121),Z6670,(R Z7514 u82 82)⟩,⟨Z1626,Z3471,Z6824,(R Z7720 u118 118)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R (R Z2350 u38 38) u42 42),Z5264,Z7200⟩,⟨Z774,(R (R Z2774 u38 38) u50 50),(R Z6182 u85 85),(R Z7389 u118 118)⟩,⟨(R u91 Z1378 91),Z3188,(R Z6750 u82 82),(R (R Z7564 u82 82) u118 118)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z3689,Z6861,(R Z7815 u118 118)⟩⟩,⟨⟨(R u106 Z495 106),Z2416,Z5735,(R Z7235 u118 118)⟩,⟨(R u91 Z977 91),Z2856,Z6320,(R (R Z7420 u85 85) u118 118)⟩,⟨(R u27 Z1400 27),Z3268,Z6774,(R Z7607 u85 85)⟩,⟨(R u37 Z1971 37),Z3811,Z7060,(R u37 Z1971 37)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z2106 121),Z4926,(R (R Z7104 u85 85) u118 118)⟩,⟨(R Z616 u108 108),(R u44 Z2454 44),Z5871,Z7299⟩,⟨Z1158,(R u121 Z2940 121),Z6485,(R (R Z7490 u82 82) u85 85)⟩,⟨(R u27 Z1559 27),Z3388,(R (R Z6803 u82 82) u118 118),(R Z7675 u118 118)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u44 (R u36 Z2241 36) 44),Z5033,(R Z7149 u118 118)⟩,⟨(R u78 (R u70 Z717 70) 78),(R u116 (R u114 Z2684 114) 116),Z6006,Z7347⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u57 Z3112 57),Z6733,(R Z7521 u82 82)⟩,⟨Z1658,Z3564,Z6831,(R Z7731 u118 118)⟩⟩,⟨⟨(R u72 (R u70 Z393 70) 72),(R (R (R Z2355 u14 14) u38 38) u42 42),Z5296,(R Z7207 u82 82)⟩,⟨(R (R Z799 u8 8) u14 14),Z2815,(R Z6222 u118 118),(R Z7399 u82 82)⟩,⟨(R u91 Z1383 91),Z3211,Z6756,(R Z7572 u85 85)⟩,⟨(R u37 Z1881 37),Z3696,Z6873,(R Z7846 u118 118)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z2434,Z5748,Z7246⟩,⟨(R u116 Z1033 116),Z2862,(R Z6370 u82 82),Z7428⟩,⟨(R u91 Z1427 91),Z3273,(R Z6779 u82 82),(R Z7622 u85 85)⟩,⟨(R u101 Z1985 101),Z3841,Z7070,(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u106 Z2166 106) u108 108) u122 122),Z4948,Z7112⟩,⟨(R Z640 u14 14),Z2475,Z5964,(R Z7312 u82 82)⟩,⟨(R Z1195 u85 85),(R u57 Z2950 57),Z6504,(R Z7501 u82 82)⟩,⟨(R u91 Z1584 91),Z3415,(R Z6810 u85 85),(R Z7685 u118 118)⟩⟩,⟨⟨(R Z321 u8 8),(R u37 Z2291 37),Z5052,(R Z7164 u118 118)⟩,⟨Z729,Z2700,(R Z6118 u85 85),Z7365⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u121 Z3143 121),Z6739,(R Z7540 u82 82)⟩,⟨Z1765,Z3613,Z6837,Z7782⟩⟩,⟨⟨(R u72 Z404 72),(R u106 (R u78 Z2374 78) 106),Z5596,(R Z7218 u85 85)⟩,⟨(R u72 Z812 72),Z2831,Z6258,(R Z7405 u82 82)⟩,⟨(R u91 Z1388 91),Z3245,Z6762,(R Z7580 u85 85)⟩,⟨(R u101 Z1896 101),Z3746,(R Z7039 u82 82),(R u101 Z1896 101)⟩⟩,⟨⟨(R u91 Z548 91),Z2438,Z5752,Z7266⟩,⟨(R u22 Z1097 22),Z2869,(R Z6406 u85 85),Z7436⟩,⟨Z1496,Z3282,Z6784,(R Z7640 u118 118)⟩,⟨(R u101 Z1996 101),Z3863,(R (R Z7082 u82 82) u85 85),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2011,Z3883,(R Z7089 u82 82)⟩,⟨(R u44 Z578 44),Z2444,Z5848,Z7281⟩,⟨(R u22 Z1106 22),(R u116 Z2891 116),Z6457,(R Z7465 u118 118)⟩,⟨Z1507,Z3327,Z6791,(R Z7657 u118 118)⟩⟩,⟨⟨(R u65 Z127 65),(R Z2217 u108 108),Z4980,(R Z7125 u118 118)⟩,⟨(R u78 (R u70 Z705 70) 78),Z2613,(R Z5974 u82 82),Z7334⟩,⟨(R u22 Z1205 22),(R u121 (R u91 Z3029 91) 121),(R Z6618 u118 118),(R Z7510 u82 82)⟩,⟨Z1618,Z3449,Z6820,Z7707⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R u101 Z2316 101),Z5228,Z7190⟩,⟨Z760,(R (R (R Z2748 u85 85) u113 113) u118 118),Z6148,(R Z7374 u118 118)⟩,⟨(R (R Z1357 u82 82) u122 122),Z3174,Z6746,(R (R Z7554 u82 82) u118 118)⟩,⟨(R Z1817 u97 97),Z3661,Z6857,(R Z7805 u118 118)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z2407,Z5656,Z7229⟩,⟨(R (R (R Z878 u82 82) u85 85) u113 113),Z2853,Z6317,(R Z7411 u85 85)⟩,⟨(R u91 Z1393 91),Z3264,Z6770,(R (R Z7602 u85 85) u118 118)⟩,⟨(R u37 Z1962 37),Z3756,(R Z7050 u118 118),(R u37 Z1962 37)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R u121 (R u106 Z2093 106) 121),Z4659,(R Z7098 u85 85)⟩,⟨Z612,Z2450,Z5852,(R Z7293 u82 82)⟩,⟨Z1148,(R u116 Z2903 116),Z6463,(R Z7480 u118 118)⟩,⟨(R u22 Z1515 22),Z3384,(R Z6797 u82 82),(R Z7664 u118 118)⟩⟩,⟨⟨Z141,(R u44 (R u36 Z2231 36) 44),Z5008,(R Z7142 u118 118)⟩,⟨(R u78 (R u70 Z712 70) 78),(R u116 (R u114 Z2674 114) 116),Z5983,Z7341⟩,⟨(R u22 Z1212 22),(R Z3074 u52 52),Z6672,(R Z7517 u82 82)⟩,⟨Z1628,Z3472,(R Z6826 u118 118),Z7721⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),(R (R (R Z2351 u14 14) u38 38) u42 42),Z5285,(R Z7203 u82 82)⟩,⟨Z775,Z2806,Z6190,Z7390⟩,⟨(R u91 Z1379 91),(R (R Z3205 u118 118) u122 122),(R Z6751 u85 85),(R Z7567 u85 85)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z3690,Z6869,(R Z7834 u118 118)⟩⟩,⟨⟨(R u78 Z497 78),Z2420,Z5736,Z7236⟩,⟨(R u91 Z980 91),Z2857,(R (R Z6350 u82 82) u85 85),(R Z7421 u85 85)⟩,⟨(R u91 Z1422 91),Z3269,(R Z6776 u118 118),(R (R Z7609 u85 85) u118 118)⟩,⟨(R u37 Z1972 37),Z3816,(R Z7065 u118 118),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨Z88,(R u106 (R u98 Z2148 98) 106),Z4930,(R Z7106 u85 85)⟩,⟨(R Z617 u108 108),Z2455,Z5872,(R Z7308 u82 82)⟩,⟨Z1164,(R u121 Z2941 121),Z6487,(R (R Z7492 u82 82) u85 85)⟩,⟨(R u27 Z1565 27),Z3390,(R Z6806 u85 85),Z7676⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u44 (R u36 Z2243 36) 44),Z5038,Z7150⟩,⟨Z724,(R u116 (R u114 Z2686 114) 116),(R Z6018 u118 118),(R Z7350 u118 118)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u121 Z3136 121),(R Z6735 u85 85),(R Z7531 u82 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3572,Z6833,Z7770⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),(R u106 Z2356 106),Z5568,(R (R Z7212 u82 82) u118 118)⟩,⟨(R (R Z801 u8 8) u14 14),Z2827,(R Z6224 u118 118),(R Z7400 u82 82)⟩,⟨(R u91 Z1384 91),Z3219,Z6758,(R Z7576 u85 85)⟩,⟨(R u37 Z1885 37),Z3742,(R Z6875 u118 118),(R Z7852 u118 118)⟩⟩,⟨⟨(R u91 Z541 91),Z2435,Z5749,Z7257⟩,⟨(R u116 Z1035 116),Z2863,(R Z6378 u82 82),Z7429⟩,⟨Z1455,Z3275,(R Z6780 u85 85),(R (R Z7624 u85 85) u118 118)⟩,⟨(R u101 Z1986 101),Z3854,Z7074,(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2170,Z4949,Z7113⟩,⟨(R Z643 u14 14),(R Z2483 u108 108),Z5965,(R Z7315 u82 82)⟩,⟨(R Z1197 u85 85),(R u57 Z2953 57),Z6510,(R Z7503 u82 82)⟩,⟨(R u91 Z1586 91),Z3420,(R Z6812 u85 85),(R Z7686 u118 118)⟩⟩,⟨⟨(R Z322 u8 8),(R u101 Z2304 101),Z5194,Z7165⟩,⟨Z732,(R u37 Z2703 37),Z6134,(R Z7367 u118 118)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u121 Z3149 121),Z6740,(R Z7541 u82 82)⟩,⟨(R (R Z1812 u97 97) u100 100),Z3614,Z6838,(R Z7784 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z2382,Z5601,(R Z7219 u85 85)⟩,⟨(R u78 (R u72 Z817 72) 78),Z2832,Z6262,(R Z7406 u82 82)⟩,⟨(R u91 Z1389 91),Z3246,Z6764,(R Z7583 u85 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z3747,(R Z7040 u85 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩⟩,⟨⟨(R u91 Z554 91),Z2439,Z5819,Z7267⟩,⟨(R u22 Z1099 22),Z2873,(R Z6414 u85 85),(R Z7441 u118 118)⟩,⟨Z1500,Z3309,Z6785,Z7642⟩,⟨(R u101 Z1997 101),Z3866,(R Z7083 u82 82),(R u101 Z1997 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13208 ok13208)
