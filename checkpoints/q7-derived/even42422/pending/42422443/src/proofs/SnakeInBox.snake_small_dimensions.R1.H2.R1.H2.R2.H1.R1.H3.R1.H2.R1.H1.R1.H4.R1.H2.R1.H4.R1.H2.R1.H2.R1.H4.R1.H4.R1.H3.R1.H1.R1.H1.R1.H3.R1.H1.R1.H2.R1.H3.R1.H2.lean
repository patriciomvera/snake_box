import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s19154 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 9372062967922403770396) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 127552476479496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16846119067) (lf 882808885621522468) (lf 16846119067) (lf 16846119067)) (lf 1157564758855778496)) (node (node (lf 97317584773257) (lf 9298194936729743179822) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953526453) (lf 127552744914956) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 1153029265336959044) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 33537051025429) (lf 1112519961656279088) (lf 33537051025429) (lf 33537051025429)) (node (lf 70922862567473) (lf 693635711844433940) (lf 70922862567473) (lf 70922862567473)) (lf 8657952817) (lf 1008913529518686238)) (node (node (lf 10625756967207516209176) (lf 8117233999950018412552) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 13758931085) (lf 107762474844186) (lf 13758931085) (lf 13758931085)) (lf 16846119099) (lf 123154966773804))) (node (node (node (lf 565285) (lf 109962437427240) (lf 565285) (lf 565285)) (node (lf 3288719401) (lf 5682263784414951669772) (lf 3288719401) (lf 3288719401)) (node (lf 8265136760400524181660) (lf 140746078945316) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326235)) (node (node (lf 954848893111279762) (lf 9298167925027583557696) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9224227824150620029082) (lf 7231817309306648477710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143297191) (lf 127556637229126) (lf 131407143297191) (lf 131407143297191)) (lf 3359103)) (node (node (lf 88521223397517) (lf 1466448) (lf 88521223397517) (lf 88521223397517)) (node (lf 7121298999747529801888) (lf 891794094777729044) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2056403) (lf 109964250480692)) (node (node (lf 8265006124671624773784) (lf 6493974564656153624584) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 16040714439) (lf 8781695098869074690074) (lf 16040714439) (lf 16040714439)) (lf 17249050813) (lf 8264843990133075312664))) (node (node (node (lf 756688309946753158) (lf 9150593959243499175976) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1532083) (lf 6936696424625011425292) (lf 1532083) (lf 1532083)) (node (lf 140202699612319) (lf 11811815472) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 84626873552489231146975240) (lf 135798813130760) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661785629) (lf 990869989521391630) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608659657) (lf 140752253354076) (lf 128108608659657) (lf 128108608659657)) (lf 117660831580246)) (node (node (lf 8117414157133615939732) (lf 5239505895649074839560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026932878649893058) (lf 8117450179329202356244) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16980549845) (lf 117661167542358)) (node (node (lf 15503532199) (lf 1071931485487136776) (lf 15503532199) (lf 15503532199)) (node (lf 121510330785989) (lf 7231970441589584003104) (lf 121510330785989) (lf 121510330785989)) (lf 9445881521099734106302) (lf 810733698323677212))) (node (node (node (lf 96217938927759) (lf 1008911876090232876) (lf 96217938927759) (lf 96217938927759)) (node (lf 2023609) (lf 8781442889593360089100) (lf 2023609) (lf 2023609)) (node (lf 53332555735073) (lf 8781532987974186729532) (lf 53332555735073) (lf 53332555735073)) (lf 3490135)) (node (node (lf 10404369013426501156891) (lf 1112496870032703508) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 9530114062) (lf 4228341791) (lf 4228341791)) (lf 8523735147) (lf 878294296783290396)) (node (node (lf 122606218043535) (lf 7231763262812585050120) (lf 122606218043535) (lf 122606218043535)) (node (lf 127556839325892) (lf 87971265249306) (lf 127556839325892) (lf 127556839325892)) (lf 13872528070710259515448) (lf 1117018065000661092)) (node (node (lf 128105521225897) (lf 107761266884616) (lf 128105521225897) (lf 128105521225897)) (node (lf 1108007568553951382) (lf 120957017227296) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067553) (lf 9297996768450533867548)))) (node (node (node (node (lf 1597587) (lf 864777994169057310) (lf 1597587) (lf 1597587)) (node (lf 16040468655) (lf 8781641045777941495816) (lf 16040468655) (lf 16040468655)) (node (lf 53332555767837) (lf 990899676335603748) (lf 53332555767837) (lf 53332555767837)) (lf 3178765)) (node (node (lf 792721505079361672) (lf 1008916279774150708) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953526441) (lf 8560280119092047478796) (lf 12953526441) (lf 12953526441)) (node (lf 16443580645) (lf 130855037943876) (lf 16443580645) (lf 16443580645)) (lf 3449251)) (node (node (lf 51131384569883) (lf 1112516663926652988) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115691421873) (lf 6493974571253223391252) (lf 106115691421873) (lf 106115691421873)) (lf 8657707057) (lf 1116999921246863400)) (node (node (lf 123705863954585) (lf 9445399573259522048008) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695823) (lf 8191246166121964421146) (lf 1695823) (lf 1695823)) (lf 14020102025499227619388) (lf 1135009370343440442))) (node (node (node (lf 13355786375) (lf 9297942731852075089960) (lf 13355786375) (lf 13355786375)) (node (lf 4362477609) (lf 666609716033650700) (lf 4362477609) (lf 4362477609)) (node (lf 1826911) (lf 15972810788) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 5838675991) (lf 1117009269243183188) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 8191048001141289992206) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870067985174806694) (lf 9445804931310846591046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539327)) (node (node (lf 103914386186381) (lf 16577691740) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933327044768) (lf 999880487445233684) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389599349) (lf 878307492936286266)) (node (node (lf 1859747) (lf 87970057289736) (lf 1859747) (lf 1859747)) (node (lf 16040714383) (lf 990879885126041632) (lf 16040714383) (lf 16040714383)) (lf 9445872513900345000124) (lf 1143997876691894296))) (node (node (node (lf 900812294652559497) (lf 9298275998224501112872) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 93091568025198314593337380) (lf 8117288045344570212364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9371954918371161194654) (lf 1071953475720052784) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3522881)) (node (node (lf 88520954929289) (lf 1112470481216372748) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115557187741) (lf 96766553096206) (lf 106115557187741) (lf 106115557187741)) (node (lf 136904835899561) (lf 130857453863016) (lf 136904835899561) (lf 136904835899561)) (lf 136352529252472)) (node (node (lf 52229017165851) (lf 6936606350433440595976) (lf 52229017165851) (lf 52229017165851)) (node (lf 1468229559387799623) (lf 108861583835156) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16443416757) (lf 136352865214584)) (node (node (lf 15503581351) (lf 792708306576998408) (lf 15503581351) (lf 15503581351)) (node (lf 134704470204565) (lf 882793493264105504) (lf 134704470204565) (lf 134704470204565)) (lf 2105473) (lf 1116978477548273692))) (node (node (node (lf 927837190414786694) (lf 1035944469373550636) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 2023615) (lf 882782498147827724) (lf 2023615) (lf 2023615)) (node (lf 123710025212065) (lf 127555966140476) (lf 123710025212065) (lf 123710025212065)) (lf 3342685)) (node (node (lf 120409073901723) (lf 1112485875721568288) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575611) (lf 120955809267726) (lf 12953575611) (lf 12953575611)) (lf 8523735087) (lf 878304192388087836)) (node (node (lf 8191210140627843104918) (lf 8117206978352254140424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127556839309448) (lf 891797393312612378) (lf 127556839309448) (lf 127556839309448)) (lf 9445854497302812360888) (lf 1144050657881211000)) (node (node (lf 1044931881915957384) (lf 8781532959386884407304) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1794139) (lf 8560280130087163756576) (lf 1794139) (lf 1794139)) (lf 8658034753) (lf 1117002669220626460)))) (node (node (node (node (lf 172041) (lf 9297942726354516951070) (lf 172041) (lf 172041)) (node (lf 131403519221903) (lf 9445732839631948070920) (lf 131403519221903) (lf 131403519221903)) (node (lf 12839492374438441861148) (lf 108857020432420) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3260687)) (node (node (lf 29139004497941) (lf 9150539925943575281722) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 666610812592488462) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 9445723865418042146884) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 33537319477261) (lf 13154803780) (lf 33537319477261) (lf 33537319477261)) (node (lf 141300197744817) (lf 720657309608706068) (lf 141300197744817) (lf 141300197744817)) (lf 958547) (lf 107215269134380)) (node (node (lf 106113677893785) (lf 7231817306008113594376) (lf 106113677893785) (lf 106113677893785)) (node (lf 5436465167) (lf 1071941381092147226) (lf 5436465167) (lf 5436465167)) (lf 141304224768221) (lf 1135023663994601556))) (node (node (node (lf 13355901063) (lf 8265006128515753967656) (lf 13355901063) (lf 13355901063)) (node (lf 106114751733905) (lf 693631310845132812) (lf 106114751733905) (lf 106114751733905)) (node (lf 69825364418591) (lf 103365904662576) (lf 69825364418591) (lf 69825364418591)) (lf 3359023)) (node (node (lf 14429659287) (lf 9298194957620464107604) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 720654011073822734) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273498665) (lf 15972810832) (lf 57731273498665) (lf 57731273498665)) (lf 107213659177000)) (node (node (lf 103914654638221) (lf 1112516666074136668) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 792714903646765076) (lf 1728707) (lf 1728707)) (lf 8389566549) (lf 109964250579008)) (node (node (lf 10773348927599370633253) (lf 9445453616455050592264) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 14430150867) (lf 7231916398394055458848) (lf 14430150867) (lf 14430150867)) (lf 115457138711704186634616894) (lf 6420223628153316507676))) (node (node (node (lf 112160656195725) (lf 864790088797028396) (lf 112160656195725) (lf 112160656195725)) (node (lf 9002857885867424759956) (lf 9445453618654073847820) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843297) (lf 130853695766576) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 720660063086346376) (lf 135799081926668) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139101174472885) (lf 8781496933888400261134) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117020816129196200) (lf 8781695135152958406748) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 107212584615960)) (node (node (lf 122606352326811) (lf 8117197971152999383048) (lf 122606352326811) (lf 122606352326811)) (node (lf 7896134315035445444742) (lf 1153002877057892372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 974935) (lf 1035944475614822484)) (node (node (lf 26940786647049) (lf 8781442887394336833544) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098995421161226388) (lf 8560172043696106668064) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658083961) (lf 9150368772665060474908))) (node (node (node (lf 88520417992845) (lf 1008923970718318636) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653869361316282518) (lf 9445615748240659480588) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1153045214564941984) (lf 108864805060676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440993)) (node (node (lf 981886983818403986) (lf 1112516662047604768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 8781641049076476379150) (lf 12819325103) (lf 12819325103)) (lf 139654017630382) (lf 963877533110681628)) (node (node (lf 18144022470681) (lf 5682263782215928414216) (lf 18144022470681) (lf 18144022470681)) (node (lf 1679555) (lf 1071941381091786778) (lf 1679555) (lf 1679555)) (lf 8523849851) (lf 1116978479159509020)) (node (node (lf 1523874) (lf 8117459179931387346952) (lf 1523874) (lf 1523874)) (node (lf 14967087323) (lf 9445804910420125663264) (lf 14967087323) (lf 14967087323)) (lf 141304359002305) (lf 8486511165991677591580)))) (node (node (node (node (lf 303117) (lf 9298194927933650157598) (lf 303117) (lf 303117)) (node (lf 131404458745999) (lf 7231763265011608305676) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709890928797) (lf 655396) (lf 123709890928797) (lf 123709890928797)) (lf 3522841)) (node (node (lf 99516071190675) (lf 9372080998813587701818) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819341499) (lf 81373390077966) (lf 12819341499) (lf 12819341499)) (node (lf 128108608643271) (lf 9445804930211334963268) (lf 128108608643271) (lf 128108608643271)) (lf 3416479)) (node (node (lf 51129237020685) (lf 1044942877702815812) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728417) (lf 8560009907512451268628) (lf 141300197728417) (lf 141300197728417)) (lf 2007251) (lf 1035935128356700206)) (node (node (lf 123708011454617) (lf 8191047997842755108872) (lf 123708011454617) (lf 123708011454617)) (node (lf 7449862223) (lf 127553684439066) (lf 7449862223) (lf 7449862223)) (lf 17249050869) (lf 1135030261064368224))) (node (node (node (lf 92919001391241) (lf 1117002670025932840) (lf 92919001391241) (lf 92919001391241)) (node (lf 105564995911824) (lf 84671790792716) (lf 105564995911824) (lf 105564995911824)) (node (lf 123710025162911) (lf 8191237171017337569328) (lf 123710025162911) (lf 123710025162911)) (lf 3391803)) (node (node (lf 14429708439) (lf 9372063005305799114848) (lf 14429708439) (lf 14429708439)) (node (lf 35738221977629) (lf 882783596853886990) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121032805) (lf 1071978764487606352) (lf 8121032805) (lf 8121032805)) (lf 107214867136570)) (node (node (lf 121506572181645) (lf 1153057309192093790) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747322053) (lf 8117414150532183326740) (lf 117111747322053) (lf 117111747322053)) (lf 16712114405) (lf 1035935129564659776)) (node (node (lf 6912598055) (lf 74772159692808) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 8117360113933724549152) (lf 14430134419) (lf 14430134419)) (lf 141304358756543) (lf 8486258964412544385052))) (node (node (node (lf 1171471) (lf 864793387331960876) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 9395535884) (lf 1515699) (lf 1515699)) (node (lf 70925010329681) (lf 8781641067768174051376) (lf 70925010329681) (lf 70925010329681)) (lf 3211601)) (node (node (lf 828750302635262088) (lf 98415820800014) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1135012671898681500) (lf 8560172033800502018062) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 1867980) (lf 954870333587488792)) (node (node (lf 122606352326799) (lf 5460875831733246869512) (lf 122606352326799) (lf 122606352326799)) (node (lf 128106595147973) (lf 8781695095570539806740) (lf 128106595147973) (lf 128106595147973)) (lf 2023639) (lf 1035951072684589152)) (node (node (lf 89464347826477860678582280) (lf 8117414143935113560072) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12618104422856248672278) (lf 10738073632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658083905) (lf 7084387479601361141788))) (node (node (node (lf 97317584773263) (lf 1144052852273938476) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362543145) (lf 1044912086343876620) (lf 4362543145) (lf 4362543145)) (node (lf 15504023779) (lf 990899676335702084) (lf 15504023779) (lf 15504023779)) (lf 3285391)) (node (node (lf 18143888236557) (lf 135804450734116) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 693635708891643924) (lf 17114325167) (lf 17114325167)) (lf 8657952873) (lf 1116999920441557020)) (node (node (lf 53328528793625) (lf 7231790284410349322248) (lf 53328528793625) (lf 53328528793625)) (node (lf 1794243) (lf 8781442897289941483546) (lf 1794243) (lf 1794243)) (lf 16980599003) (lf 1008893187614048286)) (node (node (lf 33538393350157) (lf 999873890375827464) (lf 33538393350157) (lf 33538393350157)) (node (lf 14967070931) (lf 11811553316) (lf 14967070931) (lf 14967070931)) (lf 141304224555201) (lf 9150611967044938924060))))) (node (node (node (node (node (lf 1335431) (lf 9372080982320913285148) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 130851011411976) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675162) (lf 891816085010481188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1157563659344150720)) (node (node (lf 720655664502898824) (lf 9298276001523035996206) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416622761) (lf 130851279847436) (lf 12416622761) (lf 12416622761)) (node (lf 13134604255219359170628) (lf 120959433146436) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375481)) (node (node (lf 51129237069845) (lf 882808893070671932) (lf 51129237069845) (lf 51129237069845)) (node (lf 70922862567457) (lf 84672327663636) (lf 70922862567457) (lf 70922862567457)) (lf 7449747505) (lf 1144021518340046878)) (node (node (lf 88521357631641) (lf 8191020976244990836744) (lf 88521357631641) (lf 88521357631641)) (node (lf 1810637) (lf 8560172040397571784730) (lf 1810637) (lf 1810637)) (lf 1144052860663316666) (lf 1008905282241953844))) (node (node (node (lf 9597689991) (lf 954855485616783400) (lf 9597689991) (lf 9597689991)) (node (lf 4362477615) (lf 5903624713299868942348) (lf 4362477615) (lf 4362477615)) (node (lf 9298167940976811344028) (lf 14764703780) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178785)) (node (node (lf 954862087250813074) (lf 9371954901322555981888) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548349) (lf 7305604285601620901902) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394310) (lf 130855172161606) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 103914654638235) (lf 2023504) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545776) (lf 81369229459476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2056371) (lf 954870335466537012)) (node (node (lf 8265006124671624741008) (lf 6936696422425988169736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165199) (lf 882793492458536992) (lf 13893165199) (lf 13893165199)) (lf 16980549853) (lf 756688303235072024))) (node (node (node (lf 900803498022609030) (lf 9298167911833444024360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1466531) (lf 7231844329804901122060) (lf 1466531) (lf 1466531)) (node (lf 140202699579551) (lf 990888681219424304) (lf 140202699579551) (lf 140202699579551)) (lf 3375425)) (node (node (lf 10330428900450345598996) (lf 1112485874110955528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 95507501207548606221221916) (lf 999877188910350350) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608659625) (lf 127558247841886) (lf 128108608659625) (lf 128108608659625)) (lf 123158389719136)) (node (node (lf 8117414157133615939724) (lf 5460866824533992112136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276696404162) (lf 8560172037099036901396) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16980549813) (lf 123158725681248)) (node (node (lf 11745419427) (lf 1152996279987765256) (lf 11745419427) (lf 11745419427)) (node (lf 117112149942421) (lf 103364830920736) (lf 117112149942421) (lf 117112149942421)) (lf 9445881521099733975230) (lf 837755296490553372))) (node (node (node (lf 113811198713999) (lf 1135012667535654956) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564851) (lf 7231970430594467725324) (lf 1564851) (lf 1564851)) (node (lf 70925010313249) (lf 108864268189756) (lf 70925010313249) (lf 70925010313249)) (lf 3178845)) (node (node (lf 102815008792731) (lf 135800021090330) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 990869989521752078) (lf 8523341883) (lf 8523341883)) (lf 7449960495) (lf 107212853051420)) (node (node (lf 122608365592719) (lf 7305550239107557474312) (lf 122608365592719) (lf 122608365592719)) (node (lf 110514207752328) (lf 8117288053041151606810) (lf 110514207752328) (lf 110514207752328)) (lf 13872496543863466164280) (lf 1117019164512288870)) (node (node (lf 128104984289417) (lf 8117450172732132589576) (lf 128104984289417) (lf 128104984289417)) (node (lf 1108003719927611542) (lf 122056528871456) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658067521) (lf 9371783744745506291740)))) (node (node (node (node (lf 1597603) (lf 963857187447603230) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 9445723832432693313544) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725987057693) (lf 999906875724562468) (lf 68725987057693) (lf 68725987057693)) (lf 3162383)) (node (node (lf 10134659219) (lf 1035937877538422836) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 8781641047976964751372) (lf 12953526425) (lf 12953526425)) (node (lf 15638241477) (lf 140750642741316) (lf 15638241477) (lf 15638241477)) (lf 3473785)) (node (node (lf 18143888187405) (lf 1112497972765573188) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 6936696429023057936404) (lf 106115691421857) (lf 106115691421857)) (lf 1657395038999347248) (lf 1144021519011135528)) (node (node (lf 106113677910161) (lf 693629111821877256) (lf 106113677910161) (lf 106113677910161)) (node (lf 5436465223) (lf 10335420442) (lf 5436465223) (lf 5436465223)) (lf 14020102025499227422780) (lf 123158725263456))) (node (node (node (lf 10134610055) (lf 7822257249148155150376) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783081) (lf 81373255860236) (lf 106114751783081) (lf 106114751783081)) (node (lf 69825498701911) (lf 17180917796) (lf 69825498701911) (lf 69825498701911)) (lf 3326245)) (node (node (lf 5838725143) (lf 1117019164847833190) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311931) (lf 8781343811501069385742) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 14764703824) (lf 1908841) (lf 1908841)) (lf 107212585435160)) (node (node (lf 121506572230797) (lf 16577790056) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602263833815416992) (lf 1071938082556903444) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8121131109) (lf 109964250529850)) (node (node (lf 29140078370853) (lf 8117288043145546956808) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978770998018190) (lf 999887084515000352) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2089087) (lf 8265006119719660945432))) (node (node (node (lf 1155085) (lf 9372080988917983051816) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 8191075021639542636556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9371954918371161129118) (lf 120958090969136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 88520954912905) (lf 1112477078286237708) (lf 88520954912905) (lf 88520954912905)) (node (lf 139101174472891) (lf 8117360104038119899150) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474212521) (lf 140753058660456) (lf 128108474212521) (lf 128108474212521)) (lf 138551552508028)) (node (node (lf 52229017165839) (lf 7305541231908302716936) (lf 52229017165839) (lf 52229017165839)) (node (lf 179226167328839) (lf 9932767252) (lf 179226167328839) (lf 179226167328839)) (lf 991351) (lf 138551888470140)) (node (node (lf 15503515783) (lf 96766150443016) (lf 15503515783) (lf 15503515783)) (node (lf 1098999269653364932) (lf 107762877497376) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 70927023841401) (lf 1134992876326191132))) (node (node (node (lf 927837191354318991) (lf 1117009263874179116) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1368215) (lf 107761535320076) (lf 1368215) (lf 1368215)) (node (lf 141302345490593) (lf 130854501072956) (lf 141302345490593) (lf 141302345490593)) (lf 3162463)) (node (node (lf 837756402579759250) (lf 1112492472791433248) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953575599) (lf 122055320911886) (lf 12953575599) (lf 12953575599)) (lf 69826438291503) (lf 878307490923020316)) (node (node (lf 8191210140627843104910) (lf 8190993954647226564616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 876635) (lf 84667764342810) (lf 876635) (lf 876635)) (lf 1153058410315284664) (lf 711654512695427100)) (node (node (lf 1044936280432255112) (lf 9445615746041636225032) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 6376104027) (lf 8560289137286418513952) (lf 6376104027) (lf 6376104027)) (lf 8657838145) (lf 9150539909450900865052)))) (node (node (node (node (lf 303113) (lf 8265006123018195828766) (lf 303113) (lf 303113)) (node (lf 11745419407) (lf 8781695088973470040072) (lf 11745419407) (lf 11745419407)) (node (lf 12839492372788973043740) (lf 13288128548) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3326223)) (node (node (lf 46731190542357) (lf 9298113878533520130106) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 6493920524759159963662) (lf 1531963) (lf 1531963)) (node (lf 61029942616135) (lf 8560289157077627813956) (lf 61029942616135) (lf 61029942616135)) (lf 3219847)) (node (node (lf 51129505521677) (lf 16577495108) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744801) (lf 87970862596116) (lf 141300197744801) (lf 141300197744801)) (lf 2023669) (lf 13423370284)) (node (node (lf 106113677893777) (lf 7305604282303086018568) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989319) (lf 1153006175592775706) (lf 6375989319) (lf 6375989319)) (lf 141304224768189) (lf 1144030863249358932))) (node (node (node (lf 13356032135) (lf 9150449844055423057960) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961000) (lf 6936669403027247153164) (lf 105564995961000) (lf 105564995961000)) (node (lf 105785658228184424664121374) (lf 882802289357127728) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391797)) (node (node (lf 10671546515) (lf 9298276022413756923988) (lf 10671546515) (lf 10671546515)) (node (lf 33539064438813) (lf 87970459942926) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121032807) (lf 17180917840) (lf 8121032807) (lf 8121032807)) (lf 13087408172)) (node (node (lf 121506840682637) (lf 1112519964609069148) (lf 121506840682637) (lf 121506840682637)) (node (lf 1859779) (lf 96766955749396) (lf 1859779) (lf 1859779)) (lf 8389566517) (lf 954870336271843392)) (node (node (lf 1368103) (lf 792708304429416456) (lf 1368103) (lf 1368103)) (node (lf 14698586323) (lf 7305703374689027883040) (lf 14698586323) (lf 14698586323)) (lf 115457138711701987074490430) (lf 6862945485923151052828))) (node (node (node (lf 13691388045) (lf 109963242799148) (lf 13691388045) (lf 13691388045)) (node (lf 1098979476296319124) (lf 846753699786424332) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690051153) (lf 140749300564016) (lf 53332690051153) (lf 53332690051153)) (lf 3162443)) (node (node (lf 828750302635278484) (lf 16577036300) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139101174472861) (lf 882783597659455502) (lf 139101174472861) (lf 139101174472861)) (node (lf 1117020815994978472) (lf 8781695136252470034526) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 878300893584719896)) (node (node (lf 88521357582479) (lf 8190984947447971807240) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486430125394151096454) (lf 120956211920916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2040055) (lf 1008923977362178134)) (node (node (lf 57727649128485) (lf 7231970428395444469768) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002017000365523092) (lf 8781532972581023940640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70927023808609) (lf 9297942725255005323292))) (node (node (node (lf 97316511015053) (lf 1144031961552699436) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362543157) (lf 108861046964236) (lf 4362543157) (lf 4362543157)) (node (lf 140752589668512) (lf 8117459212916736180292) (lf 140752589668512) (lf 140752589668512)) (lf 3514795)) (node (node (lf 981886983952621714) (lf 135802839924772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 8781650056275731136526) (lf 12819325087) (lf 12819325087)) (lf 131407076245678) (lf 1008913529384468508)) (node (node (lf 35736342749213) (lf 5903624711100845686792) (lf 35736342749213) (lf 35736342749213)) (node (lf 1794253) (lf 792718202181648410) (lf 1794253) (lf 1794253)) (lf 8389615675) (lf 1134992877669023772)) (node (node (lf 12483674274) (lf 8560181037701221892104) (lf 12483674274) (lf 12483674274)) (node (lf 14832853203) (lf 882802288551657508) (lf 14832853203) (lf 14832853203)) (lf 141304358772929) (lf 9150593952646429409308)))) (node (node (node (node (lf 565261) (lf 9372080983420424912926) (lf 565261) (lf 565261)) (node (lf 8781505959783715618958) (lf 639588118269378572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103322218653) (lf 120952453726244) (lf 139103322218653) (lf 139103322218653)) (lf 3162395)) (node (node (lf 117110136316053) (lf 954873085050912832) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107355) (lf 8117234003248553295886) (lf 12685107355) (lf 12685107355)) (node (lf 131407277777095) (lf 13288210502) (lf 131407277777095) (lf 131407277777095)) (lf 3441021)) (node (node (lf 51131384569877) (lf 1112516664463523908) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197695665) (lf 9445453623052120358932) (lf 141300197695665) (lf 141300197695665)) (lf 2056439) (lf 1144021519413788718)) (node (node (lf 123708011454609) (lf 8781343808202534502408) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989263) (lf 130852219371546) (lf 6375989263) (lf 6375989263)) (lf 141304224719069) (lf 1144037460319125600))) (node (node (node (lf 110511187435657) (lf 8486457129393218813992) (lf 110511187435657) (lf 110511187435657)) (node (lf 434227) (lf 8117261023746805940236) (lf 434227) (lf 434227)) (node (lf 140202833862815) (lf 8560172052492199690288) (lf 140202833862815) (lf 140202833862815)) (lf 3522875)) (node (node (lf 7895918115861830975622) (lf 9372081019704308629600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 891790796242845710) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258153) (lf 122060555403356) (lf 7047258153) (lf 7047258153)) (lf 107215269789760)) (node (node (lf 121508719730829) (lf 1071984266676387944) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377215173) (lf 7305793440084505690132) (lf 125908377215173) (lf 125908377215173)) (lf 16712114389) (lf 1116999922857476160)) (node (node (lf 11342766243) (lf 9127100424) (lf 11342766243) (lf 11342766243)) (node (lf 8043744303020015894674) (lf 8191147090228696973344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 140204578824415) (lf 9150341751067296202780))) (node (node (node (lf 148439304486927) (lf 954865381221548076) (lf 148439304486927) (lf 148439304486927)) (node (lf 1564857) (lf 999876089398722572) (lf 1564857) (lf 1564857)) (node (lf 53332689952801) (lf 8781650074967428808752) (lf 53332689952801) (lf 53332689952801)) (lf 3260753)) (node (node (lf 1269787) (lf 135799216144398) (lf 1269787) (lf 1269787)) (node (lf 4362592315) (lf 8781532962685419290638) (lf 4362592315) (lf 4362592315)) (lf 2064588) (lf 1008913529116033048)) (node (node (lf 87421577519247) (lf 5682236760618164142088) (lf 87421577519247) (lf 87421577519247)) (node (lf 110514274869385) (lf 6936696432321592819738) (lf 110514274869385) (lf 110514274869385)) (lf 2039929) (lf 1117015865977405536)) (node (node (lf 97318121824393) (lf 8560136001704948105224) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609976631495) (lf 990879885126402080) (lf 122609976631495) (lf 122609976631495)) (lf 8658067577) (lf 900822190524940316))) (node (node (node (lf 88520417976457) (lf 9297996778346138517550) (lf 88520417976457) (lf 88520417976457)) (node (lf 8120705081) (lf 1071933684510752780) (lf 8120705081) (lf 8120705081)) (node (lf 15369789603) (lf 999906875724660804) (lf 15369789603) (lf 15369789603)) (lf 3441009)) (node (node (lf 33537319477275) (lf 16577331248) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114325151) (lf 6493947549655459119124) (lf 17114325151) (lf 17114325151)) (lf 7449944145) (lf 1144021518205829148)) (node (node (lf 53330676293663) (lf 7305577260705321746440) (lf 53330676293663) (lf 53330676293663)) (node (lf 119860593524930) (lf 103364428267546) (lf 119860593524930) (lf 119860593524930)) (lf 16980598971) (lf 1116979578671136798)) (node (node (lf 33538124849165) (lf 1044909887320621064) (lf 33538124849165) (lf 33538124849165)) (node (lf 16846151899) (lf 990888681219162148) (lf 16846151899) (lf 16846151899)) (lf 1157564759124410592) (lf 9150620974244193681436))))) (node (node (node (node (node (lf 1597575) (lf 783713199668428830) (lf 1597575) (lf 1597575)) (node (lf 12819243183) (lf 8191345235418162102280) (lf 12819243183) (lf 12819243183)) (node (lf 1810525) (lf 107757508788260) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 792721505079378060) (lf 7084387492795500675124) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12416622745) (lf 140746884644876) (lf 12416622745) (lf 12416622745)) (node (lf 15638241507) (lf 122058944790596) (lf 15638241507) (lf 15638241507)) (lf 3408249)) (node (node (lf 33537051025421) (lf 1112496872717058108) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862469153) (lf 8117261028144852451348) (lf 70922862469153) (lf 70922862469153)) (lf 8657903697) (lf 109964250382376)) (node (node (lf 88521357631633) (lf 8559955857719852957704) (lf 88521357631633) (lf 88521357631633)) (node (lf 14832738445) (lf 8781532969282489057306) (lf 14832738445) (lf 14832738445)) (lf 2072701) (lf 1008908580776837178))) (node (node (node (lf 10134560903) (lf 1008898681950535720) (lf 10134560903) (lf 10134560903)) (node (lf 3288703017) (lf 6936642381429482881036) (lf 3288703017) (lf 3288703017)) (node (lf 9298167940976811278492) (lf 14898937892) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3211553)) (node (node (lf 954862087519248530) (lf 9372062987713613070400) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738222026805) (lf 693632413309550606) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870068535266394278) (lf 9445732873716808532038) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255)) (node (node (lf 86322065875085) (lf 140749501890640) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 9932406804) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1859795) (lf 1035935128759353396)) (node (node (lf 8265006124671490523280) (lf 7231844327605877866504) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040845519) (lf 87966299226144) (lf 16040845519) (lf 16040845519)) (lf 16980549821) (lf 8264898033328603856920))) (node (node (node (lf 900812294115631238) (lf 9371954888128416448552) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466515) (lf 720652911562194956) (lf 1466515) (lf 1466515)) (node (lf 140202699514015) (lf 999895880608383024) (lf 140202699514015) (lf 140202699514015)) (lf 3408193)) (node (node (lf 10330428896601853558792) (lf 1112497968739041288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 95509714830349899516968988) (lf 7231916388498450808846) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 136904835915977) (lf 130856782774366) (lf 136904835915977) (lf 136904835915977)) (lf 125357412974692)) (node (node (lf 1302559) (lf 5682227753418909384712) (lf 1302559) (lf 1302559)) (node (lf 1026937276964839618) (lf 8781532965983954173972) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16443547861) (lf 125357748936804)) (node (node (lf 15503515811) (lf 7231916385199915925512) (lf 15503515811) (lf 15503515811)) (node (lf 134705007206597) (lf 8117414157129253093408) (lf 134705007206597) (lf 134705007206597)) (lf 9445881518900173848766) (lf 864776894657429532))) (node (node (node (lf 783713206245908614) (lf 1144019866924613676) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564839) (lf 8117414146134136815628) (lf 1564839) (lf 1564839)) (node (lf 70925010214945) (lf 12617121852) (lf 70925010214945) (lf 70925010214945)) (lf 3195229)) (node (node (lf 120409073885339) (lf 1112485875318915098) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 999877188910710798) (lf 8523341871) (lf 8523341871)) (lf 8523735143) (lf 878297595318222876)) (node (node (lf 7010483411371519295630) (lf 639585919246123016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1044945627757707400) (lf 792718200034066458) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13872528070710259417144) (lf 1135033563021803622)) (node (node (lf 828759099802173576) (lf 8191237149027105013768) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1108007568553853078) (lf 127554087092256) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889394241) (lf 8265006121918684200988)))) (node (node (node (node (lf 106663500726406) (lf 1008893184392396830) (lf 106663500726406) (lf 106663500726406)) (node (lf 105015240155279) (lf 8560289124092278980616) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725718556701) (lf 1071964470836232228) (lf 68725718556701) (lf 68725718556701)) (lf 3211535)) (node (node (lf 10403094675) (lf 954873084648259642) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 9445777877827245113356) (lf 16711688377) (lf 16711688377)) (node (lf 16443547845) (lf 8560280149878373056580) (lf 16443547845) (lf 16443547845)) (lf 3506553)) (node (node (lf 33537319477269) (lf 107764152664132) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197744829) (lf 7231844334202947633172) (lf 141300197744829) (lf 141300197744829)) (lf 1657385142991847472) (lf 107214463729708)) (node (node (lf 123705863954577) (lf 6493947543058389352456) (lf 123705863954577) (lf 123705863954577)) (node (lf 6376005711) (lf 990876586591518746) (lf 6376005711) (lf 6376005711)) (lf 14020102025498824769596) (lf 1008922874427998292))) (node (node (node (lf 11208351879) (lf 8264979106917989695528) (lf 11208351879) (lf 11208351879)) (node (lf 97318524493969) (lf 8117234002149041668108) (lf 97318524493969) (lf 97318524493969)) (node (lf 53332690001951) (lf 999920069864292388) (lf 53332690001951) (lf 53332690001951)) (lf 3375401)) (node (node (lf 10671562903) (lf 1144052857240010876) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 720654008121032718) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274597) (lf 14898937936) (lf 7047274597) (lf 7047274597)) (lf 107212853870620)) (node (node (lf 88521223348365) (lf 16577839214) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 1153002877057531924) (lf 1614019) (lf 1614019)) (lf 8121131093) (lf 1035935129162006586)) (node (node (lf 55528894308389) (lf 8191075019440519381000) (lf 55528894308389) (lf 55528894308389)) (node (lf 184724396580942) (lf 1071944679626670112) (lf 184724396580942) (lf 184724396580942)) (lf 70927023726687) (lf 8264852999531353325596))) (node (node (node (lf 147337511141389) (lf 864786790262095916) (lf 147337511141389) (lf 147337511141389)) (node (lf 134702859460757) (lf 8560009903114404757516) (lf 134702859460757) (lf 134702859460757)) (node (lf 9371954918370892693662) (lf 122057602613296) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260741)) (node (node (lf 101715094446217) (lf 1112492471449255948) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100906021021) (lf 8781442890692871716878) (lf 139100906021021) (lf 139100906021021)) (node (lf 136904835670185) (lf 140753461313646) (lf 136904835670185) (lf 136904835670185)) (lf 139651064135806)) (node (node (lf 52228882915343) (lf 630578719991365640) (lf 52228882915343) (lf 52228882915343)) (node (lf 179227241070663) (lf 990873288056635412) (lf 179227241070663) (lf 179227241070663)) (lf 1040503) (lf 139651400097918)) (node (node (lf 8486285992611741450374) (lf 8117360100739585015816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990909030104334484) (lf 8117450185926272122912) (lf 990909030104334484) (lf 990909030104334484)) (lf 8658083965) (lf 7084333436405832597532))) (node (node (node (lf 927837191354310790) (lf 1135023662652096556) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 2023591) (lf 8191237151226128269324) (lf 2023591) (lf 2023591)) (node (lf 141302345474209) (lf 140750105870396) (lf 141302345474209) (lf 141302345474209)) (lf 3211615)) (node (node (lf 981871590655615122) (lf 1112496870838009888) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575583) (lf 127552879132686) (lf 12953575583) (lf 12953575583)) (lf 140203773452463) (lf 109964250284060)) (node (node (lf 8191210140627843072142) (lf 8781289765007005958152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181426532859982) (lf 990876586591158298) (lf 181426532859982) (lf 181426532859982)) (lf 1121531563521933496) (lf 85771571003420)) (node (node (lf 1425570) (lf 891787498379329544) (lf 1425570) (lf 1425570)) (node (lf 6241869851) (lf 8781695102167609573408) (lf 6241869851) (lf 6241869851)) (lf 141304359002361) (lf 9298113862040845713436)))) (node (node (node (node (lf 565257) (lf 9298113863140357341214) (lf 565257) (lf 565257)) (node (lf 16040452239) (lf 9445777875628221857800) (lf 16040452239) (lf 16040452239)) (node (lf 12839492374438441811996) (lf 990900775847247908) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375385)) (node (node (lf 46732801155093) (lf 9298194943326812946490) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751533025091634) (lf 7305577264003856629774) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 108203214782563847118798886) (lf 8781650085962545086532) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375485)) (node (node (lf 51131384602653) (lf 1112510067393658948) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557105825) (lf 8117288049742616723476) (lf 106115557105825) (lf 106115557105825)) (lf 2056437) (lf 116561319460908)) (node (node (lf 123705863938193) (lf 84671522357256) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449731143) (lf 120956614574106) (lf 7449731143) (lf 7449731143)) (lf 16980599005) (lf 1008923973939626070))) (node (node (node (lf 1122313) (lf 9371810772940340330536) (lf 1122313) (lf 1122313)) (node (lf 97318457376912) (lf 7231817308207136849932) (lf 97318457376912) (lf 97318457376912)) (node (lf 123710025195679) (lf 107763951239216) (lf 123710025195679) (lf 123710025195679)) (lf 3506485)) (node (node (lf 14429642899) (lf 9372062998708729348180) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 9445453619753585475598) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047274537) (lf 1071977664975962192) (lf 7047274537) (lf 7047274537)) (lf 107214061830190)) (node (node (lf 121508719763613) (lf 1112516666208354398) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 8117360107336654782484) (lf 1613893) (lf 1613893)) (lf 7852433461) (lf 963877535526600768)) (node (node (lf 3154452519) (lf 882780298319003656) (lf 3154452519) (lf 3154452519)) (node (lf 14295916691) (lf 792721500716531744) (lf 14295916691) (lf 14295916691)) (lf 141304358985951) (lf 7084306414808068325404))) (node (node (node (lf 112160656195725) (lf 1008905279020367916) (lf 112160656195725) (lf 112160656195725)) (node (lf 1098981675319574676) (lf 882782497342259212) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 70925010329693) (lf 8191345257408394657840) (lf 70925010329693) (lf 70925010329693)) (lf 3195211)) (node (node (lf 828746454143238280) (lf 1112510063635562508) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 139100905971869) (lf 107761669537806) (lf 139100905971869) (lf 139100905971869)) (node (lf 16913301708) (lf 9445804950002544263272) (lf 16913301708) (lf 16913301708)) (lf 878307490654584856)) (node (node (lf 122606352326807) (lf 8781280757807751200776) (lf 122606352326807) (lf 122606352326807)) (node (lf 8486466154191170060422) (lf 127553281785876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2089207) (lf 1035945575126450262)) (node (node (lf 57727112224777) (lf 7305757404690416893960) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269653250196) (lf 9445615759235775758368) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 70927023808577) (lf 6862999529118679597084))) (node (node (node (lf 88520417992841) (lf 1117015860944044076) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825639449) (lf 9395896332) (lf 3825639449) (lf 3825639449)) (node (lf 140752589652128) (lf 9445624786226239815748) (lf 140752589652128) (lf 140752589652128)) (lf 3391845)) (node (node (lf 1286173) (lf 16576544804) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 8781695092272004923406) (lf 17114325179) (lf 17114325179)) (lf 139654017433774) (lf 1026927927893983260)) (node (node (lf 53328528793629) (lf 666607514057605128) (lf 53328528793629) (lf 53328528793629)) (node (lf 1695939) (lf 96767358402586) (lf 1695939) (lf 1695939)) (lf 8523833403) (lf 86871082631198)) (node (node (lf 33538393350181) (lf 9445624753240890982408) (lf 33538393350181) (lf 33538393350181)) (node (lf 16846135515) (lf 891809487940616228) (lf 16846135515) (lf 16846135515)) (lf 141304224751841) (lf 9371954881531346681884)))) (node (node (node (node (lf 303125) (lf 810740295393443880) (lf 303125) (lf 303125)) (node (lf 1450033) (lf 78074720927756) (lf 1450033) (lf 1450033)) (node (lf 139103053717661) (lf 122052099571748) (lf 139103053717661) (lf 139103053717661)) (lf 3195163)) (node (node (lf 117110136348821) (lf 1008916280579457088) (lf 117110136348821) (lf 117110136348821)) (node (lf 16845873339) (lf 8559955861018387841038) (lf 16845873339) (lf 16845873339)) (node (lf 128108608413863) (lf 1071965570347958342) (lf 128108608413863) (lf 128108608413863)) (lf 3473789)) (node (node (lf 51131384569869) (lf 1112519962998456388) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197695649) (lf 792714901499183124) (lf 141300197695649) (lf 141300197695649)) (lf 2023651) (lf 878304193998700596)) (node (node (lf 7084274890716363292816) (lf 9445426594857286320136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7449731087) (lf 8191345245313766752282) (lf 7449731087) (lf 7449731087)) (lf 141304224719037) (lf 1135033559599251558))) (node (node (node (lf 110512261177481) (lf 9298113868637915480104) (lf 110512261177481) (lf 110512261177481)) (node (lf 483379) (lf 8191048000041778364428) (lf 483379) (lf 483379)) (node (lf 140202699612375) (lf 8781532981377116962864) (lf 140202699612375) (lf 140202699612375)) (lf 3195197)) (node (node (lf 18143619751945) (lf 9298276032309361573990) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221912093) (lf 78070694576142) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500738601) (lf 127558113624156) (lf 66527500738601) (lf 66527500738601)) (lf 13423370384)) (node (node (lf 6936696433977169445004) (lf 1112519965414375528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670172896167502018) (lf 882786896194338836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16712114357) (lf 1144021520621748288)) (node (node (lf 11745435815) (lf 990866690986508296) (lf 11745435815) (lf 11745435815)) (node (lf 1744981) (lf 8560081971703559094304) (lf 1744981) (lf 1744981)) (lf 140203773386943) (lf 9297915703657241051164))) (node (node (node (lf 148439304617999) (lf 1135009369000722476) (lf 148439304617999) (lf 148439304617999)) (node (lf 1515687) (lf 792710505600253964) (lf 1515687) (lf 1515687)) (node (lf 70925010329633) (lf 107764756545596) (lf 70925010329633) (lf 70925010329633)) (lf 3342673)) (node (node (lf 32437673631771) (lf 1112485874916261908) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523358271) (lf 9445615749340171108366) (lf 8523358271) (lf 8523358271)) (lf 16913301708) (lf 1035935126880305176)) (node (node (lf 105014032031887) (lf 5903597689503081414664) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595147913) (lf 7231844337501482516506) (lf 128106595147913) (lf 128106595147913)) (lf 13872528070710259515496) (lf 1144037463741677664)) (node (node (lf 128104984289447) (lf 7305793433487435923464) (lf 128104984289447) (lf 128104984289447)) (node (lf 122609976533143) (lf 999887084515360800) (lf 122609976533143) (lf 122609976533143)) (lf 70926889590881) (lf 7822257242551085383708))) (node (node (node (lf 97316510998665) (lf 9150539919346505515054) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 120955675049996) (lf 8120639529) (lf 8120639529)) (node (lf 15504007331) (lf 1044942872669454404) (lf 15504007331) (lf 15504007331)) (lf 3457393)) (node (node (lf 51129505521691) (lf 1112510066051481648) (lf 51129505521691) (lf 51129505521691)) (node (lf 1581121) (lf 6936669407425293664276) (lf 1581121) (lf 1581121)) (lf 7449944113) (lf 109964250300446)) (node (node (lf 10625756950164884652056) (lf 666607517010395144) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14832738501) (lf 8117414153830718210074) (lf 14832738501) (lf 14832738501)) (lf 17114816731) (lf 1134993977180651550)) (node (node (lf 1433647) (lf 120955406614536) (lf 1433647) (lf 1433647)) (node (lf 14967070875) (lf 999895880608120868) (lf 14967070875) (lf 14967070875)) (lf 1157564759124410560) (lf 9298194926834138529820))))) (node (node (node (node (node (lf 1335443) (lf 810734797835304990) (lf 1335443) (lf 1335443)) (node (lf 11879702671) (lf 8560280116893024223240) (lf 11879702671) (lf 11879702671)) (node (lf 68725987057749) (lf 13153894436) (lf 68725987057749) (lf 68725987057749)) (lf 3547567)) (node (node (lf 792721505079378056) (lf 954873084245606452) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 16711622837) (lf 8191345237617185357836) (lf 16711622837) (lf 16711622837)) (node (lf 15369789637) (lf 127556503011396) (lf 15369789637) (lf 15369789637)) (lf 3424633)) (node (node (lf 51129237069837) (lf 1112510066856788028) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288241712) (lf 720657306655916052) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7047094321) (lf 1026927928699289640)) (node (node (lf 106113677910169) (lf 8781316786604770230280) (lf 106113677910169) (lf 106113677910169)) (node (lf 1679501) (lf 9445615755937240875034) (lf 1679501) (lf 1679501)) (lf 70926889361469) (lf 1116994971833925690))) (node (node (node (lf 11208302727) (lf 7822203205952626606120) (lf 11208302727) (lf 11208302727)) (node (lf 4362477613) (lf 7231790286609372577804) (lf 4362477613) (lf 4362477613)) (node (lf 9298167940976408625308) (lf 15570108452) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3277089)) (node (node (lf 2080579607) (lf 1008922878186094676) (lf 2080579607) (lf 2080579607)) (node (lf 35738222026797) (lf 84671925010446) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076843046387410583718) (lf 8781695123058330501190) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506559)) (node (node (lf 103914386186389) (lf 140754065293392) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595480224) (lf 990873288056274964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9224480056518695862450) (lf 1144021519816441908)) (node (node (lf 1368227) (lf 720650712538939400) (lf 1368227) (lf 1368227)) (node (lf 14966972559) (lf 10737713184) (lf 14966972559) (lf 14966972559)) (lf 16980353213) (lf 1008889885857513496))) (node (node (node (lf 900812294652502150) (lf 9298194933431208296488) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33538661720085) (lf 87970325725196) (lf 33538661720085) (lf 33538661720085)) (node (lf 9371954918371161194702) (lf 1044931877553176624) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440961)) (node (node (lf 84122774184073) (lf 1112510063367127048) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187765) (lf 792711605111881742) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608430249) (lf 140752387571806) (lf 128108608430249) (lf 128108608430249)) (lf 126456924602470)) (node (node (lf 18144022454287) (lf 5903588682303826657288) (lf 18144022454287) (lf 18144022454287)) (node (lf 1630279) (lf 9445615752638705991700) (lf 1630279) (lf 1630279)) (lf 16443547829) (lf 126457260564582)) (node (node (lf 11745419399) (lf 7305703361494888349704) (lf 11745419399) (lf 11745419399)) (node (lf 121510330671253) (lf 7305793446681575456800) (lf 121510330671253) (lf 121510330671253)) (lf 9408965512754617893054) (lf 109961632120860))) (node (node (node (lf 927828394321764486) (lf 116561655005228) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1564823) (lf 7305793435686459179020) (lf 1564823) (lf 1564823)) (node (lf 12987084341976450695200) (lf 122058407919676) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277149)) (node (node (lf 102815008776339) (lf 1112511164086730778) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 1071934784022380558) (lf 8523341855) (lf 8523341855)) (lf 7449927727) (lf 878300893853155356)) (node (node (lf 8191075032088930599054) (lf 78074452492296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 127556839325832) (lf 882790193923653658) (lf 127556839325832) (lf 127556839325832)) (lf 141303956185273) (lf 1144040762276560998)) (node (node (lf 1044936280432255142) (lf 8560172030501967134728) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 9076798001593970114710) (lf 130852622024736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034785) (lf 1035937875927810076)))) (node (node (node (node (lf 106505) (lf 1144001175226777630) (lf 106505) (lf 106505)) (node (lf 131404458762415) (lf 8781650052977196253192) (lf 131404458762415) (lf 131404458762415)) (node (lf 12839366271999406669852) (lf 1153029265336860708) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3244303)) (node (node (lf 1220629) (lf 1135017069743407162) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 9445804899425009385484) (lf 12416524441) (lf 12416524441)) (node (lf 1099005867797004484) (lf 8781641078763290329156) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3539321)) (node (node (lf 51129505521685) (lf 135802840023108) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691323553) (lf 7305631310497920057364) (lf 106115691323553) (lf 106115691323553)) (lf 1007733) (lf 107214866432044)) (node (node (lf 88521223381137) (lf 6936669400828223897608) (lf 88521223381137) (lf 88521223381137)) (node (lf 7449747535) (lf 999883785980477466) (lf 7449747535) (lf 7449747535)) (lf 17249050875) (lf 1035944472192270420))) (node (node (node (lf 13355835527) (lf 9297996775047603634216) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783057) (lf 5903651734897633214476) (lf 106114751783057) (lf 106114751783057)) (node (lf 69825498701855) (lf 1071977664975962148) (lf 69825498701855) (lf 69825498701855)) (lf 3457321)) (node (node (lf 10268893319) (lf 9150621005030519259220) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 6493974567954688507918) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500755045) (lf 15570108496) (lf 66527500755045) (lf 66527500755045)) (lf 107212988088350)) (node (node (lf 103914654638229) (lf 17181892736) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 7231916391796985692180) (lf 1630403) (lf 1630403)) (lf 8121131061) (lf 1144021520219095098)) (node (node (lf 55528894341157) (lf 8781370829800298774536) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 1153009474127298592) (lf 5839167571) (lf 5839167571)) (lf 115457138711704186634747966) (lf 9371657643955939688476))) (node (node (node (lf 10470162573) (lf 837768490630152236) (lf 10470162573) (lf 10470162573)) (node (lf 1098981675520925874) (lf 8781370831999322030092) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9371950412022486253726) (lf 127555160834096) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162439)) (node (node (lf 101715631349897) (lf 98415686582284) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557138589) (lf 103363622961166) (lf 106115557138589) (lf 106115557138589)) (node (lf 1117020816129425576) (lf 8560289170271767347292) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 878287699444989976)) (node (node (lf 88521357615247) (lf 76974940848136) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486466157489772093634) (lf 1071938082557263892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 974951) (lf 1008922877850550356)) (node (node (lf 1384489) (lf 8191147077034557440008) (lf 1384489) (lf 1384489)) (node (lf 1098999269653364884) (lf 8191237162221244547104) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 70927023841345) (lf 8264925057125391384604))) (node (node (node (lf 79724190736521) (lf 1144030862041055276) (lf 79724190736521) (lf 79724190736521)) (node (lf 2023575) (lf 8781532961585907662860) (lf 2023575) (lf 2023575)) (node (lf 123709958095008) (lf 8781695117560772362300) (lf 123709958095008) (lf 123709958095008)) (lf 3342687)) (node (node (lf 981886983952629915) (lf 1112510064977739808) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114341567) (lf 130851414065166) (lf 17114341567) (lf 17114341567)) (lf 139654017630414) (lf 954870333855924252)) (node (node (lf 1318945) (lf 9445372551661757775880) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 999883785980117018) (lf 1695949) (lf 1695949)) (lf 2056315) (lf 1008892088102420508)) (node (node (lf 1523886) (lf 108860778528776) (lf 1523886) (lf 1523886)) (node (lf 6376087579) (lf 9445777888822361391136) (lf 6376087579) (lf 6376087579)) (lf 141304359002337) (lf 8412724189696705167388)))) (node (node (node (node (lf 172045) (lf 9371954882630858309662) (lf 172045) (lf 172045)) (node (lf 131403384938639) (lf 639588115316588556) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218709) (lf 999907975236206628) (lf 139103322218709) (lf 139103322218709)) (lf 3490073)) (node (node (lf 46732801187861) (lf 9298276008120105762874) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 666610815545278478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407277777123) (lf 9445777908613570691140) (lf 131407277777123) (lf 131407277777123)) (lf 3391869)) (node (node (lf 33537050976269) (lf 1112511166905303108) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728433) (lf 8191075026037589147668) (lf 141300197728433) (lf 141300197728433)) (lf 2007267) (lf 109964250431534)) (node (node (lf 106113677861009) (lf 8117261021547782684680) (lf 106113677861009) (lf 106113677861009)) (node (lf 5302181903) (lf 122056126218266) (lf 5302181903) (lf 5302181903)) (lf 16980598973) (lf 1144031962760986710))) (node (node (node (lf 92919001325703) (lf 1035937876733116456) (lf 92919001325703) (lf 92919001325703)) (node (lf 105564995960976) (lf 693631313797922828) (lf 105564995960976) (lf 105564995960976)) (node (lf 140202833862871) (lf 8117450194722365145136) (lf 140202833862871) (lf 140202833862871)) (lf 3359035)) (node (node (lf 10671546503) (lf 9372081013107238862932) (lf 10671546503) (lf 10671546503)) (node (lf 35738221977645) (lf 792711602964299790) (lf 35738221977645) (lf 35738221977645)) (node (lf 66527500754985) (lf 1153042459476590672) (lf 66527500754985) (lf 66527500754985)) (lf 107214464483380)) (node (node (lf 103914386137229) (lf 1112519964743286878) (lf 103914386137229) (lf 103914386137229)) (node (lf 178127595274309) (lf 8781442893991406600212) (lf 178127595274309) (lf 178127595274309)) (lf 16980582645) (lf 1008913531800387648)) (node (node (lf 6912548903) (lf 891787497707962376) (lf 6912548903) (lf 6912548903)) (node (lf 14698602707) (lf 96767761055776) (lf 14698602707) (lf 14698602707)) (lf 141304358887647) (lf 8412471988117571960860))) (node (node (node (lf 13691486349) (lf 1135006070465789996) (lf 13691486349) (lf 13691486349)) (node (lf 516135) (lf 76971182948364) (lf 516135) (lf 516135)) (node (lf 53332690051105) (lf 8560280138883256778800) (lf 53332690051105) (lf 53332690051105)) (lf 3178833)) (node (node (lf 828750302635278472) (lf 1112516660705427468) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 864795044787683484) (lf 8117450176030667472910) (lf 864795044787683484) (lf 864795044787683484)) (lf 2064612) (lf 109964250251288)) (node (node (lf 105014166282383) (lf 9445363544462503018504) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486466157489704943750) (lf 8191345242015231868948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023655) (lf 1144031966183538774)) (node (node (lf 57727649128457) (lf 103363220307976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1761367) (lf 108862389141536) (lf 1761367) (lf 1761367)) (lf 8658083937) (lf 7084360458003596869660))) (node (node (node (lf 97316511015049) (lf 1144037459110920236) (lf 97316511015049) (lf 97316511015049)) (node (lf 8120639541) (lf 990868890010124300) (lf 8120639541) (lf 8120639541)) (node (lf 6913040483) (lf 13153992772) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 18143888236565) (lf 2023460) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819226783) (lf 5903651739295679725588) (lf 12819226783) (lf 12819226783)) (lf 1144045712428351662) (lf 1035935127148740636)) (node (node (lf 35736342749209) (lf 6493920521460625080328) (lf 35736342749209) (lf 35736342749209)) (node (lf 1794255) (lf 8117360110635189665818) (lf 1794255) (lf 1794255)) (lf 17114833147) (lf 963857191340261406)) (node (node (lf 26941055082509) (lf 9127460872) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832853147) (lf 96762392346660) (lf 14832853147) (lf 14832853147)) (lf 141304224751809) (lf 8486529180390187106332)))) (node (node (node (node (lf 565269) (lf 864783491727196200) (lf 565269) (lf 565269)) (node (lf 3288719405) (lf 8781289767206029213708) (lf 3288719405) (lf 3288719405)) (node (lf 9298167940976811344076) (lf 130849266335780) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3277083)) (node (node (lf 810733705035423890) (lf 9150593972437638709312) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16845856923) (lf 8781316789903305113614) (lf 16845856923) (lf 16845856923)) (node (lf 131407143526599) (lf 120959567364166) (lf 131407143526599) (lf 131407143526599)) (lf 3539325)) (node (node (lf 88521223397525) (lf 1153057307447263300) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197630113) (lf 882786895388770324) (lf 141300197630113) (lf 141300197630113)) (lf 2056419) (lf 878307492533633076)) (node (node (lf 8264866511433774596240) (lf 720650709586149384) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14966972615) (lf 8560289133987883630618) (lf 14966972615) (lf 14966972615)) (lf 17249050845) (lf 7084252369413516525592))) (node (node (node (lf 110512261243017) (lf 9371900844932887904296) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482931) (lf 6493974566855176880140) (lf 1482931) (lf 1482931)) (node (lf 122610245099679) (lf 108863462883376) (lf 122610245099679) (lf 122610245099679)) (lf 3326269)) (node (node (lf 31338296188937) (lf 1112473779482869768) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311917) (lf 9529753614) (lf 68723839311917) (lf 68723839311917)) (node (lf 8121032745) (lf 130856648556636) (lf 8121032745) (lf 8121032745)) (lf 116561319952468)) (node (node (lf 8117288054694580748428) (lf 1153057310265835630) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 954875284611965122) (lf 107762072190996) (lf 954875284611965122) (lf 954875284611965122)) (lf 16980549861) (lf 116561655914580)) (node (node (lf 11342766215) (lf 999873890375467016) (lf 11342766215) (lf 11342766215)) (node (lf 51132995510293) (lf 8781442900588476366880) (lf 51132995510293) (lf 51132995510293)) (lf 9445881521099734106334) (lf 9371702679952213475356))) (node (node (node (lf 1216014783430770703) (lf 109964048203820) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515671) (lf 96766418878476) (lf 1515671) (lf 1515671)) (node (lf 70925010313297) (lf 8560172059089269456956) (lf 70925010313297) (lf 70925010313297)) (lf 3359063)) (node (node (lf 1270064574955225115) (lf 882803943187972116) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341807) (lf 8191246159524894654478) (lf 4228341807) (lf 4228341807)) (lf 1957999) (lf 878288799225069596)) (node (node (lf 122606218076303) (lf 639585916293333000) (lf 122606218076303) (lf 122606218076303)) (node (lf 128106595131529) (lf 720660608143589402) (lf 128106595131529) (lf 128106595131529)) (lf 113643749955258445950943288) (lf 1035953271707844708)) (node (node (lf 101716705222793) (lf 882780299124572168) (lf 101716705222793) (lf 101716705222793)) (node (lf 1108007568553951430) (lf 1153009474127659040) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889590849) (lf 9150422815860589019164))) (node (node (node (lf 97317584773261) (lf 9371954891426951331886) (lf 97317584773261) (lf 97317584773261)) (node (lf 8120639513) (lf 122055186694156) (lf 8120639513) (lf 8120639513)) (node (lf 1035953273856082082) (lf 1071964470836330564) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3482023)) (node (node (lf 15944730714125) (lf 1112511165563125808) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221944865) (lf 7231817312605183361044) (lf 35738221944865) (lf 35738221944865)) (lf 8657952849) (lf 963877533244899358)) (node (node (lf 10625756967207516225564) (lf 81372987424776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1679557) (lf 882790194729222170) (lf 1679557) (lf 1679557)) (lf 17114816699) (lf 1144001176435408926)) (node (node (lf 61026184060943) (lf 122054918258696) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698569883) (lf 1071953475719790628) (lf 14698569883) (lf 14698569883)) (lf 1157564759124213952) (lf 9298275991627431346204))))))
set_option maxRecDepth 524288 in
private def p19154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c02d4d9d8c3e184402d4cfb874a33ea6cdc3bd06893666014800c9b2f0a141274d278cc6103a68dc07f07a9342e1c0805083470c7c04081a299bf0fb407046a98786149a351c63b0d511a6606486408d2f00a41ad80448d27124c1a6469186fa0f1c1a2468187420d42339c3a3005e01b2325c49b06a519060ed81df04e1185e1d1802f00cd16ce1c18d1a8b630ec466f454f8a9e349a2b0c0ff0c2d15462a48d0a892b153c24a43d98aa20f621d7c551075d152e2a585608acb152c2b2455f8a96157a2b1c54b0ac515362a685b08b5f15342d942498a9a16ba11dc23b049118ee325863a8c33192c30c463f8c8218fa315c6410c55188632086208c271904309436d8d260db2330c6730cc119d634c86968cd71a6433a46398d3218e2318c6a30c61194634086508ca71a4432946558d2219aa1b6c65506d9194e329836c9a770e5c02e46a185ca1a821dcc5571a7502d61dc80b4906b155441a4d298aae34a2689c5551a2534362a98d0c86af0cbc1ab434f865e0d3a2e3c5550b8d17062aa85c087770cc41dd456d8aa615b219fc32d067d17162aa85c48ad7154c2b54251847e0942253c557094d336e2ab8cda8953155c25444a38aae128a66cc55719b112962ab84a486ab0cbc1aa4351865e0d4223fc33308fd0cf6196833c868b0cb41a24343865a0d0a1a0c32d0681335e2ac8cd687bf15641ef43e78ab20f9a1f0c55907c10f962ac83e4842f0ea410b4d4f865a353a670c32d19c1365603c8d8d805e0e8c67b4d4b87420dea5afc3f516bd067603c80cb1b06077c0ed8d4b1b1a06726c9c20b04e1364619683670681363e10884f29ab70ea46ad4d8d9a9601e4187822b04e200ac0324d8b8af607c26c3c0251b0d362603d8ce49b0f009c1384d1580fe33961c28d1498db078c0244bdb841207b210bc02d042e01a25cec15b04e12d7e1f985268c3b1a4c30e4afd95fa042408a8b5e95fb2f6c07d8b8c8ccb2bf43324b5b96b6290451980fd14c92d6e5ad80f902262df25adcbc5020e2d6a543c33106f519e61828c6c8ccf0904672464d8cce19e43264a3d973a2a1c0848a3c973b041408e8b9c9b0b15f42e148499092210c2e9884a9b07008c02042a184820bcc1504a2f945e044407d81151475338e10a8ce2945f360c08e8109145d360e524810516c5360612082a087c715641f14d7f8762149a6bccd790a4d35f607d810d160135ee6b386589ac3057c6b046718d0e19c26bcc33306f5186e30d86910c4535de011806f00d111a61f884688303060432e86298c8218a26bac2ff02fd35ce1fd837a81df0ff40774d71835207ca6b7c3330a4d35ae0908d6b00a118f6349863c85170a2c1904d6d88aa10426b5c37301d935a606580428c4f19e43134d678d2619926b2c02300de019a6b1c02300ea019a6b0c08d07fa03b26afc5590aaa113a6aec5590aaa111a6adc21100d1187e33c861e8b3b164c2ce8526863b00a41ad835286270c4c18e82709ab30914121800c9aaf32ec2308be29aab08540344d53870e015a6a8c32f19ce09c41a9835503760e7c00683b907c1353e1be83c7067d35361c1837a9a97054c0ab82709a4f06dc24a444d8702015a224c44d06ee112205ac0b507c133e62aa82f51a4d170e2aa85c28d4315c42a685cd09d216ba234c469084919fe33f86a0852f154c67c423d847a037414b4d49847a0a5a6a3c25f04b605926a2c6a30d41350e1f7814d01bd35060c983269a7f09ac0b24d3d8ca21a04307424b812a092a31bc6a30c6d34ee0e084a69a7312142934d3782d6092a2b4c553052215a217cc2f909e5197e2a5852d075e158c33f865e9a6b046c51d424b8476092a2dfc5550aee16fa5aec10316b934ce34680c49a6308fc16882810a86094233fc6a30d0518ce31981d88c5f19fc31746898c8e1a1e34486869a5f14fc2d4468d8c0a1a3212ac23f04a918ce317867f0d1505ae319868482cf059c133816a9a5b040c5174afd8d261892324cafd020e2ce2303c6070c9134ae17783289a5311e425346338d3218ca693c57f0b8519de35186768ad314dc2b4467d8cfe19f257bc11315ed349629182709a47151c1294617820e03e458a46058c0a185a690c2410aaa15fc293424f847e093a129c23f04a5347e2b98295847a0a5268ec6a30cbd20d62bb85c09067156405883b107c10cae2ab81c508fa129206cc5150a420f3a068c0d904be0342193c32b04b60c9a418c8351062174c4194d1b8b3e180c20f82910a7615b268cc1511a2f02340764d1582660142689c5f305de170a688c12d00a10c6e18d831104e10d4e197835287ab0e0402943cd879a14641ea4d0f8a2a14841e541eb8162035a0f4c1e904ba07aa686c2910ad9342e04d83d09a1308242794d0785020c92682c6790ccd340e0d485269a03032c04f4cff87f2149a67ec1ff00b933ee1fe837a99f314dc2b54cf7840e01a267ac1e3008933ce022804319e30a3c0f3464f8d22193a677c0bd02f910ee17d85770875182e348860a99db03241384ceb8d22186a674c61d0d2618321d7c3af07b110ee2aa843b0bde170a673c557038209c2672c2f50afe0a82671c3a900d933861c0834099bf0a3c05883e319ae03541cf8029007e0d4a66ec28b032e035a66dc1c9095133660e084a499af02c41f041dd83c20774138449588ee12522aec54b0ab9) (ReplayFast.packedGroup 6 0x213e207838d1a0a213a6d0c35b067d367e1c88d9f1c6d03a60748da09d5b116c1d64eab872238da754c02300ee356a6f5c14b1bd508ee1718575052a1a8c124416b847605ac2e04df7811a03aa5adc37f091d28be5178b5a8a93152404d8df69d4f14ac25e827d0abd3a9605480c29c9309e425f852f0bd23922751c529097e157a11dc52f04753a862a1824e9d3f17dc14682969d3b106c23a48638a5e218a74dcd451ca115362b8854c9d3315d42a64b9782962e5a74ac2831a4514f629e8e949d2f0bb41924e95850e15b2749c39700b93a467488b61020e2f82748c0f902262e525f1c5a109b52bae5f18ab302922baa5f1c14d028e2f8a6b5c5a709b528e60818a389a7b1b0c00645ed8bda0a5a000c14f024235ac028800106de019a689c1c9043519be69e86928c27184c3374563842a344a241c563090533be0878cee851f0a3c0f24d7b9af610426eccdd907960282747c00306560d4a746c02906a53a2e23c84a29d130e1409580509d0f04546ba4e858116031c0514e8386e61362740c2e70b5d363e1d48d8e9cff0a6c0f74e7d870639346e6cd8506f50176305864f1b9a017270ec07300a60dbc70e4e2d87da03f406f441f890e12345af841e915702e41f048858a820f3a1d7c0ab075d218e13b854a90b30e0419f48518076063c06847c1848e07d43e0484f8cb60eb2335c02f07460d422b1c5630cd61a1241cc39706951f161c883ac8f8714b42a542c1870a04ec02b42bd87c638b41f042b3857a0b041598884855f1f0c15487c1054a1f12154c7c305520abc4284837915620e425988368f871f0c42782b910b1215e73e886310ae0a9442e4e7d9cfa216415888509cfb0aac15d884e84a7026c1294e7b848609040f84e798cce07c26a1cceb1a8539de0e981d1130939d62428b5e9ce7090c0d48b5e9ce302cc00642538a92094a737c39100bd39b61b984da8b8314bc2e04e6b8c6e1a52455c4bf096a22aa734c5570aaa13ba6d1cce91a85109e1f6841086db0fac1c6836c8847108c1b9842699e3010c02281bd19e119361f68da2882719342094d65874e359231fc63f0cd1188631086689ccf0e1c0284e658cae0eb22dec0810b79398e1b98e61853603c400381f09cbf010c02280ad0c8135de1c38e029a270ea46bb44378aee10dc6894e5d801a35640e182708af315e41bd4e5b85ca092272cc4af0929086610c815700d5192e1ae80290c95395e30085ff0a6e343272ac5751a9136061748d809ca700bc1d180689ca315c41244e478a5a030c346854a8bab14b42ea8e470a95393e2bb85c29adb0fac6b64e4d87e20e941bd4e4b8b0a136a709ce131a2d39262af8e478d120c1a09cc13900ad391607a84108d530f243544d1989163462721c3fd1c83049468b4d199b4e015a08fc11f1a311a46245869084730c7c11c4e3f88c238f60a38e3b8722367c1d64e398c261972688c07f1a21367e6cf86569c6f11841d64e35877638226e4c2110752085c6e484d89c6735ec20a4e3187da0db2717c32f08f611e4006835506a60e7c05a4e2d873e0d4a715c60b1c2d38a61fe816c9c4f151c1274e2586ce3382711c57b1b0138861c380529c3b01cc70e4d939b26387e0b080669c3b081c034800303d9386e23c85269c330fec1fc8e089c2f0e5c02d4ddd86be377270acd6505ee35da2e0c2770abd0bd62bf82f50b81384e17980f09c2319d42c44e0f87620f3a706c14b08ae37aa705c40107fe3826243848d0a4d381e09580569c0b0e04701c07d00a538061ad8d4e9bfb008c03b8d930c8237f20aec15b02ba19046ffc2711bfb03346c143e581720f9267bc02319ed37ee03b8dfa9a4f0fb46f9845719d6349a6fdc207030537e61f88d4c9b27019c6c980689bef0a141284df582c2058c1384d9385ee364a6d6c4571b5933de03b8cf69be705241f780de9be300ac01682708d270e543494b9d82ba2e726f7c3ed028e037c0bec61b02f937b61f681471b3a037a6a5c32f1a9537ae6f3817d1bd3189c3084de78736052c02d4de5850a035a178c2f10435192e1d0864a9bc701ec0284de1870e01fc02a4ddf8a7a37126eec37f09160d02636c08118d9376e10181ec9bb3027c2a480a083b715ec15040c98192076a6b1c159074e358a6aac07500460ea46aa4dd788da10921a4c39509260d226eac38309b1374e04f80a11ba315241274dcf8b3e136a6e6c34d03fa12442794dcb865a0dfc1bd4dc99a5213ca6e3c401053e03c26ddc39b1b753716143856a9b870d3469e8d3a9b832d7c1bd4dbf87fe149a6dec38309aa168e2d18a878b2a2d7c54385269b77053402d4db9870e01ec0294d51875235920c1c1e30469054e03a80230306055c0a985bd8c8201022d8c5990a4d033e1c1859f09a903261d0808100520dfc1ad8da5067e01141a880cf019220cc6a885bd041e13d20edc08100520cbc1bf835b1b4a0d0419f80450196121c24581db094a16c26dbc58509a936d630186010aee171a69cc4891a7136ce23c84a49b630dbc26c4daf8af6136a1cec39d19f936b61f5840e99db033c6764dab87ba02ea2d8c5b106a9340e1788d8081cb03941ff84011a0607c20d1c37f091a13742a0834482ab0c7c23582370472081432080c902aa068a6d4c37f091613626d3c4dd083a0d126d2c35b0052010a6d1c10301bd36862c082a09b3f)) (q (ReplayFast.packedGroup 6 0x1eac0ba879e9bf30e147014dc19c5618220acc37f06b205626ccc5850821364e1c18d4a9ae306041d64d5988de1e2a121c32f048609146cc4cf781420a140524cf589123702127c02f07460cbc1274b7d84ca35c4252424f849e3a3c76b49358c0617fc2b385b904e124b64968cac925f151c293492d88ae32aa3d4c5ad0f51244e27d8be492130dfc1a048f7891239d214fc48d01ca0a7c71a48f189f6321a289c4ff1915082e70e820a882b161420a433d802a253a105c20b00ee26ec14dc00f14b1082e009820a841b05246f983ef16f9082e00c8077129d06761d38df882b3122c19e4157829210ca063c077137502ee0468ede80ef02ec03b8ea9125901de03b80bb0046055c491851b018e081c032814f1d8e0a8472b8505125d031e03b80bb0046031c1af892a82af387405d88d302b2055c27d80770046031c1af80bb19ee24d20acc0bb11ee10a40ab8077004602ec134826f040e01940b484fb004601dc1038065018e0d7c05d88f11d8e0a6c0718909022207ec3b64157924602ea063c0bb0a26244a05dc0bb018e02ec7548153803230a2063cea91c3a2a0a05dc0bb0046031c066c32d1ab1031e2898910817738746fd80c7041a0334011807702ae05640ce864103be054c05d40c7818e082c67a84fb14e933d603b802306be2a02106c077074e387c6c9825b1bf9082e063802300ee0d7c07384fb02bb006460c40e78032309a063cdfb004601dc103806501ce069c0ae80c705e607ba0aec07702b9031e03b8023018e01a41d38065019a397c0b4836103c63922063c0cd004601dc105820d19ea078c3208361018d37ee70e8dff1bf63a8c77bc4fb15013a8e6ff80191bf613ec6134dff9d0a29d26c6c36f1b9d29561be8424944f3634513801d14a9363600c8017163d33de1d38cf69a4b0ccc1b884db1d4613625bec61d0cda10ca547c505151d2c1607f8b7c8c931924082811d160933d67248dfe8a2701dc6c68513066a37ec1b0451d840e07b2289c2070a25031e06380428a2733d419a8077004601a477b8d250a2614742478db09a4b008c03b80651d8e0bcc72f47e98a3634923f3c7e709661fa2714ce2901e13c6e104831f046d3c661c583ac9e2f362c6814f158b0e35b2789c14915492bce1c78af29c5b051c7164f1186ba0d42787c20505313c3674183ff1a713c2e2c785269e13052c70b4f0785de13d202ec397074a0172782c3a518493c0e2ab855309a107760ee82349df308fc77c4f018b6e3bfe10484f49dfb081c3394efb8bea377a72bc317046d36d67778bd89a1b04740828b8c8b8f36d472b8d0d0a2a171a773c02906a9048e2a985550c0103be0a88123053603ba770ccab077e2d2a742c0171695093e0178350817702ec1ef851907623b84742812f049d3ac622b8eb08117022c7734ef9850209c277bc241048607ca310cef70c42193277bc3ed077e040c207444f87c6113a77ac38f141d11262ac8555089120d62f888349de70bac1914bdf86022f7a30dc61b1db93bc62a283ca9ddf02f45a54eed85de1712775c14907de10ca774c36906a53b9e046816883d702d405280a1050a07aa772c45313593b8e1d485550aae085427b4ee1818e022c0504edf824e03c205dc0c7011602ea073c06906ea0e9c00681f300ca02ce05980e69dbb052476c4edb88b6355a76cc0fb1ae9360e1d18d828587091c1614ed7816a003276ac0f701bd3b4e1f680fd081d381e1c28e069da30c1422e817e9cc704a473180569ce3043c1df8dac9ca70bb419040e785e6039c0b44b6388c62bde181817e80d7083403582ed046d15862b08af7021604645b14af78ac22bdc5824e1f8056387a6c1c5570ab200bc1ab4b0b9b06047408c8b0a9b072f1408b8b1482af01e4106815700c908661f683eb133105660658d82816f01e4108815904320ea427a80b7046e148c18f85c288d326bc27f89b0819b39c403b8e53041a082c30b83a3065e008c7248d831ab203346fe84691d9f155c1ab4e7183be078c03b8e53041a082c30b83a3065e3aa40118d5908d20d5c2ab832b1ce137061c18dc09d9b0e0c26a4ecb86de136a764c3ed07d62e3a6c9c3a7004601dc6c940e187de05240704ec7840e07ba67ac02300ee33d2762c2071cfd3b0e122824101e136fe2008dbe9a0707c468181ec9ad70e0c6b54159874e05640354ec18a2a147c24740b784220ea46c78d5b09ea08d411b806b016e0bec1448ce688d3156405c8270826b0e0c2d3813508d139c60118e710c813a8e29f848e9c93031c6c1402581020092717c51d1c5d175613d85d49bdb03f46f64def81fa37ba159c2291c910aa615982a89c8f0e2c71b4dab84fe391a693c0fd1a4d05ae13b816a8bb7176c7514d19870e3462018c0311b5500060388000869b0e5c1a64e9985c63a6272ac2e31ca908661d482188a9f12c42a74ebf870a04e275ec3810689094e1428252816b156405a4ebb873e0cbc6fc4eb985d6086a6b5c5a709b933f61c18d6a8d3313a42194479841208da17cc2f909dd012623c84c319b1009e1ad8340804b0094021869900890096013802519da19040244299853207ba337c3970cde33f21afc35f19e93ade1cf837a99cb01c46724eb581320032759c38d08a60eb2756c38d1d593ac61f584109adf0cc46b74df381ee37ca757c3eb0726194a08fc3fd023d) (ReplayFast.packedGroup 6 0x14c42c4869b0d0e176c3d9803f0fb508f66ff87be84030b7c14a41b5844a12fc13e87970d061a2c318862f036a21ec0b28895036e076401a88ea836b089427481b505ca08020e2cd3505a20a8c1718575047a395474c824901b610a4519881102ca139440c40d38aea18dc6a2823d1caa3a643b98814805b034c0168d35061a0c5c16782c7050a1db42c18039038900fe01f88ea81a700b469a830d062e0b3c163876d01a623340e2c04f03963be447c88fd03ee2352069c285033234d4069876d0be60c340e2477381b610a4519402d83320a140698d351e3200b43b6ccfd1a690b862478b5b067d00b669a8099061a066416782c7050a08fc3b68785050a026469a8773059e0b1c11f8a7d12523be40168e9105c11db60cc88eb007629f4494802d1d221db23c2cd350be60c340cc81c58bf60a1411f80d71252361c0e284d1106e32f22fdcd350aa60b1c2fd8dde838f0bac0e38e5c8eef0dc426d45618ac21ddc51d8a2d01ee29223bdc77b16ba2c323bdc0fd021e2bfa016cdf7017603ac5ce837706f200b23bbc7771a5a288a3bbc10f01fa28823b9c1970f8517ee18681cb1df1160e0e581e481bb23bc06e8ef8849b09340e588ee849b0b442fd41cb834e07c20e2cd35049a026416382d1047e155c77c81c50ee6160c6b781ca8ee70de4006477186521bb617581ee8bbb06646f240dd8892037204dc2850136034a25ec14d0c4103762a985590eee239c49c80dd097909b669a82d109ad00b6016826c81bb1bb43b880dd0ede17743b947718f1217743c246ed8ef217743be44bd8ee21e1c06e877a84db099413684bc8ce328ac51c8a7c897b397403444098e121ddc3b7840919750b8637181ba847b0b8411e44678ce2119a25bc6ed001912c625b84b10ff112de25b87b7095e1ee225bc4b7097a1fda5f0c02300c92c162748e5a868b0dfc1a2467f8ba619fa3e1c03901ad14c629685310ffd1e5e13e87c28cff157433f8e988f2b0e1c26a478d9c562f82204c0f50f1a10223bfcc650236042458047778f2a1e5c3bf842b0eed28f651e8c668f2f10b421787969467061c1768168838f0bac0e38ef88e13330466340eb830e03aa210c37106f21082324c7091466192408c8b0494671c2451943af88620eba69acd970a8e150c26b47958f361e542188778920f3b9c1a883a106551eee2a985550bf512d625a84bf09661ee225ac7bb096a1fea075c2ed01d523be2aa82ef1df10596175855703923be2075c0eb02c923ae0cc80d6919b00ec66e44bb890212e425d47098e1223345108109145923360808d348e13045c32445cb8b962112258c7fb09621eea075ce2901d5072e0e281ca89771c2425d87608397072c75a478d881a102c3c647998f32232c46a811511991e663cc8907022223ba3ccc113023a23aa3c8c57b1b0110263b9879108121e620dfc27d0cbd06ee0df81ba9c37386c76d469982960fac1c884610c1a19b434c805e85f30be4727405380de014a792ccf909e13c2e10481ee837706ec0064e33882e0f32708c4e90ba20b942af867f0b5d2e5e0de821a95d70ea41bd4aa788c238cc71b45c195d62d845cb8aa68a5f14bc2e0881b9c221a12292c4d909b612242428f0a8873160468141d788722fec0eb89bc887310e462b81d1140d10e60e981d513990f9621c83e48a3f149428f840290232044274881a9e47149428b83ca9e43052c0a38b9e9e3f137c66d4f1d835a309a78cc1371aa53c06132825b03c93b7e1968e1906f539ae70c8e829c7311846bd8eaa9a93385c71c8f189a6f0e946e5487786fe3682439ce09068121c603d83628c3f37cc30f86111bcd203e2b985891cd635222c6c2831d41162e2c5850f0b1920362978d370b811a2618386890b81202e4058871101a10c443b480b90e6202c215880e90e710b421788729db700a41ad8da5008a20cc0248ee69daf3ab471c8de69d6f354c1ea8133010d387e1bf8e1e9d470d6c0148046967307440ebc1d7184d042e089810b167133d60a48cf49baf0e0c6eb4d25865a3492715c16f1db5384e0468e129bff0b8c6ff4dc3870e2f8a2edc27d0bb516ce09185b29ab702f4751435f81020d7a2dbc5b7074a13d427781fd0922370a67acdf308b603dc05e817c83bb38ac32c406b890a33d2015cd5b0056084403581dc9b93356c0178dc89b0b13bc17c8d849d53149428b83ce8bab0b742ea4de3870e378a751c10f1c1933a60a6864d19d2385a6ebc59f1bad39d60a5845307d6103c33186690c1618a402f822302fd378e0908de29cbf39b42124e5787fa0cbc75b4e49825a354a71aced90c4a38ae30e8e2c9c370e7c014835300920112707c3a51e0122961fc83fb074a16dc26d84d909de166470d469f8d3e162223ec1c508fa129a3ecc1471c2d1f5e29d8e0e8fab071400642af9d9613d2154c2af05521f643ea82a70fad1f6615b82ad0fb1227e71588a5113e176445c485783ea215a452c5d70bd62292715c5e90bce174445140af815a02bc0334a3394ca28940818a32998338ac6608453196538ae22a84591955331e6638cad08be32ea70fce09004d380e03482f700cd37fe2ba82949bfb0e0c6e74dfb825a378a3f2c02f07460d4a06fc61d01bd1eae0988e668f3f0e0c726404183ce01020bcc37f09160d641a0417586fe122c26a417182ea05e40b887e482eb))) (q (q (ReplayFast.packedGroup 6 0x270a2efc0210a6117762558d248b9f14c400d8e21150916ae2ba8a848b0739a449f4575803614c22a6c32f065a0d822a3c5070a063352298c32d1915148619683310012032c6ec451186fe3b7a060c0a702ee0302285c0a904fe34cc2a544d19c5624b225ac0291e2112861fb8d9287270e4c0a5805b1bd235d224ac1151e2910fe1228658867f14146294111803e2322085c33f0216044408a810d1459108e0e48d2909dd0eee1e683ba880f0b3c48442f38bc20bca145c2eb045e065e0cb828a867f2c2c0858a2302362922085c40702160cfc532440796162902179c4070b1506be2f18229060d037607182f301b905ae25c81af02d5106631d869e87b312fc0d5816a85bf09fc2e980a91d4a185430c8d1d0d1e0f64288854a81ff19c407f82de881b37c403644098a42145406c8a5507a1025e04b80930da506b637086e7035a1bd21d7cd471ca5072627781c909e90cfe087811514490ca66b98d78864b0dfc439430d86fe0cfa185c47d094e0ccc006405f87d60e44230869906da138c270805f0c2610ca184c06b15d50b6629e82d882330df46d083c1078a009c014835b06ee0fd417282431c5e149a07fc0ff022e2dec67e811885cf05146a442e58ab2155c1a7411981fe04645ca42df96a6041c581416d84be096c0b6406b86ee01aa167ce191a6d0b1e13b880c852b163c2cc8d6e8427069c10981ec850b0ea410a81ed03de000c005806d01d2070a136c0710f55094e094844c849b10fc45541b9837213ac24a42459ace392c208423d88a60fac427423b886607f42d584f4844b141c61842019b1a35320ecc38709b1072e1db843d0805071e78b84da838b04946a941c3870e0dea0decda31b7506ee7018168836f00cc2508352836b0e1c029402b875200aa0d9c37f1dbe0d12061c09101861a34431419985d217e41658324830f1064238416588620b9c1d7854d0cc21a9a09dc5f105a20c8a081c2d10bee0c8a062c0a9018903ae1d882bc81bb0b3471140d78b7e136a06ac13b0b4e397a069c13b1ccd02ee20b83ca813700bc1d18ee8813301cc1ea404f906221242e785df0bca22e201bc23f048a3402016c03719ba00dc14280d71a6a0c641858187006e00b416782c705a20a1406a8df70396037201bc26d050a00dc0658d22806f00b469a80370bf60b1c1264037850a09b46918099006e17ec69a82c705a208fc3b88309009e026c2688f031df21ddc6c387d4813734d4163828505a20b3c136802d006e348c12980990ee201dc075803b046a07c4211800b0386071c477855908921022027cd3504da0b442a3804f08f62d6c26d404f858e07c201bc26d0a8e34d416382d1050a3a5404c84db006e0dc400686ed08f60ca40f18b5a805b34d40cc802d19fa11d201fc2eb045e0ca2016c199013617ec69a82c70b920c5c2f9802d0402034c206803f009e155c05d882310de21ac42d88690bb60b8c2728e9b0d0502ee20682c705a20a8c0da88e90206043c73688e501762372027c03f005a0804069840d0be634d418683170b92066404d85fb058e0a8c77c81b30bba00d402781b50206059441588910bb609f425f863282cb06ec29488b5036e3954457863902ca1a94350887c837715cc2c4880f0d360b8c34388b50bb620fa081c0fd020e040c51f8f19161106d6112821f107e20ac41381650476139441d404f904621bc43585db0ae214a440d403f83320a1406b82851a6a0c3411f8ce7005a0804069840d0332026c01c878f1a6a0b3c01c826d1d2a0264142803f061a00b410080d30be617240cc809b058e0b44151804f1df21ddc0dd404f809e10340da8793111a06de17184e51caa1a8c72841b581fa041c46540d38be634d418685c90332026c16382d105460a1411f81b5112622dc069883d19ce22c4272823a81a734d415182d10332026c2e48201036a0b1c44985f3116e034c31685fb116621b41868285044a09f425f80d7006a07640d981b71df2155c45841b58be634d42e485fb058e0b4414281bd10ba225c44c81c5036a20ba0e2cd3505a20b1c0de8285007e223a0dec5f31a6a0c3418b82d1050a06f443c81c51df208f401f88ac847b212c11288fa838b34d416381ca837b08042f98d35061a0c5c2e482a3038a1a0c11d85fb1a6a0b4427484e5037a1e5c4418165117906f669a82d1050a08f44408847037a079401c879c847b08fc0b28ce71051071631b8d450389080611e823f050a34d415182d1058e0b3c2fd81990136172418685f3052a0b943ff87ed100614c410086830b061ef4673803f05bd08062ba82e30c6e351410082490fa613940b287fc85cb15cc2c485310a521faa11ec2851a6a0a8c16882c7059e17ec0cc809b0b9217cc14a869b0d2a1a7434386370cfa08f40e782e50b0615cc2ed82010fa2059425a850a8b0734d42e48199013617ec16782d10ffe1e5c3f6450b844a176c3fd880109ca142a172c7c90bb61f2a11ec6951a8a08fc1428d3505460b4416382cf0bf6066404d85c9061a17cc14a823d0f7a200c67382e30aea092427287fc847b1a5431b82851a6a0a8c16882c7059e17ec0cc809b0b9217cc14a823d0d2a351411f82851a6a0a8c16882c7059e17ec0cc809b0b920c342f9829519ce00fc17287fb10020b8c2728e5085cb1a6c343852905bf1f9c2ae42958fc21f8c3ee87df0ae2) (ReplayFast.packedGroup 6 0x9642f6413b820614c402886bb0bb21b32081c1030d3e17242fa85ef027605ac140827b039e08fc2a182df05661b3416e8249060e0a8c16dc29504c23a82159c49106660cb4255848f095909263218d450c8e1a1c09d82dd050209ec0b585c90abe143c2728248839f040c34f85ef0d9a04ec0e786b702760b74140827b02d6172425982e90d110a06081869f0bea1b220b5c1030d3e17d40b586c884af08fc2a1852682d70b6c14086c704ae05ac09d81030d3e17bc36686b70d620b7415982e9856e1aca0b5c2570276172426186b70d8a1acc15b816a85bf073c09d425782061a7c2f7813b0aae150c1998331047e149c2bd82570ade172419782df0d0635143668b0504923c7c35a42df8d3e155c2a18333066208fc2938591027609ec2e4832d0abe14b468786be8503040c34f85ef05010b6e081869f0bde12ac140c1b90d8d09f615b870e84eb39ec14a425785ba0b6c397419f8bbe1cdc2f3873a8207067c08186c2845709d4338419f9cf6067a0e7c2270d65067e028853102460a5434f413b80a21aea081c0510bd61aea055c0090dde0284324405184ae02ac34f800b000a002435f830b02de0c5c0e785491a620a0409d86ab011e1b34028810306461b242fc8d3d04560b7c1ef86c080a3095c34f81cf050204ec3668d31062e02ac35f8549061609f4356837100a20de41988375065e099c1768e13089e067c35783e7082e173c36041cf862e1a7c05586bf0a82095c0058005001218e420b8d3d039e0f2c12d82e8839f002c00480050d3e02ac35f8541061618e420b8d3d080a1adc0b785c90be21b341158467039d0f2e18b869f01561afc2a082570a620c8c12c828d0c261b242e986cc862f18cc34f430b8d3e02ac35f854104fa1ab412b837100a2002c30c833306620c9c1e582690a4e0964369426984c209a4190425786e209f402880ab0d3e0de4199800b066200141ba8009061617c42fc831f062e39ec35f8d3d0d9a1ab42a0822b0796149c2ab8e691aba095a1e5c379001215ec2c880f1145d0c2e34f8e7b07961504309830a87a7175c2e8875a81770cb419880ba879702ac35f41c98a82072213ec69f01560cb419886bf0a8210741e541cf8d3e14c443185f70d9107261968331083a0f4a0dfc5d10bce1d720dcc333065e072425140ab8d3e0ccc0058331000a002413e8531094e15542bb80ab1a7a39ec2f385270a6e1b22055c69f094e10ec35784370d8202ac177827d1c9e10a42bb85550372073c19983311cf6149c29f8537097606fc36444a784fa0c2e298869f0d9a174474f86c884fb06e434f800b000a00242f885f90bee1b3469e86c9097e09f4296822b1c2219fc35a86b904820a54366800b0012001469e822b06f20dd46ae8e6906660cbc66d82578aea24da115c6a3061506e634f800b000a002435884a70d2a12a436686c70aea131c2e485f90bee34f4364852d0966157434186771a8a06e436286bd099624ec49e8294837312a4363869f0d2a1b3400283750372396435a825704560bac5cb85af0d46019a263c69f0a6217443648569099a1af2253c6b106ea129c0e484c709dd129e31884a705121a7c00585f10c59129e1998375065e08ac25344e789d2139a369c26306411b2e61f8c4f09263142351c42908561a8c360454f8cee13942a7430b885e1aba0e4c00506ea002419781c9061613ba353c2831c4d1a961998331047e24ba25cc5530aaa17f2256c4b9095a12cc3b045cf886228f2264c4c90b9d129e27981c1094e131e26386bc89530ccc19784a887bf0de41988375065e0f7c1f180b908951a8e198832f01720f9a34fc68d0d9510b6216875689cf139c3b3469d89ca1c620d7c279035d18de155872c835f0b6c15581ae850f0b6c155830684eb114431b413b85de04ea081c2870205092e13a824a8d3700a4483424d876e09320dbc3a1036d1a5617788348d1b16143bb429f84820a7a345c123126916de1cb85b686e70dcc452467d822a2d8a2a8c14d16c114ee19683310a760f4a04bc32d06621542048c0970e46024436c46378c6e175c39e46718c6e1cda330c5e50a6118ee2a08639865a0cc41e546378bd617643ae45df8bd6177a319c00b0c310b461688d068c630dd41758f068b070dc402b44bb8976160a317c32d065e0d8a05dc541017518b61918619859607c2174c00b1de60ba41914615801607b2174c2e903e512e63b184b90ebd184e2aa85771add173e199832d0b9d16ae2d58d248bf71d2425f87048b5714c419683750b56243c73484ff123916ae73d85aa8be7002c0f845e58bca17642f487688bcb1cf42e8873a8bbf17a43ad45ab86e2002c19885de8a6314c42d545cf8a72123a254c1c1095115d636384e50d9914c62ba8531124a249c1b8833300160dd426c84db0a7e2a1c6c585a88a6315d42988f19003e2d422c1c707097e1d822bac575065a160c6298e211aa635dc03985cf17aa27ac56e85e500222d1a2f2cebf024a324471f8b868b9f160c6298e2100e635dc2e7858318a635dc19785e5002a27d22f2c58318a635dc2f28d53002a007c4c48ebf024a282c4ce81dd1c8d17962ba801513610ab62f28711055a1c7a2f2c2a7054a1c322c1c5030b0639ec1b8800b066234942efc4d909b6362c69c458386ea160a2e7c01512dd15d62ba8a850a62173c03d85df002a)) (q (ReplayFast.packedGroup 6 0x2c0028421037e15040e7803702d614c42c88d6f0036234a01bc32d066200dc1e8400b805a0144196832f035e00140e7803b005a01441bc832d06ea002419783630a4218ec1ef8075088e1c243a786f30db6002c04980ed16962d241738a98807700140e7805106f20dd401d858f0b42015c0b2818b089639ec14a85590aae39a409d8a3d126e1bec27286f680af39ec12b403b80a20de40048ec301e203b42bd818b04ae0592005c52101fd00160028efb005a073c002800b007600240dc80bb014234c41b880570a860de42f28531011209441308283018615ec2c880f10156192437d86e3032e1be437482a70ba902260028009001600b40dc80bb014234c40e785e50a620dc402b823f06660cc4088859c80770014004800b005a06e405d80a11a620dc402b8543039e00ec2988dc50bc900ee00481b9017602846988543047e0ccc198832f0bea1cec01d87350ab20f8c2ce825f04a100ee36a80a90dd6172402887330a5a024c6d5850b02de00d4044820b0105002e056800505aa08fc16d4005800a106c0288195005a06e41bc8375001218ec23a846f014616840a0800b01e6357c12082948017001406e841b00a2065423a85f9001200b40dc863b014616840a28051032a11bc228832f0282057c1138acf18ca35246314005805a06e41968009065e0924005809f000a15ec71986ef0dce1bac3678535043e09cc12580950c6a181431780350182031436f83e50de10016005803b06e2002404f80050a62164c2c880570c91001604b802d0012027c005857b0a2a148c28d8249039e042c2e4832d1c6602441b88333000a0dd419785e509fe153426283630ad613bc12f825b166e16f42d184748217089c16b8c64812f0cb40168009013e38cc048800b007609240e78097021614c404883750bca14042a68b4f098a13ba085c5930b221dfc5a64097801614242c78530801739ec12481cf04ae19842d0803b0016340a01dc3791d860024078857b04ae0144076818d06e20ccc0058331065e015c13b8263007635bc2ce85410a7e166c05281ed17b6042c1168cdb096206b42678c26807701441bc800901da06341b88057005a025c041803b013e044600d8110812f01441bc800901da002c04b426386e2015c1bc800901da0144005826284ef0de4761800901e215ec12b8249039e1982131c0970109095e2a985371add09260288379001600240cd85f9049203c416581ed045e0c9a124c051033617e412485a708e909260058f16844f0ab4394827d0e39087e15c82a50dd1073e1b88e7b013a13620dfc62f005906e6028832d065e06be01d8362833f154c29b83330662149c2bd85f283332bf463241978dc208a4375416b87a606fc3b44165833e1804298413b82061d7421687028207040c380842b0dfd040e21784310ea5030e199833104ad00e601c828e81630cb41988ef0815b01440ca8e9c813b14fc309409780c207b2016c02d0e86025c39885eb0a6202742ff80a7824609d204ec097005a1d0c39885eb0a62048c1b8833300160cc40028009014e1d2c3018e7b015a135426485390e0a348429382790e5615bc15582870c8a19d42c482f30b1614cc39f840508161c8429d809d096d02b60538097005a1d0c39885eb0a62180c1b8822902d61c12053ce7b012e1cc401687430bd614c40918294812f00b43a18103014e39ec04b40a78e9a00fc081802d0e86014400580050012175c29885f70e921684056823f04b2098c3908197064209dc36b816f0316064c37e84b7014e030a056c74d015a02c438b821f0e2502c6081803f005a1d0c2eb85310b4217dc3a4816502760a240e780b08277040c01687430bae14c42fb8198815b040c3a6802d0e86175c29885f7007e02b40b2813b033317ec0d7416586660cbc26f84e519b61d1a09dc5d70a6217dc3a481cf05120ccc198837501621674734890081630bac3a4805105160c8436b818b04fe159437e8683085e351474040ad82061d3401687430bae14c41ba803f0e2e13d42748901052900fe01f8050812f17c430985310a6e179c3a4403f845e1852016c03f03321d240dc874d0ba214c409d827b04fe09dc39886d70e4217e404b802d0e961cfc05880ad0e82059437e413b8e921d342e88531039e014409d87310462066c2fc82890e9614a42b8855f0d061a146a286750d421c5c17583210546162209dc7490e9a174429881cf05fa17f409d868f0c0e089c15182490b1a1c82124c2b70e25089e16e85d1060e089c38941cf86660cbc25584b307721d1a0dcc1990e9200fc0dc85ef0eed06e602885310bd21cc4118819b051234aa0ccc03f052206643a585f5052d066601f83710b0a05ae26484d4807f00fc081c68d0e9500fe081874900a2002c2fa853102d61d342ec873103360a3401f819903e5040e38280510ab612fc08184d30e8a073c3a581b90a6217a42e887310e9a066c17782d11e3a1c820dcc5c90bde3a9c3a681b90d06153c3a341cf86e236da081c1030a621a342e8874b0e9a14fc73d86128207040c39885f90eed040e38284bf1cf6040c3a585ef0e9a06be14a83750aae39a4781893d09ca1d1a09dc55f0a5a02ec39f410385fa17242ad85850bb612e42fe868f0c0e06bc395857f0d4a1c8415d83d90e250146081853100a21a7c35d813b0bd21b240b5c5370c26) (q (ReplayFast.packedGroup 6 0x388402bc05700fa05aa02bc057176d02b627f84db0b3e314a02bc0570582030c02b80ad018a00143cf8ebf1c0e068c12a8bc3174e07d40b38b130b82091c40340ad97ae030c02b80ad0246062c002879f179e2f045d181f51bfa381c1938bd516c2059c180814d1011062e002879f1bfa381c5b0802117562ebc0a684591a91048e06180570a1237f455a40ad870a140c28484db0b3e2fc202bc0c3010e015c0568bb3155e048c0028bb911d239ec1c38f191aa62c240948b6119d22eec1d2837b07f20fec00f8bb103460b3c2938ea90689048e5df84fb177a3c646ee8b09003e2ec2056c0570186021c0568dc31bba141c2848bee815b3c646e1850917aa007c58d4057976e015c0618087018a00141c38cfb015a37740c581230cb207146a980f5031a0fac2298244831b2eac00e8b16831737745e28be9038a068c58a8ba904aa07d40e9824710a600f440e40ad815a062c5e381c5003e2c3a0c5c18b038a06345d1801d1619063600f85071631048e2838122831700141c38cfb031607140c686571d662f3c00f8b16831b0e1c26c8489090a0714305864f1d2634ec1a6883906ee07f424883d703da07bc278800707763482056c0c31565015e0618087015a06345b080c3033e015a0d7cd430cad067e6ee819e831b02b45b080c3031a015e5d98aaf177230c41f6810900ae2eec0d685b718a506b62c3845f1af61f120c6c0ad01862f5c0c58ab31aa603d40c6819f8a0e2f920c6c005070e2d8473d818d09b20084476819f179e0e940e18d7303570fe469c419f87da114c0cbcdbb048a183202bc14d00ad06365b0818d0cae3acc2848bab0b6e2eba0c6cd431d260e945d5418b979a00845d4417b89f62ef20bbc2f71a7e086a0b8c43903e105966ce8cde81873874061817107a902be002838115d6057c1f983f51c123892020c0051d120ea470a80231aa2085c3cf816904be09bc057815f0081030e7108165018601bc4d282851e32007c4b9417387d6114c2084165836a030c0b2417180de05ae06189a882cb268428189ae82bf00141c38aeb07521e7c054806b092e1e5406782f909dd04ee3338f0a82473acc5f5402b875201cc734802a8223363c23e8bda8217136c20e810386ce2162080c48f08f62f6a07fc101037903ce6fa840c81e30fac7598453087d03b66fe8c52818b140c5f340c380262e9a060c507184d02ee75e83bd070e113426e80f5082902c65df850717d902b65f380ab8a062eda004c00506fe136426d82110752363c57582cf0af234a4704826b04ba09941ff8008815300141d48383061236f2051c58f0b6102761d28efe812f0014046800c812b01d45f040938382130c6944091800a0802044cdcb1e4501460b8817b02ee05cc3d0403f8a8a35fa01bc00505ea1e7c67c402d800a3732004c169081900163bb80050b5600242a9832d12220a52004c02d06e20cb41978051001213542608360801300243b1803f0e7209ec02887650a5200142d585c906e2135425c85fd0a961a1433a80370d4a15bc2bf86370b1100de01f80050b56014401685fd06e21354196832f006e0d82028c03f001202ac0288739011208fc1208725054a1cb2044c00900a202243ac80050b5616641bc832d06ea0a5430985591aba1d9c3aa842b122d022600480510ec600fc39c827b000a16ac2cf802d065a0cbc22881b9017617bc36e8e7b0ea21d9c14a8559121602b404e89150eaa0e5427084fb0152197c7578e6480a3001402885aa807f00142d58777007e01462ab8274807f00142d587770be2014401f822f012e39ec0568294807f00142d587770be200243b385a10bf209d4002805106f20cb41ba85591aba09a448b818b020500de004802d000a16ac2e48333066212ac24484c11a421d8c3b287250e5a15cc158852e80131ddc004823f000a16ac2d082da801300fc3bb8009006e124400285ab00a20cb41ba85990b4239ec14a86131cd224740918091012d0026016800901760222048c193045e09a2044c1b9014500fe2ee80050b560dc41968331007e237c5a188e10a4900fe1b884db006e0724049802d00a21c3438a809510a21b4201bc037005a002401f40379a4a00dc002832d06e216ac46f88e10662149201bc32d066202c401b808907a100de0488036816306e401640ad800a0cb41ba8e6912390276002832d121d024e049837109b1024e1b884db012600142d585a10b1e0cb419883751a4a39ec69c809d04c239a448e88f31d4206ac27287268127177401680050b560dc419684db0126132c48c891b0529024e1b884db1cf6124400285ab065a0dd404e829509de024c38540ab800a16ac2d0832d1206241414a40a78032301a050c5031869025e273869d0e35017e0a5805e81131514044409389ca2472044c089000a033c2d5408986e218ec05884d480af114c6a4403f8372027a01bc0370ddd00ee2da8d38806f024436780950dcd002e7318166800b1ddc0e78005001600dc1158530806f002c00280a68017002c1698051032639ec01f832704d20a52005c00b1cf6067a005c00b000a073c028837906ea05940b585310b3e168473d82950ab2357473482690b0608bc3cc86e50df61bcc37884e9085624da005c02d00a20cb41978871000a00b419683310012002c2108541037200dc2a983d1013e030c2c88dde806f) (ReplayFast.packedGroup 6 0x1762838ac480af06b402e8347070e3c641378d531c4235dc688812500ae13ec14387d90c1e19441a68491056228240098c2e85630824785866709e10a1e4cb801316d909be0d6805d0a0e312a130c507186d01760618297035a09840d684fb070e0e2c1a38d771bf6085c71b8ed71b3e38fc32b81450a0e09bc02e8c4c84c313ec73d838700b2023c1a382b11aa63884688812500ae3b5c71f82b900260a1c471826105662dba15cc9911332266c45f82b3859e3642158c0590517354c0968240835b012c1a3828a8187012c1a381ad070e37ec0508d7701860ab6010850717f5030e0d683871bf60d1c02580a1052e0d1c1c38dfb1aee030c01082ad1e3213ec2838d77070e2adc0a68bfe855b0e2c71b86570c9e367c71f8ed70d260514283850504de314c2db8bfc854f141c4e641ad835a005401082a71c4201cc4af42a780960d1c72480a10042005428389b2835b3c641c383470096392410b80a1038a3b5c27d81ad054e005450442a789b6136429f82a7002a2812153c5b7043616a20d6c4fb1dae0e1c19a8e3f002a095c4c7899904920e942db816b133a0fa40d642a586da38c4554429780960d1c255828b9c920282140c5030a123262137cb791c86316a12bc25713d22e146cf8ed7028a32541fe80111c822d1212bc461003e352476b8145002a266c4c38e43141d061e137899080d70ea4734806a814300d41408035051d01be03b8a5e8083140c541403584ae02840c3806f042e010414582171b520b046618c6908b600d45008d77189e0e4c0868ebf16a900d601a801106ce353c5aa428b990a116c0a58f090c22189c14b89e11aee0b0461a8c5d1aea0434145429780220a2e75f8b3e808301bc73d828b052e2bb4495802b008202ba14bcd19051739ec56a815f190d031e0638abe80df085c037818700423b5c612406f804239ec613815f157d01060378040830f0e140dc415f9dc6057a050c257030e0a2c14b82ad014235dc4f08d191401028605082a71bba0a92156cebf055a34640088b54855b004459f42a780b23ada14bccc91a323222145c0150516008414b40ad8a060e1405642978a060a9a145c0211851061e1c282971b9e00840c38385055a34641458a00855b2b540da89e0830f00d475f8385042e0ab42268da703463464160848704aa0d9c6348aed16aa332c1708247033a11940c38888855b322c56a85091c3a30d214bcc27052e34646034297802a0a5a155c45b198909ee13d8c53060630c2153c9bb1aee2fe214bc385157e014c4dd428b80a62bb213bcab900ee2fca137ce6313a5095e12b826f04ee09fe6bb8a8084ef09dc6ee8d7714d509de6bb828e84df09dc12b826f1502095c13b826f04fe36a4535427f84ae09dc19e826f84de309c0098a0084df0e2c10b827f0516122c226834509ae03d41de826e8517387414589e084ff085c00f8e1d002a008413f428d8026309a145c01100260a1e55c8b1f1c7e07145b3427f92be25d471f81c5131509de65e82871b52320a12ec3a5037e09ca015c38700e600ac6e4425784fe095c12e827705030a041538a6a84ef085c13b828b189e0a346348dc30a12332a146c115070e11841c58e370cba18a474381451aa22bb41c98e3f198606345cc428b9bba0e1c2308c350516158c62e8ad5022a0e4c642818d17021f640a386110c4e3a1a145cdc304f314246454277842e11841c5828b184e0d9c13b827919c221641468e37091a0ef41d98659079e359c78c840f022a004c4ed428b9b522784134c013180d097613f828b197a36a4134425784fe097412b8281052e0a9e6ee8a80852f09fc12e825714d50a0652c8013129d095e12b82971bba0a02152c503189d0a760da8ac4852f30d414ac503191109865b881c51655095e12b8261189d095e10b8461071638dc32c8d6704ae30d44e5848b00220d1459983bd1da607145ba42578cb2359c10b846104ae122c05d428b9906377465e425d84ba36a4125427f84fe0a1c145828f80422962145c2170516158c723865700422afc76b8f051d250a361c381c902d6021c1d28d588517005401089ba850f00846114281989e140c664427f84fa00842818c2884fb00845fc427b85fe19e213cc3e907d634dc0098a0c84ef004c4f34275842a07b2139c3a51cd233fc0b5426f8b0a2a9a134c9e300263022131c1a71d71098661380130a06284a12eccd10a06315a12dc1f5048e161c16241fd95b638fc69d8b8503fa398c0e28d5318c207bc5a280f505fe07d414982c284af085c12b801304a1095e32c8d6708c20e1c4da8011163e3c646008115038a136c5b38585084d094628189e8849730dc2818c8e8493045407e898e847f08fc120c0871c4108fe78c8284845716147584227985e140c5fd421f802a26f210dc3a5033d00de10481ed03de37f423e803709e1085e0618a47042300645d342019bfa29420f9c59709b5073e0d1802c800b001419441c3800a070a0e4c00515d50676002819c8383001473e41bf800a15e20dcc0051c99067e0028d72831b001467d418b800a35320b5c00506f50036002800c805b00145f183a915d6085414c81ef03da0a740d4847d0a4e13dc1fc802c829b001401183a915d6085467180e903e602a623e84f280d700141c18aeb015201ac28b84971ce611fa091c0050f3d031620983368187))))) (q (q (q (ReplayFast.packedGroup 6 0x257a031c1030216018c05d850709f62ffa05dc563157d018e1c5834700ae00d409282171c6e195c32786591ace118473d822704ae257c4ba88c11382043c1a483d71aa6388405d81a301ca070c1d38063137e07b40f78dad000e0ef414f425789f60044595422787160d1c02b8035024a085c71b86591ace39ec1c0822712be25d4460818d0392043c4df83ff080236b4128ce091b35089e02b81fd8022141c58e41258002346c2838ab6821700d4025834700fa0282081c03500ae012c1a380af042e02840858103070e07f41138d77024a094427d80111411089e1138021186e19bc64741fd80960d1c05780a10216085c0818387006a015c0fe8257031a35dc76b8b570022281212bc02104c107f61a380af042e012c050810b051a040e01a80db09f607f40818d7704ad040e0fe84fb1dae00d4081801300420e1c0c68d7713c907f61c58e370cae182c32c863d09f6016402b8297054a00840fe8c3c854b303400f8b2a852f13ec76b8035020600841c3818d0a0e30e2081ced7006a015c1c3818d0206007c605425180260942146c057164e012c1a380af0142141c5fd8d77052d049676b84fb185a0634617410b80960d1c05780a1042e00d402b8ed709f6042c0098125051a007414ecd77130d0a361a3804b0142042c0098057003a0e046bb818d130504961a3804b014213ec092850718a104961a3804b01420e04283818d1899042e27d838100ae040c008810b024a35dc4e041259aee06344df410b89f630a41c08507031a2ff2081cb2b031a2ca207bc4fb13a102be01a807d8242354a01ac035015e015c00882d0806b040c01a8df900f900d603e8125015e03dc1a3804b006a12ac081810b09f6266a085cbdb19fa11f41584103824a02bc5ba40f79b1204cc6f0898c815f01f416180af01ee11341a38d7709560e1408540f7820602bc161828d00fa38740088d7712ce03dc3ec8011037a183c32886930a0a0a7400f89e8853b048c6fe8a10820702bc161807d1aee0e1402b85051b9e26240098b2c815f0b0c255828d024a01f41608c3101f602bc15c83470fb206f43078651069a040c36540af854a049414e807d058230c414682c3095639ec02b83471c4a123412a8eb7015e004425583471d1626cc4e8824709260d9c44540af824602bc4618cf511fd0a9609282a4853b0a3409282cb00fa0b0461880fb0586015c162801f053a1f640de860f18721944091869318790b2e02b8125058a004400f89c4858b2cbc0108b1c85870a340b782c2851b0d1c146821685870d1c02580a0824b0494146c07d013304cc6a9407d813201f4162828d0596015c7028b77068e085c59a80f7009602841618acb0fb2051c0de860d0c1e315430e86511daa1a4c1f48d3718b10b2e1628124815302a413a42c580fa0b14146c28d01320b2a167c01312d10b2e00e8297802226f2146c09900ae26040098b2680fb026403e805716820d1c146804b014200444f18d7704c10a366dc809900fa278c03e809900ae00445a041ad85263c2a04cc28d00fa015c025838b068e35dc14b82cb1a36085c0508e370cae193c04c801105a502661a38d1b042e026473d8d77070e256c45f8ed70d2606b44cd82cf09b10b4e4b882d180262be2165cd7700ae2bfc0088990852f0a341c3838b068e0fb41658d1b089a085c07a829685970fb4146838700fa015c1c58347050e085c3bd829788c210fc71b428d852e0a34165801d16c90b2e1c58297051a0d1c16582d11b72085a168ce371c7e196430e864d1be605145648d6518990b2e00e801113650a36283828c857704c46a9428d852e0aec14642c580f60f5215dc01d055b36a4613428d80960d1c050807d1b72030c14689e6852f01f402b804b068e0aec14b80a1055a04945978a9305870e04029412580960d1c09242bb80ae012c1a38297042e028471f850715f50ace0d78eb2855b015c2838b1d002625da14bcdb9052d0a9602b8b32852f0a5c02b801316490a5e02b897e843f0b3426e407d852e012c1a3807d01420ab40108d77043d0a5e1a3807d042e015c00f801500422be44ba8e3f036a2a42143c07f1c4101f600a807c84a335dc4c041ad9aee266203ecdb900ae01f20c3c01f1305049628380a080af3afc02b410382463132061c0570186012c1a380a100e301c471040c381862b5400a896681e3140c56440c38186040c07880130a062fca078c0f1002630045f98dc30a12303a078ce7b070e004c6068b1f09b2136c08d8485091209740788c0a820725e44e282511cf60e1c26c84db090a122412e89e508a60fac7598ce90cb2061c08d82448187005403ec021003e25d202bc0c300ae040c0d68125050e01f403b83d515ad0a1e0818e1d0206030c02b81ad024a25a40098ac0824b04941434137826e1132092c38b068e0e0468882171c6e354c71080f5024a01cc32c8347042e11841c0838b09f609141b583e907da0a9469b8aaa850f0e2c1a383871aa6388468880f5024a01cc10b8aa108c238dc1f6843e82070a1c0da8103035a141c5fd801313990a1e081805715d1040e0d6805701860a5c143810305660ae60da8ac88567141c0d641039e320d1c72482171aa604942838103156e13ec1428bfe82070e2c71b86591ace11841a38013131a3b4c1de8102850f09bc283829c84df141c5f980131389) (ReplayFast.packedGroup 6 0xb1400f800102ea06b46d48c7b19d22dfa0d6c387001200041d2821b1cd205ac0d683f9059d05d600482c5003e0e1c000818d054e05d409081d91cc61224632825502361f020bac059010e0b4c24581751d7a094c237854118ca095412381d50f050b16000897d002a36a459e425781ee002409282c51b72000412b8ddd072e007c5bf8ded17910b4607a8d5284af0e1c6ee80011bc606347318c650236007c6198bc904ae31ea07bc00101ee2d3400e8c1a81ef03dc09282d1003a0a9a168c3870012000454b897d0392005459e81ad89163af41d981ac81ef03dc00480011bba0b4409282d50ac62b4a16acdb9077e0e1c0da88d911b62ac45528d2715ca0e9410d816b07f20ae2168ca970ac628a207bc2c501ee00045708387001200041d481c91cd20ffc200801f035a0b3e48682b99a7207620d6c48b02ea221475e41019a72136207bc001003a295a004c009014300046554009853e06b40808e7b00120d1c07b80a1059e0b5400082d1072e000415c816500020b5c00989a685af00046f3860f0ca2004c1a6894d09223c641584165974a2dac0a380fd02c90b561bf8d91090e0e9473484230b761aa41b3830c859f000416742d19a360ab2167c1c5055b25340098a56814303dc05080011392004c5fb40f780020ab407b42b9800227e40098c1c835b06b4137c0011d0906b60808009000203dc16781ad1a3629d20d6c397000206b415c800104dd06b61bf818d035a00044d38011162106b600081ad04df0074009897c835b26e45918d5b18390406080801b00020064602410185a209bc00082d5020206b416b8a68835b0e1c688410185a209bc0048397000204045348bc91aa6071407a8b7f028e05960d6816482030b5413782d7070e136426d853f02010b5e000801512990b5613780011aee29a40108a5685a30b44000801b002e2cf2168c26f059e0b42169cb3d13be2f246ad8c7a826304c46f042d180020b4459e801d18090b46000801f002a25f2167c001055b35dc53a426f80020284619800100422fda088c01f166100b61bf84d8801300b473d8001068e03dc0048ae081ef0284156402d81420ab4016811101ed00b6016800100ee09ba156c00118810a3600d8c32814300046558001195e02841528d531c420ab478c812d0002319415381f503a62f6402c821d010e000463280f505fe0a342db82cb995a13441c9428d843a0a346a0803d103d0b160008b4a85870aec12042b9974a37b45b542ad80020a9c00e8b4a854f000460c42a5824a0a7e000815c852f006c63b428d98ca08746a08475029e217c44e81f5051a3082050c00115c20d1c050406386fe018a146c46317b109be00d8ad284c33b04128425788ae0e4a128c51f08061464247422b8a3e05aa016c02d03b5089e55c801512bd076e0008ae0839f382c0b5414f839e319205bc0b7029e27ea0eac4d117b1073e13d8bdf176904461a38110805b00b4092414f816e27240e989b8805b0d1c0164125800229d205bcb39188e07545fb40099b1e02dc2ab800881ef0004569801512c900b61c381c90752085473d82851dc609d40168e7f000611f428c85150806338c22084f6818b0efc06240c7939a141c50340a98a0e3322025c5c908e5000600080c714b2004c02540639dc6040c0a6404b818e00044a780c70096000407b812500c629fc2db85051509018e09280f7009612ac1a38ed7042e02a403140f7818e012c00080f70a0e297a092c0c7024a012a031c04b0a0e018a092c001021713ec541410386fe073a07bc0771439039e4aa8077143d018e03180c7801e039c07b80c70032012c2db85051855039e07380f70096031c00c84ab068e26ec6128ed70152085a07bc04b09f6054a076c383041213640f684db1bfa14fc23e81a9015d031e0738019018d039e00c804b0a0e2fe2061c50501d902ee27d8c508153020405440af84123c2c12e8f24815308245ed8f0b046e11f4187831f1a1213c41d2857f0b8502861d48215015101e66ee897480cb01e4763851d040e000c11b806900ca0c54765814f03b5015e67e8c608097015c050804a80af008402b40a18036015a03fc58f0bf9017600789e080af0174073805d00ae377405340638002297a02ec05700022a040008ddd14d5015e02b805d00320ab44da405780ae017600780130095015e000894e8097000452c403580e60152000c0351c0e00046bb800100c601740818e1d059d0006081805d0002012c0da805d00020a9c00980628097141c5654001820600d402583470142000402e806300ae007454d406398460176081806300ba01fc01080131c3a35dc4b0407f80ba018c0818057018601dc057405d80c6040c03f80bb01ee06d4010805c81ef02ec010826e8177015c05d81b501872ae400f8a908177015c057c0af0022007c4da40af92ea005458f407f806a012c1a380a11bc600d4025834701420004031810300ae030c54e801f15b1018e081810b00c602bc6bb838b068e00d403f82171c6e004c32c8d670702354c71080f500e602ec27d896c8177063426d822b12d501fe090807f1a1502be0858103015e06d42838ac8815f018c73d810b0702040c01a8057068e02bc10b80130176398c2838c31022a03dc461818d0392273c1ff840104a208f205dc01d12b1018e08180631aee015c70e8a910022)) (q (ReplayFast.packedGroup 6 0x54432581c9035e333c22d8d4b0742195c305865504b106be0a880a7070e0724325818d1986036c75581af0cad072606180a71aee141c13e41af81b6118432a860b014e0e1c0a88d4b0742096206dc1510c9600c45f280a71aee00c42838bb68187054405380c31cf6080456a40c382a2029c1c38d4b1aee192c01880db09420b040918119035e030c61d8b8318be324c79080fb08b6350c3118ed88187141c6bb80c2835f06bc5e840db814e35dc73d81510c9600c4100820f0392323461d846101b62e0c0a38509192e370c71a8c5e81b71184325891b1aee30ec1c38e7b0742036c731818d0412317c0a581151aea189c32d8eaa84b7352c1308e82839305440538e7b040235dc0e4425987220fa40a5823b847639ba107ce7b0402192c1078bd0840308dc10042419b8606da107ce7b041e08dc5e5420f9aee06bc100c3871a9635dc32580291b420d6c1d9820f0d0106be2838bb081b3009c1ad82e51c15029e06c801b01b2029c0108a1681b30364053825b00322ae206cc0a70482054406c8a18814f06bc00d80a6835f0904091803102a2192c12084a1014e080467e802114b628c45298ead01f606ba100ca4d0a0a0802053c259014e096e0a880d904810966120812302a2090412c825b0942097406c8a3501f6298a12ec4a101b228d45368a63028e350c31181991bfa29c212cc25902a209040188bcb1c02005c589425982a2090401880d9148508d60f982348483090400d828e8483090473d81f304b1096e73d81f314d509660538a6a848305441208e7b0c9608dc64385070a0a30d47078c8a848305441208031180e08d673d8234848300641204209992608245cf42419cf60544018823514d507ce0f98150846f0e841ad82e5080d07ce1d0802906fe3684013835b090e1a0417281f3007d08d61d0802906fe3684013835b1b96123434082e50766382c1e780b519ae0f840a1825f1ba508261bf81cf004d05b60b68e9682a305446ee8009182600240108c7083bf119422d8ca482a305440ef41e7829606b20a8c151001232820a8c1510012141c61f4151801235dc609801914e500c66dc8030815f006c53a4031806229d400d80af18ee00c6018801b02a106de283833e82a306dc05781510c96321c0e4c507186905463258237190e14146454031806206dc325813b94be02762838a808063079c0db8241006229fc09d809c80630e8473480811cf608245ed8f0b1dfe08d40e48237000e069c67c864119da05440184241874210a411b823f9e1633e477f423781023c6a0f3c081062a11e20edc50717e906de00480af14e6006c63840af815e076c06cc1191b2502be6ee837f015e076c1ad80291b42009c34081b7091a0ec41e780d9019609640f38ea2841f06dc0fdc8331d46079c12f83e081b30dfc0138da106b600a4340848707420b9401f83b1036e377406c80cb1d46079c12f840707c1076e0ed81df8012326a0edc009015e377461f80c98a0e3282057ce7b010237740ed8e69019202ba0edc0811bba0e8405741d582120aca057c37f04122f6c0d184db046e11f40d480af0be213c20e4c20f061e08da0e0c3a506e605aa0a6c1df0d4e37441a240f788023c32076c62b0cd1024e08d83010b0e35b431f825a80d707ec5fb400980d639ec1a3809301da0022049c2a500d639ec015800101262af40358e7b054a00ac0008da900422b4a049c2a5070e01ac26d84d90a7e39ec242825d1b5235dc000834706c6024c67e8f191b8604c423783cd0e12229c77081c0812736a40008c7701260a941c3806b09b6136429f821d1cf6121412e80f708de00046328d77068e36a41b184ab09be05340e28255079a3b8443388a7110e1c2415b850d0b92226c33d8e9f0d0e218c45441c185a631e2049c2a500d60d1c6f08121012503de152838700d6136c26c853f1cf612141a38dfd1c0e03da0dcc01b18f1066622e8af680f301e43488296829b01ac1a38092820333b4636409384120ac478586671dfe0abc0498db080f3006c0078a270032005c03c40f79e1602bc10480938f22024c11940a1821228da035c06b01420a94724806b014203dc11f82a481ef0004620806b01420a940e2806b054a0e1c00480f7074a05ac1fc810081ef000403580a1054a0e1c6fd8f190332319400081b515c2000407b4101874a39a41c38e7b01a7086c080406b8706034c03583f70392076a035c0d3053e00040358a5d029e2b1a035c29f01a601ac0a6800115c2053e1608284829b0004156406b81a60a7c000806b02670b046328383037236240da8ab1157a2a940b38ae51bfa05240fa814e80d700041a38a1b119e01ac1d48383029a08545f18d6b0532084c0e08d2909ed034e00080d3188104966a981330481034e14f80d31c0e0492069c05907060a7c00082a7024a06e41628087195a00040698c65070606e402c816702ea385c3088dfd0eea189c0ea42c5853e026409242a780b20e0c14f8001024a36240dc8167054e05d470b86110c4e09ba153c001053e04941608c65070606e402c8d8902ce30745c78bdd03ea051c0d6426f858231946c481ad1bfa075212bceb706ca20820eac1f516d62e9461080fb1da106b60d68d52829f053c1938808835b38846fe8d41029e20220bac14b0aa103de1658bd8814309bc05080f70002095c0928c410012) (q (ReplayFast.packedGroup 6 0xde0538009007e008401b8031136e3afc0434037804233f4053803f004200c4004803703d2004c4ea89f3138e07d40e9807d04ad02be54a8cf51545029e01f8e7b005a008203ec03f029e0082016c3871a960e8409184db1cd237f42d1849f1b09008601f8031001200840168f1900fa26dc043c011164101f601f802d1b8639ec1c38d4b00fa034c0ca407d807e00b46e180210062309c03e8505138501f603e8021184e00fc0168dc3006206dc1c38d4b07d23c6473d813109b2136c06181af090216146a980f5010d01f601f80211cf600ac0168241184d00b60108e7b007e00240168c15180602bc1428abb00fa034c60b407d9d66195c30580a71bce2da403e8216815f0024010802d007e309c1428abb03b6305473d8387029a136c60b858507d6114c7598ed70cb2085c6b38e451bc100b601f802d1cf60532016c031005a008409d895f137e00fc4de8453070e352c1f483a11aa6136c07a858502e6198c6a180af1316052c090899e805b00fc73d802d018b072c0a8402d807e0e1c1d080211cf60314016844d01ea031c47c8c2d039e2db414281bd1581031e062803f0042309c018813b018e04f42838132818f00fc22680f5074200b41c38d4b07d2008473d84db1a3639a42c28103039e10440a08d05018e196c7558ead158504ce6188bfd156e07545b2410388a611845d540c5806200fc01080c5184e04ec14581fc818f354c0e28aad175603d41598b60818b0e1c6a583e91cf600ac6a984d909b603d424082610b0a07140908087810e00546044087810e2e8c0628b06810f38e411340219cf600fc0188009010e3c6401080d30266004c4f888c512f605ac0638103058505ae0188009007e0e1c0c689931cf604c401582171c7e258a099ce7b004206ec01f813301a70e1c1d2816b07f239a406941bb807e06be1c383a509b239a42884133807e0e1c01083a502d6086c0438e7b0062136c2d28273093e13bc21e8369069d008601f80871b863c640188009002600844bd89f50a0a27cc6d480c7803e2772010c031007e021c6e18013070e352c0618195018e00c401f8087070e352c06183e90026008422682bb01ea27fc75986591ace392c09940219b8607042848020832b0e8424d8d8481870e846e1823e810f021c00980c2830b3824016414d870e0e940b5821b1cd20532060cadf1c7a2e22043c13b007e06bc06083a11cf600c40dd8e211aa600b40438195030a112428841bb8062030401f8387035e063409d815103d2004c0e483690516272c0dd81f503a620820ddc9e7003e26120d7c03f018204ec0eb8151035e004c1c38d4b074200c47108d5302e20a2c0d18087032a064c0c2800304aa275c4e581f503760edc20181bf0b02215a0ddc3a106ae06ec40589fe82a30e1c6a583a10936054427780031cf106be0d781d78276030401f8e7b0062072c09e813b0026030401881c900620da40f4803f03ce04840e081f5038a20843e38e770236075a0f3c08708de06b43c541cb870e352c1ff8401074239a415c4021804227aa0e4c22513b5070601089c4829b07040a641bb89da199c0f741af841200fa0d6cd5708a61e320a8c3a1093613bc1ab857d0395053626c8d2f1cd904f61ea844d0242021a09dc285007d03961c381cf03b1030601f8031002639ec6a980f5074239a41c38d4b1cda06fc26c853f0b52070401580e5004203044f2896113c60acc4c840c19cf60e84060413381b21042072c3871cda136429f8e7b01c903662308ee48187002401889ee807f00c401f89bb053600fe00c8013007d03061bf8e691dfe3c2c26c81cf0ccd02be1c8860b0caa08ea053c1091a8500fe4a78031806206d4053801b007e29d2053c0af02de054401f8031075203046028243014d030600c80af02de00c40a8803f0752233c0538a68815f00fc01880af1aaa2e92057c03f006200646aa8a44807f00fc01880af0186192c06040c3807e002460940af80ee2fe201fc031036a00fa053c237014d019e0dd8066814f372c08c8234807f006401f864b006201dc09d403f804200fa031c6291db900fe0048031003239ec5338ddd00c500c60188151014e036425080c3007e35dc1608d93024631941f48167015e2dac55e8c1d17ee03ec0a380db04dd02be0a880a701b2128401f8d77015e04cc56340af8062054405380d90942030c01f8123015e059c0a382c118ca35dc0d681f5188102be0918167058231946bb8aa516e62e3c0fa81e6807f029c05780d90246036467e80a7007e037e14b8a68807f054406c84a1070600a40188da106b638041e08681027a335c01f40d9814e306401080a702a20364121820118ed036605380d918ee054401480df019a07ca06fc15106fe3684014835b0d020e8417280270062050c01f88331cf6144201fc0a718ca05441d0835b05ca00a4340837f004e121c6d080311b4a3a8c042814d046239ec26d82a90af600fa06cc0a702a20e8463b802906fe033406c8dca818700c45ec80a7814e054432581c915d9029e06181510c96029c0108c2681b7037c31240a781b605440d784a1014e048c16080c31aee141c618820f00422ff2107cead0cae00845b280fb1a8506be0a8864b01b607240d78cbd1c7e2e62104c38704b506be0a8864b0392036c0538387031a06bc667845b0f8a036c0538387031a) (ReplayFast.packedGroup 6 0x31941818035009616b470e8ebf1c0e31940048d7d00fa059c03c803e80973afc5a7810d012500d6105805300ae002c01a8065009601ca03cc38301ae1ebc20d84da807f01f40b3803f1dda204a039c00919fa319406e85ad06060e0c22e85c901ae228c00d80af143500fe03e8167102d00d6005838300ae1174029800918fe16b41cc8cfd18ca00fc75f8b3d021a08340398b7f15a604ac01a403f80a6002c00480a100f229a2005c05708ba014c03285c9001211c40058c65060600fc03d8327014e04542c380991e2a22841c386630cd216fc32786291146227c2d685370b5206fc1c480c115ce0e8c64e834b08620662060c14b0331029e65a850118850266181845d0b92161c45085bf0132228a03dc05700a6002c632830300ca1724238845d001201ec1c380d7014e32d42d688a31c3a2b8c057c14b02da205a053c5c900120e1c06b8c65060611741f581151e2a198c05385ad0732228c32984e310fe08bc3cd40a7822a0024049c0731c3a2b9a03dc03f00ae014c0058c651956029c1cc85ad08ba0fac08a8f150cc61954219814b0416006c50d403f80ae014c0058c65001231e401f811501be01cc70e8ad280e7052c6f38de90331002e0298009001600fc039807b1e321404088407b80a6002c004803f00e6140408e4073801203740048f19015d00fe619850118fd002e03285c900ae11740298009012600fc1c38f1901ae03042d68399001601cc73380f5025201ec0618b4d041a2e32061c01f048a2c043368156801716b42e4847108ba002c731807c8017002c40b40c1801202be00f8b4e807f024c03285c908e2015c22e80530012026405384f9015e030453b8f0f1d8a3b1c2e28a3701fa00fa060c45d0b9200240608f0f1d8a3b1c2e28b8d01f200fa060c45d0b9200240898f0f1d8e171401fc03f0fe902be1cc8e7b0b9211c422e80091e1e171400d88d114ee29e450d83eb0296205c21981670cda02bc0938d671ce228a2053c00901b902662d680dc812701942e4847100ae1174029800918fe31e42d6839901be0e1c78c80d7167a043c10687f502522dfa01fc2c9059a00fc45d405780ca2f64029c50900a50156239805680a7024c1c180c3071a116403285c9001213fc02a809914c22efc0538cfd186209ec75f8053166e274405e810d1ae1029e5df8acd058230c40a58d531c0e03d45bc819907de036a04cc4ff0132387402c8009002a039a04cc0090b9213fc05380c108e6015c75f8d7709fe0e3422c809912da2a7c56883ad017a04341818180813311640a58e3a80af0e0c06a4055870629bc5e98c3d1aee27a475f8b45017a33d45c2812b00aa01cc56d8deb021a015a049c0650186002427f809301320314530838700a600544e840c589fe016400a8e1d01cd026604984ff14de387461e409389fe116404c80c518b229845668bbf029603340498c30819b3c647318b370c422de2062c4ff0b92029c27f80c50199024e08a80930cf903361c68459075a196432b8d670c16379c578849515a1031600a80c51aee2a0a062c9551e32007c4c340a7949e35dc2348013175902661c6845915b629bc6478bd3187a052c6bb89e900b61844313867d19de318478c8b448127199478a406581261404032407b9d920fbc5c64065813201ec0328c40813313fc049c0c70a1201ec004806518a101ee00480c5019a01ec65c8501188901ee049850101ee03340628c331c4201ec1458110812703dc06680c5001231fc6248c1f0132002465a80a718ca024c7248b4e814f002478c8e63014d03de07b85010205047600d8a5c82070314066828d14b903de066800918fe037600d8a7a81a7002457740b7801202da066c0c509fe00242848c50818b0a1c06240a7996a029c5738b91097a2d3a062c0c514ea0314060c0090181031600d80c4818f002465840c598ee030e00d800909fe3222060c4ff150502de27f8cc4815f03dc73040a7996a115465c40a198fa13e463f403f8bc600fa043c33b1c3501fe0c9819b084901f60ba8f13156100ae0158c64809f013c11182210f69013e3d882290f9900fe2e685e1114500de42485cb108100c62ac8ece805b01fc2d885fc80430084632402b805629dc08d8a288057047408b8b4c804334340508a76801300840188009005627b40098c10805700fc0158e7b005900ae01f83871a96008401580371b86065449080d2806f00fc0158e7b018900ae018802113ee00fc01b803100560b0c01f80371b863c640108031005602dc0f4802f04da013c06681bb08e203443848db50f49013e03e802f007e00dc6e18f19004200c401580b703d20e1c6a58275042a338c0d481ef1aa6082406e821f0592110421a848f0a72013c5a8801f190101f601f8e63006f00840158013183623d473d8c65006200fc1c38d4b006e2dac084828505162af459181bd183a086c1fc8185003e301201bc0210056004c01f8031027604f400a8c048057008401f83871cf600ac0098c1b157a00dc78c8dc3018604c45918c21031a2e9405e8b6b08c637ba01bc03f1cf600ac0108013157a306c1c383a109b606fc73484d91a96053460e839b006e094468d8164806f382c0e28c05003e2c8a010c031014e00244f78021007e00dc73d815f014e00c400481251cf6057c0918d151c0e085c6fe8ebf03be030405781751c75)))) (q (q (ReplayFast.packedGroup 6 0x1400889e0800b0024008800513fa280c1be8da909fe13ec26d859f142900460048035000a018402d8027070a000409c80111675016e049805b002201f2030c035000a09a4030805b002600445924061997e05e427d8cbc80b70e0409c4035801200d202bc3a31dfa3b1c074818a80a323c46444035800a00d46418051001637f4645405180023aec638404f800236a402b8ca2806b001401a804f012600041f8805d1b52024465385051951013e00280351d760e7c73d804f126601a2027ce7b073e36a403484fb126100d60028034809b15640524035809a003c6d4837d1b9e00d427d8a8e806b00d4546404d9b52003c54584fb1511001600280a1009a001461a404d800a00240bc80b6801b04540848b60800b0134002800d00970024501404388c226a200bc175013d003627d8da914010016026804f00863874026804f0086017473d8005002e0174021800d1cf60e8c6c184051cd6016a006ce7b00ba010c6ca84df001a012c0688d95080a0dfc6d48ec50ac204fc0308673045e0142025c405074600bc1bf8da900963bf40448f0f02d1012e6c181270096345c7058e82801b01740218d9509be003400bcda9002d00361d1802f1c06185c045800d0096019c05c80728097049c0ad83a3005e358404b804b00e719ac1ab83590655001620280051dfa005c1ac866b01721f9424e8d8302b201cc1d881e11bea0f8200bc4fb16aa005c5404061874600bc26f81ad08de1dbc03087cf011205a413282fb0fea13ac03c87f0811309ac05c835700f308ac252407386b2056424587d709a501a67358dca80a310140d6846f0f5a014427d8a4d002e2c6202dc37f033e06cc04486a8800b05e4002404b83d60f0c1f040059dfa081c2028d9500b628bc0a184df009614740b183a3005e360c00381a706563a3c0798357049a0f6c67b83c906720012025c3a3005e012c00680b5011602cc5be83568097101423781ad074600bc127832b06ae1fc40f58073077a0cec2a4853d047a1fbc3d087f3001e292c05f804a80b700bc04b8d831dfa069c0d48b9d00b6038c763405b811a371c3548cf68087017403c8e7b00ba01a40bc805b1a36094c09b8381080a244c5f181a308ea02541cf81c307f20f3c75e8e190086367a04ac5c11b3d016e0bc8d1b0702016c72b81c5122613ec5aa8d5b1985016e02d807f83460e041cf8dcb033e0fe40b88003035200c4293405b880a06b41c783ad0cae182c2e0805a80f313ec0bc8aec80d3003c6d48ef680bb36a402bc00109f63282029c00900e9013e0048013185101364f0804d050e013470e8bcb009a013c56a8e3f1701013e70e8bcb038a2b5459f8001021e02f47068c71190a0e1c72b404d80ba29aa022c0091911010e0a2844880830d6c014831d1dce03ac03c402b871a02ea013c00118e500860158021004e0024029402b9882009e01085090042140406340238a06141c57a40218042008c00480c118a5008e01580211cf6002401180a1004e02da01ec4fb189d00ae01180211cf600ac04a802780520e7c018846b004d00ae03f80219b720084620402786ba12d40158e8c804329d4011803d01ea008409a83f118ca375c02b4021807a008c0108027196e041c0204027804203d423585a10632180c0138ddd05b1009e01080ef004e041c0dc403d99663a14011804d0b4211ac18c85ff0b7200246b180cb025e010c0d0814508861114022802906a20d5c01e8d13009d011664d8ae1183207dc022404d804631946b1804d15c100ae1ee83db093200aa026c009196207e402686090c160e72015c49d0626028c34540218042047c0154057820a045c5c9811f16a1010e06580a6808303bc5c9402780362dfa011cdb90082377400480691cf6009c0548c5308da167c3dd8057078e0f041e280cf0676121c7048b5f0812062c01183ab00860152054cddd001201fc02a80430a8d01fe004850300eb0004651402780d201046ee8009016e00046ee8075004e032203acddd0012032c05485070002140c653404382320dfc6ee846d0b3e375c03f818f0b663a8a011c07500860644011406980d23102013c37f1bba0d6c6d08027091a01ec1e740a986fe37741ad8da1004e3a8c01483c3090e33641aa82bd04d607ea034c0411bba01a2020c0a914be02a406180090081030e0548a748183140c66640bb87222bca054c0a9003630d205bc0bb189d02be2838c8681530574004850302a502560048503015101a60048cb109fa32ba022cdc10099008e011804300d201146788cf30752025413281890b8d029e09781a4814b155c1aa40a1800230fa04fc95d0292256a04cc3ef01f6036c76c40938002327a043c00114e501f60008b4880f700a41da83b10d36003203cc36f1b4101ce05a8073014901a6011807519e201a2039c833013d01ae07681b080cb3bbc4fb4043804601d4021405786fe107c766405586fe009c043887680a713fc628404b8a5611dc2578482807f002466440358016002428284ff1b523322005c00b195a02dc005c06500a6015c0058035007e012c7038c6508ba002475f80550b5a0e642808b73041a2cc202ac45d18922e445a7861b1be5012e2e48054807f014c0328057001600d406385ad0706172400480d719fa3194193827b10ca14040358a5c806b002c02b845d00a601942e4800919fa) (ReplayFast.packedGroup 6 0x5c004801105823314635814b0132381c5cd40258042001c0064023800e39ec00480030046014c014839f006200d454140238042001c0068507007d0086010801f8036001c00f4021800635dc008c061000f004400385030002008402f8c4c8023004400d80110a060014003801917e500860108503000e312a008c503000e39ec001801114be0284014839f06ba013401a4011800e140c01e4007800e006c00380190021001e01080031aee00040038a7f00be29f2003c0031aee021c01484ff09f60e7c0188a81000e2a12010c021003600841c184ff000a373c00c8c0e8043008c05680208047000c6bb802189fe019a00bc009055500360048c50800f000c0f18029001a001c0104001802e000410840218006078c1ae80291cf60e7c25a835307ba0f6c24c831b04e2159c269803b005900360d3800c800f0c4410282328003005c00d8017004a002400380050006008404080011cf613fc0138c75123e008c0c14027800600840f180810471009600d80050012014200fc0050089005e00b800917ce000c00f8d77002e02aa00fca47002f005c00180211aee00240858025000600140108d770016020400f4025800609fc0104023840a080c1ae8100802f000c0108d7700122a0c27d84ff000600846bb8081002e007e0f182391509005e00180211aee020473d88d702aa2a32008c005180d003624e82030399001e64480058012013c73d8003000a0df41ad80291b4201341e08e1f0b2a136a002c007000a0172003c075000b000c6ee8007000a003462c850719a1003628180071896001600180051bba003400380b1000600146ee8007001a140c0bd40058022000c1ad8ddd049e000c43b83bd00aa377400680070022021400282d1002e08f462d40178056008c2838e7519a50016001835b06fe0d042468487001a39ec014804d10ee377402a8007010a01ec2938011000a140c27f8c530b1e3b2a002c35b10b23384014831d06a2012400240078006004473d835b06fe0d04246848700aa21dc014804d1bba01ec00385271dce20cc023822d1b5e07ba008c00306b600a41cf835107b639ec026837f033e0c92006c00306b600a4026802106be39ec04080251ad21a5c1338265008236cc66c8ea90685001e1958ddb1b65001641980468007000c00680528007000c006804a8007005c73d8011000e0014001821d05160024013813d058601fc2818507004631bc6698b5901fe2e82001c007000a000c00481791bfa0a02001c007000a08741458179070e000c00f8be3000e09e4002401f870e002410e85030496076426d8c0d192a31845a284810b0a07440fa811b048e01ac0b94003800e001410e81790012000c1c3839f038600c40194011802e002473d8d830746084c0e1802f1baa004447b801e805f005c6c180710746070c109802f070e002473d8007000a08740218b3903d2015c07281a300b6147c23781ad094a20941ab83b707c2100c12f856f037e16042be856d108620b4422803710820ad41718d1f0a52106202dc3a31b0601a202bc0270087010c003800502f20e8c0e18d83070e002410e85090a06092c0ec84db1932325424484850b42114c7598dbf00e2318432e8b8500c62f4a021c1790746070c6c183870012001c019c3f90a4a144c6444017802e003c003809d0009009e00380af0009005e003800502f2002414a400d800e140c0024007802e003467e8503000d007e6d9809a801b140c00a808d001a001c78c802700860e3c01983ad003e398c4c0897103ba2562021c04313f900ce0068e1d00e5009e00a89a8801b003400bc0150095000e001803303e20bc40f6400d8a0601f2003c007001a381c0048005004e001c00683f70122006c4aa84ff12ad00360138073011a001c006800100ae005c4f74057932a387475f89a912ce25fc30f89fe802f001c006839f07e2070a006c001004e00140448005004e023400380571d7600340b38083003625144a3895301f60fbc0a4845b002e036c3bc877502fe106c15f877c80af00140138073000e000402b8088801b006c4a44007804e27f40048005004e01cc046800700fa26a470e81c5070e00040068e57003e25ea006c00d003e0a72006c18700be007c4ac4007804e02340398005000e016c70e800d13fa00241c380d9043201e403689991336256c122869880db086406c83870012024c045806c81270e1c06c80790432002401584db048a161433684110cc633ac3298e2d09c23bac4b54079843225745b08197135901b626d86631b31016e006814300b6005e04181670ed6005c4d68999028e25aa02dc00d00123b1c149805b0cb201b44d58ead140901b606c8eb31dea0eb202dc61d003625144a980e1128d003600689d9135603ec4cb400d801a09244d1400780e6001c0468027000a39ec00083871c3a0cd426c84db038e14fc0d4848f00da231c02d89f080db26a44ca8e3f12cd001e0468073004e00140a18007132a006c4a889411c7e251a003c335074e081c763851d0426001c001806d02c6058415087e9003601e46878cf6811b01cc143807c811725b46a18a0e80fb0014013807c8113006c4a5407d8036253a03cc01f128501ce01389ca80cf37f4542406180122a0a02dc39f006b0e1c0cf81d90356070a013c0150009004616080e50316068c7398170800b)) (q (ReplayFast.packedGroup 4 0x3874001800100ee003c00640018032000c00a801119ca001400381b5033a3afc0688001002e07d41608028802f0044003800d03a2008c00d87a31e0237f42e287a9002d005600c8003036a00640018015002201c400280071cf600946a9802101ea07d40148f191cc6007c0008027005a008c2688df3029205f2010c019000600540388e7b004a084c010802d874e01a2010c011000e00340e8800508de134401640158032000c0da800d002a0082016c781104a07a401c81e509561e9c1448291050600b4430887510aa0c1417f82c680330064008402d811e0002009c013001900ae151816f028e20141d7884c80030004032402980023192013c001171500960008922804700046564021800231da00fc0011695006e0008cb0802f0004659401180023062006c00113ed002e0008ae0800f0004620400580022f62001ca750003000c00d80050012000464440038002001c0058001801a006c006801900020014001850304ed0036001800d036a140c001806f001b00040788001000635dc50e40078012001c541400b8002034a003c1b50005000600f80050046002c0038009199a0044000801702960fac003802108c201841c3800d0012354c5f180f518d609143128e86802f008c0038009198900460038009004a32fc00380230002) (q (ReplayFast.packedGroup 1 0x2c00381ff001a002402c8027070e354c096800500220bfc0a381f5005605dc4048263038d003e78c800d8022007400f400b8012006a000c00b0002) (ReplayFast.packedGroup 0 0x180090001000e00c8003002200146bb8012800b00340e2800f0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19154 : (runProg 6 (evenMask 217) (s19154,get4 s19154 0) p19154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h36 h38 h44 h56 h82 h85 h86 h104 h108 h118
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19154 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z5191,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u21 21),(R (R Z6865 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2322 101),(R Z7512 u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3315 u120 120)⟩,⟨⟨Z396,Z5579,Z396,Z396⟩,⟨(R u91 Z1421 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2541,(R Z7747 u104 104),Z2541,Z2541⟩,Z3854⟩,⟨⟨Z677,Z6488,Z677,Z677⟩,⟨Z1621,(R Z7180 u104 104),Z1621,Z1621⟩,(R u56 Z2868 56),Z4228⟩,⟨⟨(R Z803 u8 8),Z6758,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1938 101),(R (R Z7355 u44 44) u108 108),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z3150 121),(R (R Z4806 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z5317 u36 36) u86 86),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u56 Z1208 56),Z6901,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2377,(R (R Z7545 u82 82) u104 104),Z2377,Z2377⟩,Z3449⟩,⟨⟨(R Z507 u66 66),Z5736,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1496,Z7058,Z1496,Z1496⟩,⟨Z2639,(R (R Z7778 u44 44) u108 108),Z2639,Z2639⟩,Z3880⟩,⟨⟨Z699,(R (R (R Z6602 u44 44) u104 104) u108 108),Z699,Z699⟩,⟨Z1653,(R Z7206 u82 82),Z1653,Z1653⟩,(R u121 Z2940 121),(R Z4432 u36 36)⟩,⟨⟨Z826,Z6781,Z826,Z826⟩,⟨(R u101 Z1996 101),Z7393,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u118 Z3199 118),Z4914⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5400,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6935,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2424,(R (R (R Z7660 u44 44) u104 104) u108 108),Z2424,Z2424⟩,Z3613⟩,⟨⟨Z586,(R Z5976 u82 82),Z586,Z586⟩,⟨Z1517,(R Z7089 u82 82),Z1517,Z1517⟩,⟨Z2676,(R (R Z7822 u44 44) u108 108),Z2676,Z2676⟩,(R Z4020 u8 8)⟩,⟨⟨Z720,Z6713,Z720,Z720⟩,⟨(R Z1761 u66 66),Z7251,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u121 Z2978 121),(R Z4560 u36 36)⟩,⟨⟨(R u91 Z971 91),(R Z6804 u82 82),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2148,Z7434,Z2148,Z2148⟩,Z3259,(R Z5089 u86 86)⟩⟩,⟨⟨⟨Z334,(R Z5457 u86 86),Z334,Z334⟩,⟨(R u91 Z1382 91),Z6980,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2450,Z7695,Z2450,Z2450⟩,Z3722⟩,⟨⟨(R Z642 u5 5),Z6196,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u56 Z2808 56),Z4128⟩,⟨⟨Z768,Z6738,Z768,Z768⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7300 u44 44) u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z3075 u44 44),Z4684⟩,⟨⟨Z1033,(R (R Z6841 u44 44) u108 108),Z1033,Z1033⟩,⟨(R Z2219 u108 108),(R (R Z7468 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u56 Z3278 56),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5211 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1178 85),Z6872,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2342,(R Z7525 u82 82),Z2342,Z2342⟩,Z3372⟩,⟨⟨(R Z405 u104 104),(R Z5610 u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1425 91),Z7023,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u118 Z2578 118),(R (R Z7752 u44 44) u108 108),(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3861⟩,⟨⟨Z681,Z6520,Z681,Z681⟩,⟨Z1634,Z7190,Z1634,Z1634⟩,(R u56 Z2879 56),Z4304⟩,⟨⟨Z810,Z6763,Z810,Z810⟩,⟨Z1958,Z7365,Z1958,Z1958⟩,(R Z3180 u54 54),(R Z4847 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5338,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1219 56),(R Z6909 u104 104),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2382,(R (R (R Z7550 u44 44) u82 82) u108 108),Z2382,Z2382⟩,Z3475⟩,⟨⟨(R u27 Z522 27),(R Z5758 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1503,Z7063,Z1503,Z1503⟩,⟨Z2646,Z7796,Z2646,Z2646⟩,Z3886⟩,⟨⟨Z705,(R (R Z6632 u44 44) u108 108),Z705,Z705⟩,⟨Z1657,(R Z7210 u82 82),Z1657,Z1657⟩,(R u57 Z2947 57),Z4472⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6786 u44 44) u108 108),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z2000 101),(R Z7405 u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3207,(R Z4965 u86 86)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5415,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1329,Z6940,Z1329,Z1329⟩,⟨Z2431,(R Z7665 u104 104),Z2431,Z2431⟩,Z3619⟩,⟨⟨Z596,Z6036,Z596,Z596⟩,⟨Z1529,(R (R Z7111 u44 44) u108 108),Z1529,Z1529⟩,⟨Z2688,(R (R Z7828 u44 44) u108 108),Z2688,Z2688⟩,(R Z4040 u8 8)⟩,⟨⟨Z728,Z6720,Z728,Z728⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7258 u44 44) u108 108),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u121 Z2982 121),(R Z4580 u36 36)⟩,⟨⟨(R u91 Z980 91),(R Z6821 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2163,(R Z7445 u104 104),Z2163,Z2163⟩,Z3264,(R Z5099 u86 86)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z5476 u86 86),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u91 Z1389 91),(R Z6993 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2465,(R (R Z7714 u44 44) u108 108),Z2465,Z2465⟩,Z3749⟩,⟨⟨Z660,Z6304,Z660,Z660⟩,⟨(R u91 Z1580 91),(R (R Z7152 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2815 56),Z4144⟩,⟨⟨Z773,Z6742,Z773,Z773⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7311 u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3100,Z4728⟩,⟨⟨(R Z1038 u82 82),Z6846,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2276,Z7475,Z2276,Z2276⟩,(R u56 Z3282 56),(R Z5154 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5233,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1184,Z6877,Z1184,Z1184⟩,⟨(R Z2353 u38 38),(R (R Z7531 u82 82) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3386⟩,⟨⟨Z471,Z5677,Z471,Z471⟩,⟨(R u91 Z1429 91),(R Z7039 u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2594,Z7758,Z2594,Z2594⟩,Z3866⟩,⟨⟨Z685,(R (R Z6542 u44 44) u108 108),Z685,Z685⟩,⟨Z1641,(R Z7194 u104 104),Z1641,Z1641⟩,(R u57 Z2917 57),(R Z4328 u86 86)⟩,⟨⟨Z815,Z6769,Z815,Z815⟩,⟨(R u37 Z1962 37),(R Z7375 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3187,(R Z4874 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1244,(R Z6918 u82 82),Z1244,Z1244⟩,⟨Z2401,(R (R Z7636 u44 44) u108 108),Z2401,Z2401⟩,Z3536⟩,⟨⟨(R u91 Z548 91),Z5809,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1507,(R Z7074 u104 104),Z1507,Z1507⟩,⟨Z2651,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2651,Z2651⟩,(R Z3988 u8 8)⟩,⟨⟨Z711,Z6660,Z711,Z711⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7230 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2952 57),(R Z4516 u36 36)⟩,⟨⟨(R Z905 u17 17),Z6792,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u121 Z2093 121),Z7424,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3234,Z5074⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5432 u86 86),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1356,Z6945,Z1356,Z1356⟩,⟨Z2435,(R (R Z7671 u44 44) u108 108),Z2435,Z2435⟩,Z3645⟩,⟨⟨(R Z613 u108 108),(R Z6072 u104 104),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1539,Z7126,Z1539,Z1539⟩,⟨(R Z2698 u120 120),Z7838,(R Z2698 u120 120),(R Z2698 u120 120)⟩,(R Z4064 u86 86)⟩,⟨⟨Z754,Z6725,Z754,Z754⟩,⟨Z1813,(R Z7271 u104 104),Z1813,Z1813⟩,(R u57 (R u27 Z3015 27) 57),Z4604⟩,⟨⟨Z1001,Z6827,Z1001,Z1001⟩,⟨(R Z2167 u108 108),Z7449,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u56 Z3269 56),Z5112⟩⟩,⟨⟨⟨Z381,(R Z5481 u86 86),Z381,Z381⟩,⟨(R u91 Z1393 91),Z7000,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2485 u104 104),(R (R Z7734 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3760⟩,⟨⟨(R Z669 u69 69),Z6336,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1590 91),Z7161,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2854 u117 117) u120 120),Z4160⟩,⟨⟨Z778,Z6748,Z778,Z778⟩,⟨(R u101 Z1890 101),(R Z7318 u82 82),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3106 57),(R Z4765 u8 8)⟩,⟨⟨(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),Z6850,(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1093 u69 69) 85) u86 86) u117 117)⟩,⟨(R u101 Z2304 101),Z7488,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3294,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5305,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1194,Z6891,Z1194,Z1194⟩,⟨Z2368,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),Z2368,Z2368⟩,Z3439⟩,⟨⟨Z488,Z5707,Z488,Z488⟩,⟨(R u85 Z1475 85),(R (R Z7046 u44 44) u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2623,Z7768,Z2623,Z2623⟩,Z3875⟩,⟨⟨Z689,Z6554,Z689,Z689⟩,⟨Z1648,Z7198,Z1648,Z1648⟩,(R u121 Z2933 121),Z4404⟩,⟨⟨Z822,Z6774,Z822,Z822⟩,⟨(R u37 Z1972 37),(R (R Z7379 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u118 Z3195 118),(R Z4887 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z5379 u36 36),Z184,Z184⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z6925 u44 44) u108 108),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2415,Z7647,Z2415,Z2415⟩,Z3591⟩,⟨⟨(R u91 Z557 91),Z5851,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1512,(R Z7085 u82 82),Z1512,Z1512⟩,⟨(R u56 Z2658 56),(R Z7810 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,(R Z4004 u8 8)⟩,⟨⟨Z715,Z6688,Z715,Z715⟩,⟨Z1749,Z7242,Z1749,Z1749⟩,(R u121 Z2974 121),Z4536⟩,⟨⟨(R u27 Z954 27),(R (R Z6798 u82 82) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),Z7428,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3247,Z5083⟩⟩,⟨⟨⟨Z300,(R Z5443 u86 86),Z300,Z300⟩,⟨(R u91 Z1378 91),(R (R (R Z6952 u44 44) u82 82) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2443,Z7676,Z2443,Z2443⟩,Z3690⟩,⟨⟨(R Z617 u108 108),(R Z6138 u104 104),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1552 u86 86),Z7133,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R (R u118 (R (R Z2802 u86 86) u117 117) 118) u120 120),Z4088⟩,⟨⟨Z759,Z6731,Z759,Z759⟩,⟨Z1847,Z7288,Z1847,Z1847⟩,(R u121 (R u91 Z3041 91) 121),Z4656⟩,⟨⟨Z1014,Z6833,Z1014,Z1014⟩,⟨(R Z2193 u44 44),(R (R (R Z7461 u44 44) u104 104) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u56 Z3273 56),Z5127⟩⟩,⟨⟨⟨Z387,(R Z5508 u86 86),Z387,Z387⟩,⟨(R u27 Z1399 27),(R Z7012 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2516 121),(R Z7742 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3823⟩,⟨⟨Z673,(R Z6380 u82 82),Z673,Z673⟩,⟨(R u91 Z1597 91),(R Z7174 u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2864 56),Z4180⟩,⟨⟨Z784,Z6754,Z784,Z784⟩,⟨(R u101 Z1898 101),Z7341,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3137 121),(R Z4777 u8 8)⟩,⟨⟨Z1109,(R Z6858 u104 104),Z1109,Z1109⟩,⟨(R u101 Z2313 101),(R (R (R Z7505 u44 44) u82 82) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3306,Z5180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z5192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1175 85),(R (R Z6867 u44 44) u108 108),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2325,(R Z7513 u82 82),Z2325,Z2325⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z401 u104 104),Z5584,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z7020 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2562 u54 54),(R (R Z7748 u44 44) u108 108),(R Z2562 u54 54),(R Z2562 u54 54)⟩,Z3858⟩,⟨⟨Z678,Z6494,Z678,Z678⟩,⟨Z1622,(R (R Z7181 u44 44) u108 108),Z1622,Z1622⟩,(R u56 Z2869 56),Z4252⟩,⟨⟨Z804,Z6759,Z804,Z804⟩,⟨(R u118 (R u101 Z1939 101) 118),Z7358,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R Z3155 u117 117),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5318 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u56 Z1210 56),Z6902,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2378,(R (R (R Z7546 u44 44) u82 82) u108 108),Z2378,Z2378⟩,Z3469⟩,⟨⟨(R Z509 u66 66),Z5737,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1500,Z7059,Z1500,Z1500⟩,⟨Z2641,(R (R Z7780 u44 44) u108 108),Z2641,Z2641⟩,Z3881⟩,⟨⟨Z700,(R (R (R Z6604 u44 44) u104 104) u108 108),Z700,Z700⟩,⟨Z1654,(R (R Z7207 u82 82) u104 104),Z1654,Z1654⟩,(R u121 Z2941 121),Z4436⟩,⟨⟨Z828,Z6782,Z828,Z828⟩,⟨(R u101 Z1997 101),(R Z7401 u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u118 Z3201 118),(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5401,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6936,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2427,(R Z7661 u104 104),Z2427,Z2427⟩,Z3614⟩,⟨⟨(R Z588 u44 44),Z5984,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1521,(R Z7090 u82 82),Z1521,Z1521⟩,⟨Z2677,(R (R Z7823 u44 44) u108 108),Z2677,Z2677⟩,(R Z4024 u8 8)⟩,⟨⟨Z721,Z6714,Z721,Z721⟩,⟨(R Z1762 u66 66),Z7253,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u121 Z2979 121),(R Z4564 u36 36)⟩,⟨⟨(R u91 Z973 91),(R Z6805 u82 82),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2152,(R (R Z7437 u44 44) u108 108),Z2152,Z2152⟩,Z3260,(R Z5090 u86 86)⟩⟩,⟨⟨⟨Z336,(R Z5462 u86 86),Z336,Z336⟩,⟨(R u91 Z1383 91),Z6982,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2451,(R (R Z7698 u44 44) u108 108),Z2451,Z2451⟩,Z3742⟩,⟨⟨Z647,(R Z6240 u82 82),Z647,Z647⟩,⟨(R u27 Z1566 27),(R Z7146 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u56 Z2810 56),(R Z4132 u86 86)⟩,⟨⟨Z770,Z6739,Z770,Z770⟩,⟨(R (R Z1866 u104 104) u108 108),Z7301,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z3076 u44 44),Z4700⟩,⟨⟨Z1034,Z6842,Z1034,Z1034⟩,⟨(R Z2220 u108 108),(R (R Z7469 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u56 Z3279 56),Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5214 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,Z6873,Z1180,Z1180⟩,⟨Z2345,(R Z7526 u82 82),Z2345,Z2345⟩,Z3382⟩,⟨⟨(R u65 Z434 65),(R Z5612 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1426 91),Z7025,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u118 Z2579 118),(R (R Z7753 u44 44) u108 108),(R u118 Z2579 118),(R u118 Z2579 118)⟩,Z3862⟩,⟨⟨Z682,Z6536,Z682,Z682⟩,⟨Z1635,Z7191,Z1635,Z1635⟩,(R u56 (R Z2881 u54 54) 56),Z4312⟩,⟨⟨Z811,(R Z6765 u82 82),Z811,Z811⟩,⟨(R u37 Z1959 37),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z3182 u54 54),(R (R Z4861 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5354,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1232,(R (R Z6910 u44 44) u108 108),Z1232,Z1232⟩,⟨Z2388,(R (R (R Z7551 u44 44) u82 82) u108 108),Z2388,Z2388⟩,Z3496⟩,⟨⟨(R u27 Z531 27),(R Z5780 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1504,Z7066,Z1504,Z1504⟩,⟨Z2647,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2647,Z2647⟩,(R Z3976 u8 8)⟩,⟨⟨Z706,(R (R Z6640 u44 44) u108 108),Z706,Z706⟩,⟨Z1658,(R Z7213 u82 82),Z1658,Z1658⟩,(R u57 Z2948 57),(R Z4476 u36 36)⟩,⟨⟨Z894,Z6787,Z894,Z894⟩,⟨(R Z2009 u104 104),(R Z7406 u82 82),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z3211,Z5005⟩⟩,⟨⟨⟨Z247,Z5417,Z247,Z247⟩,⟨Z1330,Z6941,Z1330,Z1330⟩,⟨Z2432,(R (R Z7667 u44 44) u108 108),Z2432,Z2432⟩,Z3620⟩,⟨⟨Z602,Z6044,Z602,Z602⟩,⟨Z1530,Z7112,Z1530,Z1530⟩,⟨Z2689,(R (R Z7829 u44 44) u108 108),Z2689,Z2689⟩,(R Z4044 u8 8)⟩,⟨⟨Z733,Z6722,Z733,Z733⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z7265 u44 44) u104 104) u108 108),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4584 u36 36)⟩,⟨⟨(R u91 Z982 91),(R (R Z6822 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z2164 u108 108),(R (R Z7446 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z3265,(R Z5100 u86 86)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z5478 u86 86),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u91 Z1390 91),(R (R Z6994 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2471,(R (R Z7716 u44 44) u108 108),Z2471,Z2471⟩,Z3750⟩,⟨⟨(R Z665 u69 69),Z6308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1584 91),(R (R Z7153 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2824,Z4148⟩,⟨⟨Z774,Z6743,Z774,Z774⟩,⟨(R u37 Z1885 37),(R (R Z7312 u82 82) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3101 u108 108),(R Z4751 u8 8)⟩,⟨⟨(R Z1041 u82 82),Z6847,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z2278 37),Z7479,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u56 Z3284 56),Z5162⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5261,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1186 85),Z6879,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2354 u38 38),(R (R (R Z7532 u44 44) u82 82) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3390⟩,⟨⟨Z472,Z5678,Z472,Z472⟩,⟨Z1447,Z7041,Z1447,Z1447⟩,⟨Z2600,Z7759,Z2600,Z2600⟩,Z3868⟩,⟨⟨Z686,(R (R Z6544 u44 44) u108 108),Z686,Z686⟩,⟨Z1642,(R (R Z7195 u44 44) u108 108),Z1642,Z1642⟩,(R u121 Z2930 121),(R (R Z4332 u36 36) u86 86)⟩,⟨⟨Z817,Z6770,Z817,Z817⟩,⟨(R u37 Z1969 37),(R Z7376 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z3188,(R Z4875 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5370,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1249 u86 86) u120 120),Z6921,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2406,(R Z7644 u104 104),Z2406,Z2406⟩,Z3564⟩,⟨⟨(R u91 Z550 91),Z5814,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1508,(R (R Z7075 u44 44) u108 108),Z1508,Z1508⟩,⟨(R u56 Z2652 56),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,(R (R Z3992 u8 8) u86 86)⟩,⟨⟨Z712,Z6668,Z712,Z712⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7231 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2953 57),Z4520⟩,⟨⟨Z936,(R Z6794 u82 82),Z936,Z936⟩,⟨(R u121 Z2096 121),Z7425,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3236,Z5076⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R Z5433 u36 36) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R Z1357 u82 82),(R Z6948 u82 82),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2437,(R (R Z7672 u44 44) u108 108),Z2437,Z2437⟩,Z3661⟩,⟨⟨(R Z614 u108 108),(R (R Z6076 u44 44) u108 108),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1542,(R Z7129 u104 104),Z1542,Z1542⟩,⟨(R Z2699 u120 120),Z7844,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z4072⟩,⟨⟨Z755,Z6726,Z755,Z755⟩,⟨Z1814,(R (R Z7272 u44 44) u108 108),Z1814,Z1814⟩,(R u121 (R u91 Z3029 91) 121),Z4624⟩,⟨⟨Z1002,Z6829,Z1002,Z1002⟩,⟨Z2168,Z7451,Z2168,Z2168⟩,Z3270,Z5113⟩⟩,⟨⟨⟨Z382,(R Z5487 u86 86),Z382,Z382⟩,⟨(R u27 Z1395 27),(R (R Z7002 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7735,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3763⟩,⟨⟨(R Z670 u69 69),(R Z6364 u82 82),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1591 91),Z7165,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R Z2855 u117 117) u120 120),Z4164⟩,⟨⟨Z780,Z6749,Z780,Z780⟩,⟨(R u101 Z1891 101),(R Z7335 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3112 57),(R Z4766 u8 8)⟩,⟨⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6852,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u101 Z2307 101),(R Z7502 u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3300,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z5312,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1199,(R Z6893 u104 104),Z1199,Z1199⟩,⟨Z2371,(R (R Z7540 u82 82) u104 104),Z2371,Z2371⟩,Z3441⟩,⟨⟨Z501,(R Z5708 u36 36),Z501,Z501⟩,⟨(R u85 Z1481 85),Z7047,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2626,(R (R (R Z7769 u44 44) u104 104) u108 108),Z2626,Z2626⟩,Z3876⟩,⟨⟨Z690,Z6556,Z690,Z690⟩,⟨Z1650,Z7201,Z1650,Z1650⟩,(R u121 Z2935 121),Z4420⟩,⟨⟨Z823,Z6777,Z823,Z823⟩,⟨(R u37 Z1973 37),(R (R Z7381 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3196,(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z185,Z5385,Z185,Z185⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6926,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2418,Z7648,Z2418,Z2418⟩,Z3596⟩,⟨⟨Z560,Z5852,Z560,Z560⟩,⟨Z1513,(R Z7086 u82 82),Z1513,Z1513⟩,⟨(R u56 Z2660 56),(R (R Z7818 u44 44) u108 108),(R u56 Z2660 56),(R u56 Z2660 56)⟩,(R Z4008 u8 8)⟩,⟨⟨Z717,Z6694,Z717,Z717⟩,⟨Z1752,Z7248,Z1752,Z1752⟩,(R u121 Z2975 121),Z4544⟩,⟨⟨(R u91 Z964 91),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2112,Z7429,Z2112,Z2112⟩,Z3251,Z5085⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z5445 u86 86),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R Z6954 u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2444,Z7680,Z2444,Z2444⟩,Z3692⟩,⟨⟨Z618,(R Z6140 u104 104),Z618,Z618⟩,⟨(R u27 Z1554 27),Z7135,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R u118 (R (R Z2803 u86 86) u117 117) 118) u120 120),Z4096⟩,⟨⟨Z761,Z6732,Z761,Z761⟩,⟨Z1848,Z7296,Z1848,Z1848⟩,Z3052,Z4664⟩,⟨⟨Z1021,Z6835,Z1021,Z1021⟩,⟨Z2207,(R Z7462 u104 104),Z2207,Z2207⟩,(R u56 Z3275 56),(R Z5128 u36 36)⟩⟩,⟨⟨⟨Z390,Z5530,Z390,Z390⟩,⟨(R u27 Z1401 27),(R Z7014 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u121 Z2523 121),(R Z7743 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3828⟩,⟨⟨Z674,(R (R Z6468 u44 44) u108 108),Z674,Z674⟩,⟨(R u91 Z1598 91),Z7176,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2865 56),Z4188⟩,⟨⟨Z787,Z6755,Z787,Z787⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z7346 u44 44) u108 108),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u121 Z3138 121),(R Z4781 u8 8)⟩,⟨⟨Z1112,(R Z6859 u104 104),Z1112,Z1112⟩,⟨(R u101 Z2316 101),(R Z7506 u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3311 u120 120),Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5208 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1176 85),Z6869,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2329,(R (R Z7523 u82 82) u104 104),Z2329,Z2329⟩,Z3337⟩,⟨⟨(R Z403 u104 104),Z5587,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1423 91),(R (R Z7021 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u118 Z2568 118),(R (R Z7749 u44 44) u108 108),(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3859⟩,⟨⟨Z679,Z6496,Z679,Z679⟩,⟨Z1626,Z7182,Z1626,Z1626⟩,(R u56 Z2876 56),(R Z4276 u36 36)⟩,⟨⟨Z805,Z6760,Z805,Z805⟩,⟨(R u101 Z1940 101),Z7360,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z3158,(R Z4842 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5320 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 Z1214 56),Z6906,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2379,(R (R (R Z7547 u44 44) u82 82) u108 108),Z2379,Z2379⟩,Z3470⟩,⟨⟨(R Z510 u66 66),Z5751,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1501,(R Z7060 u104 104),Z1501,Z1501⟩,⟨Z2642,Z7790,Z2642,Z2642⟩,Z3882⟩,⟨⟨Z702,(R Z6626 u104 104),Z702,Z702⟩,⟨Z1655,(R (R (R Z7208 u44 44) u82 82) u108 108),Z1655,Z1655⟩,(R u121 Z2942 121),Z4452⟩,⟨⟨Z829,Z6783,Z829,Z829⟩,⟨(R u101 Z1998 101),(R (R Z7403 u82 82) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u118 Z3202 118),Z4945⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5402,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6938 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2428,(R Z7662 u104 104),Z2428,Z2428⟩,Z3615⟩,⟨⟨(R Z589 u44 44),Z5996,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1526,Z7108,Z1526,Z1526⟩,⟨Z2681,(R (R Z7825 u44 44) u108 108),Z2681,Z2681⟩,(R Z4028 u8 8)⟩,⟨⟨Z724,Z6715,Z724,Z724⟩,⟨(R Z1763 u66 66),Z7255,(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u121 Z2980 121),(R Z4568 u36 36)⟩,⟨⟨(R u91 Z977 91),Z6819,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2160,Z7438,Z2160,Z2160⟩,Z3262,(R Z5091 u86 86)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z5463 u86 86),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u91 Z1387 91),Z6986,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2455,(R (R (R Z7705 u44 44) u104 104) u108 108),Z2455,Z2455⟩,Z3743⟩,⟨⟨Z654,Z6248,Z654,Z654⟩,⟨(R u27 Z1571 27),(R Z7147 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2811 56),Z4136⟩,⟨⟨Z771,(R Z6740 u104 104),Z771,Z771⟩,⟨(R Z1867 u104 104),(R Z7308 u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z3077 u44 44),Z4704⟩,⟨⟨(R Z1036 u82 82),Z6843,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z2221 u108 108),(R (R Z7470 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3280,Z5141⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5215 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1182,Z6874,Z1182,Z1182⟩,⟨Z2348,(R Z7529 u82 82),Z2348,Z2348⟩,Z3384⟩,⟨⟨(R u65 Z437 65),(R Z5663 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1427 91),Z7033,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u118 Z2584 118),Z7755,(R u118 Z2584 118),(R u118 Z2584 118)⟩,Z3863⟩,⟨⟨Z683,(R Z6538 u104 104),Z683,Z683⟩,⟨Z1636,Z7192,Z1636,Z1636⟩,(R u56 (R Z2882 u54 54) 56),(R Z4320 u86 86)⟩,⟨⟨Z812,Z6767,Z812,Z812⟩,⟨(R u37 Z1960 37),(R Z7371 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z3184 u54 54),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5356,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1233,Z6911,Z1233,Z1233⟩,⟨Z2389,(R Z7552 u82 82),Z2389,Z2389⟩,Z3508⟩,⟨⟨(R u91 Z544 91),(R Z5788 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1505,(R Z7068 u82 82),Z1505,Z1505⟩,⟨(R u56 Z2648 56),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩,(R Z3980 u8 8)⟩,⟨⟨Z708,(R (R Z6648 u44 44) u108 108),Z708,Z708⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7214 u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2949 57),Z4496⟩,⟨⟨Z898,Z6788,Z898,Z898⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z7409 u82 82),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z3219,Z5066⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z5420 u86 86),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1352,Z6942,Z1352,Z1352⟩,⟨Z2433,(R (R Z7668 u44 44) u108 108),Z2433,Z2433⟩,Z3637⟩,⟨⟨Z605,Z6060,Z605,Z605⟩,⟨Z1536,Z7116,Z1536,Z1536⟩,⟨Z2693,(R (R Z7832 u44 44) u108 108),Z2693,Z2693⟩,(R Z4048 u8 8)⟩,⟨⟨Z739,(R Z6723 u104 104),Z739,Z739⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),(R Z7266 u104 104),(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4588 u36 36)⟩,⟨⟨Z985,Z6823,Z985,Z985⟩,⟨(R Z2165 u108 108),Z7447,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u56 Z3266 56),Z5104⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z5479 u86 86),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1391 91),Z6996,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2477,(R (R Z7717 u44 44) u108 108),Z2477,Z2477⟩,Z3752⟩,⟨⟨(R Z666 u69 69),Z6312,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1585 91),(R (R Z7154 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2850,(R Z4152 u36 36)⟩,⟨⟨Z775,Z6746,Z775,Z775⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z7314 u82 82),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R Z3102 u108 108),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R Z6848 u104 104),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z2285 37),Z7484,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3291,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z5283,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u85 Z1190 85),Z6880,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2355 u38 38),(R Z7533 u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3432⟩,⟨⟨Z475,Z5700,Z475,Z475⟩,⟨(R Z1469 u21 21),Z7044,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2616,Z7761,Z2616,Z2616⟩,Z3873⟩,⟨⟨Z687,Z6548,Z687,Z687⟩,⟨Z1646,Z7196,Z1646,Z1646⟩,(R u121 Z2931 121),(R Z4336 u86 86)⟩,⟨⟨Z818,(R (R Z6772 u44 44) u108 108),Z818,Z818⟩,⟨(R u37 Z1970 37),(R (R Z7377 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u118 Z3192 118),(R Z4876 u8 8)⟩⟩,⟨⟨⟨Z141,Z5372,Z141,Z141⟩,⟨(R (R Z1250 u86 86) u120 120),Z6922,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2412,(R (R Z7645 u44 44) u108 108),Z2412,Z2412⟩,Z3569⟩,⟨⟨(R u91 Z554 91),Z5815,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1509,Z7081,Z1509,Z1509⟩,⟨(R u56 Z2654 56),(R Z7806 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩,(R Z3996 u8 8)⟩,⟨⟨Z713,Z6676,Z713,Z713⟩,⟨Z1712,Z7232,Z1712,Z1712⟩,(R u57 Z2956 57),Z4524⟩,⟨⟨(R u27 Z941 27),(R Z6796 u82 82),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2100 121),(R Z7426 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3240,Z5077⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u86 86),(R Z5436 u86 86),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R Z1358 u82 82),(R Z6949 u82 82),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2438,Z7673,Z2438,Z2438⟩,Z3663⟩,⟨⟨(R Z615 u108 108),Z6080,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1545,(R (R Z7130 u44 44) u108 108),Z1545,Z1545⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7851,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩,Z4080⟩,⟨⟨Z757,Z6729,Z757,Z757⟩,⟨Z1815,(R (R Z7274 u44 44) u108 108),Z1815,Z1815⟩,(R u121 (R u91 Z3038 91) 121),Z4632⟩,⟨⟨Z1005,Z6830,Z1005,Z1005⟩,⟨(R Z2169 u108 108),Z7452,(R Z2169 u108 108),(R Z2169 u108 108)⟩,Z3271,Z5115⟩⟩,⟨⟨⟨Z384,(R Z5491 u86 86),Z384,Z384⟩,⟨(R u27 Z1397 27),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7740,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3776⟩,⟨⟨Z671,(R (R Z6372 u82 82) u104 104),Z671,Z671⟩,⟨(R u91 Z1592 91),Z7168,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2856 u117 117) u120 120),Z4168⟩,⟨⟨Z781,(R Z6750 u82 82),Z781,Z781⟩,⟨(R u101 Z1894 101),(R (R Z7336 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z3118 57),(R (R Z4769 u8 8) u86 86)⟩,⟨⟨Z1106,Z6855,Z1106,Z1106⟩,⟨(R u101 Z2310 101),(R Z7503 u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3302,Z5177⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R Z5314 u86 86),(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1201,(R (R Z6894 u44 44) u108 108),Z1201,Z1201⟩,⟨Z2374,(R (R Z7541 u82 82) u104 104),Z2374,Z2374⟩,Z3443⟩,⟨⟨Z504,(R Z5710 u36 36),Z504,Z504⟩,⟨(R u85 Z1482 85),Z7049,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2630,(R Z7774 u104 104),Z2630,Z2630⟩,Z3877⟩,⟨⟨Z691,Z6564,Z691,Z691⟩,⟨Z1651,(R Z7203 u82 82),Z1651,Z1651⟩,(R u121 Z2936 121),Z4424⟩,⟨⟨Z824,Z6778,Z824,Z824⟩,⟨(R u37 Z1974 37),Z7383,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3197,(R Z4896 u8 8)⟩⟩,⟨⟨⟨Z186,Z5388,Z186,Z186⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6927,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2420,Z7650,Z2420,Z2420⟩,Z3599⟩,⟨⟨Z576,Z5866,Z576,Z576⟩,⟨Z1514,(R (R Z7087 u82 82) u104 104),Z1514,Z1514⟩,⟨Z2662,(R (R Z7819 u44 44) u108 108),Z2662,Z2662⟩,(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z718,Z6696,Z718,Z718⟩,⟨Z1759,(R Z7249 u104 104),Z1759,Z1759⟩,(R u121 Z2976 121),Z4552⟩,⟨⟨(R u91 Z967 91),(R Z6800 u82 82),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2117,Z7430,Z2117,Z2117⟩,Z3257,Z5086⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z5452 u86 86),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R Z6974 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2445,(R (R Z7690 u44 44) u108 108),Z2445,Z2445⟩,Z3696⟩,⟨⟨Z621,Z6188,Z621,Z621⟩,⟨(R u27 Z1560 27),Z7136,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u118 (R (R Z2804 u86 86) u117 117) 118),Z4104⟩,⟨⟨Z764,Z6733,Z764,Z764⟩,⟨Z1854,Z7297,Z1854,Z1854⟩,(R Z3073 u44 44),Z4672⟩,⟨⟨Z1022,Z6839,Z1022,Z1022⟩,⟨Z2214,(R Z7463 u104 104),Z2214,Z2214⟩,Z3276,Z5129⟩⟩,⟨⟨⟨Z391,Z5556,Z391,Z391⟩,⟨(R u27 Z1403 27),(R (R Z7016 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u121 Z2529 121),(R Z7744 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3829⟩,⟨⟨Z675,Z6472,Z675,Z675⟩,⟨Z1606,Z7177,Z1606,Z1606⟩,(R u56 Z2866 56),(R Z4216 u36 36)⟩,⟨⟨(R Z799 u8 8),(R Z6756 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1936 101),Z7347,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z3143 121),(R Z4782 u8 8)⟩,⟨⟨Z1148,(R (R Z6863 u44 44) u108 108),Z1148,Z1148⟩,⟨(R u101 Z2317 101),(R Z7507 u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3312 u120 120),Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z5209 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1177 85),Z6870,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2341,(R (R (R Z7524 u44 44) u82 82) u108 108),Z2341,Z2341⟩,Z3339⟩,⟨⟨(R Z404 u104 104),(R Z5608 u36 36),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1424 91),Z7022,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u118 Z2573 118),(R (R Z7750 u44 44) u108 108),(R u118 Z2573 118),(R u118 Z2573 118)⟩,Z3860⟩,⟨⟨Z680,Z6512,Z680,Z680⟩,⟨Z1628,(R Z7188 u82 82),Z1628,Z1628⟩,(R u56 Z2878 56),Z4292⟩,⟨⟨Z809,Z6762,Z809,Z809⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7361,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,Z3174,(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5331,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1216 56),Z6907,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2381,(R (R (R Z7548 u44 44) u82 82) u108 108),Z2381,Z2381⟩,Z3472⟩,⟨⟨(R u27 Z518 27),(R Z5754 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1502,(R (R Z7061 u44 44) u108 108),Z1502,Z1502⟩,⟨Z2644,Z7792,Z2644,Z2644⟩,Z3885⟩,⟨⟨Z703,(R Z6628 u104 104),Z703,Z703⟩,⟨Z1656,(R Z7209 u82 82),Z1656,Z1656⟩,(R u121 Z2945 121),Z4468⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6785 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1999 101),(R (R (R Z7404 u44 44) u82 82) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u118 Z3204 118),(R Z4959 u86 86)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5410,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1324,(R (R Z6939 u44 44) u108 108),Z1324,Z1324⟩,⟨Z2429,(R Z7663 u104 104),Z2429,Z2429⟩,Z3616⟩,⟨⟨Z593,Z6008,Z593,Z593⟩,⟨Z1527,(R Z7110 u104 104),Z1527,Z1527⟩,⟨Z2683,(R (R Z7826 u44 44) u108 108),Z2683,Z2683⟩,(R Z4032 u8 8)⟩,⟨⟨Z726,Z6716,Z726,Z726⟩,⟨Z1765,Z7256,Z1765,Z1765⟩,(R u121 Z2981 121),(R Z4572 u36 36)⟩,⟨⟨(R u91 Z979 91),Z6820,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2161,Z7444,Z2161,Z2161⟩,Z3263,(R (R Z5092 u36 36) u86 86)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R (R Z5464 u36 36) u86 86),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u91 Z1388 91),Z6992,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2458 u44 44),(R (R Z7713 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3746⟩,⟨⟨Z656,Z6276,Z656,Z656⟩,⟨(R u27 Z1572 27),(R Z7150 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u56 Z2813 56),Z4140⟩,⟨⟨Z772,(R (R Z6741 u44 44) u108 108),Z772,Z772⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7310 u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3096,Z4708⟩,⟨⟨(R Z1037 u82 82),Z6844,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2222,(R (R Z7472 u44 44) u108 108),Z2222,Z2222⟩,(R u56 Z3281 56),(R Z5152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z5221 u86 86),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1183,Z6876,Z1183,Z1183⟩,⟨(R Z2351 u38 38),(R Z7530 u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3385⟩,⟨⟨Z459,(R Z5670 u36 36),Z459,Z459⟩,⟨(R u91 Z1428 91),Z7036,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2591 u82 82),Z7757,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3864⟩,⟨⟨Z684,(R Z6540 u104 104),Z684,Z684⟩,⟨Z1640,Z7193,Z1640,Z1640⟩,(R u57 Z2915 57),(R Z4324 u86 86)⟩,⟨⟨Z814,Z6768,Z814,Z814⟩,⟨(R u37 Z1961 37),(R Z7372 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u118 Z3186 118),(R Z4871 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5361,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,Z6917,Z1235,Z1235⟩,⟨Z2392,(R Z7555 u82 82),Z2392,Z2392⟩,Z3512⟩,⟨⟨(R u91 Z546 91),Z5808,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1506,Z7070,Z1506,Z1506⟩,⟨Z2649,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2649,Z2649⟩,(R Z3984 u8 8)⟩,⟨⟨Z709,(R (R Z6652 u44 44) u108 108),Z709,Z709⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7228,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2950 57),Z4512⟩,⟨⟨Z901,Z6791,Z901,Z901⟩,⟨(R u57 Z2067 57),(R Z7410 u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3233,Z5072⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z5431 u86 86),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R Z1355 u82 82),Z6944,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2434,(R (R Z7669 u44 44) u108 108),Z2434,Z2434⟩,Z3642⟩,⟨⟨Z608,(R Z6070 u104 104),Z608,Z608⟩,⟨Z1538,(R (R Z7121 u44 44) u108 108),Z1538,Z1538⟩,⟨(R Z2695 u120 120),Z7833,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z4052⟩,⟨⟨Z752,(R (R Z6724 u44 44) u108 108),Z752,Z752⟩,⟨Z1812,(R Z7270 u104 104),Z1812,Z1812⟩,(R u57 (R u27 Z3014 27) 57),Z4596⟩,⟨⟨Z989,Z6824,Z989,Z989⟩,⟨(R Z2166 u108 108),Z7448,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3268,Z5108⟩⟩,⟨⟨⟨Z380,(R Z5480 u86 86),Z380,Z380⟩,⟨(R u91 Z1392 91),Z6999,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7728,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3757⟩,⟨⟨(R Z668 u69 69),Z6328,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1586 91),(R (R Z7156 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R Z2853 u117 117) u120 120),Z4156⟩,⟨⟨Z777,Z6747,Z777,Z777⟩,⟨(R u101 Z1889 101),(R Z7315 u82 82),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3105,(R Z4761 u8 8)⟩,⟨⟨(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R Z6849 u44 44) u108 108),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u86 86) u117 117)⟩,⟨(R u37 Z2291 37),Z7485,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3293,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5297,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1193,(R Z6887 u82 82),Z1193,Z1193⟩,⟨Z2367,(R Z7534 u82 82),Z2367,Z2367⟩,Z3437⟩,⟨⟨Z478,Z5705,Z478,Z478⟩,⟨Z1470,(R Z7045 u104 104),Z1470,Z1470⟩,⟨Z2621,Z7765,Z2621,Z2621⟩,Z3874⟩,⟨⟨Z688,Z6552,Z688,Z688⟩,⟨Z1647,Z7197,Z1647,Z1647⟩,(R u121 Z2932 121),(R Z4384 u36 36)⟩,⟨⟨Z820,Z6773,Z820,Z820⟩,⟨(R u37 Z1971 37),(R (R Z7378 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u118 Z3193 118),(R Z4882 u8 8)⟩⟩,⟨⟨⟨Z175,(R Z5377 u36 36),Z175,Z175⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z6924 u104 104),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2414,Z7646,Z2414,Z2414⟩,Z3589⟩,⟨⟨(R u91 Z555 91),Z5816,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1511,(R Z7083 u82 82),Z1511,Z1511⟩,⟨Z2656,(R Z7807 u104 104),Z2656,Z2656⟩,(R Z4000 u8 8)⟩,⟨⟨Z714,Z6684,Z714,Z714⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7236,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u121 Z2973 121),Z4528⟩,⟨⟨(R u27 Z945 27),(R Z6797 u82 82),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2102 121),(R (R Z7427 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3245,Z5082⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z5441 u86 86),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u27 Z1371 27),(R (R Z6951 u82 82) u104 104),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2439,Z7674,Z2439,Z2439⟩,Z3689⟩,⟨⟨(R Z616 u108 108),Z6088,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1547 u86 86),Z7131,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R (R u118 (R (R Z2801 u86 86) u117 117) 118) u120 120),(R Z4084 u36 36)⟩,⟨⟨Z758,Z6730,Z758,Z758⟩,⟨Z1817,Z7278,Z1817,Z1817⟩,(R u121 (R u91 Z3040 91) 121),Z4648⟩,⟨⟨Z1008,(R (R Z6832 u44 44) u108 108),Z1008,Z1008⟩,⟨Z2170,(R (R Z7454 u44 44) u108 108),Z2170,Z2170⟩,(R u56 Z3272 56),Z5116⟩⟩,⟨⟨⟨Z385,(R Z5493 u86 86),Z385,Z385⟩,⟨(R u27 Z1398 27),(R Z7010 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u57 Z2490 57),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3784⟩,⟨⟨Z672,(R (R (R Z6376 u44 44) u82 82) u108 108),Z672,Z672⟩,⟨(R u91 Z1596 91),Z7173,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2858 u117 117),Z4172⟩,⟨⟨Z783,Z6752,Z783,Z783⟩,⟨(R u101 Z1895 101),Z7337,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3132 121),(R Z4776 u8 8)⟩,⟨⟨Z1107,(R (R (R Z6856 u44 44) u104 104) u108 108),Z1107,Z1107⟩,⟨(R u101 Z2311 101),(R (R Z7504 u82 82) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3303,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),(R Z5316 u86 86),(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u56 Z1205 56),Z6899,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2376,(R (R Z7544 u82 82) u104 104),Z2376,Z2376⟩,Z3446⟩,⟨⟨(R Z506 u66 66),Z5735,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u85 Z1493 85),Z7051,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2632,(R (R Z7776 u44 44) u108 108),Z2632,Z2632⟩,Z3879⟩,⟨⟨Z698,Z6568,Z698,Z698⟩,⟨Z1652,(R Z7205 u82 82),Z1652,Z1652⟩,(R u121 Z2939 121),Z4428⟩,⟨⟨Z825,(R Z6779 u82 82),Z825,Z825⟩,⟨(R u101 Z1995 101),Z7388,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u118 Z3198 118),Z4910⟩⟩,⟨⟨⟨Z187,Z5389,Z187,Z187⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6934,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2421,(R (R Z7653 u44 44) u108 108),Z2421,Z2421⟩,Z3604⟩,⟨⟨Z582,Z5968,Z582,Z582⟩,⟨Z1515,(R (R (R Z7088 u44 44) u82 82) u108 108),Z1515,Z1515⟩,⟨(R u56 Z2665 56),(R (R Z7821 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩,(R Z4016 u8 8)⟩,⟨⟨Z719,Z6712,Z719,Z719⟩,⟨(R Z1760 u66 66),(R (R Z7250 u44 44) u108 108),(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u121 Z2977 121),(R Z4556 u36 36)⟩,⟨⟨(R u91 Z970 91),(R Z6801 u82 82),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2135,Z7432,Z2135,Z2135⟩,Z3258,Z5087⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z5454 u36 36) u86 86),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1381 91),(R (R Z6975 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2449,Z7693,Z2449,Z2449⟩,Z3716⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z6194,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u27 Z1564 27),Z7140,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2806,Z4124⟩,⟨⟨Z765,(R Z6734 u82 82),Z765,Z765⟩,⟨Z1860,(R Z7299 u104 104),Z1860,Z1860⟩,Z3074,Z4676⟩,⟨⟨Z1032,(R Z6840 u104 104),Z1032,Z1032⟩,⟨(R Z2217 u108 108),(R Z7467 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3277,Z5135⟩⟩,⟨⟨⟨Z393,Z5571,Z393,Z393⟩,⟨(R u27 Z1404 27),(R (R Z7017 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2537 u117 117),(R Z7746 u104 104),(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3830⟩,⟨⟨Z676,Z6476,Z676,Z676⟩,⟨Z1620,Z7178,Z1620,Z1620⟩,(R u56 Z2867 56),Z4224⟩,⟨⟨(R Z801 u8 8),(R (R Z6757 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u118 (R u101 Z1937 101) 118),(R Z7354 u104 104),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u121 Z3144 121),(R Z4783 u8 8)⟩,⟨⟨Z1158,(R (R Z6864 u44 44) u108 108),Z1158,Z1158⟩,⟨(R u101 Z2320 101),(R Z7510 u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3314 u120 120),Z5190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19154 ok19154)
