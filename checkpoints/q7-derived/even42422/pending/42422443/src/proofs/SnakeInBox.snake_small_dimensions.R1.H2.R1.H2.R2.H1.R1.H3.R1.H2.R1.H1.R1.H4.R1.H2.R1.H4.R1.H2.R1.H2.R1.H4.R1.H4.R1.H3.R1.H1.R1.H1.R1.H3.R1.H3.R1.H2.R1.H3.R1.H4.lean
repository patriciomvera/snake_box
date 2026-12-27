import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s25104 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878300894658461736) (lf 90119) (lf 90119)) (node (lf 450388552992464930) (lf 8707493781512778776584) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 5302181903) (lf 8191345250811324891172) (lf 5302181903) (lf 5302181903)) (lf 17248952557)) (node (node (lf 1171471) (lf 1080987068958376032) (lf 1171471) (lf 1171471)) (node (lf 15906349229) (lf 6936615359831718608908) (lf 15906349229) (lf 15906349229)) (lf 14832853147) (lf 1153058410315284664)) (node (node (lf 87971199107208) (lf 900818891990007836) (lf 87971199107208) (lf 87971199107208)) (node (lf 8120639529) (lf 7674539167076483022862) (lf 8120639529) (lf 8120639529)) (lf 70925010313297) (lf 70927023611969)) (node (node (lf 88521357615255) (lf 1112477078286237708) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 8707709964190497603610) (lf 12819325087) (lf 12819325087)) (lf 62129454227497) (lf 3539303))) (node (node (node (lf 9463472261) (lf 107215269134382) (lf 9463472261) (lf 9463472261)) (node (lf 1035920284480454790) (lf 7674539163777948139528) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61579094270030) (lf 8117504244514963456060) (lf 61579094270030) (lf 61579094270030)) (lf 16175145169)) (node (node (lf 10805715087) (lf 1144052856904466556) (lf 10805715087) (lf 10805715087)) (node (lf 105564660367504) (lf 6051252709085342334988) (lf 105564660367504) (lf 105564660367504)) (lf 121510733455517) (lf 70926889361469)) (node (node (lf 981886983952629915) (lf 9298185928430976794668) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107355) (lf 7674584203072756809742) (lf 12685107355) (lf 12685107355)) (lf 141302345375905) (lf 141304358904033)) (node (node (lf 8191210140627843104910) (lf 738675004706947098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17248559289) (lf 9445732849527552720922) (lf 17248559289) (lf 17248559289)) (lf 132506789388457) (lf 3539325))) (node (node (node (lf 13355835527) (lf 116561320345664) (lf 13355835527) (lf 13355835527)) (node (lf 15637749925) (lf 7674584199774221926408) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 8191291226307494019142) (lf 14430134419) (lf 14430134419)) (lf 8389599349)) (node (node (lf 221203) (lf 14228717712) (lf 221203) (lf 221203)) (node (lf 4094074917) (lf 7305757406889440149516) (lf 4094074917) (lf 4094074917)) (lf 69825498701855) (lf 141304224653501)) (node (node (lf 6241394717) (lf 125358554284132) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311901) (lf 8707754993589701623822) (lf 68723839311901) (lf 68723839311901)) (lf 59930430971941) (lf 9482770504547611443392)) (node (node (lf 88521223381137) (lf 936852084572684348) (lf 88521223381137) (lf 88521223381137)) (node (lf 114912455614601) (lf 8117459193125526880288) (lf 114912455614601) (lf 114912455614601)) (lf 68726792478765) (lf 14228676752))) (node (node (node (lf 7379454317793767399556) (lf 138551888470140) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403915789) (lf 8707754990291166740488) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967255) (lf 9445732879214366670928) (lf 8120967255) (lf 8120967255)) (lf 1040503)) (node (node (lf 10268893331) (lf 1026930676404617240) (lf 10268893331) (lf 10268893331)) (node (lf 2023609) (lf 8707800028486463782924) (lf 2023609) (lf 2023609)) (lf 9371954918370892693662) (lf 141304358985951)) (node (node (lf 121506840682637) (lf 9298276037806919712880) (lf 121506840682637) (lf 121506840682637)) (node (lf 9298023808194401697948) (lf 9445795893325266255886) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 13208400238713586335782) (lf 3522871)) (node (node (lf 1335331) (lf 1153057307581481030) (lf 1335331) (lf 1335331)) (node (lf 1695939) (lf 8707908125872637149216) (lf 1695939) (lf 1695939)) (lf 139654084739278) (lf 1116999920173121560)))) (node (node (node (node (lf 18692905713670) (lf 1008913530189774888) (lf 18692905713670) (lf 18692905713670)) (node (lf 125906229502117) (lf 6051171642093026263048) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712335) (lf 8560289139485441769508) (lf 1712335) (lf 1712335)) (lf 16175145169)) (node (node (lf 86871083442310) (lf 1035953271707844708) (lf 86871083442310) (lf 86871083442310)) (node (lf 130303739076749) (lf 8190993956846249820172) (lf 130303739076749) (lf 130303739076749)) (lf 14698569883) (lf 8523849851)) (node (node (lf 101165808427144) (lf 116561655595036) (lf 101165808427144) (lf 101165808427144)) (node (lf 12416622745) (lf 8707556835206096961550) (lf 12416622745) (lf 12416622745)) (lf 6510223393) (lf 70926889525345)) (node (node (lf 88521357582479) (lf 1112518859728715788) (lf 88521357582479) (lf 88521357582479)) (node (lf 70922862567457) (lf 8707755000186771390490) (lf 70922862567457) (lf 70922862567457)) (lf 504460889471877160) (lf 3539313))) (node (node (node (lf 1105927) (lf 878304193998700596) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 9445426594857286320136) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085524113) (lf 9445669817824467091516) (lf 123709085524113) (lf 123709085524113)) (lf 2007267)) (node (node (lf 9731940489) (lf 774704907478728732) (lf 9731940489) (lf 9731940489)) (node (lf 131954281611408) (lf 8117288045344570212364) (lf 131954281611408) (lf 131954281611408)) (lf 139103322218701) (lf 114852675792889672658419804)) (node (node (lf 2214830107) (lf 1026930678283665460) (lf 2214830107) (lf 2214830107)) (node (lf 9224227824150620029082) (lf 8707601871202370748430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1153045214564843680) (lf 141304224751809)) (node (node (lf 35736342749209) (lf 1112510064575086618) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 7674584212968361459744) (lf 1728707) (lf 1728707)) (lf 136905372803273) (lf 3473791))) (node (node (node (lf 21991843241990) (lf 1035935129564659776) (lf 21991843241990) (lf 21991843241990)) (node (lf 15637881001) (lf 8707601867903835865096) (lf 15637881001) (lf 15637881001)) (node (lf 134155184283858) (lf 8191345269503022563398) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517)) (node (node (lf 945853788618670227) (lf 123159530569824) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 134702859460773) (lf 8560136003903971360780) (lf 134702859460773) (lf 134702859460773)) (lf 140202833862875) (lf 139104664395965)) (node (node (lf 4093878285) (lf 1080989268317175908) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472891) (lf 8560226076996030562318) (lf 139101174472891) (lf 139101174472891)) (lf 130307766132963) (lf 3490077)) (node (node (lf 123705863938193) (lf 999902483382517820) (lf 123705863938193) (lf 123705863938193)) (node (lf 114362699792520) (lf 8117504229121800667168) (lf 114362699792520) (lf 114362699792520)) (lf 558506284292014124) (lf 126456924602470))) (node (node (node (lf 1155085) (lf 125358554243172) (lf 1155085) (lf 1155085)) (node (lf 1417357) (lf 8560226073697495678984) (lf 1417357) (lf 1417357)) (node (lf 8053850198) (lf 9445732885811436437596) (lf 8053850198) (lf 8053850198)) (lf 2089207)) (node (node (lf 10671546515) (lf 1008922874964869144) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 8707854071681992327180) (lf 1564839) (lf 1564839)) (lf 53332690051153) (lf 17114587327)) (node (node (lf 990879889489084556) (lf 1112466082901360648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592303) (lf 7674566195271317061658) (lf 4362592303) (lf 4362592303)) (lf 128108608413863) (lf 3375425)) (node (node (lf 1351843) (lf 1062977063395098728) (lf 1351843) (lf 1351843)) (node (lf 14832771277) (lf 8191201135623248773156) (lf 14832771277) (lf 14832771277)) (lf 139654084739278) (lf 878307490923020316)))) (node (node (node (node (lf 1597573) (lf 1116999921246863400) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 8117206978352254140424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165199) (lf 9445777891021384646692) (lf 13893165199) (lf 13893165199)) (lf 1974481)) (node (node (lf 113260302033030) (lf 1080990367493259366) (lf 113260302033030) (lf 113260302033030)) (node (lf 11611218065) (lf 5903651734897633214476) (lf 11611218065) (lf 11611218065)) (lf 68176164135002) (lf 16980599003)) (node (node (lf 3320675157441081655306) (lf 8855464061865049227292) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 16711688377) (lf 7305631307199385174030) (lf 16711688377) (lf 16711688377)) (lf 141302345490653) (lf 70926621089857)) (node (node (lf 122608365609119) (lf 846754799298174990) (lf 122608365609119) (lf 122608365609119)) (node (lf 11806492703664705568800) (lf 8707800036183045177370) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 128108608659657) (lf 3375481))) (node (node (node (lf 4764917767) (lf 1008913530995081268) (lf 4764917767) (lf 4764917767)) (node (lf 10920940896786378424328) (lf 7674566185375712411656) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8265082710607389065360) (lf 9445723861019995635772) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023651)) (node (node (lf 14026940557) (lf 1134993977180651550) (lf 14026940557) (lf 14026940557)) (node (lf 483379) (lf 9445453618654073847820) (lf 483379) (lf 483379)) (lf 8265136760400524181660) (lf 141304224768189)) (node (node (lf 1946378253) (lf 116561655889984) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311931) (lf 8117414147233648443406) (lf 68723839311931) (lf 68723839311931)) (lf 477437642305986594) (lf 141303956250849)) (node (node (lf 432363708182921240) (lf 891800695136108576) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 47284235067398) (lf 7305757417884556427296) (lf 47284235067398) (lf 47284235067398)) (lf 9150666052579048063144) (lf 107212988088350))) (node (node (node (lf 2684551177) (lf 1144021520621748288) (lf 2684551177) (lf 2684551177)) (node (lf 12483657890) (lf 8117414143935113560072) (lf 12483657890) (lf 12483657890)) (node (lf 6376054855) (lf 8707863110767084290118) (lf 6376054855) (lf 6376054855)) (lf 16712114357)) (node (node (lf 28589181566994) (lf 1080989264559079524) (lf 28589181566994) (lf 28589181566994)) (node (lf 1098979476296319140) (lf 8117459182130410602508) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 140202699612375) (lf 9445872513900345000124)) (node (node (lf 85837127663781805736280076) (lf 1026938377012543574) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 8560280120191559106574) (lf 139100906021021) (lf 139100906021021)) (lf 134705812644005) (lf 3522857)) (node (node (lf 123708011454617) (lf 1153024867290284083) (lf 123708011454617) (lf 123708011454617)) (node (lf 745551) (lf 9445669802431304302624) (lf 745551) (lf 745551)) (lf 139104127590605) (lf 139651064135806))) (node (node (node (lf 95117487743109) (lf 139652205404286) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218149) (lf 8707854069482969071624) (lf 15906218149) (lf 15906218149)) (node (lf 6376104027) (lf 9445777922907221852254) (lf 6376104027) (lf 6376104027)) (lf 8121131113)) (node (node (lf 7895918115861830975622) (lf 6641539521041959993372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023575) (lf 9445732841830971326476) (lf 2023575) (lf 2023575)) (lf 8657838175) (lf 70927023841393)) (node (node (lf 990895282853224588) (lf 990890333439754248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 8707583863400931000346) (lf 4228341791) (lf 4228341791)) (lf 1908841) (lf 3547567)) (node (node (lf 24741763391523) (lf 5903588682303826657288) (lf 24741763391523) (lf 24741763391523)) (node (lf 14832738445) (lf 7674737337554715590692) (lf 14832738445) (lf 14832738445)) (lf 62129722695761) (lf 1008913529384468508)))) (node (node (node (node (lf 1335443) (lf 878307491996762156) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 9445372551661757775880) (lf 6912598055) (lf 6912598055)) (node (lf 1712209) (lf 8191246184813662093372) (lf 1712209) (lf 1712209)) (lf 141303419347153)) (node (node (lf 114908697059469) (lf 1135039060579942512) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174653585) (lf 8117261023746805940236) (lf 16174653585) (lf 16174653585)) (lf 68176164134940) (lf 16846119099)) (node (node (lf 120407194820755) (lf 954857690277183528) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 8560009904213916385294) (lf 1531963) (lf 1531963)) (lf 141302345490593) (lf 141304359002337)) (node (node (lf 122606218043535) (lf 990890333842407438) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559201) (lf 8707854079378573721626) (lf 12953559201) (lf 12953559201)) (lf 136904835915945) (lf 3473785))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 15637749927) (lf 8707583853505326350344) (lf 15637749927) (lf 15637749927)) (node (lf 8855446076609772716176) (lf 8707908141265799938108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859795)) (node (node (lf 14027071633) (lf 1080958478233501740) (lf 14027071633) (lf 14027071633)) (node (lf 1532083) (lf 8191093036038052151308) (lf 1532083) (lf 1532083)) (lf 9298167940976408625308) (lf 141304224719085)) (node (node (lf 51129237069837) (lf 9298276011418640646208) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 9445579720543152078862) (lf 35738221977645) (lf 35738221977645)) (lf 1035953273856082082) (lf 9482770506747171700960)) (node (node (lf 123705863954585) (lf 1112516662316040228) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 8560136014899087638560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742819) (lf 107214464483380))) (node (node (node (lf 6198790635083801870468) (lf 125357748936804) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1523874) (lf 9445579717244617195528) (lf 1523874) (lf 1523874)) (node (lf 1108007568553951382) (lf 8560280156475442823248) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16443547861)) (node (node (lf 3489890328) (lf 6641530511643681980440) (lf 3489890328) (lf 3489890328)) (node (lf 1515699) (lf 9445624755439914237964) (lf 1515699) (lf 1515699)) (lf 9371954918371161194702) (lf 2089087)) (node (node (lf 103914386186381) (lf 1135030265627770976) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 8707863079980758712334) (lf 139100905971885) (lf 139100905971885)) (lf 1099005867797004452) (lf 3391797)) (node (node (lf 8265006124671624773784) (lf 936857586157355078) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 58280156708874) (lf 9445723845626832846880) (lf 58280156708874) (lf 58280156708874)) (lf 1135039063399170220) (lf 963877532842246168))) (node (node (node (lf 918820095555379332) (lf 1117010368419266646) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992677) (lf 9445795890026731372552) (lf 12684992677) (lf 12684992677)) (lf 6376087579) (lf 141303956283577)) (node (node (lf 204809) (lf 8412471988117571960860) (lf 204809) (lf 204809)) (node (lf 4362543145) (lf 5903651735997144842254) (lf 4362543145) (lf 4362543145)) (lf 70925010329633) (lf 70927023808609)) (node (node (lf 52229017165839) (lf 1062924286836965384) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523341855) (lf 8707601877799440515098) (lf 8523341855) (lf 8523341855)) (lf 66528037642343) (lf 3359079)) (node (node (lf 55528894308389) (lf 7674476113383164837896) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465223) (lf 8117504231320823922724) (lf 5436465223) (lf 5436465223)) (lf 1657395039200706664) (lf 878307491057238046))))) (node (node (node (node (node (lf 155655) (lf 878307491728326696) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 9445363544462503018504) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989263) (lf 8560280132286187012132) (lf 6375989263) (lf 6375989263)) (lf 16175177937)) (node (node (lf 351297264616030214) (lf 1117015865977405536) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 15906218125) (lf 7305550241306580729868) (lf 15906218125) (lf 15906218125)) (lf 14967070931) (lf 1121531563521933496)) (node (node (lf 101165808427158) (lf 8412526031313100505116) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639513) (lf 8117261024846317568014) (lf 8120639513) (lf 8120639513)) (lf 53332555735073) (lf 70926889590897)) (node (node (lf 88521357615247) (lf 1112503466565697548) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325179) (lf 9445579727140221845530) (lf 17114325179) (lf 17114325179)) (lf 66527500738601) (lf 3441009))) (node (node (node (lf 11074084997) (lf 13423370286) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 8117261021547782684680) (lf 1384489) (lf 1384489)) (node (lf 61579094270030) (lf 8191291220809935880252) (lf 61579094270030) (lf 61579094270030)) (lf 17248952529)) (node (node (lf 114909770817679) (lf 109961364504600) (lf 114909770817679) (lf 114909770817679)) (node (lf 131954281644200) (lf 6936696424625011425292) (lf 131954281644200) (lf 131954281644200)) (lf 139103053766813) (lf 68727329366109)) (node (node (lf 981886983818403986) (lf 8412553066105004310580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845873339) (lf 8117306060842591354894) (lf 16845873339) (lf 16845873339)) (lf 1013431976714698912) (lf 141304358772929)) (node (node (lf 8191210140627843072142) (lf 846761396367941658) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17248559265) (lf 9445795899922336022554) (lf 17248559265) (lf 17248559265)) (lf 136904835899593) (lf 3359103))) (node (node (node (lf 13355901063) (lf 963877535526600768) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 8117306057544056471560) (lf 101716168319113) (lf 101716168319113)) (node (lf 134155184283858) (lf 8560226107782356140102) (lf 134155184283858) (lf 134155184283858)) (lf 8121131109)) (node (node (lf 679955) (lf 123158725263456) (lf 679955) (lf 679955)) (node (lf 7852171301) (lf 7674692288364302270476) (lf 7852171301) (lf 7852171301)) (lf 4649011904371877396558) (lf 141304224522429)) (node (node (lf 33537319477261) (lf 136353670561912) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 9445624756539425865742) (lf 68723570810925) (lf 68723570810925)) (lf 7047258149) (lf 9482761497348356702400)) (node (node (lf 106113677893785) (lf 1112503469786923068) (lf 106113677893785) (lf 106113677893785)) (node (lf 128106595147913) (lf 8560181050895361425440) (lf 128106595147913) (lf 128106595147913)) (lf 68727060930661) (lf 117660831580246))) (node (node (node (lf 106507) (lf 139651400097918) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 9445624753240890982408) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510272537) (lf 8707908152260916215888) (lf 6510272537) (lf 6510272537)) (lf 974951)) (node (node (lf 10671562903) (lf 1080973871933161496) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 9445669791436188024844) (lf 1564851) (lf 1564851)) (lf 9371950412022486253726) (lf 17249067231)) (node (node (lf 121508719763613) (lf 9372063014101892137072) (lf 121508719763613) (lf 121508719763613)) (node (lf 9298023808194401632412) (lf 6051252716781923729434) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15638257891) (lf 3440955)) (node (node (lf 2617548835) (lf 1112518864292118608) (lf 2617548835) (lf 2617548835)) (node (lf 1794255) (lf 9445795903220870905888) (lf 1794255) (lf 1794255)) (lf 17047617766) (lf 1135014318682636312)))) (node (node (node (node (lf 1106053) (lf 1026927928699289640) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 6936615357632695353352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027448463) (lf 8707863092075386617892) (lf 14027448463) (lf 14027448463)) (lf 1974505)) (node (node (lf 927828394321764486) (lf 1080989267981631588) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304812884109) (lf 8559928838321111941132) (lf 130304812884109) (lf 130304812884109)) (lf 16846119067) (lf 8389615675)) (node (node (lf 32437673631771) (lf 1008916278163537948) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 9445426598155821203470) (lf 16711622837) (lf 16711622837)) (lf 8657838113) (lf 70926889525313)) (node (node (lf 122606352326807) (lf 1153019920293822476) (lf 122606352326807) (lf 122606352326807)) (node (lf 11806208975238779568160) (lf 8117504225823265783834) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 540489686490841128) (lf 3391859))) (node (node (node (lf 1006706695) (lf 878307492533633076) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440740) (lf 6051252706886319079432) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 132505178546321) (lf 8191345264005464424508) (lf 132505178546321) (lf 132505178546321)) (lf 2007251)) (node (node (lf 114908697043081) (lf 116558702706716) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475229286544) (lf 8191075021639542636556) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 139103322218653) (lf 114852675792889672658419772)) (node (node (lf 18143888236557) (lf 1008922876843917364) (lf 18143888236557) (lf 18143888236557)) (node (lf 1548349) (lf 9445471634152094990350) (lf 1548349) (lf 1548349)) (lf 1153045214430625952) (lf 141304224686305)) (node (node (lf 53328528793625) (lf 738678303241830432) (lf 53328528793625) (lf 53328528793625)) (node (lf 1859779) (lf 8117306070738196004896) (lf 1859779) (lf 1859779)) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 1610686470) (lf 1080971125838446656) (lf 1610686470) (lf 1610686470)) (node (lf 15637749897) (lf 9445471630853560107016) (lf 15637749897) (lf 15637749897)) (node (lf 16376365269) (lf 8560280150977884684358) (lf 16376365269) (lf 16376365269)) (lf 16980582645)) (node (node (lf 1946361875) (lf 125358553825380) (lf 1946361875) (lf 1946361875)) (node (lf 846777897163571364) (lf 8707709956493916209164) (lf 846777897163571364) (lf 846777897163571364)) (lf 140202833862871) (lf 139104127525053)) (node (node (lf 6241361933) (lf 1117024662405972080) (lf 6241361933) (lf 6241361933)) (node (lf 103916399665325) (lf 8707800029585975410702) (lf 103916399665325) (lf 103916399665325)) (lf 130307497681061) (lf 3375401)) (node (node (lf 123708011454621) (lf 1112511166368432188) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249747592) (lf 8191291205416773091360) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 558507933760782380) (lf 131954482741360))) (node (node (node (lf 1879154698) (lf 131955624009840) (lf 1879154698) (lf 1879154698)) (node (lf 1941677) (lf 8707800026287440527368) (lf 1941677) (lf 1941677)) (node (lf 6443155480) (lf 8707908158857985982556) (lf 6443155480) (lf 6443155480)) (lf 2023655)) (node (node (lf 14429642899) (lf 1117009266021957656) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 9445723834631716569100) (lf 1564823) (lf 1564823)) (lf 70925010329693) (lf 9445881521099733975230)) (node (node (lf 990895282853224602) (lf 720650710592782344) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362592287) (lf 8117288053041151606810) (lf 4362592287) (lf 4362592287)) (lf 15504007367) (lf 3408193)) (node (node (lf 1368227) (lf 1153049056546455603) (lf 1368227) (lf 1368227)) (node (lf 15906513101) (lf 8560136017098110894116) (lf 15906513101) (lf 15906513101)) (lf 17047535822) (lf 109964250284060)))) (node (node (node (node (lf 1204359) (lf 1135014319756378152) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 8190993954647226564616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1827023) (lf 9445795905419894161444) (lf 1827023) (lf 1827023)) (lf 141303419347177)) (node (node (lf 79724190736521) (lf 1117019164512288870) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174653609) (lf 6051225687487578062860) (lf 16174653609) (lf 16174653609)) (lf 52782799994908) (lf 16980598971)) (node (node (lf 3320675158540593283082) (lf 9150611967044938924060) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 12416524441) (lf 7674566188674247294990) (lf 12416524441) (lf 12416524441)) (lf 123710025212065) (lf 70926620958785)) (node (node (lf 87421577519247) (lf 846775145766289422) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575585) (lf 9445669799132769419290) (lf 12953575585) (lf 12953575585)) (lf 128108608659625) (lf 3408249))) (node (node (node (lf 4765048839) (lf 1026927929504596020) (lf 4765048839) (lf 4765048839)) (node (lf 11342766245) (lf 8117288043145546956808) (lf 11342766245) (lf 11342766245)) (node (lf 8855378520966094717072) (lf 8560289152679581302844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056419)) (node (node (lf 10805715081) (lf 109962438246440) (lf 10805715081) (lf 10805715081)) (node (lf 417827) (lf 7305649320498383061004) (lf 417827) (lf 417827)) (lf 9298167940976811344028) (lf 139105067180253)) (node (node (lf 4093878299) (lf 9150666030031676768320) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504365) (lf 8191201123528620867598) (lf 33539064504365) (lf 33539064504365)) (lf 15504023779) (lf 141303956250817)) (node (node (lf 432380750814478360) (lf 1112497970349654048) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 56080328089606) (lf 7674692299359418548256) (lf 56080328089606) (lf 56080328089606)) (lf 9150634525732254580904) (lf 107213659177000))) (node (node (node (lf 110511187435657) (lf 14228717763) (lf 110511187435657) (lf 110511187435657)) (node (lf 1409186) (lf 8191201120230085984264) (lf 1409186) (lf 1409186)) (node (lf 103367511432038389123694614) (lf 9445732873716808532038) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16980549861)) (node (node (lf 1879244818) (lf 1135039057157390448) (lf 1879244818) (lf 1879244818)) (node (lf 1098981675319574692) (lf 8191246158425383026700) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 122610245099679) (lf 9445872513899808129212)) (node (node (lf 88521223397517) (lf 1117010369560117334) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 8707854072781503954958) (lf 106115557138605) (lf 106115557138605)) (lf 134706081079461) (lf 3440943)) (node (node (lf 123708011454609) (lf 1153024870713393212) (lf 123708011454609) (lf 123708011454609)) (node (lf 876623) (lf 8191345248612301635616) (lf 876623) (lf 876623)) (lf 1135039063399366860) (lf 878307490654584856))) (node (node (node (lf 95118293082253) (lf 1008923977362178134) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992653) (lf 9445723832432693313544) (lf 12684992653) (lf 12684992653)) (lf 6241869907) (lf 8658034793)) (node (node (lf 1253401) (lf 954849992890368028) (lf 1253401) (lf 1253401)) (node (lf 9076653869361316282518) (lf 8707908114877520871436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 6510338081) (lf 70927023841377)) (node (node (lf 1302559) (lf 1112510063367127048) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 7674584209669826576410) (lf 8523341883) (lf 8523341883)) (lf 62129454243941) (lf 3408215)) (node (node (lf 29140078338083) (lf 6051162634893771505672) (lf 29140078338083) (lf 29140078338083)) (node (lf 15906480269) (lf 8117459195324550135844) (lf 15906480269) (lf 15906480269)) (lf 70926084186193) (lf 1026927927893983260)))) (node (node (node (node (lf 1597587) (lf 109964250415148) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 5903651732698609958920) (lf 11342766243) (lf 11342766243)) (node (lf 61579094270030) (lf 8560181066288524214332) (lf 61579094270030) (lf 61579094270030)) (lf 17248952557)) (node (node (lf 88520417992841) (lf 1144046259834699888) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953395345) (lf 8191048000041778364428) (lf 12953395345) (lf 12953395345)) (lf 139103322218715) (lf 2072701)) (node (node (lf 120409073901723) (lf 116561655726124) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751533025091634) (lf 8707583856803861233678) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 141302345474257) (lf 141304359002305)) (node (node (lf 122608365592719) (lf 1112510063769780238) (lf 122608365592719) (lf 122608365592719)) (node (lf 17248559293) (lf 9445723842328297963546) (lf 17248559293) (lf 17248559293)) (lf 128108608430249) (lf 3539321))) (node (node (node (lf 13355786375) (lf 109964250529850) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 9445453616455050592264) (lf 128104447402121) (lf 128104447402121)) (node (lf 49483795292178) (lf 9445777904215524180028) (lf 49483795292178) (lf 49483795292178)) (lf 1728691)) (node (node (lf 7674566190327676371080) (lf 109963243552820) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1466531) (lf 8560027917512914272268) (lf 1466531) (lf 1466531)) (lf 1826911) (lf 141304224719069)) (node (node (lf 51131384569883) (lf 9372062987713613070400) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 7674737325460087685134) (lf 35738221977629) (lf 35738221977629)) (lf 1876069) (lf 9482770506747171700928)) (node (node (lf 106113677910161) (lf 891816085010481203) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486466154191170060422) (lf 8707709967489032486944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8255283307) (lf 107214867136570))) (node (node (node (lf 7379382255801213173892) (lf 126457260564582) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7674737322161552801800) (lf 1417261) (lf 1417261)) (node (lf 1108003719927611542) (lf 8707854109065387671632) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16443547829)) (node (node (lf 1237015) (lf 900805697581842456) (lf 1237015) (lf 1237015)) (node (lf 1564857) (lf 8117504218126684389388) (lf 1564857) (lf 1564857)) (lf 8265145767599913156766) (lf 14093889002893577470014)) (node (node (lf 121506572230797) (lf 1117018066141511780) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 9445732842930482954254) (lf 139100905971869) (lf 139100905971869)) (lf 1099008066820260004) (lf 3359031)) (node (node (lf 8265006124671624773776) (lf 1112503470458011718) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695949) (lf 8560289137286418513952) (lf 1695949) (lf 1695949)) (lf 1135037413527748780) (lf 1008913529116033048))) (node (node (node (lf 918828891648401540) (lf 1135024766928781398) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 5682236762817187397644) (lf 11611185293) (lf 11611185293)) (lf 14967087323) (lf 141303956185273)) (node (node (lf 2214797321) (lf 8855193845887406506012) (lf 2214797321) (lf 2214797321)) (node (lf 4362543129) (lf 6051225688587089690638) (lf 4362543129) (lf 4362543129)) (lf 6510321745) (lf 70927023808577)) (node (node (lf 34636696870927) (lf 1112518859460280328) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575611) (lf 7674692296060883664922) (lf 12953575611) (lf 12953575611)) (lf 62129454243881) (lf 3408231)) (node (node (lf 55528894341157) (lf 8117197971152999383048) (lf 55528894341157) (lf 55528894341157)) (node (lf 6376005711) (lf 8191291207615796346916) (lf 6376005711) (lf 6376005711)) (lf 1657395039200673872) (lf 109964250300446))))) (node (node (node (node (node (lf 286727) (lf 109964250382376) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 5682236760618164142088) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027448519) (lf 8707854084876131860516) (lf 14027448519) (lf 14027448519)) (lf 1974509)) (node (node (lf 351306060709052422) (lf 1135030264486920288) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 103915460010125) (lf 7674485122781442850828) (lf 103915460010125) (lf 103915460010125)) (lf 16846151899) (lf 1153058410315186360)) (node (node (lf 101165338640520) (lf 8855247889082935050268) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526453) (lf 8191048001141289992206) (lf 12953526453) (lf 12953526453)) (lf 70925010313249) (lf 70926889590881)) (node (node (lf 105014166282395) (lf 1112510063635562508) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 7674737332057157451802) (lf 17114325151) (lf 17114325151)) (lf 66528037642281) (lf 3457393))) (node (node (node (lf 11074117765) (lf 136352529055790) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 8191047997842755108872) (lf 22542605918217) (lf 22542605918217)) (node (lf 7516979281) (lf 8560226102284798001212) (lf 7516979281) (lf 7516979281)) (lf 111830139851395718072385586)) (node (node (lf 14026940559) (lf 116558434271256) (lf 14026940559) (lf 14026940559)) (node (lf 131952939434128) (lf 7305631306099873546252) (lf 131952939434128) (lf 131952939434128)) (lf 139103322218709) (lf 68727329235005)) (node (node (lf 981886983952621714) (lf 8412580087702768582708) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 8191093037137563779086) (lf 12819325083) (lf 12819325083)) (lf 1153045214564941984) (lf 141304224751857)) (node (node (lf 8191210140077751713934) (lf 990876586591281178) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9445602264933595545760) (lf 6936714450018637217824) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 136904835899561) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1008913531800387648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 8191093033839028895752) (lf 128104447385737) (lf 128104447385737)) (node (lf 14765695186) (lf 8707800060372300988486) (lf 14765695186) (lf 14765695186)) (lf 8121131061)) (node (node (lf 10403111059) (lf 125357748519012) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 8117414146134136815628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 3542202753600629358622) (lf 139104664527069)) (node (node (lf 51129505521677) (lf 1080981571735781462) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187757) (lf 8117504219226196017166) (lf 106115557187757) (lf 106115557187757)) (lf 7315693605) (lf 3547567)) (node (node (lf 123705863938201) (lf 990895278289027123) (lf 123705863938201) (lf 123705863938201)) (node (lf 128107132035209) (lf 8707755003485306273824) (lf 128107132035209) (lf 128107132035209)) (lf 558507933760831588) (lf 123158389719136))) (node (node (node (lf 122891) (lf 117661972848726) (lf 122891) (lf 122891)) (node (lf 1417381) (lf 8117504215927661133832) (lf 1417381) (lf 1417381)) (node (lf 8120885273) (lf 8560289170271767347292) (lf 8120885273) (lf 8120885273)) (lf 974935)) (node (node (lf 10268893319) (lf 1135017067461705752) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 8191345237617185357836) (lf 1466535) (lf 1466535)) (lf 1843297) (lf 17249067199)) (node (node (lf 121508719730829) (lf 9372081028500401651824) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808193998979228) (lf 6936696432321592819738) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15638257863) (lf 3506491)) (node (node (lf 6644080675) (lf 1044956067815817308) (lf 6644080675) (lf 6644080675)) (node (lf 1794243) (lf 7674692301558441803812) (lf 1794243) (lf 1794243)) (lf 16108011726) (lf 878294296783290396)))) (node (node (node (node (lf 1204357) (lf 1035935127954047016) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 7305550239107557474312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14966972615) (lf 9445732855025110859812) (lf 14966972615) (lf 14966972615)) (lf 17248952529)) (node (node (lf 113259362508934) (lf 1117018065000661092) (lf 113259362508934) (lf 113259362508934)) (node (lf 166030416928806) (lf 8707502790911056789516) (lf 166030416928806) (lf 166030416928806)) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 3320549056651515281418) (lf 1008922875233304604) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 12953526441) (lf 6051252710184853962766) (lf 12953526441) (lf 12953526441)) (lf 70925010214945) (lf 70926889394241)) (node (node (lf 105014166282383) (lf 1153057303689166860) (lf 105014166282383) (lf 105014166282383)) (node (lf 11806492703664705601592) (lf 8191291202118238208026) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 540493534982864936) (lf 3424627))) (node (node (node (lf 4764803079) (lf 109964250480692) (lf 4764803079) (lf 4764803079)) (node (lf 10920940888539839889416) (lf 6936696422425988169736) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 132506252353681) (lf 8560280145480326545468) (lf 132506252353681) (lf 132506252353681)) (lf 2007219)) (node (node (lf 10805715085) (lf 1026907586123563038) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8560009903114404757516) (lf 1466419) (lf 1466419)) (lf 139103053717661) (lf 141304224768237)) (node (node (lf 33537319477275) (lf 1026937275353432116) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026805) (lf 7305757407988951777294) (lf 35738222026805) (lf 35738222026805)) (lf 6913040483) (lf 141304224686273)) (node (node (lf 53330676293663) (lf 846764694902824992) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630279) (lf 8560027928508030550048) (lf 1630279) (lf 1630279)) (lf 132506789159081) (lf 107212585435160))) (node (node (node (lf 2684428294) (lf 1116999922857476160) (lf 2684428294) (lf 2684428294)) (node (lf 8560118005452542083208) (lf 7305757404690416893960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1761367) (lf 8707854103567829532742) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 3556974611) (lf 136353670103160) (lf 3556974611) (lf 3556974611)) (node (lf 9002857885867424759972) (lf 9445579719443640451084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 140202833862863) (lf 9445872513900345131228)) (node (node (lf 6241624093) (lf 1135043458961997944) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021045) (lf 9445669792535699652622) (lf 139100906021045) (lf 139100906021045)) (lf 134706081112293) (lf 3408169)) (node (node (lf 106113677861009) (lf 1062952878165819452) (lf 106113677861009) (lf 106113677861009)) (node (lf 127556839325832) (lf 8560226086891635212320) (lf 127556839325832) (lf 127556839325832)) (lf 139104396091621) (lf 136352529252472))) (node (node (node (lf 2952896522) (lf 136353670520952) (lf 2952896522) (lf 2952896522)) (node (lf 12684992677) (lf 8191345235418162102280) (lf 12684992677) (lf 12684992677)) (node (lf 8053850136) (lf 9445777921807710224476) (lf 8053850136) (lf 8053850136)) (lf 2023639)) (node (node (lf 10671546503) (lf 1135023664531472408) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 8560289126291302236172) (lf 2023615) (lf 2023615)) (lf 53332690051105) (lf 2105473)) (node (node (lf 8117414157133615939724) (lf 936823494652878856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523358271) (lf 8191075029336124031002) (lf 8523358271) (lf 8523358271)) (lf 15503777959) (lf 3440961)) (node (node (lf 1859747) (lf 5239505895649074839560) (lf 1859747) (lf 1859747)) (node (lf 14027432077) (lf 8707709969688055742500) (lf 14027432077) (lf 14027432077)) (lf 1974385) (lf 116561320050716)))) (node (node (node (node (lf 1335431) (lf 878300894926897196) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 8559928836122088685576) (lf 3154452519) (lf 3154452519)) (node (lf 14966972559) (lf 7674737350748855124028) (lf 14966972559) (lf 14966972559)) (lf 132507057856721)) (node (node (lf 88520417992845) (lf 1135033563021803622) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953428113) (lf 6936669403027247153164) (lf 12953428113) (lf 12953428113)) (lf 558499136593936412) (lf 17114816731)) (node (node (lf 102815008792731) (lf 9150666010240467468316) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622825) (lf 8117288046444081840142) (lf 16711622825) (lf 16711622825)) (lf 141302345490641) (lf 70926084087873)) (node (node (lf 105014032031887) (lf 1112492471583473678) (lf 105014032031887) (lf 105014032031887)) (node (lf 17248559295) (lf 8191345245313766752282) (lf 17248559295) (lf 17248559295)) (lf 132506789404841) (lf 3424633))) (node (node (node (lf 9597689991) (lf 1116999922052169780) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 8191075019440519381000) (lf 92919941079177) (lf 92919941079177)) (node (lf 8855446076609906966672) (lf 8707863105269526151228) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056403)) (node (node (lf 114909770817673) (lf 864785696119324716) (lf 114909770817673) (lf 114909770817673)) (node (lf 417811) (lf 7674584201973245181964) (lf 417811) (lf 417811)) (lf 9298167940976811278492) (lf 139105067180221)) (node (node (lf 6241361947) (lf 9298239982621621616704) (lf 6241361947) (lf 6241361947)) (node (lf 68723570860085) (lf 8560136005003482988558) (lf 68723570860085) (lf 68723570860085)) (lf 15369789603) (lf 141303956119745)) (node (node (lf 88521357631641) (lf 1044923081459916832) (lf 88521357631641) (lf 88521357631641)) (node (lf 127008023060679) (lf 8117414157129253093408) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579047833768) (lf 107213927612460))) (node (node (node (lf 110512261177481) (lf 117661167542358) (lf 110512261177481) (lf 110512261177481)) (node (lf 1523884) (lf 8560136001704948105224) (lf 1523884) (lf 1523884)) (node (lf 122609976533143) (lf 9445795924111591833670) (lf 122609976533143) (lf 122609976533143)) (lf 16980549845)) (node (node (lf 3489857554) (lf 1135043455203901560) (lf 3489857554) (lf 3489857554)) (node (lf 466983) (lf 8560181039900245147660) (lf 466983) (lf 466983)) (lf 140202699612319) (lf 9335178535360133824700)) (node (node (lf 103914654638235) (lf 1080987070099226720) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472885) (lf 9445723835731228196878) (lf 139101174472885) (lf 139101174472885)) (lf 1099008067021611234) (lf 3522863)) (node (node (lf 7084274890716363292816) (lf 1153024867290767420) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 647179) (lf 8560280130087163756576) (lf 647179) (lf 647179)) (lf 1135039063399366828) (lf 109964250251288))) (node (node (node (lf 112711552966797) (lf 1026938375871692886) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906349229) (lf 8707863076682223829000) (lf 15906349229) (lf 15906349229)) (lf 8255152219) (lf 113643749955258445950943288)) (node (node (lf 2214797321) (lf 8412426952121298173980) (lf 2214797321) (lf 2214797321)) (node (lf 4362543157) (lf 9445777877827245113356) (lf 4362543157) (lf 4362543157)) (lf 70925010329681) (lf 70927023841345)) (node (node (lf 18144022454287) (lf 1062924286098300936) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228243487) (lf 8191093043734633545754) (lf 4228243487) (lf 4228243487)) (lf 66527500755045) (lf 3514795)) (node (node (lf 29140078370853) (lf 6936606350433440595976) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472298815628) (lf 8560181053094384680996) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 70926084153425) (lf 1116999920441557020)))) (node (node (node (node (lf 1597603) (lf 1026927928967725100) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 6936669400828223897608) (lf 15503532199) (lf 15503532199)) (node (lf 6443114574) (lf 8707755018878469062716) (lf 6443114574) (lf 6443114574)) (lf 16175177937)) (node (node (lf 9731956873) (lf 1135043458626453624) (lf 9731956873) (lf 9731956873)) (node (lf 16174817449) (lf 8707556834106585333772) (lf 16174817449) (lf 16174817449)) (lf 123709890977949) (lf 70926889492573)) (node (node (lf 837756402579759250) (lf 1026937274816561196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 94905178124558541550665754) (lf 9445453619753585475598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709890896033) (lf 141304358969585)) (node (node (lf 8191075032088930599054) (lf 720660606197432346) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 141300197728417) (lf 8560289133987883630618) (lf 141300197728417) (lf 141300197728417)) (lf 136905372803301) (lf 3391869))) (node (node (node (lf 10134610055) (lf 116561320296506) (lf 10134610055) (lf 10134610055)) (node (lf 12416524453) (lf 6936714436824497684488) (lf 12416524453) (lf 12416524453)) (node (lf 14430150867) (lf 9445795918614033694780) (lf 14430150867) (lf 14430150867)) (lf 9224480056518695862450)) (node (node (lf 1204243) (lf 1026919680751468596) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 8707601870102859120652) (lf 1466515) (lf 1466515)) (lf 69825498701911) (lf 141304224719037)) (node (node (lf 2214830093) (lf 9372081002112122585152) (lf 2214830093) (lf 2214830093)) (node (lf 68723839311925) (lf 8117459183229922230286) (lf 68723839311925) (lf 68723839311925)) (lf 7047258211) (lf 9482770506747171569856)) (node (node (lf 123705863954577) (lf 936852081955274803) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466157489704943750) (lf 9445579730438756728864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941613) (lf 107215269789760))) (node (node (node (lf 7379454313395251101828) (lf 131954818703472) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538124849165) (lf 8117459179931387346952) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553853078) (lf 9445723872015111913552) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16443416757)) (node (node (lf 2080579607) (lf 954848893110288408) (lf 2080579607) (lf 2080579607)) (node (lf 1515687) (lf 8191291194421656813580) (lf 1515687) (lf 1515687)) (lf 9371954918371161194654) (lf 115457138711704186634616894)) (node (node (lf 121508719730843) (lf 9150666047623862812768) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 8707908115977032499214) (lf 139100905906333) (lf 139100905906333)) (lf 1099008067021611172) (lf 3424567)) (node (node (lf 8265006124671624741008) (lf 1112510067527876678) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1679555) (lf 8707863089876363362336) (lf 1679555) (lf 1679555)) (lf 9298240007367613317292) (lf 1026927927625547800))) (node (node (node (lf 918828892453732493) (lf 1026943873429831776) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906218149) (lf 5903597691702104670220) (lf 15906218149) (lf 15906218149)) (lf 14832853203) (lf 1153058410315284712)) (node (node (lf 88520954929289) (lf 9150341751067296202780) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120705081) (lf 6936669404126758780942) (lf 8120705081) (lf 8120705081)) (lf 8657838173) (lf 70927023743073)) (node (node (lf 52228882915343) (lf 639588116323221516) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 8117414153830718210074) (lf 12953575583) (lf 12953575583)) (lf 66527500754985) (lf 3424615)) (node (node (lf 450384154677518370) (lf 8190984947447971807240) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 5436465167) (lf 8560226089090658467876) (lf 5436465167) (lf 5436465167)) (lf 13577380161132188991568) (lf 1116999920575774750))))) (node (node (node (node (node (lf 286739) (lf 116561320149032) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 5903597689503081414664) (lf 125906229469349) (lf 125906229469349)) (node (lf 14966989007) (lf 9445723847825856102436) (lf 14966989007) (lf 14966989007)) (lf 17248952553)) (node (node (lf 2877899257575230226438) (lf 1144037463741677664) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 130304812884133) (lf 8117206980551277395980) (lf 130304812884133) (lf 130304812884133)) (lf 14967070875) (lf 2056315)) (node (node (lf 828750302635278472) (lf 9150395794262824747036) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 8559982882616152113166) (lf 12416622761) (lf 12416622761)) (lf 8657838161) (lf 70926889590849)) (node (node (lf 122606352326811) (lf 1062947927746248716) (lf 122606352326811) (lf 122606352326811)) (node (lf 1581121) (lf 8117459189826991996954) (lf 1581121) (lf 1581121)) (lf 540493534982881380) (lf 3482023))) (node (node (node (lf 90169349832837) (lf 138551552344110) (lf 90169349832837) (lf 90169349832837)) (node (lf 31338833158153) (lf 8707556831907562078216) (lf 31338833158153) (lf 31338833158153)) (node (lf 132506252353737) (lf 8707800054874742849596) (lf 132506252353737) (lf 132506252353737)) (lf 2056437)) (node (node (lf 88520417976457) (lf 1134990678645768216) (lf 88520417976457) (lf 88520417976457)) (node (lf 131954281644176) (lf 7674566187574735667212) (lf 131954281644176) (lf 131954281644176)) (lf 123709890928797) (lf 68726792364093)) (node (node (lf 1286173) (lf 116561655791668) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 8560027918612425900046) (lf 16845856923) (lf 16845856923)) (lf 9445746397716005126304) (lf 141304224751841)) (node (node (lf 1318945) (lf 990890334647713818) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 7305649331493499338784) (lf 1630403) (lf 1630403)) (lf 128108474212521) (lf 3408255))) (node (node (node (lf 1122313) (lf 1026927930309902400) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 8560027915313891016712) (lf 12416524425) (lf 12416524425)) (node (lf 16376307922) (lf 9445669823322025230406) (lf 16376307922) (lf 16376307922)) (lf 8389566565)) (node (node (lf 14161240211) (lf 136352864796792) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 8191201122429109239820) (lf 103916265447589) (lf 103916265447589)) (lf 4649011904371877330974) (lf 139104664527037)) (node (node (lf 51131384602653) (lf 1135024767264325718) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187741) (lf 8191291195521168441358) (lf 106115557187741) (lf 106115557187741)) (lf 107598678076773038304280612) (lf 3383707)) (node (node (lf 106113677893777) (lf 1112510066856788028) (lf 106113677893777) (lf 106113677893777)) (node (lf 127557309112518) (lf 9445624766435030515744) (lf 127557309112518) (lf 127557309112518)) (lf 504463088763568172) (lf 125357412974692))) (node (node (node (lf 221195) (lf 123159530987616) (lf 221195) (lf 221195)) (node (lf 1548461) (lf 8191291192222633558024) (lf 1548461) (lf 1548461)) (node (lf 8120967193) (lf 8707863122861712195676) (lf 8120967193) (lf 8120967193)) (lf 2040055)) (node (node (lf 14429659287) (lf 963886878691082264) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 8560280119092047478796) (lf 1466519) (lf 1466519)) (lf 6510338141) (lf 17114816735)) (node (node (lf 846764701413228684) (lf 9372081032898448162936) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4362592315) (lf 7305631313796454940698) (lf 4362592315) (lf 4362592315)) (lf 15638257831) (lf 3522875)) (node (node (lf 11208532131) (lf 1062977062656868403) (lf 11208532131) (lf 11208532131)) (node (lf 119860593524930) (lf 8117414159328276348964) (lf 119860593524930) (lf 119860593524930)) (lf 17047617742) (lf 878300893853155356)))) (node (node (node (node (lf 1335429) (lf 1080971124227833896) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 7674485120582419595272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695943) (lf 8707908128071660404772) (lf 1695943) (lf 1695943)) (lf 2105585)) (node (node (lf 113260302041231) (lf 1135032463510175844) (lf 113260302041231) (lf 113260302041231)) (node (lf 12953428137) (lf 9445372553860781031436) (lf 12953428137) (lf 12953428137)) (lf 1810525) (lf 17114833147)) (node (node (lf 3320675158540660465674) (lf 1135023664799907868) (lf 3320675158540660465674) (lf 3320675158540660465674)) (node (lf 12953526425) (lf 6936696425724523053070) (lf 12953526425) (lf 12953526425)) (lf 123710025212113) (lf 70926621089889)) (node (node (lf 122606352326799) (lf 806229005224329230) (lf 122606352326799) (lf 122606352326799)) (node (lf 96718788228421268288241696) (lf 8560226083593100328986) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136904835916005) (lf 3539315))) (node (node (node (lf 4764852231) (lf 116561320247348) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786378440712) (lf 7305631303900850290696) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8855446076609906966728) (lf 8707854098070271393852) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056439)) (node (node (lf 114909770817677) (lf 1116979578671136798) (lf 114909770817677) (lf 114909770817677)) (node (lf 434227) (lf 8707583855704349605900) (lf 434227) (lf 434227)) (lf 9298167940976811344076) (lf 141304224768221)) (node (node (lf 51129505521691) (lf 9298185932829023305780) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026797) (lf 7674692289463813898254) (lf 35738222026797) (lf 35738222026797)) (lf 7181492323) (lf 141304224555201)) (node (node (lf 53330676293657) (lf 891800691847618592) (lf 53330676293657) (lf 53330676293657)) (node (lf 56080865017927) (lf 8707601881097975398432) (lf 56080865017927) (lf 56080865017927)) (lf 136904835670185) (lf 107212853870620))) (node (node (node (lf 21991843241990) (lf 1135014321366990912) (lf 21991843241990) (lf 21991843241990)) (node (lf 12550774947) (lf 7674692286165279014920) (lf 12550774947) (lf 12550774947)) (node (lf 6376054867) (lf 9445723866517553774662) (lf 6376054867) (lf 6376054867)) (lf 16712114389)) (node (node (lf 3557007385) (lf 1135024763506229334) (lf 3557007385) (lf 3557007385)) (node (lf 1098981675520925874) (lf 7674737324360576057356) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 140202833862815) (lf 9445872513900345131196)) (node (node (lf 51131384569869) (lf 1008923978503028822) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399599773) (lf 8191345238716696985614) (lf 103916399599773) (lf 103916399599773)) (lf 130307766132901) (lf 3457321)) (node (node (lf 123705863905425) (lf 1112518862949941308) (lf 123705863905425) (lf 123705863905425)) (node (lf 127557309112456) (lf 8707800039481580060704) (lf 127557309112456) (lf 127557309112456)) (lf 132507057823917) (lf 138551552508028))) (node (node (node (lf 24191134965770) (lf 138552693776508) (lf 24191134965770) (lf 24191134965770)) (node (lf 11611185293) (lf 8560280116893024223240) (lf 11611185293) (lf 11611185293)) (node (lf 1794139) (lf 9445795936206219739228) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 14429708439) (lf 8855446045267516456984) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 8707863078881247084556) (lf 1368215) (lf 1368215)) (lf 6510338129) (lf 70927023841401)) (node (node (lf 990895282651873420) (lf 936823497270362120) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228341807) (lf 8560009910810986151962) (lf 4228341807) (lf 4228341807)) (lf 9076843046387410583718) (lf 3522881)) (node (node (lf 1351717) (lf 5682227753418909384712) (lf 1351717) (lf 1351717)) (node (lf 15906611405) (lf 9445579732637779984420) (lf 15906611405) (lf 15906611405)) (lf 70926084186217) (lf 963877533110681628)))) (node (node (node (node (lf 1597575) (lf 878304193461829676) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 8707502788712033533960) (lf 6912548903) (lf 6912548903)) (node (lf 1695887) (lf 8117459208518689669180) (lf 1695887) (lf 1695887)) (lf 16175177961)) (node (node (lf 9731956877) (lf 1117024662070427760) (lf 9731956877) (lf 9731956877)) (node (lf 16174817453) (lf 7674539165976971395084) (lf 16174817453) (lf 16174817453)) (lf 68175962783772) (lf 17114816699)) (node (node (lf 120407194837147) (lf 8412490003615593103390) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 8191075022739054264334) (lf 16711622809) (lf 16711622809)) (lf 123710025113761) (lf 141304359002361)) (node (node (lf 122606218076303) (lf 990869989521514510) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559225) (lf 8560280126788628873242) (lf 12953559225) (lf 12953559225)) (lf 136904835915977) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1135014320561684532) (lf 10134560903) (lf 10134560903)) (node (lf 11342766217) (lf 8560009900915381501960) (lf 11342766217) (lf 11342766217)) (node (lf 8855446076609906933904) (lf 9445732868219250393148) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2056371)) (node (node (lf 14026940553) (lf 1026915282704957484) (lf 14026940553) (lf 14026940553)) (node (lf 1482931) (lf 8117306059743079727116) (lf 1482931) (lf 1482931)) (lf 9298154428528259072156) (lf 139105067049149)) (node (node (lf 33537051025421) (lf 9372026958916594040896) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 8707709957593427836942) (lf 68723570860061) (lf 68723570860061)) (lf 15504007331) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 1044933530847346724) (lf 123705863954589) (lf 123705863954589)) (node (lf 7896134315035445444742) (lf 8191201133424225517600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9150666052578913616040) (lf 13087408174))) (node (node (node (lf 110512261243017) (lf 123158725681248) (lf 110512261243017) (lf 110512261243017)) (node (lf 12483657890) (lf 8707709954294892953608) (lf 12483657890) (lf 12483657890)) (node (lf 1108007568553951430) (lf 8191345275000580702288) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980549813)) (node (node (lf 3489890322) (lf 1144052853481914492) (lf 3489890322) (lf 3489890322)) (node (lf 93696104730989123072213014) (lf 8707754992490189996044) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699579551) (lf 9445872510601273245884)) (node (node (lf 121506840682651) (lf 1117015867118256224) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472861) (lf 8560289127390813863950) (lf 139101174472861) (lf 139101174472861)) (lf 1062977070778040484) (lf 3375413)) (node (node (lf 8264866511433774596240) (lf 1153057306910392380) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 876635) (lf 8707854082677108604960) (lf 876635) (lf 876635)) (lf 1080994217999302828) (lf 116561320017944))) (node (node (node (lf 774704907479523460) (lf 1080981571400237142) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 8707908112678497615880) (lf 15906218125) (lf 15906218125)) (lf 6241869851) (lf 141303956283625)) (node (node (lf 270361) (lf 954855490448588828) (lf 270361) (lf 270361)) (node (lf 8120639541) (lf 9445795892225754628108) (lf 8120639541) (lf 8120639541)) (lf 53332689952801) (lf 70927023808625)) (node (node (lf 52229017165851) (lf 1062947927477813256) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341871) (lf 8560027925209495666714) (lf 8523341871) (lf 8523341871)) (lf 57731273498665) (lf 3391845)) (node (node (lf 55528357437477) (lf 7305541231908302716936) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 9445624768634053771300) (lf 1695823) (lf 1695823)) (lf 13577380161132188991568) (lf 1135014318951071772)))) (node (node (node (node (lf 873787397950718084) (lf 1116999921515298860) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 7305604282303086018568) (lf 15503515811) (lf 15503515811)) (node (lf 7516856398) (lf 9445624781828193304636) (lf 7516856398) (lf 7516856398)) (lf 17248952553)) (node (node (lf 114908697059465) (lf 1144050657881211000) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174817425) (lf 9445426597056309575692) (lf 16174817425) (lf 16174817425)) (lf 139103053766869) (lf 70926889492541)) (node (node (lf 981871590655615122) (lf 1135023665873649708) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819341499) (lf 6936714440123032567822) (lf 12819341499) (lf 12819341499)) (lf 141302345474209) (lf 141304358969569)) (node (node (lf 8191210140627843104918) (lf 720660610760835098) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526433) (lf 8707863086577828479002) (lf 12953526433) (lf 12953526433)) (lf 132506789388489) (lf 3416479))) (node (node (node (lf 11208351879) (lf 109964250579008) (lf 11208351879) (lf 11208351879)) (node (lf 11342749833) (lf 7305649318299359805448) (lf 11342749833) (lf 11342749833)) (node (lf 14698602707) (lf 8117504250012521594950) (lf 14698602707) (lf 14698602707)) (lf 2007157)) (node (node (lf 188435) (lf 1135012668878323776) (lf 188435) (lf 188435)) (node (lf 1482805) (lf 9445471633052583362572) (lf 1482805) (lf 1482805)) (lf 53332690001951) (lf 141304224653533)) (node (node (lf 4093911069) (lf 123159531028576) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311917) (lf 8191246159524894654478) (lf 68723839311917) (lf 68723839311917)) (lf 7315726437) (lf 9482770506746634698944)) (node (node (lf 123708011454623) (lf 936852088599216188) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107132035271) (lf 7674737335355692335136) (lf 128107132035271) (lf 128107132035271)) (lf 68727060930667) (lf 13423370384))) (node (node (node (lf 7379454317793767399558) (lf 136352865214584) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723173) (lf 8191246156226359771144) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 8560289163674697580624) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 991351)) (node (node (lf 5838725143) (lf 116561655562264) (lf 5838725143) (lf 5838725143)) (node (lf 1515671) (lf 8560226075896518934540) (lf 1515671) (lf 1515671)) (lf 9371954918371161129118) (lf 17249067259)) (node (node (lf 103914654638221) (lf 9298240002412830916708) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084401006900703232156) (lf 9445777878926756741134) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1892455) (lf 3473719)) (node (node (lf 8265006124671490523280) (lf 1153030368271532102) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1794253) (lf 9445732852826087604256) (lf 1794253) (lf 1794253)) (lf 17114734823) (lf 1080971123154092056))) (node (node (node (lf 918828892453707908) (lf 1035951072684589152) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992653) (lf 6051171644292049518604) (lf 12684992653) (lf 12684992653)) (lf 16846135515) (lf 9445854497302812360888)) (node (node (lf 101715631349897) (lf 7084360458003596869660) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 7305604285601620901902) (lf 3825541145) (lf 3825541145)) (lf 6510321697) (lf 70927023743041)) (node (node (lf 52228882882575) (lf 639588120886624268) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114341567) (lf 8191201130125690634266) (lf 17114341567) (lf 17114341567)) (lf 66528037642341) (lf 3457383)) (node (node (lf 450388552724029474) (lf 8559919828922833928200) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 6375989319) (lf 8707800041680603316260) (lf 6375989319) (lf 6375989319)) (lf 16175177961) (lf 878296496611885096))))))
set_option maxRecDepth 524288 in
private def p25104 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1176336845c9bc7105c6d54d6b881635aa64bc725192d37861388cd89bbf02846eec041082202326edc265041d3766105865b0f25375e20783e69b4f11fc6d34d278046349a6e7c247046e340c6e781d49bab0f6c1f184b09ba7099466c4dd1882e02326e7cd0301420e4c179803d0111373605683f11b85372e2268451184611ec6de813116f536f60c38dbc8e9708543a54dc984c201b201cc0650096020c079817303ad00de01b80389b8f0e4c1544dc5815a0fc40b08dc384d201f26e0c06300d536de0538db6807300e41794dbf815a34b61f88d2c9b7b104c26d474b809a012c17f874a9b770b5c3ae87970ea60a326dcc41308f6144c26d47798ef208aa6dbc3f102c236d601080789b67055c36b4db181f2012a6d7c4f508410186125805f80be002c0304dad87d2146c21a42138d4e1252106c213001e08326d5c03f011936a60c982f29b4f11f431e4d6d9b3a35b26d2c2c101ad1d8616b87710ec1355639f8d550e81368e33b87429b4301b45634d93890e065c6c94d9f9b3e2a8c54a812f1589367e6cf812b028a2df26cfcbb502722d926cec3a907cd366e0168d749b3305340998b029b2f0964640c2b91901365642288510df221326c9c11f1b23004c04546958d2a1baa6c7c66d007a1172194c2b907020ca26c6cd8d028604b40a38a989b1b36340a7813b15213636554813716d533ee28a8cfa9b1718cc2b785ea9b130ae41944d878d3e1a9c5aa445b8cda116a6c2c26f1b0707a412b46e79a7e1b9a3bec7970ef91e2e3c586249b0300541074d7f89ca124a6bec4ff092535ee226846a9af303ec0284d77805635d607d804a9ae703dc0694d718c1210ba6b6cd6d0c7935be07c80509adb0eac1f34d6b806a027c0454d6983da007a6b3c03501260232674c47b19d11e8633687a09acb063c68c4d63890a0f9a4acc4fd12b1358627e84909abf0fa428e84309abb121c0904d5b83da096268cc5191a31356637484de9aaf18346654d558c961b526a9c3ab0c79354623d83e69a9f07a41054d4d82a601e41ef811e9a97148467d4d41801a048a67ac02503d235021eac12907aa0f4467a4d49812a023a6a3c0951a5e3516005808a9a8714242124d4184de082a69fc47b0dc6144426f4d3d8a021092373c5130dcd34ee28684248dcf0fc40b0847b09be12c425a86e70caa1b3a69cc0350126022a69bc0350136022a69ac31904b134ce28384249a63121c08f4d2f87e20254696c16100f134ae336866909c534a6336866909b1349e0f4801e9a4b0f6c691c5651a43182c2f245898a8608a42c44d1f82c6077a68ec0a10119346e0c780909a331b8c26f46b18d621af431e4d1783d2083a68ac2bd0576007a39cc6e30e71344e37184d89a231074687c3d1092534366868d0f09de13ec6344d0f9a1a31742738c609a1b13c428384fd18ad342e1f9807e9a130fbc1f34d0780c604f40354d0580ba016c18981029a0706240c682f29a03085c63944e18a06109226ec4e107c613723adc0eb08b10e0e33483830eb51bae33486ea99ff1a2433086f10db533f615b8309059d33ee306843499d3144c25a444b8cce112a342c667062216a434247a399d21e8a64fc667193d33e618b8c9e863b0ac4085831c8f4b1e943d14cf788f205f40864cf581820432225c5af08951e8621e845a8edf1dbc3b887a08b2b16546784cf38272286a678c21d0add33be2a4863c99db199c2d2867e992f199c18a864b0b5619fa3a5c22b05ae325c3a54ceb829a2a62182c2b706aa0c1432b82ce99d31e943c84ce78eda1e563cb87948f0f194c36842d3856e0b4a3a7c74f0f0e1e623c9c2b7060a0b3a0d0c7590f2506760ce82eb0341339609a8a908e8b1d143b7477f8f0e1dfa671c6670c9a337c16e867e99c3199c328830b0cfd337e299856e8eb31e7c3ac475b8d2e1baa3a3c7470eb60b5a3c2c7870f093376347863c99b70ae433486970c790b3615b82cc85a30adc168431b85620c6a3bcc7790f4a1d2a66cc1e904a5335e18980e70209331e0f382208daf120408f42cb856e0b2a369c6d70c4e1b4a4b1c66d01ce10f422c455d8caa1b522abc667198d04262ab86290ab9040608482df0201258616d82e9049924ce49989610dea258a66ac6590aa90e561d0839505e5334e14483f3004a01ea668c3110d090ee61d383b8999f199c225c3150d091116222862b0895333613d807a99971b8c2f34cc5862a1a0a475ccc511d5332618b8684998f0c5c3414cc591d2239e23088e69987193433e4cc181de135c1c284590c6a1baa65fc313190532f630885e4997714fc2e34cb9860a0e9265bc229009932d613b85d69967187421a4cb1890618f2657c6030bad32b613b85d89957102c2194ca9890e0f9a653c4090c1210ca036c06300d9329600780b11939328e30a85d6994300b40264c9f8c961a02042c065010932761348c86993700540078c998496017264bc7a50eb532562f682a4992708fc02e4c91805e0212647c24500b932361f58603191710242194c85870a1a3c6424c8981fa0bca643c3ed00f510e6205808c886f10dc1ed8438990b19a426787190dd517a620985e8990719ac10e82f299030e0c34b832898ff105c048436b86d606b41c84c7d861e07340834c7b84320a3263cc5730a5a151a63bc24904720bca63ac2f5065a0e32639c52d0ac1) (q (ReplayFast.packedGroup 6 0x3a1a69bc18f082a34da743c09b082e378c6818d369c4739a4711809b15860f1c6b28173031e060c6118b7b1c5f11e47174e858a3e12d2741c0351cff105c68e4e23958639fc7114e119c62139427e8e1103bd3a0632d82d291ef03cc02b80d903ea23da72cc519121939365f28e591c9a07847324e7f965e2b0c1e383a700ea103c684847b0902308c5bd8e7d818204c44734e598c0a096c72c85d90ca639ee1298e7983da156273bc61b0d7e176273ac3b30abe1792739c02d1b6139a67348ddf149e01d460a802d082e37dc302818f0bca308c2af83ff076539c666f85e4864f122c19381229cdf09ac2eb4e6d881e37d62ff8df49cd70c2c3404e69965e293c733c02b1b61399613582529cb7153c72d4e6384b601b2730cda71a11397e244863c8ef702846fb8de3031a06246818c77073e0aa22a3c77b0eee151a72ec3ef0ba6367636286b31b4e367431e4e2f826238ba2eec27d0bb9396e13e8e3c9cb3096c2eb4e57814e395613b807a9ca709ac1258617054939466c980589c9f0fbc35f85d29c9b088c12581fd0a86309271ac27d1c6938ee70a807a9c6338ec0b08c2102a62dec03a812704ee38c271dcac31c76392e093806e99df15346774e4987b6175a71ec6050bad38ee71d815302c2308412d81271c79391e6f080749c8b17fc2eb45dd87de185c120854f0bba0aac10686c50f25390e0508253002a374271dce2d158538d630280b3047e0a92716c1271b8138062388492991303fc644445588aa03c26abc4711c6935263498d8280eb355c56185c11aae2b0c0a98b7b024e01d461082691c611b9e3038e0080eb01d41fb8d5715860fc43738095165e10042018c151846351e1d38d508dcf01d43738d57158605841f883f700f2003c00883e7090233de34c82588dcf01d41fb8d571586351c59784030dce308a03acd57158601d42e042c3818204d4086407580ea0b0c597818f1846060c5bd84791a911a6634c8328858701d40b98d57158633dc05382c29bf703a4076801e99ef01d40b98d57158633dc6fd8a4f0042389a6bfc173010533de03a8cf71a6a35260b98d571586049c0a98e2f16f534d623b847116f6061c6114cf780ea05cc6ab8ac3184236dc161cdfb149d01d66ab8ac305860f6c03a8d49165d01d66ab8ac300ea1702490c4e70921247e22288ca8b8302b41348e3f001e01da03ac2c307be38b42478d571586309c093815300ea2dec23b80c11a6a170470588e70632308c12b8d8519ee07b45f28c290da6151434e8921123e19642ad45c18b82125a69ace2d1aae2b0c0a98b7b08ee01941ec475f8d3a30a2161cd57158638ec6138e2d1aae2b0c4de89c100ca34d45278021014e01e403d812702a609bc5bd8be508ee03041ec8e0b11ce04342dc85bb01ae35fc24b837118460b0c34e831b18521d8c371875f09ba113421d4d359aae2b0c69a8e41801e38fe13482529c7b38c45bd4d359aae2b0c69a80ad00f134d601580651c5a355c561812702a634d45bd4e3b965e105c6a44e37805638da71cc1e104b132a62098ca89c6f03e40244e3589ce124a718c0c108ee044612a8319022134d606080091c16078469a4e2d9aae2b0c61080ad1aae2b0c6db8a4f1c5a2cbc01586e7184605841f88079001a1b5c7188b7a9c6700ac718c17d010538be060810c9c5b105c6a346e788261b9a714c0251c5138ae01b80589c5309bc03b4e2784d201da712cb7b018207ce06b81f30011388e6108e218296370270fc3a30166077270ec63508b5386e059824b055138662af83b29c2f0e8c30782a88ecf1d9c3d54e15801e094a663c56d198d384e2438cf69c230e8c6144e0f8dc61cfa706c14b00dd382e23b8e0981820442702c0231c09381e111804c9c0b08fc02c422183d60882701c59f0555380637185e09bff31dc1544dfd881e37d26fdc02b010537e620783b69bef028420b808e9beb15942f24df38056012a6f8c02b010937be02080909bdb159c1104d579aae01b26f5c02f1bd311441d84de78006020a6f2c5650771364e11b824705e5362e01783b09acb1044020808a9a4f00ec1d38d269ab3010420880909aaf309c12d826119b22f92317c62f1b15352e27d84249a7f0fe420f4d198826332a680c4091a9533ee2098cfa99f3104c6ab4cf78826346263ac4171ac931ce2098d5891cf019c67b46638cc634023cfc65d088d1e7623388e68dbb198c63945618cc61582229c66508a519d632f86748cc3198436e46db8cc21b6a089c067022504460338110821f019c087410d80ce0432162c2af0589021e032808681070194041479786ce31d2037c06300dd1e3e20b85e68eeb10546c94771882634fa3b3c7710ecd1d563b887548ea31dc43a8475f8f2e1d7a3aec7970eb91d263ba87488f171e7c3c5478d8f3e1e723bbc79f0eed18963c786248ebf1e3431242d78ebe0b5a3aec75d05ad3246200806519211cce3338cf88d0b1ccc3424cff86ee33fa678c66b19e1165633585948eb711043ad4ced862a33b2671c58f19c5337e3358cde998319a46604cc98cce3322661c667198533463338cd0998b199c66243bd874e0ef2341c6670d0519fe333867e8cfb199c33e40c9857a0322340c6670d010b3e15b82ce8adf19ac2b743bb874e0eea1dbc3a7076d14e61d5853888af19b422b445f8cda117a22cc66d08b1) (ReplayFast.packedGroup 6 0x12e42f386e318113bbe01783b289730fec76d44b389660f7c25c4eed87da026403c4eeb82360962774c3ed08653a360108e8c9dcf059413f807c9dcb0c4c1264ee3890e061c26d49598d3a2562728cc891ca1382e70580d7066a125a770c6a7092d3b7e23b82c29dbb09dc12b4de587fe11446f24df1830635aa3a5c02b1be2020c026804b06ea03743a54edb89de1072728c0b31ca13b661ef8ed786423b56091801904ad3b4e0c38ed182622dda767c02d07613b3627d841c9d9704e46e04ec981ea04a44b14e8d87e63a326b3c4171acd3b1e105820f0b3a3382348c69107cd0dde1bb86da9d8b15d436e418d831a023a47bc3c311ed3b0e05b8dac998b1d0439f864b19893b062a085c69d7f0fa428e84349d7b0dec6c44ebb8d121b6a1c7c6f506da0e3a65dccbb1d730f4c20f4eb787fa107a75ac68f0dd53ace058807c9d630fac2174eaf815a01f2756c4ef158e1d7e23d875e9d57181420b85e4999b11c42614c79882e39fc6fb83e7002a060c67b45e98dc617a23bdc02519991dde305877a8e9b31e43bb874c9d5300f41ca4ea78a22344a752c161039d344e2098d129d47199c2d84ea18262370274fc1571d213a6620a818f01153a460c381da9d1303e40694d0387460aaa613c3fd08393086281841c95870ff45614b2d87f22cb469f4bb38c0a105c6f18e710bad2cb601683b30af63282561c3f907f62ec45968c19149f063c6fb40c3814237dc681839f047a0a8203ac07517662b0c0618c211586309c52780210186049c05480789cd3144425a4e55881a0ee26ebc4870345370e0548e28984f030c03a8bb31586309c610c3f102823082613c0c3024e2b0c6e18e91012e2b0a104c65b041130960fe80050099308e3498d88982b0fcc72a49bd812e26f25bdc223054926f613489bc9383066404549bd811a1ce600a82528a7b14cc31e4531805e100404144e38c1e1ce2104c2090599030e5bd8e9909c6305401d8ac300ea2ecc4de89c107b60fc461084ed01ee13fc6b980d9092612642358007018602fc1eb84750c92113422983bd076e1dcc2af83c30f16309429e853096f7138c60a807517662dec6138c2109da308c243840d01ee13fc24c846d08d6113403a8bb3036206cc0b987071d1230a26bfc0211cd1309e2718c15165f0e9c2408dd68ebf104c1f344e395863a64010807517662dec2718b2f012634e461184ed18420fc40ad807889c72b0c01784010ebe2b0c200802f16f601d45d98e9f1afe30842768c23090e020c1d88173089a138c1f38c27003a09dc1294d7f96f62b0c0ad802f08023a846bf86d69d4301d45d980bd1ae53a7e03a8bb3082626fc611475f87b60f7c1f883f31842309c1d8844d1afe138e03a8bb309da308c26d84e309ca1b8c3af84989d3b0bdc33a4b7b80ea2ecc5bd8e9b818235ca74cc0751766293c74bc0f51d273a4c0694e95874e0f9a749c003009536f60608dbc9d232cbc01580751aea2eca69cc415032e34e2747c78d0d553a360548e549d131b8c2714e87812e023a741c02b137d39ae134807e9cd302a4726c26900f5391e22884c49c4b158c72e4e2387de175a708c0ef08b9380623d8d089bcb11e40bb84c49bb705146e04dcf8332066c17944418882116a276c4ed1c01372e20b83e69b7b05dc6d4c479021900fe01e803f05e534d60ca8da88ef30e9c68446638ef2198a5f2c47702ea0432561c07517662b0c09e8dc11585270e1d38dd6937f100c48049638182034a480c179010523de01d85cc917709ac72248b383d2376a399c305041517761148ca08b9b103c6f245b389d612420f9c3f303e5091e129800f00fd033601080a700f1026e1f980cc80eb01d471881cf013508ee1f98289004a01fa0f9c27700fd033604a80cc839f0fcc05680cd850601f204dc09b048e07ca04dce69039e2cbc04d8035117603fc06689bf138608ec6818088839f073c0f9c1f31c6222cc56141cf9cd2033412585b3182a39a445d8075019a07cc0798ac31c6226fc4e181cf16f6030409880d2839f00ec1f78481039e1b5c0dc8185030e12c464489630ad20eea0e7c48107de0034063805d039e12c425a86c5088d091e73488bb01fe01d406680b30bba0b2c5f281f3048d16ce03a83ef1cd222ec06681f31c62100401783b1076611442af8c2319d21afc399824b0b6a17342d948bb9cd203340f980608a7307b429c420d8ca239aa030c0b300c107ce73481f31d062cba0f9cac31cd203341e18c151c6201d4200802f049607cc07f83b10766157c1068be512023084222814b11ee3832106c6170a9e09f42d8820d0ca20b3a0f9c0751cd2033405988bb17ca0f0c60a802f08022b0c0318e3107622404610814b1c1a38440f98493018211bc69a8b7b017a047a480c0cd1cd20f0c60a84511846113456180630a2611ec6e58dbd1c4a01ba45dc24b0046153c702827d1b01033673489bf138603347438e69019a026c7118e31137e270c02f809b1b9d03367118ac31c620334459cc21088a052c48440cd9c8e2f9473480cd01fe0b2c711807507de3934123ce6901662b0c03688bb03ea22ca066cb2f1cd2388c059805f047e2f941238ac300c638c41658e891842052c706825b019a305401d8e1500b5033601788db120203340f94e8b8d260ca2744ce691c4602cc02f823f00ea0fbc7264e8781fe))) (q (q (ReplayFast.packedGroup 6 0x18bc6c4437381560f141f68ca686370dcc346831b0ece1b6a0d0c64503423a726a2cf6d081635126f4c3ff1bd1334e0568cd29f5f148405784349f5b052c0a48a509f57191c34585c30d55367e098813515d136366c68d9e9f53197467e4fa784321b727d2c6430b060c0433a4fa381de06927d0c6410b0a19d2115c2150455333e2d58cce8c8b19141624f9f8cae0b327cec7290622327a7cdc4ab0a553e663398af29f2f07441554f958dea198634486609f271e9436d4f918b2e17827c7c51303b1081e183865b040e0b422e6c3bf0b991a0e328830b0d053e36185865105993e2e2008e3a9f13184475f4f878c361b042ec4f858a3a12c27c1c6cb0bb13e063e2801e9eff1c5c64f4d4d8306054c6a6807900260f6c0454f5781563d5a7bec64f0aad3dee6648ccf00bd3de62258cc900b1391e2388e46858f008c163824304153dde1398d009eeb056c03f4f7389f610827b8c6c90c793dbe20283e69c67100c7194f6d87da02bc03c4f6b8a0610827b4c5ed1d6d0b2e18482ca836303dc0d84f67807601727b2c0971bb926f613489bc9ec7194467e409d806a02746e84f61821223126c0c00b1b013d7e01188b2993b02dc0108c9c9ebb10141e08f5b80760ee27acc0f309ca07727abc021190d347e1cc8d1e9eab057c13f80769b6b0fc40ad8db4818b03140c0811e9ea70c1c165423582be01da0f3c23503ce082a7a8c23f01660aaa7a7c5530a9618f27a6c3df0bad3d2e1e7840507993d2619082549b1710046c54f478c2a0fac2194d8384e2360a34ac69507cd38ee0178e74937b025c71d83db13793d161f9828b00f93d0e1f680b10ef5043623b812f02193d060108273190d3cfe0a1806e9df7141c20e4d8b805e362c041844d1df53cf60158cb69e7707a41908256876700b41d94f398452014279bc12f07a235f2682c05b076e039c6824f35817210da799cc7705e60e5e1cb82a29e631b042ea4f2f824e08ea796c3ed1b693cae2fa84248847141c2114f2980ea02e40588bbb1a0e2b2a793c149027a2eea792c47b081a136246cc0f505822362791c12b1b813c860208411076d0c3e18783a49e3f039c22d410785d60b6c0834f1d8792230278dc3fd1e053c4e1fc8f038a121072756c4011b1539560a48dc09c6305246fdc25d00dd368e1608c1281c30fc40b0807c819303840644d699ad22c9c29f8b289ad3150c2a28b5c9a030fc40b2807e88b3116c72a845898f3197c18180dd0eb92a4e22c879c85db1aec6d140e981d21b0c35d848107c6183c17689559902179a497c02901e6012a3aac7550f01039607280e1003d03a60748d68925b0524037492587fa0212491c2d905ce0412303c1630d8612ca29cc55504e21562074c92301d20c5c34186070cce0f8c29c858f0bc914e629c8da705720bb229cc5630a71248e07486bb0c9e12cc0e181c10cee18b418b866707c6183c6e98e170e7e179410e86e519120932074c3df01d206ee05c8d0081d337ec0dd83e507be1204074816302c231e425184a11e063c4c33b86510746183c6e9873f1902095412d8e4b125a374c0b084a3024e120423d8925124629fc54988e71571248e2a28922924b05840b184a107be0f947188ac91d5a17c44aa49238582248c4928331125d24b655e8acb058224b278cc5f1083d239e06088e69e2703a42518d689e0703a425181bb0c9a35a61d18d689bf70f7c07484a304d633de30085d8925b2af45798543125906ee0dd82ec91d715246d3473d805600bc4fb42ed85da23aa0ddc48108fe03a40b184a31902362475e873f0e7a0b6c303868281d303a478180e904ce06ea176c3e3049f19ac33485ea837711f424083e304a6095400a82bb03da023463f81bb0d321b0c1b284b30cba369c66d86670e7903a6789848108f60f9467b80e905da0e041278dfb03490bb678982ed0d763c6425942ed890211ec17681a505e223aa78cc49f0746193c6b4c60f0e8503a667b8f13090203a434c825481d3120423d83e5073a1b0c1b2836309660adc32e8381034a0bc407680e91ad2369a67bc00f04a6003c789848104ce33da78bcabb0a8a2bca78ac6bb0cb212ca782c38104b10bb61768f049e270e8c0ec4f1187f6108a787c3fb083d3a763228e9c9e1b1e543c14f0b87c6369633586690bc1255e1ef807f001e095a4a9c47d088d253e0998da491d709646ad82bb1b4d1e76475879d12a6118c4ab479d8f3a11944a74f098b22337a783c5631b4d3c161718d5b1b4d3c0e1ef83e518f13c0605a8d009dff052c6014efd82aa3b6277dc17309b537be0a58aba9217242c5fe83ed15760fa463ace211805242e6f7890b18e93bd623884e90925242e1f8890b1c5a2aea6f7cef5175a0f6c1fe83fb07f22c9c6048bf5031e37ba77ac5091dea107277cc6a709313bd677a8b7707b60ff41fd83f9164e30245fa81971bdd3bde0a084929deb3bdc23b8ef518053bde0948ef50926300a77ac3f11a0e2aea778c14109d9347623b812f1af931d67668c0292170fa41f78bfd181e242c60885f3083e0fa45fe83f917ea0ff4593804107de303c4858c110be60f6c68e8d3b1759242e1f88abb07d22ff41ef83db1de20ff41fd83f9164e30245fa8c750a221dc468986e3175a065c5bb812b0a12242c779c3b50bd53bc61f78c0f07d22ff420f83e917fa17cc60885ed07b6) (ReplayFast.packedGroup 6 0x682761c3ed1f5d37ae3818fa088ab10046f540e98a3e03a2138c6231d85010e0218454841f09c41074c29878a30a27cac27513a53d562b98fa683cf008c0f34d4d812a35327a0c36d1f293cee0568f549ddf1004777426d84da3cea773c0ab1e81181e28f86069d670fc47734e8787da3aca0c6c4170319384e20b8e868f43061c70940e781ce1e823adc66d0eb533b63268cec9f0717fc2ec42b5856a09d47c18fc187de1b2c7cbc6050bb13e0e15a82751c423d2475089a49e5b02cc74dc399055526ee1f78b2e925f00ec1e0892e856b395415a49a3880a242215ace21138a3a844d1848107de0ad44e189ba8347038c0d14e758172346a717c3fd1df535c62038d1a9ad7101c28b8d1a9a9310141e084329a0b10341d38e00993312040ab84b4992706e46d94c3d9caa01d2484c0b712112e0e05a8b82856b0acc03282b5005e002261bc3ef1f050916122805e986311c42624c29816e326a60fc0b7193124be011892e97df0e641534bbd878a0184310824b1f2e10da0c2c1850726076a5c1c4050782357a59cc50108412b3607980d494b300b402549d7830e275a128c267063e09424ebc48702aa047a4e9c31f04a924be05b8c92812705fc5de80931ae12336287843482ff024c566817f1852013452c80b5119a2ce401a8d6b1d3237c40b98c371c5e2e0a484c3eb0c3a10ca466c17f1852013452c80b5119a0f042028d5f1862024c7108acc919b05fc6148c1f0ebb00bc20084090c2239d210dc3e9194d083e011824503d2153c10741818302024c566804d14b205fc614824b0c4202dc1e2803b080a01747a38433004630f41f48bef04c23834618418181262b340268a5902fe30a405b83c50496017c0798621086e139460f846b08a230dc28b850f177a05c46188445028a24220bfc17f177a024c566804d14b2275c4e980b30eba2ce41fe8eb7083a17b46e0806d09ca049c12d8253054e0a9410d839f0726322417981d7026206045c1475d82fe2ef40268a59016600d474c8fce851b0ff4766417f809a296404e875c8127013452c892f18521d4c093817f17063a6c0268a59125e30a40bf8b8301821d4c0938373012600845de828d1862111423b8edf01a6124c0b980f308ce13940ee8cd1119924be0268a59125e0ff46b38b38987714240d8492f809a2964010841d1e060a3427d8c30812701340498a588ebb3c6c59c409381262ce4055807507fa029c7818bbc8b7f10141db417f8b7e054c5de817f16721d7403a83fd02b63084618475d8b7e056c618875d187a054c5de812702fe2ce40268a591eae0dcc12d8c3b125e307c20084ff01ee14fc777846d092615e41eb85c6925f02ac010803b1a091d762df8153009a2964010875d183e00ec4978c290156341620283c11a0924be0bf8b390b7e3f04613475d82fe2ce42df8153177a056c61884010eba308403a475d809a296413b8f568ea702ac79645bf809a2964161c02104d202a403b417f809a359c52c409b823e0f8c045404d809a399c59c404d809a049c3ae404d82fe30f40268acd0ea6026c5de417f809a2b343a98bbd02fe2ce41618c31051a002c73f42c38ea62ef40268acd02fe2ce404a8d49058601d42df8fd1186e063c74c892f03ad16fe3a98bbd009a2b340bf8b3902a62e0c76f81731bed05fe1618075009a2b343a98bbd00ca0ff40bf812702c2054c6188b8308ee0f6424b85bf083d35261618075009a2b343a98bbd09ca352459c817f024e05846888c309a9313941618075009a2b343a98bbd012a35246b28c1f1f8f0fe420e4d498ea62ef427282c300ea063c61b8d4587f61072161c04d159a1d4c5de80af058614742228db101f2229401581c50372351459c42c3881201345668753177a02bc1f684311cce2ce46d88029005a3a640458c1f186e05cc0c183bf170630ec23c82c3186235bc14682291f8d346e1f58cb2809b346c6148753177a352428e8517186230dc6e081391706013459c840b0146060c6b2808b183e3f5e0148de89a93346c6148d4907d61d4c5de8fd71672102c0518cb29faf38b46a48d1b18521d4c5de80b900560fac3a98bbd00720fdc6594d499a3630a43a98bbd1c4230c41f4851d1b8238846188c3d1b922fbc09381311706120425884b50caa01b4367825b1a913f561f784b09fa7126c1f34d1b9f9e36c40158b39005a307c20880290ea6346c5de4fd187f613a420e4fcf897230da7d9c3fb1f653f360528ddc8ea71d4c6b8cd071599354e1d48d529a8f10246b847539a8e03d40d3804702021d4c4524d479a8e2e0c7e5c1291d35351e2228d4718523f246bb8b389f93056c24083ed08163bb400883e69a8f14246a34fc7804a2fba6a3cd47083936f60948dbc9a8f3a4c61883f107ee0fec1fc8c371a8e307a7e2c0971ba13f0e1e8841c9d2703d40a08e92851b2ef46978161051a2ce27e0c15b02a630c42818bbc9f7f193c33e4fbd8c22322a7ddc47107fe0f627dcc4cf0dd53ede23d85130826362a4eac02d1bd1274623884968ebb03e474947538ea602b45de47539aee025c59c469982361a62146cbbd02ff399c52c8021014e389a026c40300560214041817f06ea27444ea804d00960bfc10a875d0ea608541464fb584b6094a7d9c4f708393ec61fe8c209b13100c0414767880e10d2346c5f11a7d19161fe8f188c5f)) (q (ReplayFast.packedGroup 6 0xad45914241a0b21884120863520bf096c15246358c6a416282ec2b51421416e30582a68b9715142e55059a076092c036825b04c2098c6e99053163d415e1338f2ca0ab151434f85f30b95414e3058f2ca09b17cc20d46358c42090465f82ed0b7a01bc093904b0a3a0fa475f83e31baa12d432a86cf0c6a111a825c1491c1a2cc281dc2ed00da09846e9903b1496381e7338a40949709847038e2f1495381e1318eb70bda17cc31b8e06a077374c036826120730bb45959031164140be2af84131a4132fe1cc904c947f0ed43ce49718cce19a43a042ed8c1e0bb4059903a85db0bb451f90551ba60e8c81780b90c46411c81c8e0d0a4202e41d1806f024e077c82186230172102482989711c2e17944b08cbea08f01b412d9047055540be307902f0746412a6aec18702aa0c846ae5043a086077a82ac60f147e374c1d1806d04b6098459080b9054d410e07181daa06f188c81b4a3f85da0e8c51f83fd1e32374c0368261148e183c7034a3f8b7a0bb46e98d69021210643078dc9164e17c41e7894885db0e8c17680b30c3e092c73182aa85db374c82182ed20ae187c51f902f206f02e482a4a3fa06e14841e483ad147d40de51f8dc90c3e0e8c5208409206e1b8c22a8a44947f372451f83bf14810bb66e9904320b2415c6e482490c3e0e8c1468a430a3e0bb4036825b04c628f40b186c305a23f9a82bcdd32086415a82cc61f074601b412d82a2a0af372450450558a4210da26dc3db09b5414e1f481ba9ecf0f0c7b35051991238aa827ce211421413613c82aaa087187c1d190432097381c03650498546411e1118e36a087374c821806d04c23884591504584ce0a9a821c06d0c3e0e8c8218e078056096c70382a2a08701b4131826104b6147c30f83a305da374c58f81630d863f9c3a1867b05a141060988b00a07f05cc0ec4d23881e348a81ec223055140ee1d1806d2073096c15350379f221d0281ac3e107ba10d2725ce4b096940ce240815d096927767f189dca06317cc699502f9b922902816cd07179d04860ab8120a05711c477050299a6a3562813c5450a7e2ff2488c58312214096329855a8f471e8c36d4d4d85720aec12c4c8f8046323a11ac0250469026e04d8d4ca04703e409a80d298e7144c23d8c7281af04cc06b409b8016003404a818302a6026a810c477026a124a142c10911a108d6142823489bb19b433484dc884717cc211501f8d4e04ec24a501d830636ca80dc45110c93ea67d482cf0cae12ca4d5c02301fe26aa80cc4b915dd034612f80f5058204fc100800701a1405e228845710a9405620b80290119404e2f8855f0b1140462f98d3a997717c465d500f8a1240362268ffea017050424c500987f63c621dcc3cf0771401e07d846aa00b13a451a4e6988f639a268bc5650779151e012826f1a2d14b629685470ac1400e20b824ea00313cc2288fff81ee11aa7fec89710ef119443b4ffb8a8a14fc5d64ff98dc614443a04ff7867a06827fac74f0ce93fce077819e9fe317c46a14fe388223f8a76cc4771db1091e1f8816582ca09cc1234ed9825e124a6a0c2730642056476c89571a8201fa090c4810241349e3ad8d26965f0fc45974fef806a01041e6437d811e0df41534fed826204f40a58b6a938300f44e04feb88ee04e424a4fe9874e0f2c3df4fe787320d927f2c3df0bb13f8e335866d00820ef27e7c14b02922ed27d7c47708e2289231bc39907460602076c0a1031e063420b86050bce03b4153863707461baa799c2810d96175251dca3b0a0228ca788c4e90a022f7a751c66b0779397e1e3805c9b230a0461b4c8387b617624f5c61b082a332a4e2c47708e22e324dac2bd0572048a4d6c4f70a1a31a20ccce6303311b5e0ab81831b221b5a4d5c24300b1269632c84469323122c72f496b89ee3c4215ac14f00dd066615a819912d626424d0c14f1b81265e339846c92d718140cc82b5186e3eba0c7c415031e023a483c011003a082a2edc3db0bb50c3631386330ab103b620b8eab1ba2179c15282a7011e03b41c2830d1905241633680ef05e5240e3608eb491ff19ac75142ad8aca3aaa0ccc6050332094c0f58de1132e0ab4159c2a5054e0c3412642ad855a378405082b3135a38c44d542b3855a066412981ed1bc223fc2ac86530566176247fc5d705670fbc4d28dc0855b094c00a82ad1f9e0232156c1991bc2265c05082b312d626d44d582290a860ab2159c0a11e92066412981eb04aa378447f82a3069217641f782b31b8123fe4cb822305360934183831511fe14ec4d048ff855e175c2ea83ef0d820d441598903120a241c47f857f0e2227aa4d2c143028a27124d0c2ad13563c8c4d042b3828a04ac4d242ad85660abc0ff41998c2e0ab40cc825303d6005412a84171b4a1e3c63f8c81070a065c0c9838318ee39e61ca82a283330ab47ca861704a607ac00a8255082e3aac6d2878f18fe3ccc0cc83830d820e6c2ea85930545360e12b8d831cf124161a8834d120939ee6e98e7a9fc30fbc365816319d13f7e32985589f9f0f6c7e74fdd878a3d1a7edc1431b81265e15a809d132e264672a8990932f181461b8e21056a02744cb4fd981c6040a7e7c5d904aa0d241534faf9c42265a5f2c12f17c93e861fc8c209c1304c47044ec184c23b02373c4130dcd307e1e28c1e977b02d45de41a185ee) (ReplayFast.packedGroup 6 0x364405d8ac2830306cc026806d0302413c6e08e21027a424c58a47799d360e64190820706bd060630b904b212e37043bc80bba10e14742d38f34809b01b40268c3d009a06cc8258e211b8204c45c5825b1e9101360d9804d017606047338dc1158704f483841819c5a06047d68dc083032b0c1d18dc11c42096c093813102922df40c08c2709ea30ac1298487030e006408f4e2d84b606cc1f786170bb21afc51e40bb8366013412d80691ed202ec716825b0c2e2dea7b4c25b07322b0c716d0851c4237040988f4914452b0e8528dc0809b38840268b45132b412c61e404d9c5a01344c9cdc10ef304f40a48b0e809b38b4710804d1caa2cc2026c04d1caa282a026cdc1034e096c098814915fa120402683f70ef22b0a026c99513260fbc30b8e6f0bb215242a686bf0d6618f402680c71b6610740c384f5166538b6710904b1b82096c0988f49160524b61f78fe5043738b425a41b3a11624b40368621049602dc12d82ab078a017c1c3843709ca03cc1318e21043604f40d9421b878a02dc5de821b17ad24b60368f6904c640b4845892d1ed2098c1fe8e21215a42447818bd6a15b098c84fcd071caa2eea848cf691b82096c1318127027a04c45b8905789023b5a7b4d08b00da24b47b4826304b638846e08e5518b604c485180749ed3096c059824b1ed23cb415583a3147b37047178a3c925b098c4968b1b027a01bc13190571696188405b824b20bd415e131892d16364244781492d84c624b45a58621078a2ef479a825b0a3a38345a9492d84c6092c848909f215a24b482b8b36a15b02cc12590ab84b641d284fc5ed0c3e106c2838b60a117098c845909f2153341c51c509fa116399c131908f9a0e2c6a845d09f2116188405c82631cce423c853508b8c4202e41318a1701f2422c5a98e0d0296096c06c80d30006013c0fa8cd91651427e03690a104c6427c85390a91c42316a854cdc104c642941cc8e21029230ba853ce2114e14296093903ea13f427c6e082631cce052452b474b8056018c3a58df31c6e07c40658008a13f427c6e0503f805640fa84fc25b04c6399c84f8131144d428e84f8b90a143098c8508e55166d42861318e2116a6096c6e081311612427e24081631dad3d2e632845518953a567a58e950799427613585d8a137092c30b82811e59425630e9094a13305140a78b0ea12f185c84ac3eb1cdd35c62878d70a1270fac30b8d6b01722d3c83489d516793cc61408f3085270a4c129509187f223dc5a0508f87d23afc834840714c2115453a508d83d60962845c3e91d7e41a42038b4113aa2d626c1c3210bb21b1c6c1508982562e626b5c0b91ad5421e12d80b920e904e65eb813916e13a6e05c8e9aa10b3adc2f68d90a1070f0c1db5081851a2f5a83fc3ef1cdd41f61e788c4a07f37cc1fe8c27010603cc272903e96f72dec71b4c959c6e3adc1118c94a097185c6c84cf399e628ca7ecc6171c910c9e1938e3b8dd6179a715d04b00dd18c61bf85e6874310042098e3a862f0e8415142c9862e3f62163c66b0cce16d2136c39b0555094620a81970115032611f8023149607a412882c704160adc16485550c6218e41d58e2b006e007c13680c8a0f7341c5d65079894e111283bce2117f141d630582a4a0e738845194dad8c4636b2838c149145941be63b82a4a0db0fa41e68432a0d7327c340864f096d41a61df8405086523361f488cca0cf01041198cc684c7098c03650658c1e332a0d5c1ab184d098e6e98d0704c5418e129801518fd41867918b76a08f411c129505d8e4e0832131c26304b637241208ba51b823d240988b62a0a70e6c1514e1b8746187c70d504784b21e3c1338697065140e61e68fbc848301b481c8240a07715142e4503984b6390a819c2670541409e20183d89f13099c1514f5f84ce094a71ccd23141933f632d8cfc877700ec1dd4a4b847e3d7a468ce6714d10d8e05c83990a3a076c1f4836320660e0405c851d07d2410c0ed8ce9034909066e9824085db02e452542b58a3a0fa425a424184820bb446882b500d929060a48074947b052404942b5856a16f4084825b04c2098c7c48a3d07320e7c03a8beb02fe02e42f782530c2210242f281ed03d625241528cf10782093251ec2b504c6096c5208e39147a01d271cca41056a098412d8dc1147a04c47a48b7294830ad4131826100c602e40598dc100ea2904098802b1be62dcc06583211c7200227c4c26304c2409c29f80b917d60e647108c030a3a058c0ed81731f12291c30890469f132e0c2988bf49c0f19a42f14a3d8c220a9a15ac3fd1b923c6415a8c1091a301b451e85bd048235a408482ed11a1292e2048f8891a309845938b2b164217bc05c861111a128f612082ed1b922c9c59585f11a65090651e82411b9202e46e99038947b01b412082ed016602e46e98a4b1b92381a120c24100da096c81d8bbd1ba6417413182611cce28f281dc06d04820bb481d824b04c6096c82981811c5e01d282cc3e307be10ca58fc47114a50ad62f98eb68483090415a826104c6417458f4d878a2e10da15ad0590c420ad412583c500c210dc0e882a8856b416431084091d7e090417682b51b0e41761cc905b84ce416a6c3cb1f03022cc42a2869d09fa18d62e483d709210ad62048d8720ba348c690855f056a15142e483d3076601bc0a78b3c856b)))) (q (q (ReplayFast.packedGroup 6 0x408245ac8b51a7e2fd245ac41312160e9c6a88c8b16710d5e1ab8263181d22a62f685f3199630421abc90b0c0a4274135869b1cf61814209890b137226dc71e87b5115222e432983e719521d7c348848516ee300c3688c111fd60d5c38a88b49cf71814485825b1c7a17643298e7a9c1f1464707453d991617b4301860117fa2ce460844858906121420986e30c0233dc2eb85e10d7214f27d4ce93148d134e26989c29ee32ff46458c209a730a2c7c34c8b9ee22aec69c8c8b164e100c60483fd17fa0fdc4858611085e143c63a4d519aa2300a7b8c90b19162c9c1fe8bfd1a723da60588fbc9a73322c593840117ea0ff45fe83c11cce291a645cc8b008234e460483fb17fa3d6605284389a73322c0208f59175a34e46018ddb1f8a2aea7accddf19153cde7e58b769a73322c1fb83a712163542645cbf507f22ff43088bf507f22ff41ff8c0907ee242c6458bad0146145c21a4c8b97ea3da460183f917fa242c7ac8abb0132322c1e683ff181234e479b8b769eb33d647b4c3f917fa0ffc60483f7014a23327accddb18053d2e26a85e68a6f143c23d89a30969087e10f85370add3d1604e81809e671c1c7fb4f2d9906179a31dc63b0c5a110a54acac5026a2a5276ec2ef05ba041205dc3e902ae0ad425886550a6205cc05d8db29daf102c6d644cd899a13241f34e7787de39da760c3ed0ecd3ae60568eb29b9b056c6e64e8784d23aba6c4c02b1b111a0632786809cc317c475c8ec09ca737741e54e2d82a6073a6ebc15f1e89343e1f7875e82db045c0b649b58a06343c610411d82b2047215dc2bb05723b72171c3f11afd047617182e705720af408e8dd7136938ae231841c9b770aec15c826b04ad0bfe71b8375042a0bfc06ec0dd1b75379e2fa85889bcb0aec15c82569bb3096c0374d0b8516342a5f2c0c117c936be03981709b0715347304b1f963e29426b6c1471df12e261338b8891d715344754cf3832e023a65ec3091f5131ae0cb809098c73a4c56d4c3d890e065c08f4c1b84fe05647434bef829a3be2068c54501a12e26240815d1dad2df6135825496f704dc6fd4b358c3a0aaa103c20706c92b0e1ed8e76903b20540fc881c938310544e04a3d87560f742ec8fdf0bad0d1e1a38171023d27a628184e915550b2e165805e93cf04c45be49e589e637924d6c1452111268e35986c51ad9265e2fa8dae84db0a0413640e381c6067a136c61b04d91ade2f6841e869f1adc7b84347824a047c1a3834f0555265628189ac8a0b141462b48bba1322c540a18b308d9333cc0a2812b14450d8e0a4813114390326064806c83d308fc01181e91bb2292a1afc4fd132d08ce339850b08d906ce111858c819303246e082631e4e098c09881271c4204f45eb8b710902096c76b40c99b8208cc0d982631c42052445d80c900ea0bb461740c9830206cc059825b0ae203240c081b31c4202cc2b8826302120d7c6028543123d0d7e093825b073206cc1198131117602cc1318995170614741b18d1f03b61b2407f817305a20d7c29883211711265612d90a2917702cc12d8995147a0e8c45d499581660e6445d499399fa082a45dceb70bda0a9a0d9cdc1046622ec1318e67036522ee6e082631cce429c0988a2711760bb453548bb84c60ff476d8e2f14ea1e8453c423d8bea024a119c2632142423a0f8c23d04660bca0d9c13d147104360ba8de7021906662af8cbc830301b445d899303e206cc02681991c4231640c08a6f132a341c5ea4995816e35ac22288c107823d2a0c0ce21005606046ba840317aa35ac632419987fa388472a8c2d03323c0c5ea41999c420ff40c08a6f0166096c5f741819c4227940cc8180917707c402688ba932718140d948d19dbe030481081731eb2034a45dce2116a11d2e1e089a283e31d2c0f881b3009a01b445d88d107de096c83f8dc1027a05240988bb91b062dba45dc8bb11a3181410788d11caa01d46b58b831866115460d48d19b8218141078149024e0ff41f78edb147a30cc35f8e688e9701340d981f10e96399c6838a36917717b430e8eb71a0e2f323a5c74b11a2187405c8d9104d637045bd814914a91d2e6e08149210a399c52a45bf80760f042df41f1809a07c46838b18841f058c1cc82810d960d9479982071e5907c602681b303e22d2430e8d91041d07c602681f1041f395459a41f1809a06cc1f786cb02c633a425c8b56836701341318b5d0366388463541b384c606cc631826305da341c5f041b384c606cc53b8eb70bda3c6c5f0806d04b607c41318e55187107c60598bee83670ff44f489e700da06063a58dc0809b06cc0268181016e0f146464181809a06cc0c081f1117601b4710820f1a0e2f22107c3fd1e06083c710825b175609745da8dc11e923fb245dc181036601b44ca861704b642146138a3d09ca1afc49641f1836601340c0806d213602cc125861704b60aac1d18e55147a01d20c0c04d036606040f88d070ef3388458a41f1849602cc84d90ab1c5506060d9904b132606cc02680cb8166394a05dc0c7088d018e07c88de809b01340d98617030202ec7108063212e3704093813d1f5a04c451982810ef2288a031ce210366185c031802b1aea01b412d8dc1117605242a78e371be6088c065800903e22f9c74d8baa9177425c0d940bb80da06040d9804d07d6185c73388bb1b82) (q (ReplayFast.packedGroup 6 0x272e2a185451871255628b8ec08357145405140e1813a2bf2051c0e10146027459940a3814601d475b80a300ea272c0d58ac70be217d461a809312aa30ac529ce631ced2556051807501c202744aa49cb83562b1c7a280e0939300ec6474955851a2cca0d5c0a300ea06ac61a80e1013a2ccc1fe8f191866107c054860b049617cc15486371e362eda0d5c0e100420fcc0d580a300ea255478d8b3292cf39dc04949559ace03820d5ce57176d03860708abb166606ac04b8ac6919f15246c146b38a02024a0d5c955035630d41f780a300ea01b412d89671cee024c35985d90bda34ca359cabb1666105c0d58c3507de01b412d89cb1392194c3598d5307ce233c6d34967835630d41f7806d04b606ac71e8c34835706ac56380e112ce02b45db496792ce2ccc6bb8a5292cf06ac563809701c106ae0368261164d0386070896716662fa461a80a300ea0ff41318ac707e206aa5f4c0a300ea0ff45f4496797ea0fbc1f98c2b158e01b412d80ed12cd2fd661a89bd04c62b1a5f5cdd1007a182c1be906e97d30fbc0d5cecd185503860708c3314a606ac5f58b331e7a2fa25f5cc3317d62fa66f08be8976737440208bb297d7405465b40e194a606ac5f5825b014601d47228bf5166601341468d77158e30ac0708bb697eb185c755859305492fae6d081ab175b30540078e649577399c52941ab94a6028c03a8c35157617b42f981ab012524e620b89388357098c56381ab16fe26f45994b7fa07a38da0d5c0a300ea272c4e483a3176e2ddc59983fd0056020c0d58df296ef37446f18ea8964f374c5f44abb814601d469f841f18320ff46ee8b32948f02ac1e2843293730f14653404981f601224dbc0ab1fb909be1378f5692cf376c5db40a381462b1c4b2c269194a094a051c0a312ab388461540a381460bb45db49399ba2005400b83e7011e1a6412c46d7877e351a05dc61d0191028e0518fcb16fd028e0518bb701762ccc7e489388177028c5db80bb14a61b5c49ccd07158d02ee05d8c19005e028c6ba8bb68daf02ac6da40bb87d20e9c2408f6e814702ec52980a31cce2cca051c40b01461b5a05dcb831be23064599851d090202ea49ac3f91d99242e1338f4882ff1a74353817e91b7383462648d7888a0424066894091ab027406448d3801a004c02e48b5802a003c02e48a9836224cc3bac1b10ee914de4548933036214da454c6f70dfe1bc449c47758e16259a0d8c7110df606c229bc6f70dde24d20d8c70712c9033678b853f0a862af204dc4f30361025629b8bfd0eea2aec04d840b164e03345d680af012a300c6db851d116a291a04ac53717fa1dd455d80cd175a026c2028bf508162c9c1f18095181223545bb81531eda003408f843982e614c2066c53717fa026c2058b27080a2fd40178095137e302204dc09b175a1dd455d853717fa02546048ef1180603345bb815b0ea6291c07a84391be62c9a21cc775157614dc7e48bfc819b026c7e58bac81371dd455d853717fa02bc0668b270136300c697800b0871026e3ba8abb01362ddc04a8c0909ce4082066c8a917ea00bc3ba8abb012a302448588d3180623545bb80cd1b62291a46ac17d1dbd234e29b8bfd0eea2aec4548bf5005e02bc6458db702c2147401c8a46915314dc5fe88a90782291c4698e67164d234e3ba8abb0a6e2ff40578ddc915314dc5fe8775157602bc6af844511811dd663a8775164e22a45238095181238cc5bb907b02ae01b472a825b20ae2faa454c53717fa41ec5c188a917e922d601580951812322c01c8e3302ae2dda454c775164e025422a8c088eeb370445a8dc10296300c29b8bfd0816028c36b8ed08a7b11442738c308a6f025425c8c0887131afc74240cd82a60332187c14d205509460508e16812b0c3c04a8b27014202745d68a471aea0254593830f0142025c5d68abb082a00a4048819720c102561878095157602a40568a471aee2eb204ac0810192242c4dc89b704a20254601853715760e240b088a919d10e2629e8bad0eea0e240ad8b771d1a3b2452348cf8a6a094a1c4c90b137226dc1c488a98d661b146a9875e87132eb44858e69071201fc01080f702020f3c46d438997d62eb46088389061e242c14a87e90ebd1dd629e813f17d514f6485828b1a0200443af4537812a300c6e0907b024e242c0a48ce90d962faa04ac251012a388455d409597fa0c3c7b88bad012a029c5938a470a6e2ddc29e815f204240fc280839d182114f629b8277082614f44aa82548a6f121c0c38153023e00340f9425184a22aec18780ab148e02bc5d680991aee2c9a128cdc1024e3bfc203890b137226dc29b4035806a09421abc1590ee90c3e485830f024e0d5c60188a9157601e4759800d17d604cc09f8b77175a22e60c38db291530c3c45488b5827a2eb2454c35718060c3c093851302922fac1cc8ed303b50d5e1878def024e242c03e827f029a2faa187c41312160d5c55d88a917fa33ec3088c111d82233428b8c03175a22d460788b90d3a2fac369838911a622fc66888d50dee235c37484cb061e233c23288a69173242c13f807d02b23cda45ace8d1f5122a61ab8abb0826242c4dc89b71152303c60a82830c0a004471e807d0bb21d7c34883e70ca6300c24288b90da122a620988a9082622d48328c109673183c2f348b982be05645d68b770a06) (ReplayFast.packedGroup 6 0x2c2266cccd904a6005473f8e6715f5328e1f58ca28ba317441f348cf87c6233a67bc6c104ea33da769c3f91da317d420f4e858cb22102356c6ad0d72354a705c26b1f2d32be6d08caf04d62c6a6d0c01d04a534261ee8f968d6b1ad43638d52995f098c1348a7c99570534353849707ae17125b2c4710d3a16ca34cc277082e094c12a8015003a024434c8b64994b030423b8e0a97d7028480e81830026022233ec3eb0c0619f25b8cfc309210dee238837a932708fc6d088b51326017a5b7c0a916db092c134907496d307c41544b678db2179a561c26b158634225b2c3f307cd2d8e6c584e51f8d2be6203848307cd2a466e0813100f918561f586150a9a3a142ec4a1b9c422f62288c657059d086e288821a933f0fac65742ff8c06179a03ec07d05fe286c4cf8f451521267e17f8a1b00fa2dbc125802101523d9c5b3809d15f23bbc2af860b08aa2db44cec4130bc901f603e8b63152101f603e8b6905fe286c04e8af907fa3a3478c8b7081cb039408140dd86ea037217fcb6315220bfc4de8af8924b105c5f542ff80fa2da4015892500fa2da44ce899f07fa00ac02582ff01052d8e0368dc11fda2d946e98b6296cb098412e8b7116ca2dae3028d9080fb01f45b8826312ca2a4203ec07d016e286c0588a91191e2be46e98ec116c501f66528c8f081218741f58d1b09ca0604548828300fa1764093869b095612645b54ca5991e2be4204861d07d6329450d80b71d1a352468d8a9116ce3b245b5850f08aa2db2652cc8f15f2374c79e8b62991f102430e83eb191e02946558ddd19493b262478fed1b813b060408ebd9e7a0602759c5011e553aa61e78f209d0b1ad431e4e7b882618046654daf811a00f4152837d03e10dee032902686930dec3978349074912a62548fd28ca30c4433f42c58c920cf41624459839236ba168c65106160b4221ec43d08b1308e1a88c2292430f5c4904e0f8746383a734c4a70885129625284429caf02c4760495b81623ba24a8c95108ca256a729c0b71f791d9e28b87669c67060c6fb4cab814a32aa49ec3c5016a361a454c537115224f25fec3e917f9375e0578dd68773010420883b88aef15dc6074e0d86ba077a6f8c69f0b9537be0958b9a9bd7109c2944dbf86fe1baa6d9cfed19ca2a640948aa899cb050467249ad804201da09cc9ad0271368611f8da09b3f367c5cc4da78be610926d0c0231b02017218ec3710639198626083790cc1007e3f5801e9b1f0fcc2e94d83827e2f4a6b3c01904b135960a680749aa32e5c3398b9a9a8f0f6c1ef84de99d73d1457a4ce983022a3a54ac09d1e8a2a2a4f3cceb152a052c4f34a9599d62a5263ec05318f9160e29d858319d134e6131803899d705240998cea9a5f007412c45838b0615fc4074ce99022225c2c0888c983b051c12f86a71839334622887c299871a4c75e4cb381ee11b20a2c503028a34420fec543045207f2599c4011665329e0c08ac8994b378c7558f09011e179c64285d28cfb19f4661864b0ba5323e052840b1a35322e1f882831c823dd225fc3fd0a623ab425f841c98eb0e0c2f1430780ea0c1c346826315810c1e1318ac88407080c1834c73894a111261cc6430afe19d261ac6211e691d6e708875b08ae10fc092421b87de11ec35f821a89e3114427884689867180c75848d1826a2342618cd651b1e022a617cc09012530ae1d383cc982b160460746398c7218cc2464be19ff630545f04c1da0760f5c24a4c19899e067a5cec17902ea2e725f6cbed0ce9305629f8543175d16662cc8cf098231b6c2fd87850f51303e0fc809498131454760410d87fa0432083c12b11cd038e08380e283b304140ec4c0389fe23a204dc17901352ff62878407085d2eee1f58bba8f070e0c12c477d8efa1e0a5f6cf0d0bf51dbe3858331071a1dbc7d549378b0607e47994307860e3e7a499c2031f1906c629b8933036224da5f4c5450129291e1f68a468a6f1b6429b438987de0e225ddc40919652ede2818f1092ab02bc4aa4b8187da3da25bfc0a51dad2cde1f98d38919b101c4664acb8c363cc255dc19118e511061808dea81d703ac220406b80ce01aa52bc40707cd273e05a89b8939b0304811453d87fe14f201ccb7f14ae27344e78b81159600e403a8f4317da03e46ee8b3700562aec027822918712e064e68ddd01912dfe01c8b7f00e9273e01c8075139e295c5bfc09d0192327456549cf808e273401c8075139e032456583ed157640e24e7cc1d13aa028c4e68d9b031e2eea4e6c0391e51272e27d84928d67060c0508d64807300e45658dc100722b2c7938b8114ae00e456580c9139e27340508777187237745968c1c807310645c08bfd177602b44e789cd17d22edc5f68039166e1ddc60189cb1ec100e61fe8be9083e17b45c08a5700560ff42728bfd177602b401c8b7f02c20e8c3598c2e98071ddc7294bfd8a122fa66138be897eb054c1614b8197022b2c04e8b3717ea2eec6db828d185d2fd604e8f1b166d2e0684f809d166e2fd40518dc11c5e04c404987a117012fd604e8fb317763f446178db701922b2a5f4c9bd166d2ede0128dbf015a30bc7148501024e024c0a983a311a22e02599c02f0dc6104c70c85e0964f0ff476d4ac787fe3b6a55dc62107da02c48348c1d005a2aec5dd89551bd2028a55dc62107da02c48348d9b1839))) (q (q (ReplayFast.packedGroup 6 0x10c45758057156213fc50c8b2b90ce214c21487c0943310c422247eb8fe21fac21487ae931b398c4cb843115d6015c1d38ad915623e845714431932e398c50c843102ba262e54f80571f962ac2218c9971cc628641d583a9131a262c1a783dd07ca12d41d38ad900ae2cac287845708612cae5588a639e262b8a218c3a7132e2b64287843115e128667318a188af715e42bd88109433265c50c801714c63d645474a639656298c2f683e11f152e1e501802d132e015c6ba8ab094c728644cb805714c62e1c3e58295016e212c7318ab1151e280c42e8429110206bc6f94b878c222862595c09304b6265c02b83a715b23cfc5e34a63814a2cac3e54a1984b6265c5c683a714322e1c56c4a1994320fe420f8a63012617b412d8997171a0f847ed8f8b151d2e6e32b8210971b265c02b806d1561298e12d806d14c52e1e79f80929657005c1f082990119298e02b8997074e2ac456c809d1b36280a50cc25b132e2b8c04980571e7e2f424ebcc5d1de2318240cc65d05a5205622288408667222c405858511190cbe02b83a7178e0f941f084bf16c62f7a196c32d10320ccc415432d865e0cb440a4997803a38fa034c4651085015e034899700ae02b40508ae315262a3a034c997074e01a404080b30302275c5318f3d1ba62fda4ebc069010203241f086051f1501a66e98069132e0e9c05980a1143233a45a185dd1655265e1ee80111c9a265c4eb8057002e39fc0648fe907c218141d58011002e0e9c72f8cf10bc9265e00b89971ba22a3a4cbca93132d275e1ee80111c9a15c44eb818107c20e9c5478ad91dde157c6904ac986021fca549c3a715b20f941f084bf16c62bc24ebc01707c202324cbc057074e265c2b883c70f7d265e1d38057188e265c57183a9002e3d140c083c91d32405c630499787ba0044726405b874e0f243df405780ae0e9c02d8853079a265c25785a9017240d24cbc99700b610a4429499780b61f02218c45110aa10a43e141b58266329202dc1b500b62e1c093801d1f6a01ba0dac011015e34b4222405b970e015c5018127088a055c54f80c11d11015e0da851d088a0ea41d381b50a2e115c02b801100b63db456c901b15e1016e1d483a7036a145c22b80b50022005c0e2886500b601643eb844b08ca21b20dac1b5016a0f741f08431078a2614257c867095e21b24c2c011002e3de2257c3a9074e119c23087d71e3e21920dac445016a0f741f08431078a10d402b8db7036a3efc3018af507560ea41d38af719aa14fc43e888d08ce11843ee8f1f10e906d657a898d1a9a0f941ee83ab07c212bc4d18af70a7e21a4329855480af015c05a8189888a1f0202bc057016a00441d4801707c214746af8ebf130a02ec0458e99031206d402c844b1525261602b84ad0a3a00747da83e507ba392a02bc057170e2b2202bc985132e024c00d805713ae2e1c1d483a708ae052c634901b189d2e1e1f283a9088a111c32a82b495930f941ee8f84932f05244c2c0b50f5d154e3f48839066e213a2a7c03b2105098604a826104be2b22190c32104ea3b5217fc40905fd152e1f5827d0c3a176229cc54b0aa6153c29c85d8857b0af40638f4e8b6711c42d9498187f6265a467c98520162602412c825027e233a394c4090bcd19463948650966b06044ff456f85d215bc2f245b5849616d2565c4130bcd2b164f9826314911b3e347864b0e2e1b3a413c2fd1872339c3be48259f9e233c0a68aa885bf1a4c36a42dd85b60b7416c82e105be3942184c8270e0e2092121c2430046017c45a83090415233e467813d02822b12467cfcf15451fce7fa82308fcf1c2c1c6442d885a109403a455d895a15721c0c1150702308a101c35904051df61b4838c8bf73d543be85fa82a303840a8403f807e02423f2c7e50fce07e43f9462f9ace048a290c4270b3e0f1a278c5ff0bc109b609e809a843714fc5f4420f84b23d7c640862e840f233c6e5413189722892070cb8d026203841b18207027a01f45b58241144d03860a4805701c201d4103813d026201f41208b910c0a083a070c13d026201f41038149013a235413680e107fa0604721821a84db3f8410785ed0c3612e46998ba0843712e469980a30436024a103c14b0262081c5cb813d00fa01a44f38b8d1446015c5c5809d0166092c2784207824e04c40a5813d00fa01a44f38b8d1446015c5c585210be217d45cc8b9b01660e6456582810d82081c136452182962e340988a2300ae2e2c09e807d1e1e2e5469b8eb7160513c658180c904da38bc5cd4057971a04f4098807d029601a40938ed713ce288c05a809d073213c40ef852100ae03241408b348a4302d4308843689e3052c76b8131027a01f40348b8d144602d42908517172a13c46cf89e704ce2ef2278cb9b078a0f046a884f1170d367e7bd8d51118d336633984f0971b399c09e813100fa33646cf9041171a377c5c24b8d9b3e33640989041027a01f452789d51719367e6cf8ed7827a04c4176807c9d37090401c4d9f829633640988b8b0c2201a44f3813d026201f40a58cd9171609045cc82811d36088c6b74cd9827a04c403e814b00d2049c66c89e71b3e0a041cc80ed207e2c0a6cfccd9029601a41318d9e9c873c642fa803914a6024a66cc06d027a04c403e814904b603e466c82611c8600e40768df315f9390e7338e431f82) (ReplayFast.packedGroup 6 0x6dc1c284cf05ea06f42ef860b0c0a37445c681a50c4e0c2450c855501b60dbc10c884705ae1dfc7624151819e148401a8705108a042c3e9815100d30c4c06788510706132c034410b806a148438280cf108a0c4c42881a7003a06e40e28b8d02163d7c6404151834e042c0e487bc8217006c1f28125019e1fe441c868b0fd2154c18e810b0eca1d240a8848f102906fe01a87050b3a049c1f2801b037e074c0e8811f0f621f443d68337068a1eea19bc0350e061f2c158868b066e0dc418e876318f2177c3e482190f6d16762ce81cb03a61eba2cec01d0022005c00d87f1038e3e021a2c34519011486067884d006a16b42908996868b00741a282528a43074c3e643138626033c01a859d0dde213436c85210b062f7a2d6c29f0f99167618980cf109e00d436c852117be0a7c3e7457787521e7a290c6f70de22272189c035062614ec43786f110d50c4e189850f8d0a12de29d885286271b640678035109e3294378884b04572fdc41f40cf806a0e1c06786d90dea32945a1850f17ee2182067c387006a033c45084b713be2274290888f045615d4189422b819e228401a84b716560e1c44e82fd0a42223c4f089df084e0ea41d3857706121e043a883c710de16b43cf8811106e07e4115457793be177c1848fa71431148601a8387096e278425b803516560e1c4ef83a70a4112de0678035096e165444288610b46040a25bc0cf006a223c25b888510c2040c22585710b2e204c106889505f2085c41b81f90cc514ee1d48be2896f033c25b85a910c112de06788a10bbe22546708861089620dc447801d0022204c108857686d316a47df40cf819e0da429d84b710a60f840818bf70b2e179229dc0350e1a2e1c4428ccf0b9e14ec43e85958b2a16722e7c035110a16a442b453b8a76202400e801119c2177c10888310aee21fa25bc3a90c9e12dc3fb84428b3b33b42ce8a3c8b2b173c44b44b78752129c5f4438b87560e9c42d859510090da601a8707070e277c1b4881f05321f321b4c01d1f690c4e2ef8a1885eb0e147dc4103874e0f1c61584291309033e067820d006a1c1c081886d07520b1632e84488207049c1f283dd07523152067c341024e00d4383838707ca0f741d583a9074e1c2c25a84b71132277c5a18835171a0abc17a80cf1526039c43c84470cca1964446830906d20e2c40885950626286410c81030e8e1d843ab8781058a150c36e410381b6037c08181b90ff90e2e1b4866505ea0abc0fc8215058a1d5c3ac87470ed6036c06f838b0ffa069c1c28c188e1700d4386870b195e1114435886717ee214a657c707088a21b2417c82f019e1f5a652cb8710a2213c379884498c31c4c42886fd1095317616c906a91330f941ee83a917c612da442cc5d11321c544424c5d8e161c344404c23984636525c6c3e50036048c5c6811e96872d0c38386fb114131563cf84b6987319a43478d4d1aa5307e32a83a90885225e1d5864d0b3a1552389cc1f0e2a1bfc44340bb8e2602ec44047138e2a1c4c44b4c239846221c37d888298471c4c380889e983f226c380888097ef0e9c2d48427078d22261d483a711112fa632784428fef00d41f283dd07521fdc25b87070fea2f8e327844697bf225c44d86ef11312f1e37c8896977b19542234b9b803a00443298b9a86ab0d5465c4ba187c218c25c6c4cf0705160e14b8da08667160c19948339cbe3fa240ec3a707910b562d487be8463011c1e4422d84620b5411641f5903a07d40fb8832970f2e1c450870111092e1e38686f5110d2cae595889d0e262212252c65509492d0e44f86f511392cae383870d11052a4e3f087070fa5222626584568afb224c2bf88888af715ec2be889694c719a43478d52858b0bd41624821874e01541e5430986122082408c811102528f61d5801d00223b1c407c64d0ab115f62be880e8cff0b64316867e9433286444a481190061c1c4084a1991261c1c42449e1907e217c3838860886310c444d88970df6212a4efc32f1132225c383884a932f265c44188850e0622024cbc99711321c3c44e49978e121c1444b473390ae2184384885c886310c437f8711113d143e28786ff0e162282287c89b0dea2262218c8510dee2132197c32f109e1c0c426432f8e221c2c44e40bb8e22220a02bceb51b8e166c2f24035865e02ec01a805708620074732443194f2366c5f1432f84c6265c05d8035170d02ee4cb83a715b202ec1318c5481770e9c4cb8ad900ae2f1c4f089df07ba0eac1f080bb1b3a376c62740bb8862342201ac3a7006a02745a18057178e02ec78d8c4681770e9c01a899715b210c405d403580ae00d4197850f17a10cbe02b809d1e260cbc6574035806a265c1d58011002e0e9c60f80b719d61efc21389850f961f342c285790f6633c43e440bb816e005c0088c1f013a0f7400e80bb019228f42ec823f0e660aaa01ac035016e40d404e80ba931b118442a498b8faa119c42f450f9a0e00d64cb80351315027e00e8011002e006c7c04035932e00d4547898d08aa2bc404f850f15262b8a04fc997006a2a3c22a8af107ca0f846c54035932e015c5588035013e298a01ac99707520e9c01a8af108ae33424c6c997131a0274547498d932e015c5588aeb09fe263405b8c2715c526364c684451655263602b801d0022005c00d852b1f0110c64c68e63132e)) (q (ReplayFast.packedGroup 6 0x1c8c430886308821e443d28cff10450a764028151053a218414fc33710a50a761c3866f10ba0eac1d4869b08821cec3cd8745045620ec66d865910a505460a8880507160c0442f829d0e6e1cac390883f10c2218c344829f0b420bdc17a429d82a22014180885f1a9a00d40348861053a20fc37d886314c6195442943018e62333a17bc0690dda19041d583a90f4e1e3442986590886335424785bd0d510bd61b6868900d21bb436d429f86da1a2417e80690dda21643d1836682a312dc42f8301003a004400b801b02a20a7c43080690e6e1c8441f886305ea007c42983a90cb239a217ac36d0d1201a4376864107560d041c6876d0ed61e543c686750d5615c442985bd19a90a7e02d8d4d0e56194c01a8a6310c61bec14f883e82a312dc42f885910a6054419b886082a30c0400e8011002e006c03486ed0e6e1c847d2883f10c61e6c49b836d0e8a20b41c681510682007a02dc7c1068a016a147c57107560e9c3168653051e0bda16cc64b14c60b647bf41898abe178203cc2b70cae18f202dc0790f7a062402d82f5095a1f0217ac18900b60f941ee87af0962195418980350d861abc1ba87b90676353417a43a58672205a1bac05b03121abc35d86c307560ea415b863d06e30b84288436f8432307c11743698f2e3e4c3b4425785be095a05dc0bb108a2134387884a86270c4c3e2420d841a1c4c422433587560ea435883350c790d9e32185750ce90d86333866918450c4e03c87bd00b61c0461c87d085eb007400d8011002e3e0402d83e507560ea41f08a630c7a1f4469482f50145072e4f387ec80f30f74008831300f2016c1d583a907c2072c39683a3073635343e087af0caa0cd46d2863c866b0f9400d86930d5e048c6c641cb80b635343e0865514c61f440e583350f890d4e1a986fd0dee220a1a9cbc711010d2e3258a62868b016c19bc3a909490cd602d83a9094a1f02197c655065d0cc632a8a628627016c1d487c10caa0c4a197c3a9062712b422442f787560ea417b83330cd60b5c3298cdc85ab1bdc3878886839700d402d86f90dfa1f343e582d503950bd618982f4863b0e9c3098619078d0c4e25d84bd042a1f0a184c86f0b8621aa17bc57b101a22442c2889285eb13043d842d787c2179a147ccf1051d0b1633386690e750ac651c8a71055f3bc453a4293911a1f742328874851f0a3c448857511150a3e2be85730af2223202ec5a500b908be3eb886508c6219a116c21903ef08b40fb887308ce21e2116c7db0fc211843ec421987ca0ea41f083a708ae116c07784de842b0ea41d380ef08bd081618182fb109907de23284631105033e0678069109d01761ee83ab042e193410285d90aa9016e02e87cf042a092c02d857100d207dc3e586ed07ba0f8420c84330b4e166c3e387c90bf61eda10ac05d074e0eac67881f703f30f842f241f7803a0a4a02ec011002e0e9c3d987cf00d201743e681f70f96187c311883283ef161410a822f008e016c2c28641060201a4376841917d9017603486ed051e15c430f87cb00ba016c20c90350e6a1c7c3de82190fa101762b887b30022005c023805d0b46165c3e387c90c8e170c11681f703f21ed43dc82af03de3e32157c35306961ef43dd82f906ce1dba116c74d04590a3e0088017074e20cc34187b90f660f7400e8011002e0f841d386230f9610cc1e680590aae19343e382111829085610a87b6845f0c04117874f088108ae17c836706621f9a10cc68906da304210bc3ab101d08362728c6083f70ea457c41f58c1e383a0dfc6ff037d07a6379866083a3102461941cb8c961942034c69b00d107161ef8484837f17b43ba41a5828226d206dc26503d1027e1d583a70b3101a604f803500d2036c4cb829f003a004400b801b0f9a1c147c040db834a036c1d384270c160f1a0d2c1bf01b600d438183a7034a0f2421487ca834b00d40df8703034a1f7c06d80530f9506960df8035062601a40d288890e0621da0dfc0690f9a027c0dec01d0379036e03480db10bd06f614a825281b700d406d870310b9069644f87031135036e0d2809e80d3027c06d806917ee069614f87be80d3027c1888069034a2e841d241a5803a3d7a081c1f5101620040fd87fe81bf338c2f240db813e0c44340803501b6143c04fc0cf01be027c06f80cf034a20ac324822b109620fc081844b0b4615c42cb8803108e21240fc82170b8614b206fc035019e01a44ef884d0e0a211406f8deb13c106e60be807c81bf033c01a884d0e0a21140d2882b05ee0abc18988510996133c42187f901be20e419a81b881bf037c067884d0cbe00d44ef831310a20eac1d48cdb0bbe0c2450c837504320b5c3bf8ec51d0a211a0dcc0cf006a21343828845037241e442041b98632033c01a884d0e0a21140d2832f13be0d8421687bc834b033c2bb884082a30ea425382c4813f211401a8709109621041b4883e80d3027c06780690a76210204fc069013e072c29d81d1041a042e41787ec81b7219c384886a813f34bc01a83130b06027c1cc806907ca0074008801707c2006c1d38c810706061c2f28253023e0a5414781c3206a016439985970795027e44d8709110d01a601a806901b614843828313037e027a06dc29f03a6265a034c0350a421c1432f8313019e0eac00b89df10a2211408587d3060601a441c82b102a2) (ReplayFast.packedGroup 6 0x332092c0e710d1042e02d83a7002e10ac1e3801b00d2187c06740e781ce042c2cf80168247006c03480cf00b6005c21487428217005c073859103f1039e00d8069019e016c1d380e7042e005c085874308520f1a085c0e7002e042400d8069063a033a081c5851591039e00b80bb003601a4067805b07ba10a421587430c9a14e408540bb874e0f1c00b409f8752111a03cc87b113a11943f1405d8fbe170c3ee403580b610a40f4401f964e2bba00dc01b00b602ec00b8429051e006c02d80bb002e10a421583a9074e007c04f8a6305ce116c01a83c5124607da01ac3a9074e0b9c22d805b07ca0f7474a805303ed007e00d805b0176005c214801f065e12ba00fc01b0176005c01a805b0852007c38d821900ba07dc63e82e705e202c419a405d84321fac3fa84610fdd00d600d805b0176005c214801f0e3608640e681f6803f006c02d80bb002e10a4215803501ce30e400d80bb002e016c214828e80371a6c02d83e507ba007400883e1074e005c00f801b00d2017401a8c23041a0d8464b85a90b2a01e46a683cb19c20a641088103035e06f44d186b517ce074c03a410b8756168c2aa405d8036007c034805d013e02ee697807985721a4c14a405d802e017400b801b00b6014c392807880ff289c5388a39021a285a03cc01f045901761d3861f0795006e05d801b05c206b403c401b8176417400d83590406195c00882cd041222ca00dc017003e02ec02e810b0036004419b830507ba01fc32b83e5086200d409282cf05c201e434986af0246072a092c0bb0036017400b8011060a007c0858431006a0f7403f82b709ca1a6c1f283ab07520d3436186b102460a6c6d98dc1119d042e19b83050e562fdc14e803480bb017405d865709560d6c00e8257056e0dc435640bb802e0e9c1e4810b0956016c0e4801703d20f941f0801b074e011c02a83c7183e14ac29185710dda1cac3978727053e05ac22c89070592049469582b90d261ab46a980bb0c7e040c3eb886d100e08143f942c9802e016c02a810b095607241d383c70a561cac14f8459120e1cbc09384e50d360eac0b98381035e01d46a682c90ca6156c24c89c70d590b260d78907020630ec5d2429f87560ea41ae86c1120e02ec47f8d4d0d61042e00b81e918e6042a14ec87110da1bec420429b80b60e9c05983c8852b199c3258d5280bb017402d421598b62f3c7498a6a835f0cb441c83a5105102ee1d59024803f368402d8299042a007c0d7868f0aba02ec38b8719095d08560d780bb0e2e1c6410a828f8caa12ba10ac719003e1a3c1f283dd07521b5422384b0835f02ec38b87190cd2005c02d83ab07520e9c35886c30792014c31d87d710da119c43340bb803e1a3c1f283dd0176192c3678a630d9a0d7462e40bb806a005c02d82951a9a02ec02d8669075600741d483a7079202cc295834f09562e346cb401f835e0f7430b8d4d003e39ba0f4c05b074e014c1e441d38a022dc20e3d077156906be02d801d035e0a6412941bd812a016c1d3809d0152032455e8ab30d1a2ad20d7c6690d1e01e400b805b074e0f2c0298821035e35341988d531736007c1998095038e06f40e941c7803e19a434780791aa62e6c0d78333012a040c19886b90d8a1ad401a81c7105e1f920e3c05b00e611640b881c70175074e081825b00b620bc03687e500e62bca0dec21b10d106be32587170cfe298a0d6c01d0d2609620a8c1591a15039e1a9889f05aa226a04fc0bb0e8200d203cc3ab075201e202ec1c91f35007e3298a62802f017442b8069002e039c41f81ad10c61c041b68151006a0cac3928861013e0cfc19e87ab103620b43a28933003e201417c8390835b353438e834b019d039e42f898b10ae0e9c42980e71319054638080350e4a218404f87ab0e8a214c0a8838f034e06b40d787fb05921f520a8c2f905f620143ea85ab1ef9027e7a081e9097612f43fd821510a9005e02e885700d220fc42e8715006a005c39f87410c96218c1b6897107560ea46a686b10c7a1a1c34986af10760da44168f6306dd007e0d78f630fa9005e00b8d4d00d2017442b883f10ba1c5401a874312e20eac1d486df0c7a193c42940179a9a01a441f805d10ae217438a80350e2e217c17e801d0022005c00d8a630ca6195c1478859105a3a743cd8745013e20ec411882706d60cec3fd8381003d027e74e879b0e8a1e5a034c1bd00b501760a881d300ba027c02d806910be217443186f7006a0e1c14f873a813f054442e81d300ba217c14d809f0dda1c643918861107e190417e86750f361d1402d82911036208c19f877c85370eac1d385710af233c442d409f80b600d43888069853620fa02ec05d10c61c7c03482d910c101760e9831500ba21843938c9e80bb05440e9809f10ba216c272869b00d21bc4344805d0e6a216441f85c30c8e15cc1b68ebb0f4e1ea43c687850d561aa42fb83411a21074e0a8829d10be074c43080690e3e0b5a0e9c29d10be054442e805b003a1c9c01a82d910c61bfc41f81d306220d2412c429d900a054442e805b003a00443378585053a16dc42c82f510c20bdc01a87110dee20fc43181d306fe0d544168211181d0bde38c82d685eb21640a8885d0b0a1c0c22085c30f321e142fc429d853a054442e803500d21bdc43088630ca630e214ec15110ba201414e883f0e5e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b412d835506ce29ba1aac18106aa37021b3c36714e10dae592809d14890da6591809d14850d9e30b835886c302ec2ea4239882a08e4124803e86b7400c3bb435981422df47328015054e023404483991906060c745435597d603821a9c4b915110d3e00484bf07422bba1a6c6011c9d0d2e7668a8686930fc41a2ce411cd50d0605681531c510cfe0d28082867b02a43bd400980120eb4097833782a61702103c21f06450026789800907e20eb404181611d0d07960af85c083c726f450540678a06020a004c3ad025e374c49a820707f200244d389a91e322e5c3bb8b03097e08345ca4009926a081c00483f91e323534739806702f72d4404e8a6e80cf02b45b689730eee2842004c02f1b62081c1fc89351e320304056800914862db404a4009805e0fe478c8067001214c46488eef03ca078c0bd8c7b0eaa1582103c337126a334c5cc82071ce629c2103ccd3015a1dec1ef83db013a2d4c1038b6318cd0cde20c83ad015a111419b8f1d00423a3479d8b99180a00e419dc0c1129d0cde22280ad08323c740108e8d013a3cec01c81b5051a2c2219ac60507410cce0da88d107460e64049433189722d3a197c25f116d0cb62778c668647095464085e2863b082415c86d086271a9c0494311882a31aa184c60f0bd10c1610c8aec860329fc22a8ab885fb0864500415d8902057217dc50d09ee2bc20aec15d06410be6240822a85ef0fc417ac47b04550bc616080d885c30fc412b40858bfe021420b8da485b3143427b8c0c85af3c6c04142d5815209fc0ac89ac859f02745944125882608c409242cd88260a3c09242cb87e60a0c04b81d317650b2616080f701b10b161f98cb4835f3e84041412f9e26020a092c4131b4a32c411540cf828e04bc50e40839ba6020c09281af154a2e9c0678e611789033e0678125035e2a945d38605058a01b2041c1af010628bc0928f4515490b1612e8d9117610ae62098230819f04940d780ce856f01e455840118022174214fc0110951039600880e4853b00446e5429b8022133214ac0111c010a4e0088d14851f0044348425780221d7a118c0111ac508be0088ca8845700441f342118dc6148a0fbc01104ea33dc20b8dcb1f2a0954129832303da087c31e85eb090601520d7c1af04c6084201bc0371bd906be041821103ee08440d7821d042206bc1158f45013a0a0430287791a7e17d450d86c119063e2a116cbb717b108ae04186051b2241ca10ec6cb1cc634fc7e385ed09ca24b2108c125010627c404e8a7d07f2107c25f822a835f374c0d741f791aa28e20d7c125010606bc0fb822d042202747a2821d019108b672a8ba4835f27c4557809d14fa06bc1fc88251552107c77a822b8bda0e8455542279ea60b2a112c4b915550876718806d1a7e096c2fa89668433004468741af8022343c0d741f783ee086404e8d3f1b8217b445d84bf074238c40514219810608467188a2c83ef2e944d08baa824b04941f889bd010607dc6bf8a2e83ef0fc46bf8210824b07dc1fe81251d9a2f02092c1f7051a049210bc60f1a310496106812483ef26f458883f903ed0846503820d097e28d2106c3f90d6e0e82104c6011665081e0be8530840b105c0478dd1002a3c1412c803d0c1631dc2f3904705521a5c0cb8b771b7d080e6e880151ebe24e20fcc273127102162ff8417010a158c2f241f79d9a2c520f4c66b1c0d074e20b80970c16369449241cd8bea3ada0e5ceab037b087c73241af897e2aaa0d6c5351c7d049625f8bd282470604556403f9b9e00fa06ec47b1d4d012e0258e2b1d9d020e73981231782374c5d380dd178608a42a18c2501062a94131825d178a2dac5d8412381063884552410b829e084a067c0cf1549039e2f98d3c81bb020c552860b0ae2374c5d389b31a9a37240c08bc51d56158c04280cf9c422f02042c011082e0fbc1038e5c8107374c5d389b1135e26f458883fd005638dc6f98083010a089411380dc817708742c98cde813f004456140798c361afc1f7909c80d317d469d405d8c1e178c59c840f043d016e2408fd480ab004434a40359c4227ca00ec01107d2295a00dc5f109c1005e1ce87428023004402d801b00aa005a00dc01b00b60e9c00b84290791006e008810b003601a4067805b074e005c3a180550b5e0f32008c01b00d2033c008801d0cee042c01a809f00f2005c02d80bb00a60ea402e881d108210641d5873f19b615c4376886b0bfa1e243a2886f045620f205dc0690036042c06780790e7e004400e8677058a0ea41d38d4d1aa61b8422b805d045d027e00d80690022033c00e86770752111c4034079803601a4067801d0e3e0f84008810b1f22005a01ac05d006a049202ec011003601a4067801d0cee027a01ac01b02160c2200ec10b01ce006c03480cf002e1d0c39d803511120a4c085801b00d2033c39d80e7002e1d0c4448035003a01e402e85c31ff901e6085801101ce16c42af801b00d2033c3a184e500f202ec7e3810b0036048c1ee80e70ba629ac04e8eef169502ee085801b00d2033c3a184e502460f7407385d3074e3114530809d184e2d0203cc3a70216005c0918230803b042c00d8069019e1cec00b8743111200d403c401181ce042c00e8011075202ec091868304222f8c08580bb00b60f941ee80171d2a02ac05a80e70036174c0928be11a0e) (q (ReplayFast.packedGroup 6 0xc8c12a8c810bce3cb41f08fd8874335341d6834b075a027e1f786051cde35341d0826b0a9a152404f83e51f2d0f9e0c08a8487cb095410683e1998602ec1514361882e1e3c13a85e51f2a240c1b043dd857233bc72243ab848e1a621d3c28b186d0e9613b81f39c2a07ca0dcc17903710e862ff83e31e1617fc1f7822b0bca23ac71243919c6201d21c6cc9f05b63ad21bac5970f390d3e2ff85d90d36125a08fc14d1aad030e20b817316ce131a012c009004a31641a78a6506ea2d140618f3d17f1030e004802506ea2d14061827d1b82049c08f80e081870024012834f14ca31642de80c315b60e342ee8bf8871b334c6bb8bc8869f00940048e8d15b60eb4683834f17910e2e718890b00e906f60de85e4863b00bc0048f8b137e104c56e40259c4218141c680090722009456f8a691f160a0c12884131906073c62f869b024e2742012c009004a01d418e860500120e847c5814d074a0a0c0e78c8302a60e2a1d2c9f91e7a071a1d0c605001209f46698f8b029a104c6418add0d36274218ec60500120e841f982831c7a3e5c34d8653063a0e9c79783a5092e11c45e5402582a200941d4c15f039d00963028025074f00247c58413074a28c42ee8ba8874b35dc7788a6682a30a0430280091f160f6c2098c8319ee2b7434d85b315c50096140860500120e841f98025047605447cb812707171a6c1c543a193f235dc55343918c0a00247468f8b082603b21c7c90b16010e362de8e2101850e2e0048f8b092e104c4e2438797f2376c5d44381861a06de31c848d0c56156208bc0530f3903b622a8adc8187045c0618a8d00122d2c7a180b11ad2042448f40c38c0a06dc1f982830bae17643298e8d022e030c076855908120c2629985e4818706dc14180c286033bc468e8b47045e2c020dbc11715160c2453f81b70bba27b20dbca7f00122a141f5860308122a1c54583ad016e11140db854314fa232c6b58f01060106de0a084ed151208bc68e8a7a822f0dd420b8381014a18447ac808f00160e1c1f68c871dda10d413f81b702d6045c11543879eb200a404e8db114010e0600489bd15c10dfe7788aee86eb0eb40e5430984fa030a180c729061a0af4375421591f623e42bf88fc81db00245a48a0f0bba2c82061c009018603b45468f43169503b600480ed1e863a346698b45141e3a4c58940ed80122a140768e7313d903b62a5869b08122a1c71a80b714fa346c272900a8187002404e80ed06023d0c04b8d4d13c6378c06182148603105c5708987131202943088dae81db027400480ed191e353416589f918c62a9a0fbc3f3053a105c6f286992006094c0fb8f49002a087c3158627091a31fc26a85ea857b0ba473842519d262f32104cfb314e9047e777855f0a6205cc3028f8b0bc60f8c7248c830cd21a3c15e811e835f1e4c7a8413d95760e8c06e87711ff219ec4828567061100266e9800880971a8401c401f88ee407a004c04b001204f400f81af0d1a2af20d7c3ad0412020c6cd813d0012007c4f981af013a0c020d7c13d0012007c0d78219156d0826004813d003e094453f804b06ea17d455f8209097e2ae21bac009027a007c1288a7f035e2adc7878fb715710946004813d003e06bc55b804b075a0dd42f685f5157e3aac12880bb1c9d0dd609e8009003e06bc55b82191e1e2ae20d7c009027a007c1d68fd115720dd452781ae86eb002400f813d1fa22ae40258a7f04123b4c55f4371887e115a00fc04b0bba007a1b7c5f51a650dae578821915d5007e1fc8ecd003d0bf613a8f48803f0dac09e8009003e27ec2de82fd158e27f21b5c36b009615c41fc8419075a0f1c78980831d5a107423084630166231c4518f7d11810dae09e8009013a2a1c00f8d4d009615c41d6834a86d33ecc544401f827a002400f836b14020274198c28d1519007e09e804b00120dac5008ae9013a2a3469f85f515ee007c21c8770827b04f4596804a827b38841b4804b1a9a04f42b883ad06621814135834b04a6300410f899c86970fbc302826b1cde094c7cb8e770ca6087c0f6820c866304f41a583310c8a012a1b5c68d00950da65938331827a0da409e84b906d6086409e800901920274562413d9c4204f20c1c183166108766628d02827b012c20c83ad07f20dbc69f85ed0bea3704093813d01c20524041821d00da107412d80ed06620e8425f8f8b1a1a028c1ed8cf686632d543d08330843b12041c4821d01250dbe0258e6106db37040708149121600e2168c2d10e850d3e059818c86972354524420d84aa0b3463a412f814204ba0c6c60504d6094c12a82a7043e0e4c1d185e50bc6104c34b86ea8307242c581412f9bee39fc0c68de3082e060c00a820e81af030406b404b9ce6012c004812f13fe0d2c576800913fe083454a434b80122c9c54a412f875a012c097834b06da00244b48d4d041a0d3a1b6c00906da27f21acc26b06b10db600489691a9a12fc1a7c77713d90d2e1d6804b025e00241fc836d06de3b341a5834f01962ba21a7c36f06da08641fc841f0bda0d3a1a5c09d06960864546436f813a0dbc593800907f23bec1b3436f80120d4a1b6c0091a7e17cc1b680091a7e17cc7e384ef041a0d9a1b6c09d1c362a3a1b3ce1b15e10d568178eee80970fe41aa802d00950d561fc83ad06aa3c0c04143559e8a0fe4766818104c6) (ReplayFast.packedGroup 6 0x28420ffca6f055a0602002c4b901863b0406181ed007e010c11e82290a8632dc6128dc1000a00a412d825d03fe0afc1b781270c0a103c16982d71a322d5216bce7f13d635645ec81971bdd0b4e30280a318d2179c4e9839b12060d9214ec29d1e96356211ec40f0c0a06041568d590bce08f463242b79216028a0f6ce210185071626b83bc818700fc02180c313f607145438f3d056d071606181c5007e12ec0208e7f03da2aa20e2c0c3007e071415bce6d15cd0716061804313f62b9475589eb0abe379c1b540c39fa200fc0e280c30086103c30282ad0bce3564576823d89ae3aa2061c1c5007e010c0618041081e181473f8fd11ab2179c2b883cf1e42113426b8aab13d2401a061c03f0086030c73689fe818700fc0e28043018627f40208e7f13d627c450182398a063caa061c03f038a11c427483fb0c0a030c6ac41c5807e07147e88239051a348c54542398c0a3cf45448eb31a322a3a0e2c04301db0a344f6403f847a0b4c01281c5008629744ee84171a9a181475585e70abe03b462489eb0dd2313c6f38c4b0ace08e401f82b7062e0c8a076c4bb00da09740768c1685a7388411e42b785020e5a11ec1c5004a2b447e88ad3149e0cfa0e2c043004a06340e28a5d1d7a2cf20e2c0251c4206320aecddb177d05167e88aec82873ecc5694043813a010a065cadf0ce62b8a021c0430432032c02180bf881e01e603c831c80873a340218143017e051456d8f23171505160218ddb017e010c0a18d1d152d02fe0a180bf17f20e2c56d40bf8086050c06588f7017e376c56f40bf8086050c0a2815d017e370455a415d890e050c0938147064201d205fc1450976010c01285bd1afa11cc23a84ff093203dc17880be828b010c0a18145028e0bf403a41459b82010c0a18144817f13fc6b98fff196602fc22986730ce23a3c3b9414589da2b72021ce8d0286010c5538e211791050e74680cb0086050c0a2815d16d626ec0e28f2315f60b4c57e41c5961a01f45bd8b6b161d05760a280cb0286103c021829506d229f20a2c143043205140658143137608f47a28b6b02ba0adc09581c505b2309a15bcfb316e908f60a280cb028626ec47b804300fa08f404a8b6b00fa2dec5dc423d96d605745d28183826e37020aeca53047905160a182190196050c47b8043028a05747d98aec82bb010c06588f7028605141fe8fb3083e17d403c8af0828b2ab45558981056d050e0ae82d7067205146e081430256060a19cc2d702ba069454342d782ba010c3bc8a7c82bb3c6c0ae42d3828637ea0f6cfb315c905761fe80cb11ee010c0f6815d051a2f5420f86050bea2f6420e839b0d821b8c272873e82bb0a340ae8baa83db010c14684b917a505765da8e311551041e7e88aaa8197010c01280cb17e23a340128bbf16762b3c0f682191882041c5c2815d072107b60128acf03da2efa065ce8d019615c401282d31e8a2a0a169c04305ad0b1e7108c16854b143427b8c5283db376c61f40cb8c0a09ac12a8e65043e07b42f285e30826320c72483830d721562021c2c701960b4c6a6840f0c0a3694059826b04aa179c2f2831d1cca0a940e78c810ada061c00c8d931912010a11ec23d00d90cd60c58042847b0ff412e823d083d0c76302826b04aa0e0c2f342d381660b4a163c0b307320b1a169c3a3058f181413582a6854712e410c8ad2831b2a0c1468ad0819702cc065818c84931e2c3d38376839f0e4c15341c59bb239da0a8c413038a08aa07fc30d057a38ea05dc18113d900de23b89ca805b092c64d80611b8e0b1c07f8037191100966e98d4d075a00b41a58024813f322c04f402d805a0fcc1418f970c0a38f43298d4d0a920b3474683ad079202ec6c88b370752148c2228d0d127d02ee0a8802d07e60a0c7cb86051c7a194c6a68549059a02ec291800900ea3a341d683c905a61114080891b127e249c46f833912623e74233894282a300b41d681cf02a60c8a05dc02d07e60a0c7cb86051c7a194c6a68549075a39dc64583e4805b374c6a68605001202ec6c88281004a00b44c18151150a105c75585e70ace092400480bb005a054454283ad01d905460168009063a002401686051a9a02ec6c88025084e2a140a88ada841b0e2c1c3402d8176242c30280bb1b2200942b882811a9a0024151820d07ce105c755809d03d2179c2b382490c0a36441068ec900590a8e30280bb1b2200942b88d4d084e0602124c6e904720e5c01f40ed8c0a105c2f3828116fa0d84829838281770e8405d82a3001200946a680ed04922a12076c009004a03b418ecaa70c0a0c72076c0091a9a18142138a85066a03b2151c0bb00120a8c0128571074235341f3824984920c5e0cb826b20c50926302826b1cca07a412a801503d61e3c63f83831a6a092418b402d8012315c5328b4507fe00b470c8eaa854702ec106c081009a009205dcd4d075a0d2c00483ef0742120414e820d150a00bc12b8add017626fc553420d9a9a0eb41a583a1041a0fbc240829d001215c41f3420d80122904017820d07420fbc240822b07ee095c004807500de09745fd8901175108366a683ad06960e8405dcd4d075a12040ab8389018a0fbc302826b1c4639943178f970a9a15240f58325041a19ac05d82f3073e0a8a1d0c3ad07420c8c0124427882e36943bb43e199120182191c60504d6))) (q (q (ReplayFast.packedGroup 6 0xc063538545092e0f5c2e442fd82d638a2173c00915a10b96353824c844f089c494408788f205f404342d980763d6c1dd843d1ba90b5e02f88d319250b4e78a8952859b0ff41fd8a8885970a3454142c788ee3b820aac18702aa076a075c47b030e22e464c80eb09b5001e100800701a90ae61fd8f6a855b105c02085651ab20ef42f183851fe505de503817714090a4e0048a82808b0b9c172804505250a962a38cf51a8233f2151c40f1a2d0a7610d88c4852b13a427b8bd6806b13a401a42859c2230c20efc4651289005e28f8163073a005c3038f7d03bd09761608bf8802f147c361801684a3086c142424d89f6053424c423d8786272211cceb7169d03a6074822a839b1a840e6422d9fc640a20e5c48f039508561f185e4842313fc659401d88f60072102d003040904be6ef812e841b19f400242078a9218520ffc3ef1b3907f6011899283ef13ec68841ed831607720e6c14f0929071e31486330da106fe0418bbe836f0b1c56040258a4e230c01281b7037e14145e541bf89f213ac5e441b78a1a2edc27a8bd2804b00944eb8bd083631d0c108873a80d301a404941ad8076103c2ef8cc1077905761c2805482a319b475140c39f46135c2f340bf870a179a04fc6e30a321d02042c215010a16144884085922a1604489406982920534575404983022bd2021c537115206c40df8703127500fe6e08aea806b13dc51940059ba60012012c995045900160248b6b009200d4002809f007e009401a804314b62fc4621822900d238dc59d406983fa012601f8025006a276400283f3187e0124034828b166e3e0c0e38c470d3616cc6204069809200d401f8025187e276400283f300ea09dc0e38c4108e205341a74049806a00fc0128bf10086296c0028c43045201a414581f7167600fc0218025006a296c0158005075201245df4069806a001413b869902a2009401a803f167600d401f8025000a0fcc1178c410086296c015834502a626fc5df4035800a00d46a6815c806b39b4021803f006a299400283f3138611bc1418f97074a1a6c0938496806b00fc00283f31a9a0b2c01a8bf9164201a405f83a9045e2ea45f28b7280d300146a6803f006a2fe41f9840f05063e5c1478e3d1386030c1d28bfb036e054c7788ba8806b00146a682cb007e00d41d480691e7a094462c4035800a35341f9840f05063e5c1478e3d1386030c0db8035000901a601f800507e62d141808b12807f00fc0028069039a00946a6808504323a946458283010639dc15281ad184e07b2034c1cd00d200fa0fec3ab000907b66de8afe839b00146a6803f02bb0fcc207860505063e5c6d28d9d0ad6179201fc0051a9a00fc145815d07e6104c3028e3d1f2e1b1c18482cc8397140c51d41c787e6104c11584830bfe36941ee415d808600940e3815d14ba3f4452f41c7800a00fc59b802502ba071c6248c4f07f613d420e41c782ba001401f83a91d26020a0aec005007e02fe2078b37063900fe01f8d4d000a010c01280bf14ba030c021802514be13a42388079149902fe0028d4d017e030e1f9841304560ae430282831b4a030a095cfd1167d02fe012803f017e0014141812b18922cf47d98083015a3252095c03f02560c8c0ae41ad984e2cfa0aec00505060546302820704a504ae002803f1d2638b404140c382a2175c3c38fe4817f1a640024079829a124a036c3f3195901ae2819004807f00146a6840f0c0a36941f9828313863f9414785d70ca61b440a880351a4606da01ac3f30c0a0a0c2eb8d4d081e36944e18fe50ca606b44c84005800a00d455a802517e200fc4dd80e1007e0014012803517e22ad44dd806b16e501361c28eb4807f00d400281c6806b00fc2ff804d1b220014012803507222b3a026c005006a00fc0368025009a2b3a036c035000a009461f803f13b62764567877702b900fe0028043006a009452d8c4303963cf459d40359cda103c03c8005008600d44fc8adf15b600fc79e8a84807f010473f8e93154d00d60218005006a38845324035800a00d401f8f3d168a09ac12981e103fa0974765838f00e900fe0028181006b010473f8dc1041a3b245e4812b171500160128d4d000a00d401f806d156500d60028d4d0086009401a803f13ee01b6061806c810f044c001808680f3086403c4035800a073401a8025054500d62078df5006a001425d80be806b00d40e68005081e0c141148e37052a2a2201ac005008600d20e6c00500da3534061c085009901b601f800500d335341a5403f800a086405f4035881e18144dd83ef00820ab414e8e7f1ab2179c1c2819f01de3aa2002c043000a00fc01a8a42807f001401f8ab700d2030c6008b2307fa06040368fb304b62eac0e68ed1180d073630283a32091030e002803f00d22c8c55b81811cf607346034069800a00fc0128bf300d2010473f8fb3175501a601f8005180200945f98ab7008608f44f58a4f180e01a45d5403f800a388401f8e6714fd00fe7e88005004a38845598ab900820ab473f89eb012a2a8411c8abe800b010c01f80c303da00141698a6d03fe15c4207898114e6181416b8a1100da3ecc6138dc11c62096c51984e5024e29441cc86c10bca3e247f387430ada0c2c12642d7808239fc7d98a32853b1814207829c85a707fc3028dc11c62294468c890b14e61b242fa8a4f1d6e) (ReplayFast.packedGroup 6 0x16e20c81e0801b03b400d8d4d04d604dc45c800d1b9a055c23d80c50242293c0c3832500b6032414980c7028a27ca063c51309ba09940f88d4f1166196c65e87931f1d016e45c80c70a26055c1f7805b177a3262149c0c9140109ae0768dc5003610640028250826f03b46e2813700360904112c35b028b097c10b9055140504de0768dc500360d2c5138a01026e05146e98a48828b37ec500411186c604cc4f740ed803603b40888a51028a028c2749021066e28720a2c01b022203b40568145044a28720a2c01b022229441a58039026a11dc24b821702fd0446076834b0036051419b826b14da288c23c826902660304088426b84d60534163830f144909ae53a8a2709d240820a2c0ed015a0514112c153030e34c40068e26828b006c1a580ed028a29c4100c2171ba629cc52185f30d3e08920a2c9bd028a08041fe826b0a024132135c1b5042e28a2100c1b5140905160da8a2681db0d2c00d818f04a205140768e33040103b652780c901d9094674d89f4828b006c1a5818f028a080400d834b0832063c0a2825107ea080a128c18f014208060648fd113f9063e4fd824114e10516100818f0289089612f85ca840302840a2c0c9140205144f740899bc209ac5be8e6506b2022400a86171d160ca4046830d0bb5059653688e71421051627d801e82870fbc115847d088e18a432c8e5c81c3053c0fb40d182120f3c14e401b81a226f400d40518c2e166c155401b883200140688d4d00360384004805102863ecc62841438012098c0a140519a9a034400d80e100a2341c80c40519a9a05147d982631fc6069c57680f51e3232ec1c7825b05f63564307817307aa3ce40288a9b1572088c0c990671cf10516020900f05450386070812f010503860708ddf0525038613180e11bbe0e2a070c26301c21acc11240e1808239fc30582ac8037374c00d800901c205146838ad681c3006c0688d0701c235640cb817304c6071410b901115ea2a7c1ea8f18828b002413182170712143456c40e188322af40e2821707722bcc0b28af68037374c068801b149e05145578dc11e4e2e2407041658abe379a0a2c0830832098c55081c50772404c55640d18696006c0a282011cce374c12884b907e22d6459280d102ca028a128c26904a212e458b429389722f72128c3f102c23aba100c01b05c2051620c81e1028a399c1a94145883205140f0c005019105160a2801b1cce0da4149414584c605147338a7d03c23fc454541e184c600247338d231505051600d82631a9a399c19082630a8a05145458f190be20e3c11483d30b8a163410b8705151d0516305813d20622a3a095c13d15b1012609e8abe803701244de801a81cf38fc0f08200803710640028049052a0b9c00d80e716ba3a4c18480ad1fa23acc5ac8b6106661e8418b40e788320024691830a80370b9c14a80490256006c073831d20120e12073c0ad01ce0d0411a8e29028a049c77a40e7883200147e88b570be2039c128860f16b5006e024829505ce04ac1bb801a870b069458c4377825602b46e98419000a35a4084907c863b3a4c58b412b863a0024691812a863b0c74198cd23067d0c76056833701ce111427d81f71192366428c863711a22c2a00dc0e70662006c18e4331842e2c72173c28d052b01247338295162a03d41bb8009167a3ce46918b50852b374c20c800516a6002459e8b231a4617045a8815f1976097c5984145814606d458241399fa2308458b410782a63a42024c4191a9a001402482630192041c0978139083200146ed8fd117b904e620c8d4d000a01240648107025e04e420c8d4d0092041c00280c9025e35640cb8ec88273376c04141078012106400280c904c631346ef8107052a0fec633410784c6106400280c9001231346ef8d59032e04e46e04049809210640028331070a0b9c6ef89e9020e0e1c0a2838f8be210921c5caad20122aaa083c2e71bbe041a173c00905cd041e4f48417008215941de844d200e041a1c2c009083200145748ad115ca0fec1c24331801210640028a4f06620e2c56b8aaf1ab2065c68e8a9c87170cc41c58a4f00120e3c041801b15a90e3e198838b1ab2106400283f5079e134c790438b8012106400281c515ae071452780670713002410b8da715b1071620b8041038a3562198ca4f0012105c20c800515d22aa456880411ab2071457383b91e3217c429f855f07a61094272850d0b8a161c575869b0cde138a165cd4b051a17c454540498832001402482cb06620e1e7e88aee86630cc41668f1902890cc60048d2305cf3f4456942cb859a106400282e7070a2ba2024c387059610640028331042e039c547864500910b2e1c380091a460b2a1c3c419000a2a1c1738ae907fa0e1678c8d2315cd04ee09d89ca852b0a5420e41df9296077c47143779ba62c8a1b7c00915ad0dae2778aec86d334145464121830e04820dcc1b91b110a5614a8c6685f70bec55584f515610d962778aee8647051c09d807c85730ae46e485f106450d868548a0086b7374c4f9434f940217c44ff434b8832001219cc14d028228b20bbc1b902ed0c4e34e83128647374c04a40899cca0054044412f86b604ba190cdd314fd0c7610b8b5e862f0014584430b800a2d02184c005163507163058565038a178a182c21b02120c1447a807311590c16084821b122d)) (q (ReplayFast.packedGroup 6 0x3cec0fe83c700763814078c1c3054103b65b7800a806b03c400c80ed066200d4004800b15522b44206900d0a9d03c600c80ed001602cc004809d088a23041e1818c81db002c04e80190596002c04e8a870c8a2b9a075c69d20150376005803b01b902161cc8d4d20b6021200cc00b05c6002c04e801901d623dc0768d430be23c6c54a40ed955a191453e40eb8106002c04e80091e362a0a070c0211eed036e05483f10ef5012611f8a4b04ca033c06d8e03048900660058049007610340a88abb0032016e01d8d4d0166008c11f89ab198e414200cc00b009223dc6db8109042e016c0668abb007610340a88d4d003203841cf8297129217942b683b505e6062c6dc40e1957600ec20681511a9a144c05980e1046e364c64481ec81c32aec01d840d02a2353405982a901c232242b6822081c31034289805f03ba06b47798f24803300ec20681511a9a094c00c800f03d60b74644833505e503760678e048093374c0058d4d1b6e02cc02480090bda17c42f9812b15a9034600a826504a5033e11f80231496099467e8d4e815b06446c990328113144c74f4049801636dc0448049015a092c305813d019e0e6415440cf8016092c2898db70a8a42ac2e385cb07a61a6c07580cf0846024a067c2c10d3e035c54f40ad8832002c0428217060e09846f88af48093002c6db8d37012a29fc30583fd08460122044c00b0ae204240428419001615c46db83070112150416083c7044d02260058db71a6e29fc55983fd1d5a106c22680dd0a0e2afa033c60f073207d404f80670d7a155a00bc60f002d019e033839903ea146470640858826093c20983990166099c7af82550542006400a821f03d60c7c6c985eb1912062c07884cb03b9019e30783a30dc6146410e405b8be217cc57a403589f614245544025876a136200dc3b51a25003627d832c80170094005808100360d2c006805b001200d202dc00d004a091c04240358192091c4fb402580360094005805b1e3628ca012c00b07fa006c02d8025006a1072012c05b0016006c7d880ce80170034044824700ce006c006805b1a9a02240058a11015a04e2005c27f08323d9404b84171f8a384c0e9800b007a0f2c03b8159033e0df4307802480cf022420982f700360034044800900b603445068a5d012e0d5c0339021143d034600d808900b63d9450381a514210226004801b010a0d2c08d406b9bf20a8c1e74035806a01ac536408580b6006c042808913fa3ecc4f8408986960484044408580b6006c0428d0501a203244f88f1b13d9034668280ed021a03841318360810b006c02d834b010a034408681a502890436020831081a302146d981f6810b02144fd405b801a079402d40c38c1637fa02dc05b00360d2c00489f704822982056c3fd01a1016e006801b00b63cec13f815f015a08d475c83a9073235040058eaf07b602b420c80c3021903461fd8a128187377c068860b05460aac0e78cd701860752086ca2711a229c202dc01b0832377c0028d2300b5042e782820e80ff056c1a4400d80fe00341f8810b02b60d12006c00900361064002811b08320014085800d0036046420c80051a46043402dc05b13da0d3c75b410d9a4610640028041062204347ed81368243098c104410d8832001451a8a3920120432085c00900fe003400d8419021600140978121149a028c01c90091a462952090c0090242020c7d98a5e824304c44de83f1028a04b40908175081e09a4115825508de0c640874121883200140048a17142613dc1c78120828b10640028a0714720ff478c810c825f01fc170810b8012003400d810b025e020c50f8f2313ed04be20c8005023210640028dd31a4604bc4f8813793fa0d3c4b5412f883200147188ac4823727dc1318a60821710640028119083200146e9810b1589046669c89f4821738c40a28a0081c33f2c4f7407f801a006c03f80e11466002452e8f651e362842070c00d00360384035833902160b9458f84928217106400282b081c3006c00681a5019f10640028a39042e04340e5838e80ff006c20c807f13f60014042c26314e101fe03f800d0036353404280cf145a3ec450540cf834a03844f84085801210640678503000a374c20b83f5045e08ac49c808513ea00e452680a31a460ae2042c46f028e02144fb810b14c102162378417200635646918195023605b408c810904aa356c84682910532264411683270cf202144ff810b14ed033e4f88a2d029e033a076c419000a27c4044c263147101fe00d800d011203b44de834b00fd048671c8a14821b28dc691808280ff031403f812100d63ebc1098a2d143a04340f1412182ca288a088c177146a28940ba8a1281db03146e089fb13fa27a46a240cf9b8227c2044c01b001a02241a589bd00fe09a410b841304aa32042f385ed019e080452840cf83961092062c0c514a228cc0968a22818b0c8c0678a2c8113003400d834b011227d41128a008113098c5388039144e28e423b8503039a085c53c400d81da371400d80ed0112003406240c793fa090453a40c597d60d2c06482cd17d6032450080091e3227dc6918b34811303b46e2800d003603141288a1d014627d40448e7d14150316006801b1a9a0314097824113da27f42de84551e1e27dc691834e818b006c062408981420222062c0c506962802062c1111b81) (ReplayFast.packedGroup 6 0x3c60048bc881db002458040e780122e42072c00916e503860048b8a81bb00245c940d580122882069c009179903460048a5a819f002456740bd8012299204ac00914610226004896e810700245d4407b80122fe203cc0091569017e0048ade80b70024589405980122d1a023c009164100ee0048b44806f0024507403580122a12011c009169500360048b4c800f00241608ae10a8a097c003400b880a0f04497890911ad002620c800500160274064800b004608fc0f7800d013a002401a8039027e00dc546827b067a142407b83f116a601e41e88046806f0ff4781800c8047002c04e80c9001a00240118039006b0694005809d00123c6c54680e116a5008e006813f0012002c07b80d905823c6c167400d801602740648009001600340118035007602a47bb82d5046a370c03e8bd7024e00da01dc009155e0024005823f04f202cc65f85ed013a2a341fe8399131235347b98f0f15d22bbc0b1851302aa076c68f8a9d032203cc0608c8901aa0afc0f340358016003411f81ef013a002401c80350152370c13d833d024e0fc402c8b1b01062f5c1fe803b1c0a03cc023c4fb0016011c12680d90842111435086a506862464081846c80b3002c02c810c806b00245578039001a00d40048aaf15d209340a681b51dea1a8454e8aef0f422bda01ac009007200d402f85ed001602cc0048989047e371c02d405f80120dba01ac0090016027454683fd01663c3c577841b0a0e2bdc1d18089153a030409980d301e6118c7028ead00762b5a006c00b013a0024006803500423ddc0569081163500d601a800b00122abc05980d0806b002c01a80a9019d00d6004800b155e02cc04a400d801a00d4005809d0012017c03d828d163501ee27d800b015202f202fc00b0012017c1718bd6801b002c01a80a900f6003201ac00b00122abc059803481a30e642f69044817b17b401a805f001636dc0048039088a03445fa80bd00120b04126811f0d361a845cf8ba30a320e8c168892a81a30024126814d036a01e43508b7908e2304c0a98e591815017e0058db7001200e46028db70582035c5fa8b98806b002401c8abd006a017c57440bd88ee04ea02fc00900160b04126814d036a047c35080d9153a2bbc57b80f3030e146470f403580122af401c80090016027454689891a9a0b0406b8a9d02ae02f4577845515ae017c579898115ee103c01a40bd82ae144c45c8187017a2b340eb40cf80160274004809516362abc1fe80211eee3dcc5eb40958016027400480ad151a0ff404a40ad80423cea04ac0091ee62ba420d8163001226241cc8d4d001613941b281db208602b203dc009007213ec7b983d100f10036005809d001200345468b531b6e2c6a006c3fd001200e403d8bd715d2301420d800909ca00342838c6f0746041c19d8b9880f70ff420d800b001201ec0048039001602541718aae812b141c004800b1b6e0d9457b83a30582022406b8a9c80f72ebc6db8abc80c3051c164403581660e8c30780350a3e410a01ac0b30bce385c3728d9280330204064400984c600240768034801301847d980350032002c00488f715a501860058019006a027425c82cd1556002c211836680bf0f0c03080fd049602cc0ab82d705b206142b483e0806b006409080cf01a200d425c800b067a0fc402f8c64806b0344067800b013a042410d807b006a025406e84f701ca11c477b40e5801602a4023817b185a05e408d40dd80162f545dc84e920420b5403e4095819e03440848035012a04ac078407b81a2002c04e8b5700f60a34632407b819e03445ed800b013a2d5c054802107e23ddc6da807b014606745ce813f04b60c12068c0cf00160274068900900160cf41f8805f0c8a2d3a068d0090be2002c0548021013a03440518f7704fe08e403b81270259034600582e301cd033e06880dd0016008479d8db701ca30b423884e9019e124a072cf0f061e17cc2f6800b1b6e02a40728c6c8257097c0a6830081bb4024068c00b013a03445ab83fd001636dc63280a91ee617b42f980e518e1034600580211e7602a420c812b047e0374068412b8016008479d80a31b6e039e29f85f11956300412f82c101cd0486090800b013a0064166812b0be20dac6138a8a825713bc20d41218016027400c82cd1e322bb2068c0d11cbd046e45682d5033903961d18269054d033e09382c28093099c12a403585c6002a00cc019006a04ac0058049019e016400580a9047a0cfa067c049021a017e0d2800b0152106402f83c7007638140798dc3024e033c00580d3018201f416a812e819f002c19580ce8093002c0548dc3024e039411e80590106002c04e823d0a1215c40f78f1b167a0fe407b80d908da108c0d0832b00910166054827b1b8608fc0108f3b03fa016411f80151b02082c2a8859f035d03960058dc3024e02a420c810d00be0f1c01d8e0501e6046c005809d01ca048416a8b310c8a30b2090c00b013a0482072cbb505aa258c03e405f84f608fc05480210486017c45a80e48257002c01a80a916da00d400c812a825f2ee42f8812d9ee60f444e5412b8212086c00580a9123d048678d8fcb160503c610d800b015209a419780951fe22eaa02cc0f100b1046e005827b047e02a420c832b03fa0f1c01d8e05054a002c054832b05fa043600580a904f6370c11f80210832)))) (q (q (ReplayFast.packedGroup 6 0x39ec106809300a604042228005081206340b181ad0f3a0f341da85e482c700141f5818d0536075a029c445000a10241f5818d02c606840d680530bce1e74268822a82c70a6c39441578102026c0ce844511e605d40bc8d7d1729051e04984450102026c0ce8db302d223cc0ba817902ae376c5ca40eb8bce0af475a4093800e08640038005031a024c0758dfd010210241f58e5b004e051c022c6c50089056e0c68dbf03ad01166d2822b008a3c1c10a41478126001c075800507d6396c013818d1bfa02040a1c5d301fb0014204818d1b4a0fac115804511d503ae003809b01262dac0b380eb000a102407e83cd035a0a7c097c00508120fac0c6854b01fe174a07ec0070136024c5b5816701d6083408080fd0233001420483eb031a08ac14f8215093e045e51f81ac81fb001c077c00507d6382a06cc47d08ae11fc002840907d6063410680d90ba6126c24f81a1022e06b206cc0d90bcd03ae00283eb069a1afc28d84b505a612ca06cc6eb042a0ba466f4093800e0014204818d013602040af874b1b2202dc1388d4d040e059c106819d01260014204818d1b4a04fc0a188aa812702040518ca7012605e433988ae813703ac06c8007000a0fac204822b090211bc0d280fd000e026c0778a6d1b063a5a077c4f302f203ba04dc007000a1d4c7ab81270512026c0b18c0081d7001c00283eb081208ac23780d901d603f60a38d7c81d7001c0d2800507d61024115848101d60362077c403031a131c36c81d681d703ac0778e6714d903be741826d13f503ae195882502e2001c0028445016e22aa06cc0d9000e069407780eb0412028a077c0d9000e00141f58409045612040d280eb01463a0c52840eb800e00141f58409045612040d28101000e001420483eb031a111467b82810a4a08540d78eb10b220f341068a3e81b3001c00283eb081208ac24081a51d1a001c002874b01b2028c22a81b681b300141f580b719ee14940d0407f87d20f7c30686e30a2a344c6a38d5501de387201cc60d0a2a006c21b402f9a4e16fa00dc4090c1a1b8c28a8cfb0bc20f7c00d4007805e001c170800712ca00bc00382e300fe091c06c8074800f341c01c80f71f9604e44858075000e087201cc02f1a0e102430883e90072086c05b8271119a10d46a484e502b603dc119846b15e2114456c40399a0e00e47e58e6713dd036609f816480970fa417a4039841600be6838039009600bc64e80f71f96038416a8075027e03646e98008805f00bc02540dd8eba048205fc4091f1501867af821f0bc900be07b8445024218447e58a9900c22b9c005823315a22bac0178de9044a2b92030c121016e18442048081078a092c47b88df086e41644698ad1068e3bbc05f81a3099e062201ccd07009603ac06e80391a3a039c16a807500c2374c097403981523d0c3088ee70ea600e409380fd18123bc40b18c0a81fb00e427f80f7201603643508da281bb13fc08c8d1d16de03f46b6807505aa402c11382110d360374337860f073606c207ec0fd05aa06ae1008074823302a41f684090c223b9c3a98435024e12646ab81aa81d7341c075814509fe402c34d86a70d3a01d409b839b0c1e084433781b081d7341c075837f01d6341c68e84ff1de2402c54d86a7056d03ae683804b01d6184427f8fff089a16fc56b8eef0422157c33781191f32089457b4119878a16d2075c4bb088a13fc07581710282243428a81ab0da6243a075c4bb088a13fc6838d1d121633940b4900b121a1a740fb404b809603ac08081ed1e8602c408c8a431f96288c0b18c1b14a1046622280fb114903ae6bb89fa8097046402584ff0202111407580f70a4623a2075cd7701620fb42048611086a149468e86ed01d6306c19c82af1aee34740758c1b016213fc77c81fd092503ae7788a24809713fc0808445009603dc110404b882612ec6bb84ff01620fb43088cfb086a34740758a2714f2402c60d804a81d713fc0758c1b0356402a075c0eb145104666bb84ff1a3a27bc1ad8a01183a242c08c422781ee0d7a112c409199506ae353869d0355088647482170a5508766e98078843702dc1f489b884171024105420f87d208aa105c3e905f108260a0809a840f18746b88bfd016e0f32102c48909163d3c7a64063888a018a100c4ff1ad907f66178b1e83ef2a6c28a8a9e835706ac04941f582b201d20f8d02101a907b673380bc83d714741f4842e83cf151412f85c882f705ec09e41879b76061a0f1c25f0601021e201808683bb0ffc72341db9a9a08120bbc1771f0d075e0b685e683a705dc7cb41d182da13c20e6c1770bb1072e17f80048387323c00241af933e00120d6c1d1000906960bb822e83432eec0024191991a00120c6c6030009062e1038ca2830f0fac2039095046207ec677418591a204e20bdc241026105de1f5800482db102400241659aee0354473810282c703dc09f82f082bf0f14484415782f2055a0adcad520022bb20abc175153505564fb845513f9054e20283bf0c42256a004c00904b9032e00480ca82a300246b2414d801225b203ac00900e905160048ae0827b00244fc413b80122a9a09cc009152d04de0048ae282630024535412f80122ffa096c009179d04860048ada823f002462d411b80123162086c00915b9041e0048bca8207002453340fd80122e3a079c00917a1) (q (ReplayFast.packedGroup 6 0xfe00283eb031a07342e98281061a056c375804300d200fa00fc0050812063409780ff035e0a0400f402d801200141f581bb000d009e0028409031a179200fc1c70bce15bc75a400b8012001420483eb031a001c0408ebf03d602d40058039004e007c1df8045000a0fac0c68142803f00140c684091d7e02d40f583eb079a083400f822b005a15ac10a401f841a00140c6840903d63afc05a83cd0a3a0fac00f81c1045608542508a3e80733784004402d831a00142048da503fe248c08c401f8a3a0fac15a85d3096611f44d2400b800e0024002840907d603a2004c01f001200b40038009001600e408f80211e7601d40da833701cd00e6004800b000e36dc016ce67026100962a286348013002400fc96500150026003800b003e374c0f2807505c20cdc004815103c606d407240098012035c070401f9cce002c012802d003e00e408180bd09ce07c201cc007014e2db200fc02d004a019401c81030112053405e80d5080611c4273817d07b216e42dd84c5098e24845b2801f089e0c6c3518249010d00e6003800b015a01d401c85c11c7e09a40938255190201746868ef88073002c00380ad00ea046c29f8dd304d2042403d844504be2472016c00b066e001a012c00b000e36dc081802508aa0342012c0071b6e040c2078b2f01aa001c1f8816108f205f40608da9022604cc18c822b00ea09cc4ab40198c2202e43b3401792c2371a007c0b90c221d9c28b8f350746003c033803900fd003e1d186e70b2e027a005ce670032374c005800f0812001c500802513ee1cf40aa84010a2e3bbc1d8855f089a3b8c4f7801d13f6005c23b86e7009e280a012cdd30016003c00382ed13f6036400bcdd30016280400780070c2202e401283d7009e280c1d18217208a27f41878250801700640168987000e003c30882ed002e002c05f8ad6809f1a746b0402d800e003c027840900ee018401680cd0212020c0428ad503323bba042c00719f202d42048611010a1794369817f0abe257c77785ef15b1020e06e8ad080c3003c003804f00ee35342048611002e1794030855f1dde2b4c568830f1581005e30880b5002d01de1768006809f2e0c47b83c111ad00b6304893c804b001c00782ed031e02e4308840913fe14fc1bd8083018e280c28b8d870ece1b8c1e683df0049005e1e2802c801f399c00c8145027a003c09080070166374c03c812b00ea0e644858184801f04f4007805f11ee033c22a8eef205e0432007c145027a001c05985710a7e374c03c8109001e232c45b826700ea0b0440c88bc801f15c412d825f00ea005c1cc813701960a842f781b2800f003c4b28006805701f409a8496800f013c007802b07d606342048dd3000e425484e85e50ae20312027c02b001e10240af800f031a10243a581bc8057003c4b280f10056001e0078409000e020430881230bca348c2af818113e22a9420083b2805715c4078800f0812026c00380810c22374c2f38093019201dc2f28aa117c21b644f8855f005608a42c4804f0b1617bc23284671562085c5558403199903c60078c9d001e026c003808101e203cc0c08aae81e701dc0648dd3155a2a846148f5f02562a8a078c571001e102404d80070102184406485e50abe3bbc0058aa481a710240c68f43050606bc0e980c50bc9004610280108127032455740838d3a17bc2e2407781922aa2007c007001e348c0df845506aa041a007c00701a6001c6e980830126026c00780a91e7a0252007c0f11c7e003c6e9808304d20954002812d00ee049c6ab81e3020e01d410b835101e614ac222895881fb04b4131813a81d7184472b409b9cce026a05bc0730749026e05b8965013502de04d800705c6025204dc09b08f6104c05b8081041e078206cc6091bf9026e040809b016e001c0f0820b003201f45b580d90372060c05140d996d628b40a48dfb1bc228aa05bc007016e04ec1f48409013627c417a800703722aaa05bc007041604ea04dc0930812026c0af809b012608641f484090e9609c406c822a8137024c1f480810c2202dc4668d490192001c55284551555024e0038081000a032409d4025804a1782038c00507d606340d7835d0ba5014e0028409031a03ac07f82870399001e003800507d61024029822b031a369404d807108f607ec222814702d60a2c59b8f570202024c15d818a812706340e68005035e0fac204822b041a024c2f08f43018b194c2998558812713240494071800e00141f5840900a608ac0c6809b022e01c4039816b05162cdc0d78525042a16440d64073800a0fac204822b031a01ca038c053000e00142048117136e04041f5822b031a02040388445018a149410a8dfd035a165c1b8879c818b02040038053022e001420489b7020201c459b80fd00a6001c0028409022e26dc04d80c481fb02040038053022e001420489b7020201c41f5822b08de055a038c00507d61024115818d08fa08546fe845700e20a7c24f8375035901c60028409136e06340e68d8f0b2203f40388190822f001c00283eb0812014c115818d0136058c222814702d60a2c59b81af1eae0734292820d042a03ac0808116818b35dc0624163800e00141f5840900a608ac0c6814700e7127425181a100e607320a3c007074a014a049c4d10f39014e0038053000a06340a384091b4a061a029c007028e) (ReplayFast.packedGroup 6 0x102c6e8808f002a05cc0cb825904a601f418c802d13e20fb40fc402d88ee052c08740298136025420584bb005637740478029145e05cc11583e90a7a28ca015c095014a026a014cdd1011e005401e8f051dd6067a013c40b01323ba2012c6110551002e0b683f30456009424582f9004e0634002828301622e0468d81cd00161c6439780d300a21782012c02707e60634002802504ae25540164025804e3a3401281a7005200ac11d8e81006202fc6de805c8063069c0ce8031027e0b04478803311b20442019c1a7020100c606a8dbd014500ae0c682c48053009c039816a804b063416280b702da0fcc0c68025051e01b2012c18d00da009c0c6816d000a1a6c3c38ec30049009e0c680050516375c1d381cd0d3600c40128031051606bc0c681cd0d8e0e9c0b683f3045600140138029024a14cc2f084c91cad00a60608d1d008d009e018802b051606bc0c683a702da0fcc115846f004e0e042c881ad09ca3bdc0144031831a0a2c0e686c7035e00146eb816d07e608ac6d2811d132214cc013402b9e860012012c02500ed00a60388dbd01b5009603e84770055006e077805a801f040403140039ba6019c00780e5003602a401284ff000601ec76c80d1034a01fc60e890b0165009601a840901ae0fa400780e5003602a417c80d113ca095c03d400f80ce006c054802900fe00d417680d7000601ec0078019010a1a7402784fd07ae11dc012804301a2096c77e80b2805300d417680d71ad6000c03d401b8062021c00d80e501f6019c018808700523ce40444029806200cc00d80e501ae021c27f8035077e101407d846b089a35d401483b6803700d4202801b077e00fc05c8f46807f00d400d83bf0066035c03f803f010a1a7461a85170b6601ea01fc03500360efc81b401b8062021c01a8405003600d41f580891cea06ec27280850ce603e4236401b8062021c033803301ae022401a840500fe02e430885e50abe15b42c482b30bde099c04280b3206e006c187807a806700d417680350062021c07280330b9a00a46ba403380ce02240188087045235e4072403180ce00c40448543006a0f043a581091282394c1f48444806300d41e084050aca3d6a001c03f01ce000622883ff09ce11c46f483af03ba130c234846b09220004001803100660de4344864106063eec21d87610a5e1892078c0bb000a04c401b89bd04c604f2046c4171b56377404681db011e005408540ef81de341c01a40ef81de04fc09480751a82031a077c0211d2e00da076c48f01da0274749804c81db00140a0848f0042008c02680f5088a040468384ff11ba00d477c81f481d3183c20b8dd1011e2ddc01e819516d102ee04e8020800f001c05d40e7800e25fa072c00714f903860038b0a81bf001c50b40dd800e2d4a06dc007160503660038b1a81af001c54340d5800e2bf2068c00714f503360038afe818f001c07640c1800e263a05fc00715f502f60038b06816b001c58240b3800e2a02056c007166102a60038a82814f001c59e409f800e282204dc007140d024e0038b1c8113001c5454087800e27b2042c007151d020e0038b508103001c5aa407f800e2a3203dc007151101de0038b1480b7001c02d4059800e0162038c007169d01a60038b1080cf001c53f4065800e2c8a030c00716c101760038b248077001c01d4057800e266a023c007133100de0038036807f001c4be4035800e00d2011c00700450036003800c8043001c02e80070042098c01a4021800e00fc0238e8d0046008403a812b05c600ea010c0070042015c13f8d0105aa018401d403f800e370c06d803b00ae00fc0ac80619a3a03b201fc00701b600ec746802300ea1a9c6e180a9047e015c0d3803f02d5015e00380571ba6011a02ec0050045015e003805b00ae36dc01a80050482008a02bc007007600140118057025601d202bc007000a008c0568241006901560868217026d013600380bd006e00144de813d02f6376c04a4045800e027464e803a80871a9c0f3403f9a8236142a38cf5022a196c67e879305be229c45f81a9116100e60038b5c805b09dc0b581f2803f05643a94017899e2b2a005c18d035e1e1c0e64009881218342f240078012001c0058005015e2eb2005c00b000e00246b580048017002400283eb031a002c247802d002e007c01c803f071a174a01fc005031a37f420480de8073001420483eb031a07442c781af0ba6192c14782750da1007e0038009000a007c05c8190803f00b40228383000e002400283eb002e273c0c68dfd0016123c222803f00720014204818d0342007c0e085e50f3a3c243ad807102dd00e60038009001600b400b8045007e0724002840907d6063401c80570ba500fe002818d091e10241f58055000a0fac4e7818d1bfa1114204803f0852007c2f28f090ba63ad402682eb05b6076201fc00507d6273c204818d008600fc2e940439d6a013417582db020a075201cc0050812010a00bc02d00120014204818d002e01141c180390bc901563188054802f0024016818d000a001c05c874b01de011434786eb039e09f400b40458396002200fc2ef1dba11743ce400b8012001420483eb031a001c005801f1bfa273c7c58e6714b9010e0c6803f8b22179201cc21f04b1007e004802d041a00e40058005031a001c05c801f0e96005c01f8eb50395))) (q (q (ReplayFast.packedGroup 5 0x3400c8001020200cc1f6802f0dae11140088e7300d100be00c84450002001c006810100663a4c015c009000e1454005800d0032024c06c80f90d3a2734476807d18361b4a008c0fb1805001e003802b0005001e71080110006001c0c040118012006400380830c12102403883ed148e00044ea80a7077e41a4057800e800f00640048011000200d4003826f0005001e008800100e200bc0538d0707fe11441d780770abe001a017c02f001100d600c8011000215c40328035000638c4056800901921d2c14081af02ee014a01ac019002201140004011802201941148d6e802300240088f430005004602b80471d42036c00484090c22032413e81d3002206ba016c009024e052c3a98002803b1e0c2f340198032002c001801d00120fa420482ed05f22a4200cc01900572594004401d803a00241058d0700060024204802b1b7a400406680b102a636b40158dbd017a008c070402b9f9602d2014cd070005008e07b823280430dcc004401d803a002200dc00d1d4201f40d280c88013006c0f080030012371401d40098042000c0048ddb00b50026006805908e2008400180091216012406383191c11008600481e500460084063402381da016a010c9cd00690026010805b001a01642388009024e00140118ee100e9008600281ab00450026002802300ea0024100805a801301d400485c100050026006805908e200140218022800f00340108f5d014e01c466c8009010100060038037005a280406f813112ee25ec052840b005229dc310804b14e2000453a89c10056052c63b905f00dd0006003802d009600045384029800e00b406f81310ae200a4538803f08160294308906c805300b4003804d14ea003401480df02620294205808f032e3474513404d800e00b4000c0df026202944bc89751bba0004530403f800e00b406f8fcd026100b6131803f00960134052802d006e27f46ee8dd11fae27da025c0f1007e02941f482028087053c2738212807f00dc0018007019100b6078802d006e098c0014007800e070c6e9809e800f00fc0e18571006e001a01fc00508120fac0f7818d212a1794062909c806f03c401f809707da00da01fc965006900de6e881f90e7100d601080368067388400140319b82000a006c00d0a2e293c01880eb000500c6527800d1ad6032200cc0c90005003605d8a4f006e006400689cd018d003652780190f42003427e8a4f003200140118d5d17de01d200cca4f003200cc00180050482008a00cc4070096293c018801880670b8401d403187d60fb406e8241000500b620580a519e60232015c19b011d00a60158095013600a451a801d1466) (ReplayFast.packedGroup 4 0x17bc00b895d199223ba004c6ed00aa000c00680a1000e04ec6de8138800f003c004800b000a03f46838003013a0004004800b000e043407d84f31b36033c0208d7b00d5003e7198002801726f40014009800600543118b7f000e102c05280110012002c6d5809d000237446ee8285011e07a46a6839501d20bcc0618025054e042400783cd04463b9418a825b004e077c22285e7190a004c65080190b86236c56b401992a2238200ac003000e102c05286111ba2005400e401391ca253423289468023000c01e81930115003e0018fef086d00366ee80028017000c052840b032a023a004cc8f0005001e0018007014a000c0038097082a065c0068091002630f40938dc10006049c04e80011d2e04ea003c003032e105404740038006006400880070016002400c800d000601dc00080f5001e0efc52c80a68017000c00c800b0023020c003800d00ee002467c80230101002e0018019000e003403b800906e600a2001c007001a004400c80090016000408084450036000c01580ea80233a4c000800b803e00240038e210006002c0558c090021007e30880088023001c0068011003e00b401084fd0931008604984ff0931007e016800900423f2c017869d0626038400f8030805f00e401180608043036434e8092802300cc0108009000e)) (q (ReplayFast.packedGroup 2 0x150430785ed00be032c2c640098016000c004800d013a000409d8d9b019d0036001800701420232004c003000a00340508d59027610440a28007013a000407d8009026e142c00780e30a5223bc2f7805f0aca34940ae85e2801f000c00680a10276002409b850b013a000407d80051ab205140e2805f0196) (ReplayFast.packedGroup 1 0x181c3000a098c000400586da00060018007000202940464001800626f40018dd300f2027400080090c16017c1148005028a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25104 : (runProg 6 (evenMask 217) (s25104,get4 s25104 0) p25104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h85 h88 h98 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u88 (R u85 Z1178 85) 88) 119)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s25104 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4264,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z908 u2 2) u146 146),Z6728,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u37 Z1971 37),Z7552,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u119 Z2887 119)⟩,⟨⟨Z300,Z4660,Z300,Z300⟩,⟨(R u88 Z1136 88),Z6890,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u101 Z2311 101),(R Z3101 u108 108)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z5117 u36 36),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z7060,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2449,Z3274⟩,⟨⟨Z751,Z6044,Z751,Z751⟩,⟨(R u91 Z1591 91),Z7350,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2660,Z3792⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4380 u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z985 u87 87),Z6771,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z7706,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,(R u88 Z2904 88)⟩,⟨⟨(R u88 Z387 88),Z4732,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R u88 (R Z1248 u87 87) 88),Z6932,(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,Z2362,Z3174⟩,⟨⟨(R Z668 u69 69),Z5497,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1481 85),Z7087,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2481,Z3298⟩,⟨⟨Z774,Z6237,Z774,Z774⟩,⟨(R u88 Z1650 88),Z7391,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2686,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4520 u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1028 88),Z6798,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u121 Z2106 121),Z7771,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z4859 u8 8) u36 36) u42 42),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u10 Z1324 10),Z6983,(R u10 Z1324 10),(R u10 Z1324 10)⟩,Z2392,Z3199⟩,⟨⟨(R u10 Z684 10),(R (R Z5755 u36 36) u42 42),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1516,Z7142,Z1516,Z1516⟩,Z2554,Z3315⟩,⟨⟨Z814,Z6503,Z814,Z814⟩,⟨Z1851,Z7455,Z1851,Z1851⟩,Z2762,(R (R Z4016 u8 8) u42 42)⟩⟩,⟨⟨⟨Z193,(R Z4584 u36 36),Z193,Z193⟩,⟨Z1114,Z6853,Z1114,Z1114⟩,⟨(R u44 Z2229 44),Z7811,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z541 91),(R Z5015 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),Z7013,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2433,Z3240⟩,⟨⟨Z712,Z5869,Z712,Z712⟩,⟨Z1549,Z7171,Z1549,Z1549⟩,(R Z2616 u55 55),Z3579⟩,⟨⟨Z830,Z6600,Z830,Z830⟩,⟨(R u101 Z1894 101),Z7483,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u119 (R Z2853 u117 117) 119),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z4288,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z927,Z6734,Z927,Z927⟩,⟨(R u119 (R u101 Z1987 101) 119),Z7557,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R u119 Z2891 119)⟩,⟨⟨(R (R Z347 u69 69) u87 87),Z4676,(R (R Z347 u69 69) u87 87),(R (R Z347 u69 69) u87 87)⟩,⟨Z1140,Z6896,Z1140,Z1140⟩,(R u101 Z2320 101),(R u57 Z3106 57)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z5148 u36 36) u42 42),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1423 91),Z7065,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u44 Z2453 44),Z3278⟩,⟨⟨Z755,Z6092,Z755,Z755⟩,⟨Z1622,Z7367,Z1622,Z1622⟩,(R (R Z2670 u36 36) u180 180),Z3832⟩⟩,⟨⟨⟨Z88,Z4424,Z88,Z88⟩,⟨Z1005,Z6778,Z1005,Z1005⟩,⟨Z2055,Z7711,Z2055,Z2055⟩,(R u121 Z2932 121)⟩,⟨⟨(R u88 Z391 88),(R Z4753 u8 8),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 (R Z1252 u87 87) 88),Z6940,(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,Z2369,Z3179⟩,⟨⟨(R u10 Z672 10),(R Z5611 u36 36),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1496,Z7092,Z1496,Z1496⟩,(R Z2486 u108 108),Z3303⟩,⟨⟨Z783,Z6272,Z783,Z783⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7403,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2690,Z3884⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4536,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u88 Z1033 88),Z6803,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7782,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z455 u74 74),(R (R Z4869 u8 8) u42 42),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1351,Z6988,Z1351,Z1351⟩,Z2411,Z3203⟩,⟨⟨(R u10 Z688 10),(R Z5775 u36 36),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1530,Z7148,Z1530,Z1530⟩,Z2568,Z3456⟩,⟨⟨Z818,Z6514,Z818,Z818⟩,⟨(R (R Z1866 u98 98) u108 108),Z7462,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R (R Z2778 u38 38) u182 182),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z4600 u42 42),Z247,Z247⟩,⟨(R u88 (R u85 Z1124 85) 88),Z6859,(R u88 (R u85 Z1124 85) 88),(R u88 (R u85 Z1124 85) 88)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z7836,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z550 91),(R Z5022 u42 42),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),Z7024,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2437,(R u119 Z3257 119)⟩,⟨⟨(R Z719 u74 74),Z5956,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1558 27),Z7299,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2630,Z3614⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6691,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1933 101),Z7517,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u119 (R Z2857 u87 87) 119),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z6742,Z933,Z933⟩,⟨(R u101 Z1997 101),Z7563,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u119 (R u88 Z2895 88) 119)⟩,⟨⟨(R (R Z352 u69 69) u87 87),Z4696,(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨(R u88 Z1239 88),Z6917,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R (R (R Z2350 u38 38) u42 42) u174 174),(R u121 Z3137 121)⟩,⟨⟨(R Z643 u141 141),Z5179,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1427 91),Z7073,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2464,Z3282⟩,⟨⟨Z760,Z6125,Z760,Z760⟩,⟨(R Z1631 u24 24),Z7374,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2676,Z3858⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4444,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1015 u24 24),Z6785,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2059,Z7722,Z2059,Z2059⟩,(R u121 Z2936 121)⟩,⟨⟨(R u88 Z395 88),(R Z4782 u8 8),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6945,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2377,Z3188⟩,⟨⟨(R u10 Z676 10),(R (R Z5708 u36 36) u42 42),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1504,Z7122,Z1504,Z1504⟩,(R (R Z2511 u33 33) u177 177),Z3307⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z6315,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z7435,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,Z2695,(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4552,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u87 87),Z6833,(R (R u85 (R Z1089 u69 69) 85) u87 87),(R (R u85 (R Z1089 u69 69) 85) u87 87)⟩,⟨(R u44 Z2175 44),Z7788,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),(R Z4890 u8 8),(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R Z1357 u74 74),Z7003,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2420,Z3207⟩,⟨⟨Z695,(R Z5790 u42 42),Z695,Z695⟩,⟨Z1536,Z7159,Z1536,Z1536⟩,Z2582,Z3515⟩,⟨⟨Z822,Z6529,Z822,Z822⟩,⟨(R u37 Z1879 37),Z7467,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2796,(R Z4048 u8 8)⟩⟩,⟨⟨⟨Z285,(R Z4620 u42 42),Z285,Z285⟩,⟨(R u85 Z1128 85),Z6871,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z2278 37),Z7845,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u44 Z3066 44)⟩,⟨⟨Z560,Z5060,Z560,Z560⟩,⟨(R u91 Z1392 91),Z7030,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u44 Z2441 44),Z3266⟩,⟨⟨(R Z723 u74 74),Z6006,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1565 27),Z7304,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2647,Z3620⟩,⟨⟨Z884,Z6716,Z884,Z884⟩,⟨(R u101 Z1940 101),Z7531,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2871,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z6747,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2011,Z7700,Z2011,Z2011⟩,Z2899⟩,⟨⟨Z383,Z4716,Z383,Z383⟩,⟨(R u88 Z1243 88),Z6926,(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R (R (R Z2355 u38 38) u42 42) u174 174),(R u121 Z3150 121)⟩,⟨⟨Z657,(R Z5318 u42 42),Z657,Z657⟩,⟨Z1447,Z7078,Z1447,Z1447⟩,Z2471,Z3293⟩,⟨⟨Z768,Z6146,Z768,Z768⟩,⟨(R u88 Z1646 88),Z7385,(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2682,Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1022 88),Z6790,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2063,Z7727,Z2063,Z2063⟩,(R u121 Z2942 121)⟩,⟨⟨(R u88 Z399 88),(R Z4809 u8 8),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6954,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2381,Z3195⟩,⟨⟨Z680,Z5750,Z680,Z680⟩,⟨Z1511,Z7127,Z1511,Z1511⟩,(R Z2537 u117 117),Z3311⟩,⟨⟨Z810,Z6388,Z810,Z810⟩,⟨Z1814,Z7440,Z1814,Z1814⟩,(R u37 Z2706 37),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z188,(R Z4568 u36 36),Z188,Z188⟩,⟨(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),Z6838,(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1094 u69 69) 85) u87 87) u117 117)⟩,⟨(R Z2219 u108 108),Z7804,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4908,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u91 Z1378 91),Z7008,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2429,Z3211⟩,⟨⟨Z705,(R Z5800 u42 42),Z705,Z705⟩,⟨Z1544,Z7164,Z1544,Z1544⟩,(R Z2591 u98 98),Z3564⟩,⟨⟨Z826,Z6570,Z826,Z826⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z7478,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,(R Z2803 u117 117),Z4092⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4640,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u88 Z1132 88),Z6882,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u37 Z2291 37),Z3091⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5082,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1399 27),Z7053,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2445,Z3270⟩,⟨⟨Z733,Z6019,Z733,Z733⟩,⟨(R u27 Z1572 27),Z7317,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2652,Z3784⟩,⟨⟨Z898,Z6723,Z898,Z898⟩,⟨(R u37 Z1959 37),Z7540,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2881 u24 24) u55 55),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4272,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z920,Z6730,Z920,Z920⟩,⟨(R u37 Z1973 37),Z7553,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u119 Z2888 119)⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4664,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨(R u88 Z1137 88),Z6892,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u101 Z2313 101),(R Z3102 u108 108)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5121,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),Z7062,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2450,Z3275⟩,⟨⟨Z752,Z6072,Z752,Z752⟩,⟨(R u91 Z1592 91),Z7352,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2662,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4384 u36 36) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z6773,Z989,Z989⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z7707,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,(R u88 Z2905 88)⟩,⟨⟨Z388,(R (R Z4741 u8 8) u36 36),Z388,Z388⟩,⟨(R u88 (R Z1249 u87 87) 88),Z6935,(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,Z2365,Z3175⟩,⟨⟨(R Z669 u69 69),Z5592,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1482 85),Z7089,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R Z2483 u108 108),Z3300⟩,⟨⟨Z775,Z6249,Z775,Z775⟩,⟨(R u88 Z1652 88),Z7396,(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2687,Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4524,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z6800,Z1029,Z1029⟩,⟨(R (R Z2164 u98 98) u108 108),Z7772,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4861 u8 8) u36 36),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u10 Z1327 10),Z6984,(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R Z2403 u175 175),Z3200⟩,⟨⟨Z685,(R (R Z5758 u36 36) u42 42),Z685,Z685⟩,⟨Z1518,Z7144,Z1518,Z1518⟩,(R u34 Z2557 34),Z3316⟩,⟨⟨Z815,Z6504,Z815,Z815⟩,⟨Z1854,Z7457,Z1854,Z1854⟩,Z2764,(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4588 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z6855,Z1115,Z1115⟩,⟨(R u44 Z2230 44),Z7812,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z544 91),(R Z5017 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z7015,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2434,(R u119 Z3245 119)⟩,⟨⟨Z713,Z5870,Z713,Z713⟩,⟨Z1550,Z7293,Z1550,Z1550⟩,(R u119 Z2621 119),Z3593⟩,⟨⟨(R u1 Z833 1),Z6620,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 Z1895 101),Z7487,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u119 (R (R Z2854 u87 87) u117 117) 119),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z6737,Z930,Z930⟩,⟨(R u101 Z1988 101),Z7558,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u119 (R u88 Z2892 88) 119)⟩,⟨⟨(R Z348 u69 69),Z4680,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1141,Z6897,Z1141,Z1141⟩,(R u101 Z2322 101),(R u57 Z3112 57)⟩,⟨⟨Z621,(R Z5150 u36 36),Z621,Z621⟩,⟨(R u91 Z1424 91),Z7067,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2454 44),Z3279⟩,⟨⟨Z757,Z6098,Z757,Z757⟩,⟨(R Z1627 u24 24),Z7371,(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z2671 u36 36) u180 180),Z3835⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4428,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1011 u24 24),Z6779,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2056,Z7718,Z2056,Z2056⟩,(R u121 Z2933 121)⟩,⟨⟨Z392,(R (R Z4759 u8 8) u42 42),Z392,Z392⟩,⟨(R u88 Z1253 88),Z6941,(R u88 Z1253 88),(R u88 Z1253 88)⟩,Z2371,Z3180⟩,⟨⟨Z673,(R Z5618 u42 42),Z673,Z673⟩,⟨Z1500,Z7094,Z1500,Z1500⟩,(R Z2487 u108 108),Z3304⟩,⟨⟨Z784,Z6293,Z784,Z784⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7405,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2691,Z3886⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4540,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u88 Z1034 88),Z6805,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7783,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u10 Z460 10),(R (R Z4870 u8 8) u42 42),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R Z1354 u74 74),Z6989,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2414,Z3204⟩,⟨⟨(R u10 Z689 10),(R Z5783 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1531,Z7149,Z1531,Z1531⟩,Z2574,Z3508⟩,⟨⟨Z819,Z6516,Z819,Z819⟩,⟨(R Z1867 u98 98),Z7463,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R Z2779 u38 38) u182 182),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R Z4608 u42 42),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z6860,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7837,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z554 91),(R Z5026 u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z7026,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2438,Z3260⟩,⟨⟨(R Z720 u74 74),Z5969,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1559 27),Z7301,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u119 Z2632 119),Z3615⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6697,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1934 101),Z7518,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u119 (R (R Z2858 u87 87) u117 117) 119),(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z6743,Z935,Z935⟩,⟨(R u119 (R u101 Z1998 101) 119),Z7565,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,Z2896⟩,⟨⟨Z380,Z4700,Z380,Z380⟩,⟨(R u88 Z1240 88),Z6918,(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R (R (R Z2351 u38 38) u42 42) u174 174),(R u121 Z3138 121)⟩,⟨⟨(R Z644 u141 141),Z5180,(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u91 Z1428 91),Z7074,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2465,Z3283⟩,⟨⟨Z761,Z6126,Z761,Z761⟩,⟨(R u88 Z1640 88),Z7376,(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2677,Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4448,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1016 88),Z6787,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2060,Z7723,Z2060,Z2060⟩,(R u121 Z2939 121)⟩,⟨⟨(R u88 Z396 88),(R (R Z4789 u8 8) u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6950,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2378,Z3192⟩,⟨⟨(R u10 Z677 10),Z5747,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1505,Z7123,Z1505,Z1505⟩,(R u121 Z2516 121),Z3308⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z6316,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z7436,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,Z2697,(R Z3988 u8 8)⟩⟩,⟨⟨⟨Z185,(R (R Z4556 u36 36) u42 42),Z185,Z185⟩,⟨(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),Z6834,(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1091 u69 69) 85) u87 87) u117 117)⟩,⟨Z2196,Z7790,Z2196,Z2196⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z4899 u8 8),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1358 u74 74),Z7004,(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2421,Z3208⟩,⟨⟨Z699,(R Z5793 u42 42),Z699,Z699⟩,⟨Z1537,Z7160,Z1537,Z1537⟩,Z2585,Z3539⟩,⟨⟨Z823,Z6530,Z823,Z823⟩,⟨(R u37 Z1880 37),Z7474,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2800 u117 117),Z4080⟩⟩,⟨⟨⟨Z287,Z4624,Z287,Z287⟩,⟨(R u85 Z1129 85),Z6873,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u37 Z2281 37),(R u44 Z3069 44)⟩,⟨⟨Z565,(R Z5064 u42 42),Z565,Z565⟩,⟨(R u91 Z1393 91),Z7031,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u44 Z2442 44),Z3267⟩,⟨⟨Z724,Z6008,Z724,Z724⟩,⟨(R u27 Z1566 27),Z7312,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2648,Z3718⟩,⟨⟨Z888,Z6717,Z888,Z888⟩,⟨(R u101 Z1941 101),Z7533,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2873,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4332 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z6764,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z7701,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,(R u88 Z2900 88)⟩,⟨⟨Z384,Z4720,Z384,Z384⟩,⟨(R u88 Z1244 88),Z6927,(R u88 Z1244 88),(R u88 Z1244 88)⟩,Z2358,Z3158⟩,⟨⟨Z660,(R (R Z5464 u36 36) u42 42),Z660,Z660⟩,⟨(R Z1469 u21 21),Z7079,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2475,Z3294⟩,⟨⟨Z770,Z6148,Z770,Z770⟩,⟨(R u88 Z1647 88),Z7387,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2683,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4476 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z6792,Z1025,Z1025⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z7729,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,(R u121 Z2944 121)⟩,⟨⟨Z401,(R (R Z4828 u8 8) u36 36),Z401,Z401⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6955,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2382,Z3196⟩,⟨⟨Z681,Z5751,Z681,Z681⟩,⟨Z1512,Z7137,Z1512,Z1512⟩,Z2541,Z3312⟩,⟨⟨Z811,Z6497,Z811,Z811⟩,⟨Z1815,Z7441,Z1815,Z1815⟩,(R u37 Z2708 37),(R Z4004 u8 8)⟩⟩,⟨⟨⟨Z189,(R Z4572 u36 36),Z189,Z189⟩,⟨Z1095,Z6848,Z1095,Z1095⟩,⟨(R Z2220 u108 108),Z7805,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z512,(R Z4911 u36 36),Z512,Z512⟩,⟨(R u91 Z1379 91),Z7010,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2430,(R Z3233 u55 55)⟩,⟨⟨Z706,(R Z5804 u42 42),Z706,Z706⟩,⟨Z1545,Z7166,Z1545,Z1545⟩,(R Z2592 u98 98),Z3572⟩,⟨⟨Z827,Z6572,Z827,Z827⟩,⟨(R u101 Z1889 101),Z7479,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2804 u117 117),Z4096⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4644,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u88 Z1133 88),Z6885,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u101 Z2304 101),Z3096⟩,⟨⟨(R u44 Z583 44),Z5084,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1400 27),Z7054,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u44 Z2446 44),Z3271⟩,⟨⟨Z738,Z6020,Z738,Z738⟩,⟨(R u91 Z1580 91),Z7345,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2654,Z3786⟩,⟨⟨Z901,Z6725,Z901,Z901⟩,⟨(R u37 Z1960 37),Z7541,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z2884 u24 24) u55 55),(R Z4216 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4276 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z922,Z6732,Z922,Z922⟩,⟨(R u101 Z1985 101),Z7554,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u119 (R u88 Z2889 88) 119)⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4668,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1138,Z6893,Z1138,Z1138⟩,(R u101 Z2316 101),(R Z3103 u108 108)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5123,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z7063,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2451,Z3276⟩,⟨⟨Z753,Z6080,Z753,Z753⟩,⟨(R u91 Z1598 91),Z7362,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2665,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4412 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z6774,Z992,Z992⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z7708,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u88 Z389 88),(R (R Z4742 u8 8) u42 42),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u88 (R Z1250 u87 87) 88),Z6937,(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,Z2367,Z3177⟩,⟨⟨(R Z670 u69 69),Z5602,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1487 85),Z7090,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2484 u108 108),Z3301⟩,⟨⟨Z776,Z6269,Z776,Z776⟩,⟨Z1655,Z7400,Z1655,Z1655⟩,Z2688,Z3881⟩⟩,⟨⟨⟨Z139,Z4528,Z139,Z139⟩,⟨Z1031,Z6801,Z1031,Z1031⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7773,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),(R (R Z4862 u8 8) u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1329,Z6986,Z1329,Z1329⟩,(R Z2404 u175 175),Z3201⟩,⟨⟨Z686,(R Z5764 u36 36),Z686,Z686⟩,⟨Z1528,Z7146,Z1528,Z1528⟩,(R u34 Z2560 34),Z3339⟩,⟨⟨Z816,Z6509,Z816,Z816⟩,⟨Z1863,Z7458,Z1863,Z1863⟩,(R (R Z2774 u38 38) u182 182),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4592 u42 42),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z6857,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u44 Z2233 44),Z7833,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z546 91),(R Z5019 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z7022,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2435,(R u119 Z3246 119)⟩,⟨⟨Z717,Z5871,Z717,Z717⟩,⟨Z1552,Z7296,Z1552,Z1552⟩,(R u119 Z2626 119),Z3595⟩,⟨⟨(R u1 Z840 1),Z6659,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 Z1898 101),Z7514,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u119 (R (R Z2855 u87 87) u117 117) 119),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z6739,Z931,Z931⟩,⟨(R u101 Z1995 101),Z7560,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u119 Z2893 119)⟩,⟨⟨(R (R Z349 u69 69) u87 87),Z4684,(R (R Z349 u69 69) u87 87),(R (R Z349 u69 69) u87 87)⟩,⟨(R (R (R Z1170 u21 21) u24 24) u55 55),Z6898,(R (R (R Z1170 u21 21) u24 24) u55 55),(R (R (R Z1170 u21 21) u24 24) u55 55)⟩,Z2325,(R u57 Z3118 57)⟩,⟨⟨(R Z640 u141 141),(R Z5158 u42 42),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1425 91),Z7068,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2455,Z3280⟩,⟨⟨Z758,Z6100,Z758,Z758⟩,⟨(R Z1628 u24 24),Z7372,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z2673 u36 36) u180 180),Z3837⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4432 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1012 u24 24),Z6782,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2057,Z7719,Z2057,Z2057⟩,(R u121 Z2934 121)⟩,⟨⟨(R u88 Z393 88),(R Z4778 u8 8),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1254,Z6942,Z1254,Z1254⟩,Z2374,Z3186⟩,⟨⟨Z674,(R Z5619 u42 42),Z674,Z674⟩,⟨Z1501,Z7119,Z1501,Z1501⟩,(R u57 Z2490 57),Z3305⟩,⟨⟨Z787,Z6305,Z787,Z787⟩,⟨Z1765,Z7407,Z1765,Z1765⟩,Z2692,(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4544,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1039,Z6830,Z1039,Z1039⟩,⟨Z2170,Z7784,Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z462 10),(R (R Z4873 u8 8) u42 42),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1355,Z6991,Z1355,Z1355⟩,Z2416,Z3205⟩,⟨⟨(R u10 Z690 10),(R Z5786 u36 36),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1533,Z7151,Z1533,Z1533⟩,Z2578,Z3509⟩,⟨⟨Z820,Z6522,Z820,Z820⟩,⟨(R (R Z1868 u98 98) u108 108),Z7464,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2790,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z4612 u42 42),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1126 85),Z6869,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z7839,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z555 91),(R Z5027 u42 42),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z7027,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2439,Z3264⟩,⟨⟨Z721,Z5997,Z721,Z721⟩,⟨(R u27 Z1560 27),Z7302,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u119 Z2639 119),Z3616⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6713,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1935 101),Z7519,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2859,(R Z4156 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z6744,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1999 101),Z7697,(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2897⟩,⟨⟨Z381,Z4704,Z381,Z381⟩,⟨(R u88 Z1241 88),Z6921,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R (R Z2353 u38 38) u174 174),(R u121 Z3143 121)⟩,⟨⟨Z647,Z5187,Z647,Z647⟩,⟨(R u91 Z1429 91),Z7076,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2469,Z3284⟩,⟨⟨Z764,Z6128,Z764,Z764⟩,⟨(R u88 Z1641 88),Z7383,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2680,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z6788,Z1018,Z1018⟩,⟨Z2061,Z7724,Z2061,Z2061⟩,(R u121 Z2940 121)⟩,⟨⟨Z397,(R Z4802 u8 8),Z397,Z397⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6951,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2379,Z3193⟩,⟨⟨(R u10 Z678 10),Z5748,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1507,Z7124,Z1507,Z1507⟩,(R u121 Z2523 121),Z3309⟩,⟨⟨Z804,Z6333,Z804,Z804⟩,⟨Z1799,Z7438,Z1799,Z1799⟩,Z2698,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z4560 u36 36),Z186,Z186⟩,⟨(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),Z6835,(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117),(R (R (R u85 (R Z1092 u69 69) 85) u87 87) u117 117)⟩,⟨Z2214,Z7795,Z2214,Z2214⟩,(R u121 Z2978 121)⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z4901 u8 8),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1364 27),Z7005,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2424,Z3209⟩,⟨⟨Z700,(R Z5798 u42 42),Z700,Z700⟩,⟨Z1539,Z7162,Z1539,Z1539⟩,(R Z2588 u98 98),Z3543⟩,⟨⟨Z824,Z6531,Z824,Z824⟩,⟨(R u37 Z1881 37),Z7475,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2801 u117 117),(R Z4084 u36 36)⟩⟩,⟨⟨⟨Z293,Z4628,Z293,Z293⟩,⟨(R u85 Z1130 85),Z6875,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u37 Z2284 37),Z3074⟩,⟨⟨(R u10 Z576 10),Z5067,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1395 27),Z7033,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2443,Z3268⟩,⟨⟨Z726,Z6017,Z726,Z726⟩,⟨(R u27 Z1570 27),Z7315,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2649,Z3763⟩,⟨⟨Z894,Z6720,Z894,Z894⟩,⟨(R Z1957 u98 98),Z7535,(R Z1957 u98 98),(R Z1957 u98 98)⟩,Z2876,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4348,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z6768,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z7702,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,(R u88 Z2901 88)⟩,⟨⟨(R u88 Z385 88),Z4724,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1245 88),Z6929,(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2359,Z3172⟩,⟨⟨(R Z665 u69 69),(R Z5475 u42 42),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1470,Z7081,Z1470,Z1470⟩,Z2476,Z3295⟩,⟨⟨Z772,Z6233,Z772,Z772⟩,⟨Z1648,Z7388,Z1648,Z1648⟩,Z2684,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4480 u42 42),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1026 88),Z6795,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u121 Z2093 121),Z7731,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2945 121)⟩,⟨⟨Z406,(R Z4832 u8 8),Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6956,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2388,Z3197⟩,⟨⟨(R u10 Z682 10),Z5752,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1513,Z7139,Z1513,Z1513⟩,(R u34 Z2544 34),Z3313⟩,⟨⟨Z812,Z6501,Z812,Z812⟩,⟨Z1817,Z7443,Z1817,Z1817⟩,Z2753,(R Z4008 u8 8)⟩⟩,⟨⟨⟨Z190,(R Z4576 u36 36),Z190,Z190⟩,⟨Z1112,Z6850,Z1112,Z1112⟩,⟨(R Z2221 u108 108),Z7807,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z518 27),(R Z4912 u42 42),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1380 91),Z7011,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2431,Z3234⟩,⟨⟨Z707,Z5847,Z707,Z707⟩,⟨Z1546,Z7167,Z1546,Z1546⟩,(R Z2593 u98 98),Z3575⟩,⟨⟨Z828,Z6580,Z828,Z828⟩,⟨(R u101 Z1890 101),Z7480,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2805,Z4100⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4652,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u88 Z1134 88),Z6886,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u101 Z2307 101),(R Z3099 u108 108)⟩,⟨⟨Z596,Z5085,Z596,Z596⟩,⟨(R u27 Z1401 27),Z7057,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u44 Z2447 44),Z3272⟩,⟨⟨Z739,Z6029,Z739,Z739⟩,⟨(R u91 Z1585 91),Z7347,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2656,Z3787⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z6726,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u37 Z1962 37),Z7542,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2885 u24 24),Z4244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4280 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z6733,Z924,Z924⟩,⟨(R u101 Z1986 101),Z7556,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u119 Z2890 119)⟩,⟨⟨(R Z326 u135 135),Z4672,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1139,Z6895,Z1139,Z1139⟩,(R u101 Z2317 101),Z3105⟩,⟨⟨(R Z616 u108 108),Z5124,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1422 91),Z7064,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2452 44),Z3277⟩,⟨⟨Z754,Z6090,Z754,Z754⟩,⟨Z1606,Z7364,Z1606,Z1606⟩,(R (R Z2668 u36 36) u180 180),Z3830⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4416 u87 87),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1003,Z6776,Z1003,Z1003⟩,⟨Z2054,Z7709,Z2054,Z2054⟩,(R u121 Z2931 121)⟩,⟨⟨Z390,(R Z4749 u8 8),Z390,Z390⟩,⟨(R u88 (R Z1251 u87 87) 88),Z6938,(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,Z2368,Z3178⟩,⟨⟨Z671,(R (R Z5608 u36 36) u42 42),Z671,Z671⟩,⟨(R u85 Z1493 85),Z7091,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2485,Z3302⟩,⟨⟨Z777,Z6270,Z777,Z777⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7402,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2689,Z3882⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨(R u88 Z1032 88),Z6802,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7775,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z450 65),(R (R Z4865 u8 8) u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,Z6987,Z1344,Z1344⟩,(R Z2406 u175 175),Z3202⟩,⟨⟨Z687,(R Z5766 u36 36),Z687,Z687⟩,⟨Z1529,Z7147,Z1529,Z1529⟩,Z2563,Z3341⟩,⟨⟨Z817,Z6512,Z817,Z817⟩,⟨(R (R Z1865 u98 98) u108 108),Z7460,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R (R Z2776 u38 38) u182 182),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4596 u42 42),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z6858,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨(R u44 Z2242 44),Z7834,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z548 91),(R Z5021 u42 42),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),Z7023,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u44 Z2436 44),(R u119 Z3251 119)⟩,⟨⟨(R Z718 u74 74),Z5872,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1554 27),Z7298,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u119 Z2627 119),Z3596⟩,⟨⟨(R u65 Z859 65),Z6689,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z7516,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,(R u119 (R (R Z2856 u87 87) u117 117) 119),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4300,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z6740,Z932,Z932⟩,⟨(R u119 (R u101 Z1996 101) 119),Z7561,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,(R u119 (R u88 Z2894 88) 119)⟩,⟨⟨(R (R Z350 u69 69) u87 87),Z4688,(R (R Z350 u69 69) u87 87),(R (R Z350 u69 69) u87 87)⟩,⟨(R u88 Z1238 88),Z6900,(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2329,(R u121 Z3132 121)⟩,⟨⟨(R Z642 u141 141),(R Z5163 u42 42),(R Z642 u141 141),(R Z642 u141 141)⟩,⟨(R u91 Z1426 91),Z7071,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2463,Z3281⟩,⟨⟨Z759,Z6106,Z759,Z759⟩,⟨Z1629,Z7373,Z1629,Z1629⟩,Z2675,Z3841⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4436 u42 42),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1014 u24 24),Z6784,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2058,Z7720,Z2058,Z2058⟩,(R u121 Z2935 121)⟩,⟨⟨Z394,(R Z4781 u8 8),Z394,Z394⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6943,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2376,Z3187⟩,⟨⟨Z675,Z5641,Z675,Z675⟩,⟨Z1502,Z7120,Z1502,Z1502⟩,(R u57 Z2499 57),Z3306⟩,⟨⟨Z796,Z6313,Z796,Z796⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z7408,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,Z2693,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z4548,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u85 Z1073 85),Z6831,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u44 Z2171 44),Z7786,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z471 10),(R Z4881 u8 8),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1356 u74 74),Z7001,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2418,Z3206⟩,⟨⟨Z691,(R Z5789 u42 42),Z691,Z691⟩,⟨Z1534,Z7158,Z1534,Z1534⟩,Z2580,Z3512⟩,⟨⟨Z821,Z6524,Z821,Z821⟩,⟨(R (R Z1870 u98 98) u108 108),Z7465,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2792,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R Z4616 u42 42),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 Z1127 85),Z6870,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2276,Z7841,Z2276,Z2276⟩,Z3052⟩,⟨⟨(R u91 Z557 91),Z5038,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z7028,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 Z2440 44),Z3265⟩,⟨⟨(R Z722 u74 74),Z5999,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1564 27),Z7303,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2644,Z3619⟩,⟨⟨Z883,Z6715,Z883,Z883⟩,⟨(R u101 Z1939 101),Z7521,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2870,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4324,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z6745,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z7699,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u88 Z2898 88)⟩,⟨⟨(R u88 Z382 88),Z4712,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1242 88),Z6924,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R (R (R Z2354 u38 38) u42 42) u174 174),(R u121 Z3144 121)⟩,⟨⟨Z648,Z5216,Z648,Z648⟩,⟨(R u91 Z1430 91),Z7077,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2470,Z3291⟩,⟨⟨Z765,Z6145,Z765,Z765⟩,⟨(R u88 Z1643 88),Z7384,(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2681,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4464,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1021 88),Z6789,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2062,Z7726,Z2062,Z2062⟩,(R u121 Z2941 121)⟩,⟨⟨(R u88 Z398 88),(R Z4807 u8 8),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6953,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2380,Z3194⟩,⟨⟨Z679,Z5749,Z679,Z679⟩,⟨Z1510,Z7125,Z1510,Z1510⟩,(R u121 Z2529 121),Z3310⟩,⟨⟨Z807,Z6386,Z807,Z807⟩,⟨Z1813,Z7439,Z1813,Z1813⟩,Z2699,(R (R Z3996 u8 8) u87 87)⟩⟩,⟨⟨⟨Z187,(R Z4564 u36 36),Z187,Z187⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6836,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z2217 u108 108),Z7803,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4903 u8 8),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u27 Z1377 27),Z7006,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2427,Z3210⟩,⟨⟨Z701,(R Z5799 u42 42),Z701,Z701⟩,⟨Z1542,Z7163,Z1542,Z1542⟩,(R Z2590 u98 98),Z3563⟩,⟨⟨Z825,Z6532,Z825,Z825⟩,⟨(R u37 Z1885 37),Z7476,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2802 u117 117),(R Z4088 u42 42)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4636,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1131 85),Z6878,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u37 Z2285 37),Z3089⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5079 u42 42),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1398 27),Z7035,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2444,Z3269⟩,⟨⟨Z728,Z6018,Z728,Z728⟩,⟨(R u27 Z1571 27),Z7316,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2651,Z3776⟩,⟨⟨Z896,Z6722,Z896,Z896⟩,⟨Z1958,Z7538,Z1958,Z1958⟩,(R Z2880 u55 55),Z4184⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4360,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z977 91),Z6770,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z7704,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,(R u88 Z2903 88)⟩,⟨⟨Z386,Z4728,Z386,Z386⟩,⟨(R u88 Z1247 88),Z6931,(R u88 Z1247 88),(R u88 Z1247 88)⟩,Z2361,Z3173⟩,⟨⟨(R Z666 u69 69),(R Z5479 u42 42),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1475 85),Z7084,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2477,Z3296⟩,⟨⟨Z773,Z6235,Z773,Z773⟩,⟨(R u88 Z1649 88),Z7389,(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2685,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4516 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1027 88),Z6797,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u121 Z2102 121),Z7770,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2946⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4857 u8 8),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1307,Z6958,Z1307,Z1307⟩,Z2389,Z3198⟩,⟨⟨(R u10 Z683 10),(R (R Z5754 u36 36) u42 42),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1515,Z7140,Z1515,Z1515⟩,(R u34 Z2553 34),Z3314⟩,⟨⟨Z813,Z6502,Z813,Z813⟩,⟨Z1850,Z7453,Z1850,Z1850⟩,Z2755,(R (R Z4012 u8 8) u36 36)⟩⟩,⟨⟨⟨Z192,(R Z4580 u36 36),Z192,Z192⟩,⟨Z1113,Z6851,Z1113,Z1113⟩,⟨Z2222,Z7808,Z2222,Z2222⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z531 27),(R (R Z5012 u36 36) u42 42),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),Z7012,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2432,(R u119 Z3239 119)⟩,⟨⟨Z711,Z5858,Z711,Z711⟩,⟨Z1547,Z7169,Z1547,Z1547⟩,Z2594,Z3577⟩,⟨⟨Z829,Z6598,Z829,Z829⟩,⟨(R u101 Z1891 101),Z7482,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u119 Z2837 119),Z4108⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4656,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u88 Z1135 88),Z6887,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u101 Z2310 101),Z3100⟩,⟨⟨Z608,Z5116,Z608,Z608⟩,⟨(R u27 Z1402 27),Z7059,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u44 Z2448 44),Z3273⟩,⟨⟨Z742,Z6031,Z742,Z742⟩,⟨(R u91 Z1586 91),Z7348,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2658,Z3789⟩,⟨⟨(R (R Z907 u2 2) u146 146),Z6727,(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u37 Z1969 37),Z7543,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u119 Z2886 119),Z4256⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25104 ok25104)
