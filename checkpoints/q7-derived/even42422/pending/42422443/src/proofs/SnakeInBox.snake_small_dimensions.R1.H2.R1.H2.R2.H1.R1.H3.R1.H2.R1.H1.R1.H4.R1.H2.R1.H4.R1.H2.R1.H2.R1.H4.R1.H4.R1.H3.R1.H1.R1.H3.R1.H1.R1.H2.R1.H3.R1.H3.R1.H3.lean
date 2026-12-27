import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s38762 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 1153006175592677402) (lf 57349)) (node (lf 3825541157) (lf 1026927930309902400) (lf 3825541157) (lf 3825541157)) (node (lf 1925259) (lf 1116987273641852972) (lf 1925259) (lf 1925259)) (node (lf 1117020816129425576) (lf 738671712144752660) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 927837190347636870) (lf 3211615) (lf 1071984265401319528) (lf 927837190347636870)) (node (lf 483379) (lf 1144040762276560998) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372022478413690945710) (lf 1044943974597197894) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 1035935126880305176) (lf 1062977067220303976) (lf 1269787)) (node (lf 4362559517) (lf 7822194192156302082076) (lf 4362559517) (lf 4362559517)) (node (lf 9298154428528259072156) (lf 12013633604) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141303956283625) (lf 1044925283033743396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123708011454623) (lf 1144021519011135528) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 1144000075715706908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 129753110470764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841345) (lf 96766955913236) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335431) (lf 3375413) (lf 8707908122574102265882) (lf 1335431)) (node (lf 3959808045) (lf 1035937878545055816) (lf 3959808045) (lf 3959808045)) (node (lf 6375989319) (lf 8265042163909842763828) (lf 6375989319) (lf 6375989319)) (node (lf 1126030764565946594) (lf 84671791300634) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801187861) (lf 3195245) (lf 1044925280483311652) (lf 46732801187861)) (node (lf 466983) (lf 7822194189957278826520) (lf 466983) (lf 466983)) (node (lf 66526963769417) (lf 1135017065582559304) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007267) (lf 1062971567246245982) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 900805696709787676) (lf 1044956066809086020) (lf 8043618171440365453450)) (node (lf 8389042205) (lf 7084360458003596869660) (lf 8389042205) (lf 8389042205)) (node (lf 140202833862871) (lf 140749501988992) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816747) (lf 127552879132740) (lf 17114816747) (lf 17114816747))) (node (node (lf 15235080355) (lf 1135001673426501676) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 8486340035802906968104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 16577331288) (lf 61029808136231) (lf 61029808136231)) (node (lf 70926084087873) (lf 1153002877057794068) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 11812470872) (lf 10000375941)) (node (lf 129754184655012) (lf 1117009268907638868) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698586323) (lf 9298059835337991585850) (lf 14698586323) (lf 14698586323)) (node (lf 139104127590605) (lf 130852622270574) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 3506547) (lf 9445732855025110859812) (lf 7822122132367603810436)) (node (lf 2023591) (lf 8265096191712208519192) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 1117015860944175200) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 999880490666934292) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572181645) (lf 1134992877333479452) (lf 8560280150977884684358) (lf 121506572181645)) (node (lf 17114341567) (lf 8265042150715703230492) (lf 17114341567) (lf 17114341567)) (node (lf 70925010329693) (lf 98416223354900) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 1062977064938602600) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229436579) (lf 878307492533633076) (lf 125906229436579) (lf 125906229436579)) (node (lf 729161) (lf 1116985074618597416) (lf 729161) (lf 729161)) (node (lf 66527500755045) (lf 135805658841156) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564758855778496) (lf 87971265544218) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 598057) (lf 3244369) (lf 999907979665588294) (lf 598057)) (node (lf 1071953480082833550) (lf 1117015862219309152) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134155184283858) (lf 9371846814931498893376) (lf 134155184283858) (lf 134155184283858)) (node (lf 69826438324327) (lf 122057602990174) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671546503) (lf 3408255) (lf 990900781484572742) (lf 10671546503)) (node (lf 12953526441) (lf 9297870667660967264284) (lf 12953526441) (lf 12953526441)) (node (lf 105181121531399715726917660) (lf 9530605619) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16443416757) (lf 11812470926) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326799) (lf 878300894658461736) (lf 9445732885811436437596) (lf 122606352326799)) (node (lf 141300197630113) (lf 8412724189696705167388) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589668512) (lf 1062947928685772826) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985951) (lf 87970862891028) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8412526040113757855876) (lf 1008913531397734458) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876611) (lf 864785693971841068) (lf 876611) (lf 876611)) (node (lf 66528037642281) (lf 81373391061012) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 96767358566426) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3408169) (lf 990876586591584282) (lf 548871)) (node (lf 128104447402149) (lf 1116998270033264704) (lf 128104447402149) (lf 128104447402149)) (node (lf 761933) (lf 9371846805035894243374) (lf 761933) (lf 761933)) (node (lf 1925227) (lf 81373256417300) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3408225) (lf 96768029655076) (lf 1812111379)) (node (lf 1466531) (lf 138551552344176) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 1008916275210747976) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926084202601) (lf 120955675050072) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 50031738707987) (lf 1144021517937393688) (lf 108857557303364) (lf 50031738707987)) (node (lf 8389091381) (lf 9150359765465805717532) (lf 8389091381) (lf 8389091381)) (node (lf 53332690034719) (lf 12013633624) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445854497302812360888) (lf 108863463473222) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 123708011454617) (lf 837764093187670060) (lf 123708011454617) (lf 123708011454617)) (node (lf 56630687899719) (lf 7822320294045380313118) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 130852622098542) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023743073) (lf 999895884232376340) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1597579) (lf 3506487) (lf 96768030408740) (lf 1597579)) (node (lf 1342130966965354530) (lf 1117002668079775816) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16040714439) (lf 9298167918430513791028) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930661) (lf 1062934183850901530) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 8117459195324550135844) (lf 83418980840616371454885892)) (node (lf 1515699) (lf 7822230218754297856024) (lf 1515699) (lf 1515699)) (node (lf 103971162662587912732344344) (lf 8265105231896812109908) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023651) (lf 1071984264059142248) (lf 2023651) (lf 2023651))) (node (node (lf 51129237069845) (lf 954870333855924252) (lf 1062971565098647620) (lf 51129237069845)) (node (lf 1564735) (lf 7379535384781250838556) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 16577200270) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 990900779202871366) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528357437477) (lf 878304193596047406) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259987013) (lf 8265042157312772997160) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777095) (lf 130853897633902) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002305) (lf 1062930883168370708) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3211591) (lf 129754184548460) (lf 1105927)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1008908578629353530) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135037413930598604) (lf 891802895568650276) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 8781713118765142343716) (lf 7822230220957885309060)) (node (lf 3825639465) (lf 9150548914451132366872) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 9372063005305799114848) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 87971266150426) (lf 7852564565) (lf 7852564565))) (node (node (lf 990878240020267148) (lf 878296495940796446) (lf 8781713137456840015942) (lf 990878240020267148)) (node (lf 12819226783) (lf 9298059818845317169180) (lf 12819226783) (lf 12819226783)) (node (lf 6510321753) (lf 1071955127537877012) (lf 6510321753) (lf 6510321753)) (node (lf 1153060609606975724) (lf 1153051256509431916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99517145063557) (lf 1008913530995081268) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646790) (lf 7379508371979579588652) (lf 1646790) (lf 1646790)) (node (lf 62129454243913) (lf 135805524607064) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227907) (lf 1044923084815794202) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171595) (lf 3391829) (lf 120957017227352) (lf 1171595)) (node (lf 97318524526761) (lf 1144037463741677664) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269653364884) (lf 9371954901322555981888) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110621361578709332567638062) (lf 140749300662400) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1253401) (lf 3309953) (lf 1071965574777389126) (lf 1253401)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 98416223944724) (lf 139103322218715) (lf 139103322218715)) (node (lf 974935) (lf 120957017636956) (lf 974935) (lf 974935))) (node (node (lf 122606218076303) (lf 900827139132686376) (lf 9445795936206219739228) (lf 122606218076303)) (node (lf 1153027620231053472) (lf 9298167905236374257692) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504023779) (lf 135800693194788) (lf 15504023779) (lf 15504023779)) (node (lf 140204578824415) (lf 999887088139354132) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912598055) (lf 102263910432826) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 8486403088396713525292) (lf 1679555) (lf 1679555)) (node (lf 108807751488355205353373736) (lf 11812323468) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490073) (lf 999895884635029530) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 8191345245313766752282) (lf 9518817198302440767492)) (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 7315628109) (lf 7822257255745224917044) (lf 7315628109) (lf 7315628109)) (node (lf 8255299691) (lf 1062930885316018196) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161191059) (lf 3391845) (lf 999895885306118180) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 1135043458626453624) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882121) (lf 8486529204579442917448) (lf 66526426882121) (lf 66526426882121)) (node (lf 7584194665) (lf 130851279847512) (lf 7584194665) (lf 7584194665))) (node (node (lf 10404369013426366930962) (lf 774704907143184412) (lf 1062958370958917700) (lf 10404369013426366930962)) (node (lf 4362510381) (lf 7822203199355556839452) (lf 4362510381) (lf 4362510381)) (node (lf 69825364418591) (lf 122057804316766) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 127555161145448) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079192) (lf 900827139401121836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 127008023060679) (lf 9298167906335885885470) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081079461) (lf 990890335318802468) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590881) (lf 1153018271563251732) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 990882088713158692) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 963886881576763476) (lf 7315234853) (lf 7315234853)) (node (lf 16040714383) (lf 8265006138411358617658) (lf 16040714383) (lf 16040714383)) (node (lf 110016824881924623630630988) (lf 11812470924) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 117108525670547) (lf 3309935) (lf 1071946878650351652) (lf 117108525670547)) (node (lf 2023609) (lf 7379562404179991855128) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 1135023662652325972) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 1153052355886841966) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1026906486276390940) (lf 1153049056546455620) (lf 88521223397517)) (node (lf 8523358271) (lf 837755300114546716) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 12013649988) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8658067565) (lf 129751902421080) (lf 8658067565) (lf 8658067565))) (node (node (lf 88255274378863047984037892) (lf 1008913530592428078) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 598087) (lf 9150485872852442087464) (lf 598087) (lf 598087)) (node (lf 131407143297191) (lf 120958292295748) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751841) (lf 8781641052375011262484) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 10738139204) (lf 13355835527)) (node (lf 131403519221927) (lf 1117010368419266646) (lf 131403519221927) (lf 131403519221927)) (node (lf 51133264076869) (lf 1035930176393625658) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298226494919463764140) (lf 1044925282899525668) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659603) (lf 3506553) (lf 11811881028) (lf 5838659603)) (node (lf 4362543129) (lf 6420178592157042720796) (lf 4362543129) (lf 4362543129)) (node (lf 53332555817045) (lf 1144039658134306916) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114405) (lf 84671925518362) (lf 16712114405) (lf 16712114405))) (node (node (lf 1288081174635470870) (lf 1008913529518686238) (lf 1153042459476590680) (lf 1288081174635470870)) (node (lf 1581121) (lf 954848890426392604) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 98418103107610) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609204256988) (lf 693635711039127572) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 125906229502117) (lf 107214464221236) (lf 125906229502117) (lf 125906229502117)) (node (lf 1900745) (lf 9297969755648862617644) (lf 1900745) (lf 1900745)) (node (lf 57731273269289) (lf 1112518865097424988) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 738675005847797786) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918820095354028164) (lf 3211609) (lf 999920074293493852) (lf 918820095354028164)) (node (lf 864788446912544936) (lf 1117018061242564708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 103367511432038939215151126) (lf 9298276011418640646208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773452495) (lf 122055186694212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520954929301) (lf 878304192119652376) (lf 129754184122456) (lf 88520954929301)) (node (lf 483355) (lf 756690506821730332) (lf 483355) (lf 483355)) (node (lf 139103322218701) (lf 12013797516) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023639) (lf 130852622286958) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104918) (lf 1008913530189774888) (lf 9445795942803289505896) (lf 8191210140627843104918)) (node (lf 565315) (lf 9150611967044938924060) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 12013797444) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106302) (lf 792723704303091732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15503532199) (lf 1135014320964337722) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 9298113870836938735660) (lf 1695939) (lf 1695939)) (node (lf 136904835915977) (lf 120955809661020) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277083) (lf 1153018271965904922) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 8560289133987883630618) (lf 1335429)) (node (lf 1044931881915957412) (lf 1008916277022687304) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 8265006135112823734324) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 738675010679635994) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 3424615) (lf 891802890871013412) (lf 1220629)) (node (lf 828761849185206420) (lf 6862891440528599253016) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769429) (lf 9371972920119112007752) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007733) (lf 1062970467734618204) (lf 1007733) (lf 1007733))) (node (node (lf 102814874558611) (lf 837755301926486044) (lf 127550328864836) (lf 102814874558611)) (node (lf 8389140525) (lf 9150368772665060474908) (lf 8389140525) (lf 8389140525)) (node (lf 105785658228184424395685918) (lf 129754385711212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114833147) (lf 108861181182020) (lf 17114833147) (lf 17114833147))) (node (node (lf 319523) (lf 1026927928967725100) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 774711502401011752) (lf 127008023044231) (lf 127008023044231)) (node (lf 1099008066820260004) (lf 12013928516) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926889394241) (lf 999880487445495828) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 565253) (lf 3547567) (lf 1071946882005975076) (lf 565253)) (node (lf 130304007577765) (lf 1026937276360065108) (lf 130304007577765) (lf 130304007577765)) (node (lf 925793) (lf 7896107285733515526202) (lf 925793) (lf 925793)) (node (lf 110016824868412175078228012) (lf 120957017620572) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516071190661) (lf 3482023) (lf 8781641061171104284708) (lf 99516071190661)) (node (lf 1564839) (lf 900803495874592792) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 1026943867859796064) (lf 8255135771) (lf 8255135771)) (node (lf 2007157) (lf 96766956519444) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230797) (lf 85769423708188) (lf 999907975236354118) (lf 121506572230797)) (node (lf 8523341871) (lf 7379562406379015110684) (lf 8523341871) (lf 8523341871)) (node (lf 9371950412022486253726) (lf 98417029316628) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768237) (lf 1062970467868835932) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 99517145063587) (lf 1116999921649516590) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 1026913081534218280) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266164902) (lf 135805256138820) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410592) (lf 8781713109969049321492) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 204807) (lf 3293515) (lf 129753110380612) (lf 204807)) (node (lf 131403384938639) (lf 1026943873429831776) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 1144016568390123578) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826572574827) (lf 11812307012) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268893319) (lf 3391869) (lf 129754184122436) (lf 10268893319)) (node (lf 12953526453) (lf 8264852999531353325596) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057693) (lf 1144050653250650224) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 1062934183985119258) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326811) (lf 1116999920575774750) (lf 1071986461069115480) (lf 122606352326811)) (node (lf 141300197744801) (lf 8265105201110486532124) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474209) (lf 990890334647713818) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747966) (lf 8707556838504631844884) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526040113757855906) (lf 878307492936286266) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 647235) (lf 7822257251347178405932) (lf 647235) (lf 647235)) (node (lf 66527500738633) (lf 1153057309863182440) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227913) (lf 8560027925209495666714) (lf 3227913) (lf 3227913)))) (node (node (node (lf 113811198697607) (lf 3244381) (lf 1153042461624369244) (lf 113811198697607)) (node (lf 105564995961000) (lf 1144039662764933220) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108007568553951430) (lf 8412670170690432434248) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144045712696983726) (lf 140746884644932) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828750302635278484) (lf 954870333587488792) (lf 1062970470150537308) (lf 828750302635278484)) (node (lf 1126004372998078618) (lf 6641602571436743295004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 11812306995) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 113643749955258445950943288) (lf 891802895702868004) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 106113677910173) (lf 107213658914856) (lf 106113677910173) (lf 106113677910173)) (node (lf 1859779) (lf 9150620974244193681436) (lf 1859779) (lf 1859779)) (node (lf 59930430971941) (lf 135802974896198) (lf 59930430971941) (lf 59930430971941)) (node (lf 2105473) (lf 8117306064141126238228) (lf 2105473) (lf 2105473))) (node (node (lf 15503581351) (lf 954870336271843392) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 1026915280557473836) (lf 1794243) (lf 1794243)) (node (lf 136904835899561) (lf 130851414311022) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490079) (lf 999883785980379162) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 8117459189826991996954) (lf 155653)) (node (lf 7046766629) (lf 1035935129564659776) (lf 7046766629) (lf 7046766629)) (node (lf 8634058124478226382986) (lf 1135001672419770412) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1049465172316979368) (lf 96766956503060) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927837191354310794) (lf 3244383) (lf 1071986464424575084) (lf 927837191354310794)) (node (lf 417811) (lf 136348770959472) (lf 417811) (lf 417811)) (node (lf 53332287348821) (lf 9150548940839411433544) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129856946281) (lf 1062958373106712646) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044376608787) (lf 107212585173016) (lf 1071984266475061352) (lf 17044376608787)) (node (lf 8389140539) (lf 8264916049926136627228) (lf 8389140539) (lf 8389140539)) (node (lf 9298167940976408625308) (lf 16577036356) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 136905641238713) (lf 1062939681543258148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 106113677893785) (lf 810742495423397932) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681115941660810297348) (lf 9298275991627431346204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 135805525033068) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808625) (lf 891809493175287828) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1597575) (lf 3391797) (lf 9445777885523826507802) (lf 1597575)) (node (lf 1342104577880981538) (lf 109960491827272) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449731143) (lf 9298059832039456702516) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 990876589812842522) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3244397) (lf 1062939679261229092) (lf 83417800140907063963435012)) (node (lf 516135) (lf 8412490000317058220056) (lf 516135) (lf 516135)) (node (lf 53332287234073) (lf 1144024264971518024) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007251) (lf 1071978766501003358) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 900827138327379996) (lf 1062970465587003460) (lf 8043618172539877081226)) (node (lf 8388976669) (lf 7379508363183486566428) (lf 8388976669) (lf 8388976669)) (node (lf 123710025162911) (lf 140754065391744) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816731) (lf 129751902421060) (lf 17114816731) (lf 17114816731))) (node (node (lf 1017911383462019235) (lf 1135014320024813612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 837761897184313384) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 120958292983900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 116061638510497148659695712) (lf 8707754996888236507156) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 120958091526236) (lf 11074117765)) (node (lf 129754184654988) (lf 1135023663659057236) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698602707) (lf 9371846811632964010042) (lf 14698602707) (lf 14698602707)) (node (lf 139104127590573) (lf 140748226920576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 8707908128071660404772) (lf 7822230220957885309074)) (node (lf 9076653869361316282518) (lf 954846691403137048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 1135030259722092640) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 1062930885450235924) (lf 8389566565) (lf 8389566565))) (node (node (lf 720662262378037388) (lf 1135014318951071772) (lf 8707854103567829532742) (lf 720662262378037388)) (node (lf 12819325103) (lf 8486403079600620503068) (lf 12819325103) (lf 12819325103)) (node (lf 6510338137) (lf 990890334245060628) (lf 6510338137) (lf 6510338137)) (node (lf 141304224653533) (lf 1071984264193359976) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 860233) (lf 1144006672785473576) (lf 860233) (lf 860233)) (node (lf 57731273498697) (lf 1062958375723958342) (lf 57731273498697) (lf 57731273498697)) (node (lf 1157563659344150720) (lf 891800697484918810) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4899282969) (lf 3260753) (lf 1044943975939375174) (lf 4899282969)) (node (lf 1071961176731410574) (lf 1117015865977405536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120960574963860) (lf 1008911877164236864) (lf 120960574963860) (lf 120960574963860)) (node (lf 69826438291503) (lf 127555161129064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3441023) (lf 999907980739330118) (lf 14429708439)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 105181121517887267174711324) (lf 12013650060) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 991351) (lf 10738581572) (lf 991351) (lf 991351))) (node (node (lf 122608365609119) (lf 878304193193394216) (lf 8707908158857985982556) (lf 122608365609119)) (node (lf 869299194036617376) (lf 8486511165991677591580) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140752589652128) (lf 90170691313700) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358887647) (lf 891800697082265620) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1368103) (lf 1026922978950807610) (lf 1368103) (lf 1368103)) (node (lf 876635) (lf 9298023798844391161900) (lf 876635) (lf 876635)) (node (lf 62129453998121) (lf 84671925944346) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293461) (lf 891809493577941018) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3424553) (lf 999883785980543002) (lf 286739)) (node (lf 128104984289447) (lf 1116999922857476160) (lf 128104984289447) (lf 128104984289447)) (node (lf 893005) (lf 9150611976940543574062) (lf 893005) (lf 893005)) (node (lf 7449976939) (lf 990873291277959188) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 3440993) (lf 891809494249029668) (lf 82814444134824463330082835)) (node (lf 1466515) (lf 139646433361987) (lf 1466515) (lf 1466515)) (node (lf 53332287348809) (lf 9150593976835685220424) (lf 53332287348809) (lf 53332287348809)) (node (lf 7584211049) (lf 122055186694232) (lf 7584211049) (lf 7584211049))) (node (node (lf 10404224882845128286226) (lf 878288799225069596) (lf 990900775847247940) (lf 10404224882845128286226)) (node (lf 3959791645) (lf 9297933718055750565916) (lf 3959791645) (lf 3959791645)) (node (lf 69825498701911) (lf 16577036376) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 11812323416) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 864779649745649816) (lf 878304193461829676) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 98531217821735768226848834) (lf 8486403080700132130846) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081112293) (lf 98418103189540) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023743041) (lf 1044931880506163220) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1335443) (lf 3522871) (lf 90170691452964) (lf 1335443)) (node (lf 1342130966965370914) (lf 1117002671837872200) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 13893165199) (lf 1026919678603984948) (lf 13893165199) (lf 13893165199)) (node (lf 62129722662957) (lf 1071941383105658906) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 83418980840616371656237060) (lf 3162479) (lf 990882084149723172) (lf 83418980840616371656237060)) (node (lf 1564857) (lf 810731503327019032) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 9150548947436481200212) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 1153049057351958632) (lf 2056419) (lf 2056419))) (node (node (lf 6241361947) (lf 963877533110681628) (lf 1071978764487606340) (lf 6241361947)) (node (lf 4362592315) (lf 7822257242551085383708) (lf 4362592315) (lf 4362592315)) (node (lf 122610245099679) (lf 98417297702948) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 999907978457628742) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528894308389) (lf 878307492130979886) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 8412616109902717845544) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 135802974158916) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969569) (lf 1071938082557329428) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 581639) (lf 3227975) (lf 130853696176238) (lf 581639)) (node (lf 7449600047) (lf 1026938375871692886) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 9298167921729048674362) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598572) (lf 90169349439524) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1237015) (lf 3424633) (lf 9445795905419894161444) (lf 1237015)) (node (lf 3825639449) (lf 9150593950447406153752) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 1035953266137808996) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 738675010813853722) (lf 7852564533) (lf 7852564533))) (node (node (lf 990879889489035404) (lf 878297595452440606) (lf 999920069864292440) (lf 990879889489035404)) (node (lf 17114325167) (lf 9371846795140289593372) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313305) (lf 98417029365786) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609606975708) (lf 720660612706942996) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125906229469349) (lf 1026919680415924276) (lf 125906229469349) (lf 125906229469349)) (node (lf 15570903238) (lf 7822230229749414133804) (lf 15570903238) (lf 15570903238)) (node (lf 62129454243881) (lf 135805658841176) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293443) (lf 1062937483325308954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1269899) (lf 3490133) (lf 122056528871512) (lf 1269899)) (node (lf 106114751783085) (lf 1035953271707844708) (lf 106114751783085) (lf 106114751783085)) (node (lf 134155184283796) (lf 1116998268758130752) (lf 134155184283796) (lf 134155184283796)) (node (lf 110621361578709332299202606) (lf 108861046964292) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5972893719) (lf 878287699444989976) (lf 1153030368070205510) (lf 5972893719)) (node (lf 16711622809) (lf 8264898035527627112476) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 98416626597914) (lf 139103053766813) (lf 139103053766813)) (node (lf 2040055) (lf 122056529264734) (lf 2040055) (lf 2040055))) (node (node (lf 122606218043535) (lf 954855489308098600) (lf 8781713150650979549278) (lf 122606218043535)) (node (lf 9445602264933327044768) (lf 9371954881531346681884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15772475619) (lf 12013928608) (lf 15772475619) (lf 15772475619)) (node (lf 140204578824383) (lf 1044923084413141012) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11342766243) (lf 107214866874426) (lf 11342766243) (lf 11342766243)) (node (lf 1794253) (lf 9298059827641410191404) (lf 1794253) (lf 1794253)) (node (lf 136904835916005) (lf 9530605636) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162395) (lf 1044931880908816410) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 8560280126788628873242) (lf 1106053)) (node (lf 128105521225897) (lf 954873081494143048) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906611405) (lf 8264979113515059462196) (lf 15906611405) (lf 15906611405)) (node (lf 909419) (lf 1071938084570775572) (lf 909419) (lf 909419))) (node (node (lf 10403111059) (lf 3457381) (lf 1044931881579905060) (lf 10403111059)) (node (lf 101716973625493) (lf 1144050654123114616) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 1026930673720262728) (lf 48934106505241) (lf 48934106505241)) (node (lf 8657969261) (lf 140746884644952) (lf 8657969261) (lf 8657969261))) (node (node (lf 87421711769747) (lf 878296495806578716) (lf 1071965570347876420) (lf 87421711769747)) (node (lf 4362510365) (lf 8264925057125391384604) (lf 4362510365) (lf 4362510365)) (node (lf 105785658228184424664186958) (lf 135804585345118) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523849851) (lf 129754184401004) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880453062808) (lf 1008900880973979692) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 118210990497927) (lf 1134993975838375966) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008067021611234) (lf 1062947929356861476) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590849) (lf 891794094777991188) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1089541) (lf 3375425) (lf 999889287967916068) (lf 1089541)) (node (lf 892973) (lf 1008922874092453972) (lf 892973) (lf 892973)) (node (lf 794703) (lf 864793390553235514) (lf 794703) (lf 794703)) (node (lf 110016824881924623630630956) (lf 10738565188) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117110136283283) (lf 3342703) (lf 8191345250811324891172) (lf 117110136283283)) (node (lf 1564851) (lf 7822320290746845429784) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 9150593984532266614870) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 693635716005183508) (lf 1859763) (lf 1859763))) (node (node (lf 121506840682651) (lf 1026927927893983260) (lf 1071986461069115460) (lf 121506840682651)) (node (lf 4228341807) (lf 9150422815860589019164) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 129754385727596) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 8658067549) (lf 140747018862680) (lf 8658067549) (lf 8658067549))) (node (node (lf 88255274414891845003001860) (lf 1026927929101942830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 9371846801737359360040) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 135804450734148) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751809) (lf 8707863083279293595668) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355901063) (lf 3195211) (lf 120957017227332) (lf 13355901063)) (node (lf 105015240155279) (lf 1135024766928781398) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076821) (lf 9150620990736868098106) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135037413527748780) (lf 1062939681409040420) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5838725143) (lf 3539321) (lf 120958090969156) (lf 5838725143)) (node (lf 8120705081) (lf 6862900449926877265948) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057755) (lf 9298276031209849946212) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 990876589947060250) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615255) (lf 1026907585788018718) (lf 1062971565098647640) (lf 88521357615255)) (node (lf 1441222253865320504) (lf 9150539909450900865052) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 141302345490653) (lf 135801498451994) (lf 141302345490653) (lf 141302345490653)) (node (lf 2089087) (lf 7305604288900155785236) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565637) (lf 1116999922052169780) (lf 125905692565637) (lf 125905692565637)) (node (lf 647245) (lf 9371756731943835041836) (lf 647245) (lf 647245)) (node (lf 66528037642341) (lf 1112519964609069148) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 738675007189975066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918828891447050372) (lf 3277145) (lf 1044956070567280732) (lf 918828891447050372)) (node (lf 864788446912544936) (lf 1117018065000661092) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 9372062987713613070400) (lf 122609976631495) (lf 122609976631495)) (node (lf 140203773452463) (lf 127552744915012) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349909) (lf 878307490654584856) (lf 130853695766616) (lf 101715631349909)) (node (lf 138001528610971) (lf 9150341751067296202780) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103322218653) (lf 10738565239) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 140748226936960) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843072142) (lf 1026913083346157608) (lf 9445804952201567518828) (lf 8191210140627843072142)) (node (lf 581699) (lf 9298185919634883772444) (lf 581699) (lf 581699)) (node (lf 59930162520133) (lf 10738393156) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099733975230) (lf 738671707312914452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745419427) (lf 1144021520219095098) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 1008900882047959084) (lf 1794255) (lf 1794255)) (node (lf 136904835915945) (lf 122055321288798) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293467) (lf 891797393312874522) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 8707863086577828479002) (lf 1597573)) (node (lf 1044936279962468516) (lf 1008916280780783688) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 647239) (lf 864790092018352180) (lf 647239) (lf 647239)) (node (lf 16846266603) (lf 96767359156250) (lf 16846266603) (lf 16846266603))) (node (node (lf 29138736029715) (lf 3539303) (lf 90165859614756) (lf 29138736029715)) (node (lf 1098979476296319140) (lf 6641602569237720039448) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332377) (lf 1035937872975020104) (lf 53332287332377) (lf 53332287332377)) (node (lf 111830139851395718072385586) (lf 1071977666989375580) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6862900449933387776138) (lf 837755297094647836) (lf 129749620555844) (lf 6862900449933387776138)) (node (lf 8389140509) (lf 9297942725255005323292) (lf 8389140509) (lf 8389140509)) (node (lf 123710025195735) (lf 135805524869228) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980599019) (lf 9530179652) (lf 16980599019) (lf 16980599019))) (node (node (lf 811043) (lf 1035935128222482476) (lf 811043) (lf 811043)) (node (lf 8486466157489772093634) (lf 9150359772062875484200) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099008067021611172) (lf 16577331268) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926621089889) (lf 1044916484390289428) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 1153011675298791460) (lf 2483200005)) (node (lf 130304007577741) (lf 1035944475614822484) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473472877428808) (lf 8265042167208377647162) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 110016824881924623227781164) (lf 122056529248350) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117110136316053) (lf 3359091) (lf 9445723847825856102436) (lf 117110136316053)) (node (lf 1564823) (lf 9150485864056349065240) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 9298185957018279116896) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 81373390471188) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223348365) (lf 107212853608476) (lf 1062958370959065158) (lf 88521223348365)) (node (lf 12953575611) (lf 9298023790048298139676) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 135800424661012) (lf 1843297) (lf 1843297)) (node (lf 141304224768221) (lf 1071977667123593308) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125905424130211) (lf 1135014320159031342) (lf 125905424130211) (lf 125905424130211)) (node (lf 598085) (lf 9150611973642008690728) (lf 598085) (lf 598085)) (node (lf 9076870067985174806694) (lf 129754385449028) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410560) (lf 9445795896623801139220) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2751668231) (lf 3342667) (lf 130852622024772) (lf 2751668231)) (node (lf 131404458745999) (lf 1035951072684589152) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574823) (lf 108863463456838) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429659287) (lf 3416479) (lf 130853695766596) (lf 14429659287)) (node (lf 12416622761) (lf 8412426952121298173980) (lf 12416622761) (lf 12416622761)) (node (lf 68725718556701) (lf 1144052852273938544) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 1071941383239876634) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357582479) (lf 1135014319085289502) (lf 8560289170271767347292) (lf 88521357582479)) (node (lf 106115288670369) (lf 963856089681149980) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589668572) (lf 1112510064575086618) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634616894) (lf 8781343814799604269076) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412490009117514285188) (lf 900822189384204346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 8264979109117012951084) (lf 745551) (lf 745551)) (node (lf 66527500738601) (lf 1071986465699643500) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 8707601877799440515098) (lf 3326217) (lf 3326217)))) (node (node (node (lf 113811198828687) (lf 3277149) (lf 1062971568588423262) (lf 113811198828687)) (node (lf 105564995944616) (lf 126456924340326) (lf 105564995944616) (lf 105564995944616)) (node (lf 1108007568553951382) (lf 954873079682203720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1076488969238724782) (lf 108861047111750) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 101165338640532) (lf 963877532842246168) (lf 1071977669405294684) (lf 101165338640532)) (node (lf 137451504287898) (lf 6862963500321660567580) (lf 137451504287898) (lf 137451504287898)) (node (lf 8265136760400524181660) (lf 12013928588) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 113643749955258445950812216) (lf 90169483657252) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 123705863954589) (lf 1116985075893731368) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 9371981903129110954012) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 135804451291228) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023841401) (lf 8191093040436098662420) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503515783) (lf 963877535526600768) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 9150611975841031946284) (lf 1925315) (lf 1925315)) (node (lf 128108474212521) (lf 140747018961024) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522847) (lf 1044919782925172762) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 8707755000186771390490) (lf 155655)) (node (lf 10920940896786378440740) (lf 105562445316160) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679437) (lf 1144008871808729132) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 81373256253460) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600842271574514024582) (lf 3277151) (lf 1153051257717391468) (lf 7600842271574514024582)) (node (lf 1482931) (lf 136352529055856) (lf 1482931) (lf 1482931)) (node (lf 48934106603593) (lf 9371909869724328706120) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926084202605) (lf 1071965572361470022) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 1116999920173121560) (lf 1071986465498316908) (lf 32437673631771)) (node (lf 3959857197) (lf 8412490002516081475612) (lf 3959857197) (lf 3959857197)) (node (lf 1826911) (lf 108863664783430) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1071946880798015524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863938201) (lf 878300894926897196) (lf 123705863938201) (lf 123705863938201)) (node (lf 97926681115943859833552900) (lf 9372062967922403770396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307766132963) (lf 130852622024755) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808609) (lf 96766956077076) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1204363) (lf 3359031) (lf 8781713113267584204826) (lf 1204363)) (node (lf 1342130966160048162) (lf 109958679560259) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449862223) (lf 9371846808334429126708) (lf 7449862223) (lf 7449862223)) (node (lf 68727060930667) (lf 999883789067599898) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 83418980732527781374738436) (lf 3260781) (lf 1071946878650187812) (lf 83418980732527781374738436)) (node (lf 319511) (lf 9150359763266782461976) (lf 319511) (lf 319511)) (node (lf 66526963769369) (lf 9372062992111659581512) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007219) (lf 1153043559793819742) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 954848892238331932) (lf 1071977664975962180) (lf 1286173)) (node (lf 11658900736126495326236) (lf 9297969746852769595420) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 140202833862863) (lf 98416223961108) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816699) (lf 130851414065220) (lf 17114816699) (lf 17114816699))) (node (node (lf 1351717) (lf 1144021519279570988) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 9150422822457658785832) (lf 4899528773) (lf 4899528773)) (node (lf 108203214755541699262988326) (lf 135804451422300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002361) (lf 8781541973183208931348) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 122057603154014) (lf 11074183301)) (node (lf 129753983254668) (lf 1135023667417153620) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430134419) (lf 8265096210403906191418) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 96768030244900) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 8781695104366632828964) (lf 7822230218758660702340)) (node (lf 1515577) (lf 9150539907251877609496) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 1144037459111051360) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 1071938084704993300) (lf 8389566549) (lf 8389566549))) (node (node (lf 990879889489084564) (lf 1144021518205829148) (lf 8781641079862801956934) (lf 990879889489084564)) (node (lf 12819325087) (lf 900805694897848348) (lf 12819325087) (lf 12819325087)) (node (lf 70925010329689) (lf 1062947928283119636) (lf 70925010329689) (lf 70925010329689)) (node (lf 139104664527069) (lf 1153049057486176360) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 95119098552453) (lf 954870335466537012) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047159881) (lf 6862999537914772619308) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498665) (lf 135804584968280) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162371) (lf 87971265708058) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657146372) (lf 3293521) (lf 1062958374448889926) (lf 9740205152083657146372)) (node (lf 8781505959783715618958) (lf 1135030260728823904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364884) (lf 9150593972437638709312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 110621361578709332567834702) (lf 129754184384620) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14429642887) (lf 3473791) (lf 1044943977013116998) (lf 14429642887)) (node (lf 16711688377) (lf 6862945485923151052828) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715324264476) (lf 9530605687) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1040503) (lf 108862389731398) (lf 1040503) (lf 1040503))) (node (node (lf 87421577519247) (lf 878307491728326696) (lf 8781695135152958406748) (lf 87421577519247)) (node (lf 1153027620231119024) (lf 1008892085954936860) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 98417297850404) (lf 6913040483) (lf 6913040483)) (node (lf 141304358887615) (lf 87970863054868) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3154452519) (lf 1026927929907249210) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063703106) (lf 7822320301741961707564) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 66527500509225) (lf 10738581644) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326229) (lf 96767358730266) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3457321) (lf 1062934181703254042) (lf 548883)) (node (lf 101716705222821) (lf 1135012668542779456) (lf 101716705222821) (lf 101716705222821)) (node (lf 6241755205) (lf 7084387492795500675124) (lf 6241755205) (lf 6241755205)) (node (lf 893035) (lf 999880490532716564) (lf 893035) (lf 893035))) (node (node (lf 10134659219) (lf 3514795) (lf 96768029818916) (lf 10134659219)) (node (lf 1482805) (lf 139651063988336) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 9298167929425630068808) (lf 66526963769431) (lf 66526963769431)) (node (lf 8657969263) (lf 127552744915032) (lf 8657969263) (lf 8657969263))) (node (node (lf 10404368998033204142098) (lf 756690508633669660) (lf 999907975236206660) (lf 10404368998033204142098)) (node (lf 8389091373) (lf 9371720694350722990108) (lf 8389091373) (lf 8389091373)) (node (lf 53332690001951) (lf 120958292688988) (lf 53332690001951) (lf 53332690001951)) (node (lf 1121531563521933496) (lf 120958091378780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1008894837821505688) (lf 878307491996762156) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 98530627489893313900199942) (lf 900806794409476126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 98417297096740) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023611969) (lf 1062946279015677972) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597587) (lf 3178813) (lf 891802896910827556) (lf 1597587)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1116991671688364084) (lf 16040845519) (lf 16040845519)) (node (lf 68727060930605) (lf 1153006176398475290) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190675) (lf 3211631) (lf 999889283538681892) (lf 99516071190675)) (node (lf 1515687) (lf 9150395792063801491480) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 9150593983432754987092) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 1071986463082397804) (lf 2056403) (lf 2056403))) (node (node (lf 6241361941) (lf 1008892087766876188) (lf 1062977062656868420) (lf 6241361941)) (node (lf 4362592303) (lf 8264979100320919928860) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 12013928590) (lf 140202699579551) (lf 140202699579551)) (node (lf 2072701) (lf 120955809267800) (lf 2072701) (lf 2072701))) (node (node (lf 55528894341157) (lf 900827139535339566) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 8486403086197690269736) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 12013207620) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969537) (lf 8191345242015231868948) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3260743) (lf 140749300826240) (lf 10134610055)) (node (lf 1360147564766552102) (lf 117660831318102) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 48933972369477) (lf 1026922977138868282) (lf 48933972369477) (lf 48933972369477)) (node (lf 1067481769849749676) (lf 990882087370981412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080579607) (lf 3449251) (lf 9445804912619148918820) (lf 2080579607)) (node (lf 8120639541) (lf 9298167903037351002136) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 96767359172634) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 878300893987373086) (lf 1062970465587003480) (lf 1302559)) (node (lf 17114325151) (lf 8265096193911231774748) (lf 17114325151) (lf 17114325151)) (node (lf 8657838173) (lf 135800424710170) (lf 8657838173) (lf 8657838173)) (node (lf 1153060609606910172) (lf 6051225691885624573972) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 125905424130181) (lf 1026927929504596020) (lf 125905424130181) (lf 125905424130181)) (node (lf 15570903238) (lf 8264952087519248678956) (lf 15570903238) (lf 15570903238)) (node (lf 66527500755017) (lf 1112516666074136668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 1071944682580066330) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552966797) (lf 3359063) (lf 129753110380632) (lf 112711552966797)) (node (lf 106114751783081) (lf 125353654616164) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 1135012667536048192) (lf 1761367) (lf 1761367)) (node (lf 131407411994799) (lf 9395961924) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5972893717) (lf 878288798956634136) (lf 120958090969176) (lf 5972893717)) (node (lf 9150449853405299277976) (lf 8412471988117571960860) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 135800021942298) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 127554087403624) (lf 2089207) (lf 2089207))) (node (node (lf 122608365592719) (lf 954870334661230632) (lf 9445795937305731367006) (lf 122608365592719)) (node (lf 1153027619828400288) (lf 8486529180390187106332) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007331) (lf 16577331360) (lf 15504007331) (lf 15504007331)) (node (lf 140203773386943) (lf 1062937482922655764) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745435815) (lf 1116999922454822970) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 9371846803936382615596) (lf 1925325) (lf 1925325)) (node (lf 128108608659657) (lf 108861181755462) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195163) (lf 1062946279418331162) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 8707854079378573721626) (lf 1138821)) (node (lf 828759099802173604) (lf 954873085252239432) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14832738445) (lf 837768494254080052) (lf 14832738445) (lf 14832738445)) (node (lf 1007723) (lf 1153002877863591956) (lf 1007723) (lf 1007723))) (node (node (lf 14161240211) (lf 3359079) (lf 1062946280089419812) (lf 14161240211)) (node (lf 134702591025317) (lf 1144050657881211000) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882073) (lf 9150611991234194735176) (lf 66526426882073) (lf 66526426882073)) (node (lf 8657969257) (lf 999920072951316572) (lf 8657969257) (lf 8657969257))) (node (node (lf 102815008792731) (lf 878297595318222876) (lf 1153030364848504900) (lf 102815008792731)) (node (lf 8389140533) (lf 8412499009715336232988) (lf 8389140533) (lf 8389140533)) (node (lf 105784551419033653416149022) (lf 127555362455656) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615675) (lf 130853696028782) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 1008913530458210348) (lf 1335331) (lf 1335331)) (node (lf 127007083520135) (lf 7379472340983537303592) (lf 127007083520135) (lf 127007083520135)) (node (lf 1062977070778040484) (lf 1071955128611618852) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889525345) (lf 81369766592532) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 172037) (lf 3440961) (lf 1044925284241702948) (lf 172037)) (node (lf 7315234853) (lf 1008922877850550356) (lf 7315234853) (lf 7315234853)) (node (lf 794697) (lf 9298023806540972556346) (lf 794697) (lf 794697)) (node (lf 110016382146554406048989228) (lf 108862389715014) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339658901) (lf 3441009) (lf 8560280132286187012132) (lf 99516339658901)) (node (lf 1466535) (lf 7896107267041817853976) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 9298167937122211463254) (lf 6376087579) (lf 6376087579)) (node (lf 1728691) (lf 87970863497236) (lf 1728691) (lf 1728691))) (node (node (lf 86322065875085) (lf 1035935127148740636) (lf 1153051255569743940) (lf 86322065875085)) (node (lf 4228341791) (lf 9297996768450533867548) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 130851414065203) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8389501021) (lf 999920073085534300) (lf 8389501021) (lf 8389501021))) (node (node (lf 88255274414894044026257412) (lf 1035935128356700206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7047028807) (lf 9298167911833444024360) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 135804584968260) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224555201) (lf 8781650059574266019860) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 122056528871492) (lf 13356032135)) (node (lf 131404458762415) (lf 1144031966183538774) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 1116994970223247418) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 1071946880663797796) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3187075) (lf 122057602613316) (lf 10268893331)) (node (lf 8120639529) (lf 7822131141761518780444) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 1117019159479058534) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 999883789201817626) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615247) (lf 1026927928028200990) (lf 1153043558988234840) (lf 88521357615247)) (node (lf 106115691323553) (lf 9298113862040845713436) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212065) (lf 98416626008090) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023726687) (lf 8117261028144852451348) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436549) (lf 1135014320561684532) (lf 125906229436549) (lf 125906229436549)) (node (lf 745549) (lf 7084387488397454164012) (lf 745549) (lf 745549)) (node (lf 62129454227529) (lf 1112516666208354398) (lf 62129454227529) (lf 62129454227529)) (node (lf 3383707) (lf 8117306067439661121562) (lf 3383707) (lf 3383707)))) (node (node (node (lf 918828892453707914) (lf 3178845) (lf 1062970469076795484) (lf 918828892453707914)) (node (lf 97318457409704) (lf 1135032459752079460) (lf 97318457409704) (lf 97318457409704)) (node (lf 118211661586583) (lf 9372081002112122585152) (lf 118211661586583) (lf 118211661586583)) (node (lf 140203773255855) (lf 129751768203332) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828750302635278484) (lf 900803497686532120) (lf 140749300564056) (lf 828750302635278484)) (node (lf 104466155454618) (lf 9297915703657241051164) (lf 104466155454618) (lf 104466155454618)) (node (lf 139103053717661) (lf 16577200268) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926621024345) (lf 96768030261284) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 8191210140077751713934) (lf 1026927928699289640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 9371972895929856196636) (lf 1630403) (lf 1630403)) (node (lf 55531981545509) (lf 16577200196) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881518900173848766) (lf 7305649324896429572116) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515811) (lf 900825487919087680) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 9150593961442522431532) (lf 1925327) (lf 1925327)) (node (lf 128108608430249) (lf 127552879427688) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326235) (lf 84668301475866) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 8781650062872800903194) (lf 1138823)) (node (lf 1044936280432255142) (lf 1026930679290298440) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 778319) (lf 9298023803242437673012) (lf 778319) (lf 778319)) (node (lf 16040943843) (lf 84671791136794) (lf 16040943843) (lf 16040943843))) (node (node (lf 46731190542357) (lf 3309929) (lf 990882084149559332) (lf 46731190542357)) (node (lf 1098979476296319124) (lf 6862963498122637312024) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48933972287513) (lf 9150620998433449492552) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023669) (lf 1153042460282191964) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 878304192388087836) (lf 140746079010884) (lf 8043492070650799079562)) (node (lf 3557138461) (lf 9371729701549977747484) (lf 3557138461) (lf 3557138461)) (node (lf 140202833862875) (lf 130853897338990) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599003) (lf 120955809267780) (lf 16980599003) (lf 16980599003))) (node (node (lf 11208532131) (lf 107213927350316) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 7379535391378320605224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 135802975027270) (lf 1892455) (lf 1892455)) (node (lf 70926621089857) (lf 1062930883168206868) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 11812470852) (lf 4630683653)) (node (lf 130303739076749) (lf 116561319690324) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 8412616119798322495546) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639781) (lf 127554087387240) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117110136348821) (lf 3391859) (lf 8707863092075386617892) (lf 117110136348821)) (node (lf 2023615) (lf 9371846792941266337816) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 1035951067114553440) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 81373390635028) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682645) (lf 1116978478823964700) (lf 1153030364848652358) (lf 121506840682645)) (node (lf 12953575599) (lf 7822320292945868685340) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051161) (lf 806234503185203220) (lf 53332690051161) (lf 53332690051161)) (node (lf 139105067180253) (lf 1153042460416409692) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 99517413499043) (lf 1144021519413788718) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 1035920280788975656) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 135805524607044) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171569856) (lf 738678310154043418) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 335897) (lf 3178833) (lf 140748226822212) (lf 335897)) (node (lf 855780697969049742) (lf 123154631360608) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121510330785941) (lf 8265042170506912530496) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856897071) (lf 11812307032) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 3359103) (lf 140749300564036) (lf 10671546515)) (node (lf 12416622745) (lf 711654510547943452) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726983244) (lf 9372081032898448162936) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16443547861) (lf 1153006176532693018) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326807) (lf 1144021518340046878) (lf 8707863122861712195676) (lf 122606352326807)) (node (lf 141300197695665) (lf 9150548916650155622428) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709958095008) (lf 1112511164086730778) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711701987074490430) (lf 738678309751390228) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8412526037914533249156) (lf 900827140340645946) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 837764096207568940) (lf 876623) (lf 876623)) (node (lf 57731139051561) (lf 1112519965682810988) (lf 57731139051561) (lf 57731139051561)) (node (lf 3522835) (lf 8781388854094412939290) (lf 3522835) (lf 3522835)))) (node (node (node (lf 783713206178758790) (lf 3342685) (lf 1071978767843180638) (lf 783713206178758790)) (node (lf 1466419) (lf 1117019164512288870) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 9150539933640156676168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144045712696787118) (lf 990900779068653638) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 101165808427158) (lf 1008913529116033048) (lf 1062971569662165086) (lf 101165808427158)) (node (lf 4362559541) (lf 7084324429206577840156) (lf 4362559541) (lf 4362559541)) (node (lf 9298167940976811344028) (lf 11812307063) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643491687329514818043960) (lf 990882087505199140) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 106113677910169) (lf 1116999921246863400) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943860034904130) (lf 1116978477548830748) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 64328745918533) (lf 129753110380595) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023841393) (lf 8560027921910960783380) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 8486285992611741450374) (lf 1008913531800387648) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 1035922479812231212) (lf 1925339) (lf 1925339)) (node (lf 136904835670185) (lf 693635715870965780) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178789) (lf 1062934181703090202) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286727) (lf 3375401) (lf 8781541976481743814682) (lf 286727)) (node (lf 97318121824421) (lf 107215269527616) (lf 97318121824421) (lf 97318121824421)) (node (lf 630853) (lf 9372062976718496792620) (lf 630853) (lf 630853)) (node (lf 1117020815994978472) (lf 891794099475628052) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1543675923) (lf 3318163) (lf 1153052357229019246) (lf 1543675923)) (node (lf 1532083) (lf 138547794247792) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 8412724213885960978504) (lf 66526426882133) (lf 66526426882133)) (node (lf 7584211053) (lf 1153030365654286406) (lf 7584211053) (lf 7584211053))) (node (node (lf 50029859676187) (lf 1135014318682636312) (lf 1153052358302761070) (lf 50029859676187)) (node (lf 3959857181) (lf 774704905331245084) (lf 3959857181) (lf 3959857181)) (node (lf 69825498701915) (lf 135802974732358) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153058410315284712) (lf 11812323396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454621) (lf 837764098019508268) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 9372080982320913285148) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 130853897502830) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023808577) (lf 990888684977618964) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1335435) (lf 3424567) (lf 9445795899922336022554) (lf 1335435)) (node (lf 1342130966965370924) (lf 109964249923656) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14966972615) (lf 1008905280094470196) (lf 14966972615) (lf 14966972615)) (node (lf 68726792478821) (lf 1044919785341386778) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980840614172431630340) (lf 3309933) (lf 1153011673150816292) (lf 83418980840614172431630340)) (node (lf 93696104730989123072213014) (lf 7379508360984463310872) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426767385) (lf 9372081006510169096264) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056439) (lf 1062977064804384872) (lf 2056439) (lf 2056439))) (node (node (lf 1946378261) (lf 954848888547205148) (lf 1153042459476590660) (lf 1946378261)) (node (lf 11658900736126092673052) (lf 7084387479601361141788) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 140202833862815) (lf 12013797518) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846250171) (lf 140747018862660) (lf 16846250171) (lf 16846250171))) (node (node (lf 29140078370853) (lf 878300895061114926) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 7822320299542938452008) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777123) (lf 135805256728680) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002337) (lf 990873288056700948) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 90169886736517) (lf 3162439) (lf 127555161292904) (lf 90169886736517)) (node (lf 1062946280693858444) (lf 1144030866671910996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 954865383100809274) (lf 14698569875) (lf 14698569875)) (node (lf 139104127393965) (lf 90169349275684) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 9445777891021384646692) (lf 7822230220957683957892)) (node (lf 4362543157) (lf 8265105198911463276568) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 9298276029010826690656) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 1153002877997809684) (lf 8389566517) (lf 8389566517))) (node (node (lf 990879889489084556) (lf 878294296917508126) (lf 8781650087062056714310) (lf 990879889489084556)) (node (lf 17114325179) (lf 9150485866255372320796) (lf 17114325179) (lf 17114325179)) (node (lf 8657838175) (lf 1112518860265586708) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513900345131228) (lf 1071986463216615532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905692598437) (lf 963877534721294388) (lf 125905692598437) (lf 125905692598437)) (node (lf 15570903238) (lf 7084360466799689891884) (lf 15570903238) (lf 15570903238)) (node (lf 66528037642343) (lf 135805256138840) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 990879889287249946) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155211) (lf 3342673) (lf 1071965573703647302) (lf 1155211)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134154714497172) (lf 9298167925027583557696) (lf 134154714497172) (lf 134154714497172)) (node (lf 110620845065368920025317422) (lf 130853696012398) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 1062958375522631750) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 7379454319987958022172) (lf 12416524441) (lf 12416524441)) (node (lf 123709890978005) (lf 16577052812) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 10738581592) (lf 974951) (lf 974951))) (node (node (lf 105014032031887) (lf 900812293779554344) (lf 8781713149551467921500) (lf 105014032031887)) (node (lf 1153027620231119008) (lf 9150593952646429409308) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181475939) (lf 90170691870756) (lf 7181475939) (lf 7181475939)) (node (lf 141304358756543) (lf 990879888884596756) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912548903) (lf 1035935129162006586) (lf 6912548903) (lf 6912548903)) (node (lf 1695949) (lf 8265042159511796252716) (lf 1695949) (lf 1695949)) (node (lf 108807456308923179341512744) (lf 90169484083236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408153) (lf 990888685380272154) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548899) (lf 3162411) (lf 1153006175592841242) (lf 548899)) (node (lf 128104984289445) (lf 1135014321366990912) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315497029) (lf 7379535397975390371892) (lf 7315497029) (lf 7315497029)) (node (lf 7449960547) (lf 1044916486806503444) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403094675) (lf 3375461) (lf 990888686051360804) (lf 10403094675)) (node (lf 3557072917) (lf 1135043454868357240) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 9371954905720602493000) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084186217) (lf 129751768203352) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10404369013426501156891) (lf 878294296783290396) (lf 1044943972181000260) (lf 10404369013426501156891)) (node (lf 8389091357) (lf 6862972507520915324956) (lf 8389091357) (lf 8389091357)) (node (lf 69825498701855) (lf 135804451127388) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 122057603006558) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1008911880453079196) (lf 900814492802809900) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217785703672605851654) (lf 9371846796239801221150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 135800692441124) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590897) (lf 1071953478270435348) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1597603) (lf 3277117) (lf 90170691616804) (lf 1597603)) (node (lf 368677) (lf 1144024269602144328) (lf 368677) (lf 368677)) (node (lf 14966972559) (lf 1144013269855240244) (lf 14966972559) (lf 14966972559)) (node (lf 68726792429613) (lf 90170692042788) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626131) (lf 3285391) (lf 1062939679261392932) (lf 99516339626131)) (node (lf 1515671) (lf 7822257240352062128152) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 9298167936022699835476) (lf 6241869907) (lf 6241869907)) (node (lf 2056371) (lf 1153051256375214188) (lf 2056371) (lf 2056371))) (node (node (lf 88521223397525) (lf 1008913529384468508) (lf 1071984262045827140) (lf 88521223397525)) (node (lf 4362592287) (lf 8412553052910864777244) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 16577331342) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 127552879132760) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88253503491431971867082756) (lf 963877534318641198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 900812291967615016) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526599) (lf 16576610372) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358772929) (lf 8707854076080038838292) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 108862389141572) (lf 11208351879)) (node (lf 97318524477583) (lf 1117010364661170262) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 9150611983537613340730) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135037413930401964) (lf 999889286625738788) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5838675991) (lf 3473785) (lf 108863462883396) (lf 5838675991)) (node (lf 4362543145) (lf 1143997876692451352) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 1117018059967430756) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 84671925354522) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 878307491057238046) (lf 1071977664975962200) (lf 52228882915351)) (node (lf 9371810785588751483038) (lf 8412670146501176623132) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8657838169) (lf 806234503587856410) (lf 8657838169) (lf 8657838169)) (node (lf 1139548161054703836) (lf 792718206744870932) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499013) (lf 1035935128759353396) (lf 99517413499013) (lf 99517413499013)) (node (lf 15570903238) (lf 810742498443296812) (lf 15570903238) (lf 15570903238)) (node (lf 66527500754985) (lf 1062970470351863900) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 792723704705744922) (lf 3326211) (lf 3326211)))) (node (node (node (lf 774704907278172292) (lf 3408215) (lf 140748226822232) (lf 774704907278172292)) (node (lf 106114751766697) (lf 125357412712548) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775721031) (lf 1144019866925006912) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203773485231) (lf 120955675050052) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573028832560988180) (lf 878300893584719896) (lf 122057602613336) (lf 10330573028832560988180)) (node (lf 1531963) (lf 8486258964412544385052) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 10738565171) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 129753110659180) (lf 2023655) (lf 2023655))) (node (node (lf 7010483411371519295630) (lf 1008898684836642856) (lf 8781713156148537688168) (lf 7010483411371519295630)) (node (lf 1597507) (lf 1026906484464451612) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 10737975347) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099734106334) (lf 1071944682177413140) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766215) (lf 1135009370007896122) (lf 11342766215) (lf 11342766215)) (node (lf 1679499) (lf 9150539918246993887276) (lf 1679499) (lf 1679499)) (node (lf 128108608659625) (lf 9530605656) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244315) (lf 1071953478673088538) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 8781641055673546145818) (lf 1204357)) (node (lf 8560118009301034123428) (lf 963880284506996808) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480269) (lf 9297996781644673400884) (lf 15906480269) (lf 15906480269)) (node (lf 16040960235) (lf 87971266134042) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 1071953479344177188) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332425) (lf 9298185943824139583560) (lf 53332287332425) (lf 53332287332425)) (node (lf 13577380161132323242088) (lf 1044956069225103452) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120952453791812) (lf 120407194837147)) (node (lf 4362444829) (lf 783712104586002460) (lf 4362444829) (lf 4362444829)) (node (lf 105785658228184424664121374) (lf 135805256433768) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523833403) (lf 140749300678784) (lf 8523833403) (lf 8523833403))) (node (node (lf 303139) (lf 1026915282369413164) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 8486276985408123666472) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099005867797004452) (lf 1153057305299779620) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926889525313) (lf 990873288056537108) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 303109) (lf 3522881) (lf 1062939682751217700) (lf 303109)) (node (lf 97318390243469) (lf 1026937272601968724) (lf 97318390243469) (lf 97318390243469)) (node (lf 925769) (lf 7822320309438543102010) (lf 925769) (lf 925769)) (node (lf 110016824881924623630434348) (lf 10738565208) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117108525703317) (lf 3457393) (lf 8707854084876131860516) (lf 117108525703317)) (node (lf 1466519) (lf 8265042148516679974936) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 8486529217773582450784) (lf 6107586587) (lf 6107586587)) (node (lf 9224480056518695862450) (lf 738671712278970388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230805) (lf 85771236016156) (lf 1153052355081388100) (lf 121506572230805)) (node (lf 8523341883) (lf 9371783744745506291740) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 806229005626982420) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658419804) (lf 1044956069359321180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 95119098552483) (lf 107214061568046) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973286981) (lf 8486529186987256873000) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 127555362160708) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956119745) (lf 8707908119275567382548) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 891803995751956615) (lf 3260747) (lf 127554087092292) (lf 891803995751956615)) (node (lf 131403519221903) (lf 1026943869671735392) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045637) (lf 1135009369001164858) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856929895) (lf 1153011673956614180) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671562903) (lf 3219847) (lf 127555160834116) (lf 10671562903)) (node (lf 8120639513) (lf 7895918118056491204636) (lf 8120639513) (lf 8120639513)) (node (lf 53332555767837) (lf 1135043453861691504) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 1044919785475604506) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 107212987826206) (lf 1071984262045827160) (lf 105014166282395)) (node (lf 141300197744817) (lf 9371900838335818137628) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490593) (lf 135800021352474) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726655) (lf 8191048004439824875540) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6641602578041397330052) (lf 1144021519816441908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876621) (lf 7379535393577343860780) (lf 876621) (lf 876621)) (node (lf 62129454227497) (lf 1062971569863491678) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211529) (lf 8191093043734633545754) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7527046286980775231620) (lf 3195229) (lf 1071977668331552860) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 1135032463510175844) (lf 105564995961004) (lf 105564995961004)) (node (lf 122609976533143) (lf 8265096218100487585864) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144045712696983758) (lf 130851279847492) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 87971199107220) (lf 900827138058944536) (lf 999920075367235676) (lf 87971199107220)) (node (lf 137451705688242) (lf 6420241642551826022428) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103053652125) (lf 98417297686564) (lf 139103053652125) (lf 139103053652125)) (node (lf 113643749955258445950943320) (lf 90169483493412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88521357631641) (lf 1035935127954047016) (lf 88521357631641) (lf 88521357631641)) (node (lf 1728707) (lf 1035913683719208988) (lf 1728707) (lf 1728707)) (node (lf 59930430971973) (lf 108863664947270) (lf 59930430971973) (lf 59930430971973)) (node (lf 9408965512754617893054) (lf 738671708655091732) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745419399) (lf 900827140743299136) (lf 11745419399) (lf 11745419399)) (node (lf 1695883) (lf 9371954890327439704108) (lf 1695883) (lf 1695883)) (node (lf 136904835899593) (lf 129751902683244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408159) (lf 990876586591420442) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 9445732849527552720922) (lf 1204359)) (node (lf 1044936280432255140) (lf 1035937874786959432) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 909391) (lf 7822320306140008218676) (lf 909391) (lf 909391)) (node (lf 16846282987) (lf 891797398010511386) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3178861) (lf 999889283538518052) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 7379472332187444281368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426865689) (lf 1117002666804641864) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056437) (lf 1044957168736731230) (lf 2056437) (lf 2056437))) (node (node (lf 8043618172539944263818) (lf 878307490923020316) (lf 999920069864292420) (lf 8043618172539944263818)) (node (lf 8389042221) (lf 6862999529118679597084) (lf 8389042221) (lf 8389042221)) (node (lf 123710025195679) (lf 135805659086958) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980598971) (lf 122055320911940) (lf 16980598971) (lf 16980598971))) (node (node (lf 15235063971) (lf 1116999921515298860) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 12013928536) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926620958785) (lf 1071938082557165588) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 108863463620678) (lf 4630814725)) (node (lf 96768634421388) (lf 1117009265149542484) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430150867) (lf 900822187572265018) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639725) (lf 129753110642796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6641530511650192507012) (lf 3473779) (lf 8781650068370359042084) (lf 6641530511650192507012)) (node (lf 1368215) (lf 7896161310237346398232) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 9298194964217533874272) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 990873291412176916) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682637) (lf 1116999920441557020) (lf 8191345269503022563398) (lf 121506840682637)) (node (lf 12953575583) (lf 7896107269240841109532) (lf 12953575583) (lf 12953575583)) (node (lf 6510338141) (lf 98418103058452) (lf 6510338141) (lf 6510338141)) (node (lf 141304224719085) (lf 1062971567380463710) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692565667) (lf 878304193998700596) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 9150620980841263448104) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 130853897093188) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564759124213952) (lf 96767761924122) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 598041) (lf 3211601) (lf 990900780410830918) (lf 598041)) (node (lf 1071961176731410598) (lf 123158389456992) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134705007206549) (lf 900825486107148352) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574767) (lf 120958091362396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642899) (lf 3383707) (lf 108863463030854) (lf 14429642899)) (node (lf 16711622837) (lf 9150296715071022415900) (lf 16711622837) (lf 16711622837)) (node (lf 105180088500219139439820828) (lf 98416223772692) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16443547829) (lf 90170692059172) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282383) (lf 878296496611885096) (lf 8781650099156684619868) (lf 105014166282383)) (node (lf 141300197695649) (lf 9371909845535072895004) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 1112516661644951578) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985967) (lf 96767761874964) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8412526040113556504708) (lf 954870335869190202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 745539) (lf 9297996777246626889772) (lf 745539) (lf 745539)) (node (lf 66528037642313) (lf 1153057310131617900) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227925) (lf 9445471640749164757018) (lf 3227925) (lf 3227925)))) (node (node (node (lf 927828394254614662) (lf 3162463) (lf 1062977066146562152) (lf 927828394254614662)) (node (lf 434227) (lf 1135033563021803622) (lf 434227) (lf 434227)) (node (lf 1108007568553853078) (lf 9371900862525073948744) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144045712428351662) (lf 999907978323411014) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 101165808427156) (lf 1026904287253135384) (lf 1071978768916922462) (lf 101165808427156)) (node (lf 4362559533) (lf 7379472334386467536924) (lf 4362559533) (lf 4362559533)) (node (lf 9298167940976811278492) (lf 16577331340) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 113643749955258445145505848) (lf 999889286759956516) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 123705863954585) (lf 1135014319756378152) (lf 123705863954585) (lf 123705863954585)) (node (lf 97926090784102505085681668) (lf 1134992876326748188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 129754385875052) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841377) (lf 8781388850795878055956) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1384489) (lf 1026926277485690944) (lf 1384489) (lf 1384489)) (node (lf 1794187) (lf 9150620983040286703660) (lf 1794187) (lf 1794187)) (node (lf 1117020816129425608) (lf 87970863480852) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195173) (lf 1071941381092048922) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p38762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x235c42f52c581d20642961c2bb06c5477606b91dca58307b412f52478de2491a95fc7bf0f720b941b147df918a1f7a445c8cb11151fae3f592bd91aa20ea95dc2eb0585495625d9254a5734ae420152458de2491295cc61f0c3a1ada95bc16124ed020e0348082a52b4a5417888150fe2043a95ad27305861c143e1514783ba0a4c1614869883e10748a347e78fce21a293bc55724ed4ace3b68534a5631a84355874ea55f25bc5ee52ad8ec619f2955c6cf0e9d4aa638f82f6a54f0de435b52a585c60d8a951c54109c14a861708364a52b0f7494a529f8696097a94ec043048120be457882ea5371d7c33e487791ae21da94cc069250e004c03f5297a35a138294ac2f1044d4a4e25d8534a52312ec3b185530a694a3e36c8748a51b01ac945c08f0ea14a2604784c702394a1e20a8069250b04fc03852838de21bb429c528187d60f9c93fc6f10dda14ba93ec3ed07ce49ee2d4867a913b00e42bd8203113a0e0293cc7030d6d1fc645787f0a4ef1d8c29a527587da0f9c2d48676a4e70d641af82c2a4e30fa41f7926f85160a24018526d9d2a1524745526b82c214c2934c54f0a8615248b05267804a005c20b8076a4cb056c0af82c2914f079c8ba4537910e229a299c53707e614ca931c3f507fa14c2930c0df08f54836376834724191dce3768772a4bf1c7c3a44a8f85d20872541c7130dca1df432f875894130a1405a82dd05390bd614382f4940b28145048a8f0f2e2a0a92ed1c50181496e356869f08cd4966035806924af0abc1558174a4ab155427f485b90b60f928e3c83d10bd0bd61a282f48e171bac38549878dd6471a48cc34106c91f6646287d88e1f1bac3874911930e24641868910930f0c3c1918986941b09740fc867691bb283446e525391ae2282549c78b15254676375919c95271e74549525185d64672927c833249b237c46e524b8dd60ba43845249830e0da241ec8d71079471e2fe91c6a48f038c922c43f08f9490e43f88d510b949061a4825ca47f01ac8df523d83e216da91bc33d246d48ee15d80f485371b5c170828503960a6a91cc5850d6d482637582e9241148de0f6826d04b948d637585f90e1148ce3759208a4630d2c33d486d8dc61afc8c986fd141a21b2917c12d1c4548b637687190edd48ae46d8868950f13cc0c38a86a4530a1416c86db05392a1e0358067028d283646f88c6940b28343c9878f14092836543879d1419203645c880ca44f20d4465c8cd1195489636b874aa4471f44468429f850a0a7a910c06b24270a1c909521f8e321d2290ec80d1172233a90dc28505b20a7290cc8231191485e36d874a906f1b6c8ff47d38fa620da90ac5690b25484e19d82f4a4231bac368920f055a1c2245dc6eb0daa0b7c38447e791b61f9a3eac7d511761a6a907c5690b6d208e46d8822a41b1c943b948258faa2094153520b906a202e466880a912b237c44a52098d9e1c2245bc8b9116d481e35782c2a40b1c6435b520384a20b0a900c06900ce37a28ffc7190e951fa607382c28fa31f443f451fd850e1bb439286b6a3f70ec473551f9850a0a6a8fbc2311cc947d644a88df100d47ce46f886c84c71c643b8426184c20ae413151efa3de0292552caa509322a828f8c0db01f5029e0ce81fc80130024002800108aa0a3c1bf80a723df21043f0c8af0fc147b621f84668ea3130408e4299850a0a623a6c7510d3e1d328dfc2870e3e0bea8ccc6f101b610fc23d497b8dd61b448de496f850e0bd24b5c96f12f612644b5459b865a0d4c15391991065165637591be86db1bbc0fa856d0b6903fe2ca86a10b3503de07f82af01ed0da61b682ab06d147ae3a187c309f20ba4369870c99af31a4662879d199131ae6358cd70f0233628f4c6dd0b25479e3d783410ee54796173821ca3c703f407d91e18276477e033804100e1477617191db82fa03f28ecc35d06ae0b0a44ec8430bce1f363e6889ca3af019c11e8417008601ca8eac8a3107f231441f51d385c208748e8c2b906c9473e20a8041028201c28e6c2e50e1d21c641e88d710e1472e12682a7103a2334413439f86ea0e7a8e4c6eb238f0ba4387446b85c20b9c0c8446388c61a8c23551c58d3e1ab423051c3846e01ca10fc1f10b71086610c82ad043d46f6174870c958b46f45628ac909062b2a8e0c2eb0e1d46fe175870ca37b2afc563848715812afe2468499157d46ee0348080a37307e42b485b4a36f1b4438351b581c614b41a6847b0d5a1dca8d9c8d5101d46c61b8840f0aee00e41c051af85b20d9a8d6c8af10f546ae1b8840f0afe00fc1c048178f9a205a8d4c6170805469e01f8371070206d48d2c8431007221c40151a389861ada8d0c7450d6d204646b8810a33f131c201519d8d9e1c2a8cdc2e306d5211e46a88468fff1ffc46b87d6a333237c4125191869a1c648c8519791aa1faa400c8c5100146562bc8634a32710f423851918dda149c3d38772a31f10b433f518d8dde07c4161518b868e1c9417c5189886202128c3c1bb039a00c28c2c2e3030603e28c1c6ed0ce646060fc85baa2ff45fc66a85d7177d45fe2df85c5178145f62df85c3193d32f60f885b4997316fc2b28582996f32f465b85c7197132f62e985c1197945ee06d847aa2f3084c10582c2a2ef014c1d051758aca168a556c1b7038a00c237bc6e30ded0b4616382d11559) (ReplayFast.packedGroup 6 0x13412982c2a70701fc02682c2a70310fc23d537f8fe20f929bec5710c991f3e1b8804b07561f3c422837ea6f7185c326410d896a216c3fa810ca6f312b426f537788ee039a29ec4ad0a794dd63e487ef02154dbe2bd83a926dd4dce423883aa6e315ec1df8380a6df0e042cf883b108e0e3a9b6c1db26d70d540ce8266a6d31634326531b832a4c6a9b3c515110a21329b2c6d90e954d06021823700dd235646a876326814d8e3b1852ea6c30224094810c870b15fc044840f06e218340cb83e510b621443f88805107e04340da80a10709037606e80e100614d7e1d5838ea6bb055c090935b85ee223435693598d3e4d5e2338500a6ab04fc20a8074a67b168c2be933ca6a7010403753518dba16629a7c19704494b3e22592cea69b20ec25987dc8a7b14f426f519f885a467a9a5c60d032e1f3c42d5349802601fa9a3c225268b206442d5343846e237a9a0c3fd0ced4cfe3bb87ba8b0f067c2c3533d9156225a99dc12f25214ce61f987290106094c17b533788a20dfa99ac19d00614cce259810ea6630d8413c532f898e2352996c45907094cae3b187bea63f011498f53299162199a96ed1970966044400687dca59712cc95bc08902214ace2cf838ea5530e3c94dc6671162213a948c08f02394a2e3a9846d0a6549ee12b91baa4ef10a493d51eb81e203cc16151c388520e722c3c5870b4e15ba8c9c25722fb10c404151758856014404241fd8b5607f255fc5a9073d23a6215805100fd237e107827a91b7104c8f5489d877e2272436c48710d9236621892dc91af187c94d48d5885a49da466c431256d231621692b2914f1b9c45348c380ce470a460c4a5157d22fe37391748b4b1b9c2d245a38dce168a1bfc37106fd0e0e1b88382870b0dc41c2437d86e20df21c0c371070111c63748470917b1ba48c946fb8dc61bea37fc6e30dfd1be637186f88dfb1b8c37e475b8dca1d6a3aec6e50eb91d66372875887170dcc1c5438f86e60e3a45cc5c122f90a4613f8290871b0dcc1c648af825e4a2a446c287255121a621792ca9073106c4344831885a4a42045c8390115207e41c881e8ff720e43fd47c7919a1f1a3e7c8310f9d20664188818900b20c440247f590621fd23f2c8310fc920a646b88288023235c008486b911a21aa449c8b9112522ae46d88bc9123236c46c488791b6224240dc8df103521fe44388e890e722bc43947c9918a1f22425c8c510951f7646a87dc8f8b23543e2485991aa22aa42bc8d510fd1a6e461869a90ab230434d4853917e1a6a1f2c85707c9214642a83e49053214c1f2482790b20f923eec85107c90a9e41482a68f8f209c153408b8fba022a008c7c700211f3e3e780108f971f2c00847c98f9200423e2c7c500214c9e1b883bf0aee00e4980c40f26014c96098807107d60472928c6eb24a12a0e19c8a82a47b1bbc91e5261888a4982131c6ed04c548d61749234a42317ac908520f8dde483a8f3c6ed23cd1d460358750a36b1bb48da51b78dd646da8e6c6eb239946f637591bca3731bbc8dc421f8dde087a08fc06b023d046e035811a824301ac090412380d6048a8d8c3bf23610e861ba83a087370dd41cd407d80d201f28c4c069231102160348084a2ef0dd48bb476f8dda1dba168c2d305a10bee14382fa8eef1bb43bb47718dda1dc208ec06b023911261bb844880eb019c03a407780ce01da037c06700dd1c36375870c8e131bac38447078dd61c1a3bac6ed0ee9025e1458096853b0a1414e45b78dde16da8c0c6ef230116ee37785ba8b671bbc2d94cbd8dde32f22dac6ef0b6916e637785b8873b0dd41ce456f86f215ba0d1c289034501fe034807e80e7019c039407180ce01c28bdc6f122f511e6378847889031bc4240447b8de211ea23fc6f108fd0206218808092f717e44bd4885915e2212991c5b103f94c8637a85e8a63f0b0c0798293017d4c762148402a5ef12fc97b531b8ae2076a945c06925154c6623783e5071a214c46b8848a62f0f9c1f984faa62b01a40aa8751031e007c049835506b601f4989c24f058522c644388b0a6231d54334530f885e12ec2aa926aa61b10c4985c2570cf54c2602281daa60f0d5412a8278a60b1674301528580ce105494253038c1619a28fad1f504094c061c092ffa3aa18d23edc8310fb54bf637a8c8a87a70f6c1e9873509c14a561ed929483c3084416141d983c200640ec408180d2013c12c8080a5f70b6417180bea5f3059416152f7897a1ada97ac2e305b20312979c8170fe520ae153883910554aae3df92ab0f811fb646b87eca5e30b841b152ef8c0e18142b485baa5db1c043e152eb8792180a974c2f117b54b2e03484c702d24b2a973c37708054b96972812b025a3aca972cebf024e3b4a944c06b2511462e143918aa5c727f4508878514150f6601e83db07b20f4c22c84e306fe21ee43d88af10814b2e965811ca5c33a540958e24a517055494552df8e461dca95ec7350c6d203e95e880ea5bb1d9412d867ca5b74b0c07a42f9850e0d1417c52d99c7204ac70b51c18dd6470296bc28705f14b5639887351e790bde14382f688fb1bc423e4899919a2262969c18f031a0b8c1b252d1887e1ada45ec8bd0d354b3e0208135011e031a966c02103b54b2e00f807ea5934b2408847f9911a1fe2964c00b0451473e03391cea58f21dc42f48a19142)) (q (ReplayFast.packedGroup 6 0xfac281547f8e3e52427becf7d20694f968d684e4a18b05a49f2802300fd430e0909479023942d642b883aa1430b9c10d509382661d427ecc4c702b214c27bece5128fe3df485a813f1fb2430c8628f009fb33df485a813f279e424a7bed4cb108246b43f0883b232e53547be803528fe102484990a108b2536c86193cf02623f6404484b301534b2c054830909c5536ea6a8f7d214211647808409299621048d6947f218a04c47ec84b329b31cd4271536189664d82a65d47f21263c04a6c90b5027e532aa6cd4d51efa42841dd938ea9af21ec27154d59ca251fc81a90931e0204eca65d0c52995534e3fa887ca9a30bc442d8819044d533e079835b032553261bf887b09bd51fe7289035299204948ef91cf07d642d40958f0128fe3f62a66c43b2832217aa64d0351efa532409690b4a9974f3c86154c99ca23df4092841500e2005c0938fd90ea2055478054c7855a03eaa62c41723bd4d769ae811ca987101c1bf54c18c1a08a2a5fc04b071952f601c83bd273143168498e51297a095c862868721420eec1e88b44a97b42841dd94bf2376020c02883cb297952fe85083bb07ce10ac03883cb002601f4a5ed03502be05547ec896f05e22ca2a5dc2330c6d502620b9408a9731dd43b782ab296f1a7c38546538d7a1bda325c64b07da194aa5ac1f90b6952ce15f85b6a3cf1c6429091e6a963131c08f54af806249bc0f982c2a417482c1a954ad8e361c7420154ab86721d62a54c5c1117d529e009802103bd529612d815f0105528e2568409104d528620a813f09f546f63e087bf0d9e46f2a4fc6c10df9527619d92d6a937061c1b3549982ea4e6e028939aa92f1c4c3ac549589321beaa49c6db1411524608a82f8a487107421d92430a25523e30b864ea91b1c643b952a3895a4a8aa45c4bb291310b4201544b86e6512aa43c53f0875463e3b1918e8bcf179c3e6884ea90b0d343bb54838a9a1a3421d548188924f1aa3fc15525214de629f937889a710ec2698630a4c7227c31b48c38086230a297c3f524c614bc1a68770a8fb06640f48224a817502c9485473840a51cc2c1547b82421404a3cc34511194c560999314a8ef0ff432654758266130427d5473910e2022a38c3fd09f551be02691d8a8db154c9b1546b8082050403b5469826a4a42a33c2f70245519609f93cea8c713040905363885a4d8aa30c3e5235a1372a2fc12f02b24a42a2ec6eb0c014f1e329864d0e364f1aa2dc20f047209ea24bc38d092e123c0525459885e058403f53e5885e4f92a2bc161031d51563a1855909fe0ff432446218d621882a29c249010551460ac818ea89f0d8413d544d8fba21729a5c08909664d2a454c23108161a4430685790c6a510c40288a8a89747d4305941ea893217421d54478e8613e2a22c88d0245510e0cb81b0a883212c430543f8c2e095c2188081276a1932a1ed27b009e09c2086c089021950ee0b09192a873218421d4271a326095c932835b041a09c2a1bc55309fd4ae61ba92b8a86b131c0b95433824a4d02a18c6170cf94a260b49288a8371b7ca0d542f811a0b0a994d329104d4dfe9bf8110a34b46940d8542d806202bc0ef43338666472aa15c1ff04e94ee621193b8a8534dcc1c05427a62605ae0b5807ea84b15a435b5423885e01faa10c60d0fb9507e4258850a83b010409a8070a83707448fc54198c1a20a2a0bc7630ced4ae621492b8a82b18341125413882a04e40385411859a1be2980c5772601503e4078380a81b13fc27d86d90e361adaa05c34502414e3e01e938ea81308ec03953e582d2131c03f80830806007c12993e50245501e3b18538892f125c241838ca80b0bbc090540388de21c61bf88710951500625a93ff884a1f72989c07f262646ea9fec2dd05391f963f2887ca7f70d0c17b53f992d2176c51553f784b2096c16153f588ba4f229f9c08527e305ac9f7c16d05854c4e1a49312a7db111423e53eb826e4fa60478120a7cf100c09093e58e4e0bda9f1c47308914be60e08030a567184c112522b886201fa8fac423256521ae0b392f890ab12dc25c845b10d62152437c1e723ea229a238c43d08e2116c915886ea7c3048c392c3470e4a0bda9efc02103b94f461ba93d0a7bb015416153db811202929ecc617233f01ac8cf53d785ba03f255fc429157d4f5640b87caa7a7105c11e804300ed4f4630b931ca79f105c11d8074a7631b549d853cd817e1b8406053cb8ab213fa93dc43124f54f2630d93c78c321ada9e2c0bf01821b848fc53c383ae076c2c8829ca783212c43c53bf88de0e328d0c413080613fc30d91a0a77b4bdc35b861b08054eb603484310c2e16349d653bb8ae20e029dcc61310514ede2da86b108f54dbe211936ea76b483c33d53b38c2e49da9d8c2df0e154ebe0488448a61300ac0ed40c9a6120a72061c0c9002e030a9d6c58727494eae26486b6a753464c12b808102be056c932917906b609e29d3c897110e160a9d2c4130c924b9e3a2873d25ee4b9c35b53a382aa4cea9d0c34311194e7e30987dca73b185c11c864c8fc7205c3f1538f881a4e3a9cdc42b23754e6622a837ea72f1cfc35b539588264e4e3a18648a72315ec1c0538f88b20dfa9c6c7c30f821c643bb538b868e1c943bb52398b1648e29c4c5690b69214e2c1889310a54e1e1f383f50c994e16932807f0106) (q (ReplayFast.packedGroup 6 0x2836035806725b102ee37080bb27f927fe05a955e93c707a432e88be93970b5437c46ff85aa178437f49978caa1d624b9c3372ae1254e20083f700d22834130493181c605d23aed24f0eb923fe900895308020fbcac588ff0ca2005401381db132e01ac8df89e3126227fcac68305139524c603591bf13c60bfc4cb48ff92a610041f7864912a608e491f89e311fe27fcac689cb060e24c45438972ab1b0b64538c6db23f128de3d982e5233923fe4a98239247e278c17e89cb0db655a453882fd0602272c498955b053e524c05e88ff093e28daac5c95308020fbc326895308020fbc035826f13fe1924ab291bf13960bf44f15589816a03e2a7ec0b50285254e4a9806700d23792910c2f11d912f561188e3e94db129452bc6c129f9254e4a9897394ae10e4536495392e6061c0c0893112a648845ea89e2ab0f13cc3a6557f8d9e1c1a5eac10514eb01ac03380691bc525ce4b98bd513fe55944e582fd13c648fc18a8a74aac3197c3c58717295525ce5ea89732afe09e4ab0805d11fd55864ff81851262558418089e2aac301acab04bd5932e019c0348bd4ab0b0d2c3ba55838e261d6aac0c3430cf955fe0338242aafb009c00a957ba76247240ee51ff8d9e47faabcc833249a1d629a5c03b269504468d99197044e088c1f1800b022155de47395758fa60d4aab9c7170eb555c638b850f0eb555ae36a956aaadf0cfc1b3520b859e482c102556d85be0a72ab5c2df0e1955a616f86d523f1559e20083ef0472193aab2c40107de019c16d81c3048a47e436f86db0c9128ce37080bd2435136626c8a6509b628ca405c80b0409558e4508636aac30d0c4b7555f80d6019c0a18185029202d41ff83ef05ba0a74a4986e109f1290e36d829c89b3557c26b84d91485557e49284d51281557641f8850aab7019c0348deeaab30dd41bb94eeaaaf0b943d68918a5b70b8c0c192daa64b0554098932500e2007c1f3807eaaab1b4c2ca55538ece058c29a5551857e097aaa7c13900ed553610485ad014d552e0288030aa9312cc17895270016514aaa3c167011e4f9aaa2c6132535550e39d86b6aa830534041553f88560144474839d029a11b428a5299885e058494c553d85ba0a62335c05110ca19ac45883e30cc954ee229911a8a07102428152dd85e2184c96e5539a58e1382a9bd111226654d612b939aaa6715242298c76a89b513421d5531811e4cec26487512a5f4f3423080c0a59b004c966552d8846544294dc42325365442459c667103222ca1f0c5690b650c963998324801b0f7c00683e12a4e0bc4a95c7f32a53205c114552785e204ac08855258126054c08e552385b60a62a7dc61329f554862c885890d6d19ae215886510ba22c442b85170a2605342368085074209242ce866aaa3f05ec474551d883e1074895547787d651daa8dc2cd0521546620f8407271e471ca41533785020cd441545a58aca16921dec3bd266d1846305861110a5545e30b841329164b7c20155158b1a105c11e937aa6cf183411982f107ca209c3f888170222002ca60438d8766012c23793670719514e8cb91b3021e088c0a69452aa2700e41dd94c2aa23012c1c7550f86fe543643d84dcaa170cf412f550980fe0644026804f24e5541e071847aaa0b1634325550382aa23a2a7fc16111d13e9620d8fa51d8a1074a7f88e902c23dbaa80c20d04f5511e25d8553288d0cce1998228a9ff107c7da54fd859a1bea9eec05327b953ee3aa8664a9f300ac00c80c4a9ef081490ed21d0df9116e21e845aa9eb0cfc0b882af06cd4c761ba931ca9e70144215839ca9e30b8c1b354ef81b611f2a76c2bb055603f2a75c88711914f7e00993dea47748ec1b35219a4320a42a74d1b30445539e090811d068a0bdaa6fc045018a4bb601581dc9e0313b436c87469ca3149c1a68774996732cc77b8f010aee3c0a659ccb30af615fc7a04cb39e4615e479047c78dc60b5c06687c699070c5c18e830b18192f561198df695fb2f545e38af905fa2bf25e3cbd506020c1c5e34bada9be2ec42e38bac97c708e4a474bdf8b5219ec12e805108f60e825eacafb178a0c4c5ea47418e824bb25e8cc8317c62f4417e8bde9907320c5ea8309178d320e181831517892b2e1d883bb221111c628684709593034c4364ac7803201c231dc3bd0766443a319c63307ae18ea55dc803035d2ad62c292f6913b037c01844a78b5e0e82251c3711139125637786ed0d01124e728857f1d4d12462038e72891f1244249848f156e123455d448f892a123c64544938922320455a84a5190512462488493158e12845644493894e128c6594491891612442498aca8b3707942cd4c4186420c1c62054e5883a150c21d54db807a530a5d5d4db1755538e1fe83eb0c9150463609410916b232c45a54e18b9e2ddaa6fc5e10b9632725dfc5c90bbe178c5df54dd87fa0fcc656c6ef0dda19da655c053073d32a602280be971b17c43864ac5987e2d140828b8c91832b144608ca9091e12246564ca99956126c65948c1893e230424a8ca8a85f011406180c1050a50baa6dd4db29ba178c2ea8bbaa9bb536c5e085dd199d536e2ef85e50bb22ee25d5cbab29b6324c2ed8c9ea9b7175c2f08c9497572ebc5d885d317555356305841f0fb9532e31287dc8a3305342368518a92312cc2704503895a107441444fd89fa) (ReplayFast.packedGroup 6 0xef441d919711d205a47df82330e0704acaa442958c1a08cc14a90470d224c9a14ac069082a0dd4028804324de582423984bb257211dcb13843103c2163c9f782950e06597c9cd5407808610c4824840706e20f2481f90410836183424b9043077a5a1c2a4883b1092217c3ee94bf087612ac259846d0d263efc8268169280d125e81f804b0836410401c8407082a473c0388f5f01ee049409c94bd08aa03b45598fbf107621042778089108e1f8424b8ab6ad0f0dc441e9419271e12ccb42cf5f2b223efab41d1ab1086205cb1f939aa52b08cc94a53e5a7ca2102b40c72705f559fe1ce83a10b520f42b3ec5b1074159ee22c845520d159e6839938f1ed559de1e8839eaceb023c0b85437897650dab39c60b0c6d189e1f1883d10ee0df431384dcace300ac0ef53e9826a4fa29d3c565274e168ab37c53b087559b625a9366acd70dd41e356698b3a1d4c34053efa7ee4624b0e93eeaccf12cca6a5665846a4bfab31cfbf1ebe05349b05623ac4610eab30c85d29c9554615d95508c67210c29b8632acbf077401784030cda1802b2ec57f2349596e19f8362acb315fc2bb9034acaf12d492756558ec6154c3e056538afe58cab28d1b32829593ea0c8880ac9b0a1414481dca1c7106c20e90e2ac9715dc53756458386548a438d6472c8a21c2b24c7df0145591e01e845510e159167c68451239e43e2b21c41f08364522b20c24100e54e4601f9390ac7f0924b1a563d81ae0b0ab1dd5eb10b958e63a99302a7b704949ed5637a356210c40b96358c1a08c49a756338c164bfab18c4b302564d9ab17c6910d0e440ab16d4e5238e536ab15c34304bd58a601581d6ac4f05b4b12c25b22e958262159608abb310bc0b495d90245553e20a954eac47535442e41e184120782b10c0930245587e2608500ac3b16ac053561b8982047aae7c4c72b9d47d620a91f4ab83185cae055478982551a9f5c4c127d558661298083067e09da97cc1d525f1585e0ec922904f54c2600b9308ac2b083414981d8ac27052cae7814682d701340b556118dda1bc40b08538ac1f0fac1fe864ea70b4e1415f960d809e4c4ab05c05111d2056c98956098dde1bc402883a0ac0f055408f55fb84721634107945d03b20a14afd5605887e11825edcbdd08722f6ab01c41f0d1a153c21d535982aa22bc26081330ea2047c00f80952c020bdc4469358ac03094c0af807ca6c34e3c3f59360abff107c20e915eabf74e1cafd824f04a64e0cafec35b042609eaafdd1bb010609d4026815f22f1038612b95d5294a185c218867d01c209dc35783610ee53d8e7b1938f20bd57e620f841b20cd421e843854720f957de2bd8197234957d637783a0a567065c95953bd88264ef2af9c4130c920ff427c55b787ce56daaf8c41f0d1610eaaf7c423297d57b63099400abd71074af4c4b50fb94ffe256861327fd0ea602583a8abcf107c20d9144abcb0a2c14381209f4b107c7d255e380fe0594989481b900e206c12655e192de2cc2aefc7530a2d5776217816900fd576e09981550ea2576600f807ea757132c9d5554780d24a3409b9546abaf055c543931e90cf206443355d5885e058404155d3803600bc0eb55d188fa14e2ae7c08f0245573619d888cab971b7c8fc55c98d3e1aac2cb5383a4ca4e0a070c2570862185c986927b0cfa09d413b808301c20d34170918cab8f1bc407182c2a8bb1bbca2e55c58bf609eaae1c16522f157062d4930c90b3216442e5311884a4c42adfd5a5070155f61ad827aaaa71b5c2cb54db88aa536aa98c0d7262554be06b80f8aa4f037ca9751a5807e4692a7dc12f2a614b7609592dc8b370b3c2cd47cf80721f3a1c6c4210719320e21294fa978f320c5e354d588165352a2ac41328a9528e20e94a2a907107ca41536f807e4dba46ac42d11a914f6206853c977f12cca9344d9824a1362565d1b72af9003e2ab9552801b003c00643bd80720ef231dc3c115950f161e2863a975b2efc5d6549b85b2526aa4ac6bf29294dde01b9370a6d3014c9bb428384724da2045c28301154cb601e932ca66b0cfc99a49e38b7e278aab9c3372ae5546e360951a894f10a42534b8d8da62e32a4fc2cd293d529621894a4a65f056499752cb82524b2a453c5c5114d4bfe20792ff070156f6217816d06960212a35c41528d556ee3d89250ab73036c92245878c3a161a930c6f124c148d63689234ab6f0fd432755b5915a19a2ad9c6130451032606481d8a3eb130498e43a9875247d2ad8d1c7070156be260813309fd56b62568514aa5f036c23a952eab571b7c2c95231a46219daad4c5690bde32f2946c13725191f8e3f180a2ab4f106c1d89510ab4b471c21d55a385d61c2aad0c45309bd567e1d291aaab3b04741f9807eab371094994453d88a214f2accc0ad0061565e2748402ab2b45e413d52a786ee4a9aa3dc01700361d440b393e6a8d310540a0808f098251eca345593847a1942ac8c135251122a601b88a8ab1f1b4c383558b849250aaab8c373095a10843ee544b876a512a454c2031151517e263945eaabf12b427147ff8ffe06ba8d2d1a50701500e0769402a77f10fc23c530186e24c029bfc3b523e94cd60be94f08cff109c21685b28cf319fc1fa867880ef105c03b524f85e2184c9bf523f811e046a543c37500aa4cd233ac421277d19be33786750805)))) (q (q (ReplayFast.packedGroup 6 0x101c1b89325250e5124943932510e20e142038371085e0584a7f945902d657541e4801f009e092428a8107077a11442a48841107e46b443090e723c204ec1f5961110a210ec20f841b21d121463498687220e36a42ab9273031d041e1b88407049214541e4803921f636947f38da32bce1a1c3058107027601bc11692ff0afe423c98f8343158914567f290f321da437c2598687083e182cb33940710ba2124456843b297e19a429d928a870b00e4203837108621454009804300825674a2c807f2376053412496a7083a0e142a188511e9e5a3c7b84851a97a3fb4421846d08de205cb3f963521150e167f2908d070a3e1228ac40706e221447c6841d1b3e150ca659287264a0204a52843106e236947f38da3096a4e0c6d08fed1f0e04ec8f596a3029a593c28a4fed81da591a6d0c43108da11bcaa490e09b3f4a1c9928081294a10c420390ed1b3e36847f2853f27065aac7c2813b23d612b429f841d080e0dc430694192bd2112c41d80c3052649ba7c6d287264a101c87b90ef1fd20ef422885490966589a428d287264a101c0b094ff079221447c683bd08a21524420883f235a218487391e107d623347f6843b0d263fc42599418a1cf101c2318c770aae3fb421d86931f225a847f84fed87b6106c26e872f21d53e3694393250102529421884071b4a3f9c6d190e12706106c3068f8d020f00e41b884631f0e115407694bd01122e2441d88410fba1f8408380a490a310c40b594ff02c24a1c9928081294a101c1b890ed1b3e36847f290df058612cc20d860d10a220fc9c78f851f1b04ec8f596a290e300e4203837121e25ac400980412b3a51647c68fed21fa52f4076841d0a8612d441d883f10e21f7442b886108da11bca7290e7085623a4b3f814d220a196428b56b1a1e2101c99292871fda43e42a484b32572114442091ad0256137ab54cfef212e3e3cb5491aaad1b0dc47f7968d212d5abe1b8909121fe3fa48d5857f0d0e182c41d92ff2cce08b49aa90f6ad5b1a4c2a68cc2ad574e3cb54c87b2d415676009801702aa04c4ace56a7ac6e42421c2c4b504620e12b52c44b0a765694a894acd976a017456656a380fe007c05f82d903155a8625984590252137ab4fc29301855126b4d9449083a14fc256969d0d0e43cc2289418ad3b101c1b894870c4e21747f2966721e551268778fe921fe1524b33868728915a6e87690f72bfe3f9c87d8543096a1a1cb115449883e5122b4cd1c72985506620383710c1a50643ee946110be20ec21d862906f95a5e0cb96958af608bc8d2563bac765392a1cc53b28715a4e37886ed0a6549c63098197268d23561dd829511aa106c20e8e5b29fe398246ace5d1cca101c14a837111aa39842a192711cbe532e2288627077a12b441d8841235a532c26e5271852a399472e88d51cc2101c1b892711cce1a1c30594e510be217441e95e9297a386c4578e02a4e3397414a8e6511aa39842a18cfb19fe101c1b8843124e2539434886931cc639a4aed94a50102156470d9383096a0abc1af87050f821d4cb498e5b00a259fc236964f0a255a4e1c3846f079211fc64052719cca2354730840706e2217c41e94bd1c0622bc70d84b528312356203816124e2397c2a483bd107620fc423886128b253fc21d80491cb61a4c343838f1cd22354733527182c210bc9878555097611b429a875324e2399cb4994bf29fe396ab49c687109e22c4981969184925752938c161085e155425d8535261e11b401c8cff080e5a4446287691cd21a4c2a7843b10be217441e88472356544c8d894bd070252fc722844b1cc6380c2b88e5b027a014423984770b5245d427d825924e15a460b08830ad1f1834b46c4b52d1755748d552718b0e5a24674804524e15a2616181e124f21802b43c7350256138246ac59d11a9189e2288549080e0dc4a72885f0c4e140aa43c41d290d5a163d48262ad070554849566590c25392b2fc0bb053a1b6c27e563f89664d9a8eac33d06c918e6207838123aa18e2b13c841235a1cd426e55df809619d2aa4c0512cfd53360448127014952ee2f683a0a80f182c2118828a57310341de51efa7fe20ea871d197177d125e1a08774852b0eec7188295092e107c8254497a0920a5401c8497209640a4298c6870c16438a24bd049052a101c1b88531208a412c3438497208614fc25694cc8a63101c1b891ef2096410c343860b257210ec29d8531113e20eca8984d5297514c621788472cce3efc0b484c711d214c481f93ef88da52fa95cc37110be217441e9667271e5a128f7c043007210548209413239e01c47df8f5f024a022407694db08aa47ba871c57f2cc90a56824829521c64ae4822841d00a210c41b880430c1a4104b3f854308da4e6c474825b029a038c0b894132086140c44095aca1c710c4871903f208a4fbc81491ab108620ec40b884710ae58fca88859d280e410c256853f01060534aef8678a80f40a48d58843102e58fc41d8431080e0dc48dd801328261834af48fbea7df101c3068497208655c441d83bd2081125e021840706e210540388125027259b47df4295a0920a5424b92b9ad0640a2937d1ab2a26423c228908c892f10c42038371207e40a420d91ab108620ec40b963f2376020c00981691f7e18343ee84b320860f2424b429588624124203940700a259fc82082952086) (ReplayFast.packedGroup 6 0x4c240ed90fd0b3706742dd92ea864f06bc2cd8326ae9f065cba7575da71e4dcc9bf5713841e5c4abadd1bb23024baa055c0ab06fd597e16e965eae27237c13a824f23b1509e2179426ae23211c3088600adef5bdc13a4ab99c660e9420383870caa37fc07b83c91c6e5c44b8980ed00b620ec55c8463108e10e4aef8ab70aa638eabacc05d035d520e2049482a8f7102ca4188a128f559961d896652bbd2aaebaa8aaaaeaf1d0c325537f80964dfabaac29f0dbe55a414f829905b6180435082ad0b75320e4588c82aea7108c23795df0eaa21344428512aea3562c421574f81120bc43e488132e615d36421974b902e59ce1179672a513216c40c97308bcf0bbc0b4961325110ea61d5857b0b3e080c2f383a8ae930f2403281ff0c05570e13b827500fa0cfcae1558b832e200c40b81af2b164acaae7c2ef02d2573ab39c2f12e61512e0258423289554b61b984ad283e577aa3dc4112ce508ae8d893730751002e005822a8d0710540349413098204e4a3d43b58b3e1a0c1da82030af2179ca96574389664154ba18082ae8f12b41249346a69710449a5574585aa0812ba1c1691f815d061198634ae7f0a3c1788b1eae7b055403f973b87e6048ab37c8652cdd195e1c5865729c95ce614782f1182922ce30988b3256559964259664ae6f08c47235735930a06ac4cc573381b611fa40ac81501120bc43f8810aae63065cad9572f8ac23312a95c4b5024e0bc40cb8613045e54ac95b56c39c7638dc70b96c329c95cb61189442ae5701a412994aeae5308cca655727abba0512b92c2332d8d5c8e979810a9a8f0bc45984d459a8e3514161416b885e05aab90d07b20ea14fc22c84ad2991367e01f8d9e8a6300fc29846a98d52165a676cced19d60b0ab8fc089024e595ab8ec22f25655c6e1bc83e907f6193caa9864ca81f00fca0792b2ae3338ec2568e38abef101cafb571787720edc7465715910a2052b89cdff10e238dab88ce411bfe38dcb5b8e42ae1f107c20e8ea2ae1b1a5475857098c264d1a6eec36111bd376e6ed8ddd0585496eb84925b262d194634a96b489d713ac328533f8e0a0bb414f869f0db64cfab85c3610ab2064ab3dd5cb14e2192a7b2c37f2cf63d92332c8b10cc95aeeb5d9390a80b5014ad952078d4e481ab84c3f307ce4c5c94784feae0f117404880c0975f2eb464f8c9b0b9e2ebab82c10b021e002c1f18228ae075bfc984533b827a4ceaa1ad43502415c0622a84511f5d453622c845522995bfe106820705855bf6081801089c712cc2714bdb85e22f6ab7dc3810ae2192ab0bc2392c2d2acea5781f70585016e0768455156500160d7800500b6028aaf9c7430ab257cab0bc20f0b1a585ca824267855a099ab7cc64914e20312b7bd1810c01099e1558266adeb1b3c3a556f3811e04bc09052a38e664a8ab78c41327d64a341a296ef85ee223430d8648a60b15c498256ed867609e2b75cc890f2e3172b74c73309c95b9e0fc8600a90351dca4056e58e721adab71d3b10e161b440ee56e185865b6413c96df868219f2b6cc2512db15b7637786eb0c095b6e142828903ad5b6612a82c2adaf013419f96caaa6354c403f56d58242025435b56d3a2f209d2b68c20328855b2ea2e96caad9f467438586d30a01451e022964d004201348a354d9ac6e40e2a3cd28d27d651e4a6c56cda5723b9ab65c1dd21cf0a1487356c9907e4eeab0ec04f2c395b1e17894c10016042ab62c7b127615b0ea00885cad83182c2bb868325fd5afeaed83e726b15af61e492eead77203c959568d825e5a32a7bc2d529ed5ae62bf863890b3216498856b7ac06471c43856b58a8e10ea863c57f0aee431ab39c72f2ce502ae42087e101555ace29b9632ad631b7c9fe56af84924c429a6d34d271d5aa69ee847707411bf624f86fcad4f182c3418630ad431bb433c569d8afe15dc7be569b8c6a0f7421d401980560064063568d811e4c7ab28d651113d18ce2bf863323555a2e14993dcacff153c349843aace71a14b3955d7848a09d299dc4c12a4a04f4022806b09824cec04795d6aceb580c42f92532cc31cc4b1956538dd61bb43e0564fac9e064a901d3072405593e06b818eab3b0bc4999559b885216a4ace8cab2b3645e2b19c60b0d0e18dab13c60b0d0e18d2b0fd3ab0245586e44687250f7d163e2c786db03b1567621485a9157e181465580550e0a0b0cacdc2550eca19e2aafd1eb285d55260fb94ae9ecb3d942288f66a9b304dcb0f5271896a49c2a65c6872c65512609b928890ab12cc42a54198266586a9cfc459095a53629ccc4592abd4c960469674a60304f427e528b80260312937c1330982581a883c4212bd143f61bc819f006143c62ed8b6ea1df130409150eb8dae16623f3c8dd0eb10a5620f82948c231674ad3460f8c1e184222dc0ef0fce116a873c2d9058542362bd91a49f1b1a449804da9896a566a6d0d59d264923561209354918b20ec95c4871807a4e62052c0ed02520292428c09108c1199e2aa84bb118914569cf883a870b19cc30041078776041a14ac60b0ccd041e14a88d5080e0dc401c8871070a041c009804300825674a2c96af083a14542a1885126aa5a6cb4e86872d51214611688511fde3f3c6cfc6872ca52146306841d080e0dc4b4695e90d0e598228ac3711fca43cc84684b50c165a2a083c871070a)) (q (ReplayFast.packedGroup 6 0x230c1f4808707ce0e1c32a83bd0ae2589c44f96671f8200e497f43bd841e01a498492cd21fa5d6a043d0531af63f1c01c823326ce4bfc25a8571010e41c2074c06d070e03a41e583b1070e195471e8e330b3e1a2c1158407094638fc717804504720db464d40e981d238cc203871b1c72215471f822f1c5e16341078611107a0ef471b40e990aa01b404c8e3f070e1c6c71c859b1c5e065c7198407007233d46778cf319e20ec4025842306e622241de951307021f64088844b0ae2385c9c3808f0bce1f5c30881ff0416084c032886b2cf603a4945807e9113210c41d881725ba4ffcad98e172b9e38ea3ecc85500da026471f83870e3638e42cd8e2f032e38cc203803919ea33bc6798cf10762012c2118373077a544c1c08111089615c470b808f0bce1f5c30881ff0416084c134806510d603a4041807d07ce0fd400996f88bcf0dcc40893b92b6612ac2f397188c230e1c42486108e37215403683870caa1f6471f871b045e38ba3ecc3b1009602642118373070e19546798cef1c7e38cc209871b0072101c71788891c2e0bc4088973110261f6441f884b2a260e04ad395ef0ae21674244974891134faca3c82ef08965cc4407951290ab2154119840b0c160ec41c38e331c721cd401c8d9f2c6618e4717889f0ae2083c42386118c224baa42ac23310a921a6a1494be90ab0ec420586870c1601b41b9838710aa385c1788e3707925b0cb3a8e430aa630fc8df872512de0cec3df4855a892102c3438e3b2cca38da417c1352681022e068808a8b37083c0228655047216340ed819f0b351fde2c58ab48e37104c022820f04720a0c2c686190b36076a1b6c21f07c20db40ed46658cba569a2bac22f269d0c9e332884e84970b8c07e408782d6021a088c22f080e184c01c82f12e62204c40b883f104e544c1c086c90aea2152043c42f008a58540ed92cd26120674b9593f280db021ca258ab9022201b47b6823b1ec2101c025936f1ed6105c0398013002e01d40cb86131a7234ec2118373045e092c7b381452e4e570cba38f68849708bc20384171a7234ec01b83b102723d2c1789731102620fc4259513070257bc225857108da192c3a2948080db2ae4a258087022200dc025837300da0c9c82c841700e6004c309828f045e1fdc12590532bba4154ac594a2864f2ae4043944b022208bc1938ab9010e512c088806d006e012c1b9871b028a01d420b974f1f951c6e55c8087289604441478327080e2ae4a2580870222012c9b7806d07620e1c38d83cb20e62f2422c829f0dc22f9238dc3b10222065c20391a70ae201b401b83870caa01a44178417270e01cc86297552b162f3c325864d0026213c38d807f2b4e521432d8bd2905f41d4ba8938e864f2ae4a2580870222012c03680370762105403a8139045e0c9a1dac83b27750c9e0cb840726de0dcc1c38655051e5d3c8d38fcb1f9215c4baa864b179e13cc21c8bcc80db00dc1d8804b06e608b411d974f1f9601b482c8407064e41d4096972080db01a4217886900da4312193c4150272504c2608017023a04841a2935a82230ec421183731eba40dc3098035082e08ec03980750026006c092902b080e04447de80892cae0c9c8199035085e167c34591bb04924a6a193cd691aca108c1b983870caa01a4178924f2cae12ac819842f02d6509cb0c840300fe45e430c814d04f6042c17287ef2d925bda088c1392bba40c481991ef271d021ea258ab90762021c08883b50a62415a088cab928960442043c3b1022214c47b083b1022214c401b804b06e60c9c11880870fef105403a813904950c9e1d881110a6208b43fb8087876214c401b804b06e6065c2058d6f1ae6414c147812d28f61cd4b19889f114622948d987c5100220bcb1a8087064d1fde20a822d006e0ec4025840b0d0e108c1b987f700e2092c00b84c102421d4417783452e62223440b966f09fd1fde116813901ee00dc025868706e60e1c32a828f2e9e3f140768aaa84975d3c7e041119eba40ac1d8840b04960444bb290308223105403a82330221092e1d8840b045a092c818938f0e6a5acc421424b845a35a46b283b108161a1c2118373082a044403880170026092c7de8089024e0bc4b2b9033284e0aacaf0424b898204843a88345111a1404b5284fe8223133c01a83b1299615f42b98d631ace102c343842306e6049409c8fbd01124d9cb2b84b7097222ac3fb88890222227c41d885d2cc2536c2a8843a82230bc48cb91b3108e0444b6395ef0496034c0a856798812140c42f9486a8972ae48eb88c307ce101420a97132cf20ec4a2556799ec23db41158f6aa897512c83a90592eba41faa25d75f0d0e182c1b9967920ae167c9bf929b1092512c12485032e8559e611597632cf15d7e839822b20a55c4e55c88c3082a4d04b898f61074a05148eb8f6d0c163d8401c88c3082a3d9c69d82370086083cb6d83e70e6a08cc31c8571259a076446f82d92bc55c4e55c82370086083cb6d88c3082a10149a0812523ae0ec401a975f20ea4164b908d832a3205acb899084aebf0ec455c82370086083cb6d88c3080a0dccbaf97671aea1cd4119947b2c66417444f971327fe05ac82a57678762230c2029765a71e5d8e42185372ec31cd41199632aebf00d41d88ab9070e230c20a9053041e08dc021865500d208cca658571259a) (q (ReplayFast.packedGroup 6 0x199aa12c3b729b550360099412a80b1b4cb0253f3885e58429f6c2392a094cb6206932c9ca7038c72940df81be4fb25efc42917bd4f9e03593e691b7594c46d466b884a19aa9eac04528594f2e1fe940c9907184ca0f937e909f4dfc2cf8c83109d4f1e3908402a7775bac64647e58766577a052c45327761f9405253bb88121524ad05381897652829b1c43126b70204a529382852b1a1c14a5353876654b21a7c76d06aa0d3a2b5c5850ad54cae1c0887b09c14b260cf92ad8b5e3432945c13b2681491e93d804d04ae5864b6951ef82764d4a876d27b00a250fa862d27b010251ba81ac3bb1b3d3e9611e864c9ed719dc91892de87eb0fd43244e538a464e026edc2bb04b9375e14282db24c9373e86c90d70d1e43726e1c74d196136fe6df8e6f08a638126dfc45508a2382a66ecdbb18d631c66dd8cdc98db31c46358dbb18d931c63c1878b0efa31c266ec79719b936ee3ce87871b7531b63c1877b18d936ee3c98cda9b47434487684591f09214e13682e123a9124e24985770af6394a336c66d03f20db22b3c56710a5364e3a193ca9b17095c9984d81ab9219226bed5dd02d21f64027962b010535860ac90929aa305a429a4d498aae4caa69fc4c3098a0ff42168763291e193433b873f284934ee20994469a6f07d42b685b699930b943688c698f6e1c2a5e3c2cb013e0a42593cb8116fa1e145b24afd95fa2f1c5938b1f05fe2c82593c311060a2c9a06cc0d918d231943c58cc89a67101cb164c698f121e8463940d98f3a1e6c3c18c6881af035c06c807e9a4b151c29f91509a3349a48aa854d2295343630c856e9a130afca634d0589764d8c92388308a4b46ec1a4807e8a3b149428e840299d7104c3a1948e99bf54ec7ce4c398856582a608c44501be025a5ecc6d30e151fd63fa881925912f2e1f891ba82230144215839e80b736040888d1919c633ec1dd8bcb01321a9415486b5056e0a14684846701f6016c1e883c91ae6011c69d4bcb856e04446c083bb19c6089435286b5050e33a46dd8ceb05e22f2c68894ff1a1211f41e4930f1a1a11842288c36979704441128ce319d236ec6758d1919f60bc46c083bb080e0dc420e8d7d0a0a1ad415b82871a1211ec5e594f3187211bc6824bcb850a0f441e48d732b824e6c67b8d1d0492065c117970884fb004c93d41118d6a1a941128d7f1a66358423491d71b020dc413e8287077635445e58d3f1a4a337c69e8d371a8608ec11782f101c22f646a48fa508a204425e5d1d718222f2a6a8c2251b4204c49e78d2c97970a146a88d4f1ab208ec117828f08b22f2a608d1d7011230446c8938f0fd62efa608c287050a08bc14782f118222f1422c823b1b45358611291d728ca215409f8d8b050e0a1469f8d51051e0bc40938b1e9a6708946bf8d81080e0dc415a82b305520adc69981071b422ad46b08d930776065c6a280891b7e373c94292990026375c93d8127083a595c6ed4dbf811211649b087cf029a23a46e14d7f8082473c09d8d7e9b770a1c1458155025e046a6c3c089032e1f243f78bbe9b0336ec1128d991a6234046b58da11b024f3c11d94651a82355409280e11b6202246df8409001a12cc20f924e9b03475c1178d8c9aff1a9435a8285051611840634d7d856a0acc15482b7050e12b425a8d0d24de33b26bbc42d255935ce11c820f0b1a07626b8c46709f135be385860085130a24142804503b935ae20b91e09acb049c5724d3b80d20a2414583752a95184609986109a73185c209948a800f0a3c1788d36800b001c0024d27850e0a2cb9e4cf185fa27aa5e6c6430b312a6e18a8303182908966938d6b05520adc1428cf1179a35fc8eb94090476359400980330082065c93d8d3901ea361c03686131aee4e6c124822f051e089454d881300ba20040d74bcd8c4635ac5e68d65156b1acc3528289050a08dc0218ab50b26077a5f4c08917a74f54a604bcd9ae22f2601b8231032e183420583bb0afe46ac31c8b3ba34e210c40b830929812ad611b804315692ae6147822f17912ad610796da95570eec1e08dac918b104c9e848ab80825022444c2570862185c33d4855827218423ecc4c72bb11f5e59d8309164d1c6e2f883a08c231304af245e781820b74063459b88264f1c3a2864a8ad7162c9de453187860f0474644a387760f0c1e09118877b01442159609040e08349f8807e876b4e04280436d8ad616d2074cfc5010f152421d406d81d201b40209409239e108c1b983870762021c1e5836d20fe416483a868b26fe101c3098849109620f441488612a26134421d436d8762473c305868708165d7c1b685310e6a58cc31882352cb240aa1b6d1cf2ebe01042118373070e19549a08237024a04d41b683b50b3e08cc5f443b5ac7e3f22043c3b101d201b40209409239e02642118373010e416483a8d811afa00e420383b5206e08bc0cb83bd1f96044496e88c4877b184c8e790752b22023c09a907b23be528c1f5881728090ed6074806d0082502482c8407239e41d421183870caa4d044618237026a0f9c7e583bd25ba0ed2043c3b101d201b48e7840b010e128cbb08531a39e128c205868706e6227c29b966710ca521c2cd95911f7a14c47e0459ba06614c482a44a3a0a614c4818408784660dcc211806d01d2473c02083b10c161a1c2058237041e5b6c9a08125026a) (ReplayFast.packedGroup 6 0x1bac37687b8978316343034bbd8e661cc48914b77964e2d0c3ca877d16d52d0e5c1879b16d1174659e8b4909aa2d020e7c5bd2ad6073a2e4c5c9168a2b9c49185cb15c62d0a2e4c5c912762bc457185d116ed17262f185c9121e2b8c5774baf97822ebc5d685cd0bca2ef25dbca870b6927be2d886170852177433e49a1934227bc57785c715e127be2f094e093432bcc5be85cb16f105be19f816e922324444d089ef061625025d0c36127ad2e6e8738b9786aa53b251fc4490e561ada45cc18927ad1776376834121cd0e560be952e839f22e451f8b9b0bba2e5c13a81d105ba2edc0de81cf11fe2eac1ca81fb17f24f045d0829c97f325d42f08a6e974317745ccc2dd052e03ea1cac6ef0bba16f416e90e7067e0d541ca80f9015a43f49e083750b6d0e561ca805722fa16e25cbcb9b147e2b641358ba5176e1b7c5048b970bc2173c6288bfd06162dda5cbcb990b8e2bbc5cb830b17412e665788ba306162e625cdca3f17f22e945db86df14122e6a5d2c33d0dde07e48734b9b97f209ac51f85bd15b20b741428c4f174a2ffc5cd85cb18012e965d28c9d0b962de41858c52993b2df41858c54974b2bcc1858ba4989f1bbcb6c91b897832ebc5d68cd50ba22f025fcca3f199a2fe413a416fa86a05ba605c33f06aa48fc96c4bfb831203f25fcca3f117217742de82dd050a06f40e888ff14e62dc45d58bb70dde2fe457193c1072a16dc2dc80570c3a10c4b704bf991722b646279229061e334a51fc8b90bba2b64136826f039628fc6278c0b04422fea5b7c1832b1128fe16e80fd0bba081c0e5826f11722b6416e828503120d540c18361231a51e49a08cb7147e1e6c6914a3f97f231341858b6e91730b741428a3f27ae0d548c6896b0bab22e42ea8c9d0ba6326a667c571252245fa666c0b52309332e0a590ef0285325664a8dfd0256382a64ac127245d324616e80fa94c30a743518096949f04b4709947b1c2128fe2b88bab12d716f41e845dd85ba572cab485dd176e324416e95cb11fe01a42de826f2cf632ca2eec0bb2b1a32441f7953d016a0ffc28082dd2b9623fc20083f723f21a8435195690b7a0a142ee826d231a5b7c65e45dd816a02ec4868a0d0312556c4b585db0bba298451f8a290906589c527490d927a176c4864c91ac7e59ba2ecc5d91922332c2ef8ccc992317342e48cce8bb3325464885c7192517562ea85d919a959be16e85bd043654f416e91f90d4255a4ae585bd176e16dc1ba8bab072a15b49e0563faa7a02e416e95cb2ad202b4142963f17162b8c5db566796f217145795659965a2ccc3c28b36a86b50d408d4b0596e62cbc1868b0495c707d4571563f85724fe48c695d786ea16f41e683c3143a22e451053f986ea16f41e583c327f228725dcc64917714a462ed85d312f145fe4be8a850bae29ca5dcd1df2bad2ede5db917f199e2ee46664b5f85ba0a141ba93dd27812b8e0fd93c095b30cec57191dd15b12b8eb1f8a0895b3596419d8ad9252225ba56cc3f307f20fac7c84ad786760bda285c50b15ae2d642888b6a95af143c2868b5e8a172b6456b850b15c5596e027824f00f9527638f949cacb30b7419d829d2c7f1a7c17b56338d0e436ab16c04f00f9589e1c8847ca74f19749d356238e6a04b422c8b54ab874be4ae5559985ba0a141618d0903de07ac9e0c0b92b312e2e0f795c28a7b0e9c29e93c10ce9189620596228a1314245c544dd895a14fc2068459271e20ec420883f2ae246b443084dd0c4a50fab0ec61f080558462bd82032349582e22c94c8a53b4a1494e9354abc348c4a4655df8e0e46dc3678648abb3209ca2687dd0a6e20ec31884d506f9573e0e191308ebb1d741a955c383d600c2ae0c6bd0ba61be2ad0c7210edd56461b8840d27fd09960f68264a35301a421891a8a8e30fb4a3853c985ca5b3a2c2c58527921cfc2c5864a8b0b1934327858b0b0a5b92890c57f0af24482ac5c7ed10225b1aaaec2f11ff5552e1788fd0985330a417e8c668d631ac435584ccaa7700dcb68552d85e23f02999c2f11f954bce9799332a52f103c8d594db10820f8c94b54db807e5ae29a9c42126a54f9e34f93e6a99b1ac43508460977746f413c4bb98b962eea5dbcbb7299a2ee42e08bbca99b176c2e78cca976f17842e385d3176d4f9e3558598a23317cc91e50dd8caa46021e2c3bb078a4462472c8b711c9408e1789022a09b25bc1a196ec8adb07d42b681a29fe317740d58f7c9f2325bc17b808f09964f9a78bc2b90556085243ec7f510f939a6734904d1e2e3fc47c88d6b020e43727f8cff121b9029604484b3006a029287ac4b507193fc678b803d209a43d422a80ed284a21043f08e691b4253347f8518984b64622a63c60d2ab9521e99992f304455206207965ca2630b6c53850c7a2e2431c89846538ba6194aa3cc28505b60b0aa37c5ed271149a60e19568982f305c182831f063a2cd260bd269163e0c8c60b5269861a0c2c5924c0d863e0c346064d258a0a49a469251f7a3ee39126ddc2ff06320c4460b4c6b98da31ac6dd8c6e98db1d4c6364d938826364a699c3b71a65512e104961ca20f0dcc8835449881658caa23c40d2d5550fe2049486a85b05e4b2d51f580d647d261cd60918714ee61b993b8a70315549c052c98b124b22a05c08f281550a68eb8ab4978f1b345e3466782c6))))) (q (q (q (ReplayFast.packedGroup 6 0x18041e84a6185ba02b4530493d9a4a3462492c93d124a556a49bcb3316122e0a487c785170d22665968b69061a2c0a1c9c77b16d505be16e893702dd093602a84292cf905be12682dd072647e434e958d2ad228640b7802517364cd415c965b29e206246fd881d16ca207e3c88b7e903b1e3c5a1424da66a0b741c991f90d3a5634ab495cb192228640128ad9127e24f45998adf16fa2dc45c18bfd066a2c6440e881f03c62b8c126865d16f1207e1c982dd23f21a745cd481d927a24fc40e881f1132239c4f18a8316f22e1457185dc87272e844878a19004a4ec45be84390725243e1c9890f093232da1c9c0bb15b2009450c890f17424ec445c85d116560b746488297164e02b405c892d16ce2d342438b590de22ff45898221160609bca0d81bd00620e4c07e8bb9079932de50c8025017631a621c8b5097fb02b405c826b067a27fa5dcc35518165b2a5cbc2f116572cac599849916592496492849912592c261868b08964f24a4aac892b090e120c49f8c69125d2976a2e8dd4921f29740d28c91015a02e450c8025039e02ec16e955b164e0704a0d81cb121e00c45fd80fd23ba0d5413a8935aab602b405c81f713fe177437896930a163712487c90f125232dc35f8ba529ee079c49a4b27aab6297464880b9143205bc01285d1039e02ec16e828517fa2ee46698b97164d334e10781b92cd64f025dcd2cd01fa0d545dc4bfdaab61bcc0d282dd04de09ac5fe8cb701fa302c1aa90e6981702b405c8a87181532de48a890f189e24a252ecc91052e0b7452e89370e152976aad8c91015a28640128ad905ba24fc9eb818906aa05f41b08b6715be32dca0d95c31612334c2ee90e7170a5a4c2878a5c99a72ccc0fb8221163132de14281cf0ba2009450c8c9127ae0d545dc893f2ab602e40b78b27037a2ff48738b5f18172b8c5ffc60107992ff6a2e8dc69773083c6e396fe964f16b468590e694bb45543c48b26949f22642d14a1981ea060c05a8145028654f420a88c281eb286456c82dd199a05bc1f593e9023e05f407a4a1995b20b7450c80b523b648fa50cc2dd01f20b7414e86d50d3e1a8c914802515b206241aa817d03060d84a58877322f6142c5bb8ea493ff0b7487395992a9209d2488ce2702563a5a012c02507a21742353d34100de02e4a9e45ad833a076a012c911024a174456c82dd0b5a1b7cae585f70b1a0a7401286a70dda22e44ff874f0f724cd491f9341141b0b0415e8d0f025633b24ffc2dd122216b4ae586df004a22e4353858d024a02ec27e8749126f0d8407e44d987d20fe427d402585ba24442d686df053a572c0e084d9004a174413a833d16be0f22488c4d9024a2b6405d82dd050a083c898953d23f22fec05c869d09fa01bc60591788b5b136416e828528ba16b430086d52ad203249d8819d23b116b65fe84d9824a174405d82dd04de4f5c0c48355283616b426c84fd07a228dca2e89108b5b0d542e882dd268247e4ab4869d12220f4226cc2dd28362b640e785d1074609ac9eb835502fa0d8426c826f276216b40958d0f12223a5a2d6c2dd1c4e16b46764911a1ce16b630085ad0791136611681252832047c91f94b107e60fac1fe92df2a7a020c0b7867d047213640968df089b3382c5278e1482df4d048ef953c804b04942e881cf15b202ec16e8069004a0fdc03383ef07fe2444ab284d9031205bc5068e3d0a021b6c53895bb0f6a074411c94f10ac218043a483410a721ab4b1344d992220ffc1f7806b00ce049405d82dd09f64b641b084d914e208e43a644d980d6019c1ff83ef0176049427d92d9122255942008027002a007403481cf09b227fc49b8f3693ff01ac0338c94926f0d5413585d105ba0f2449b95cb177124de0e8954d2d9524460928ad912220b7405d85d108020ffc1f7806b00ce29c45fd812509f64b641b0874d05060f422e8c5d113fe28644908437126d28662e889ff07fe0fbc03381cf01760b745ff83ff07de01ac03384fb25b20d8465b8a5d086e286265bc0692ab632dc095854f1e7932de03580670a92388a5ffc189141a38f42808a712b762ffa64ec1e529ed313e0f2974505aa1afc90e4b999c822b160368e348ba302ec16e85d10db62b14a9e80b5189e2e62580cb0116560c345aa4c4f97f613f25ccc5d10dbe2b14a9e80b50daa1a740e78ad9050a22e49eb835502fa439c91f965b18a6313c2518b9898a745e43034c4f9e6e04ac76b4b99968210e45a24ac59732174616e93d7053a0d849d88a0906aa02b405c81cf15b217448fc823917fe4d04628819d150e0f14562820703b6570c0fb8274958b248c4c8830b13b9174616e91f927ae0a741b093b117fe28249a08355015a02e40e78c4f0ba209ac1368ac518a3345c8734ac5833a07dc0ed90fd0b2517469eb83610e9a0b748fc829d27622ffc56c8a0902fa48fc0c48355015a02e40e780bb0ba2314c37790e718a22b8c56283f107f619f22e8d3410bba314474b8e2702561742629c74d17fe19e45628c5121ce37646e68d5f02562dda628ca8707892b169a08ac4989f0b748fc93d7053a0d849d88bff15b228240be923f268206241aa80ad0172073c05d828526021d2435386ab097e481c38c96ff0b2613ec0ce8a8707d2076c1e28ae304d619e4562ce271d4e3aa43438ac497ff083c303860503a22ff65d2827497f3) (ReplayFast.packedGroup 6 0x5f40c482b9058248a43d4892515c62d7c48e8929128a24bc49f889109071afc49b41cf85ba0ae41b1817d049258b41b28183031215a43d486791e2a197c32e8b7a837b03f416e802500f20ae41b28363030605f40c481e305822b6405d86d52ad2555c3d9829d034a067427e80b92ad606f405389ff01ea013c2418ad50b6a073c5bf856988722da20e7c6790ad22d440e78b648ad315a45ba85c98cbe3c522dacad1161e0cd438a45698c521b0c9d3843916c5120e301941b00de37a2053c2b9003a254c05341bd833a0b040fd920113fd03f62de956b0ad20b74012807905720d8c0c1817d031202ec2da81bd174a58b424180fd2451120e58184fd0906177457a8ae909aa126479645698b7a0b74012807905720d8c0c1818901761b7c14e956b124a03f62de956b0b922684b358ae280f303f42de956b01fa00942b48078917324cc47f80309017248449180308bbb176c5b981cf169d120e5a98b83039f135478641bd837a599c5b841bd837a2bb42e08aee837b173c2ed8b6c80f303f452e84831016073c03c82dd0bba1b7c0de95ca8bbb03f45d5896b01f916d648688fe8ad316f48f241bd8b7a072c4d0920f0ad216d44f7921481fb0b7407e86db037a1ecc38541bd837a0af41428b970bb91cde32f94aa8bbb009407e88e10e6e2974241880b039e06f419f80790bba2b6405d8369117202ec5a68b2d1bd257548ba88912e662d6424382f1201523860c487b506d11cde0e78a5d0906202c39b8b66917337a4aea8083262e24f239bc1cf14ba120c405839388722df207eca5d0906202c0e781bd067e177456c80bb05ba243ca0d88b90e6e03f45978adb16ea2d3c5b88b610a1e25cc49b40fd8e6e22e452e84831016073c0de833f0bba2b6405d8ad301fa59644708b9b07262d9a569c6bd0d922d4a470cb8716aa2b845b48937170503f60de802505ba03f41ac8e6891231414b99850a8e6f0b740de82bd050a1b545b7870a8e2b2c445688b0f163a2c6c58a8b130d921c54287877f09aa560c47088910e6e18a458b490f94ba120c40581cf00f217740128ad9121e15c45698af703120da4325877915be2c043178e6496032c34583865f1506239631488e50d2d2bde05d8b0115a613f444c8adf09aa397a56fcb3504422c2a49bc4990f0a2c22487ca5d0906202c0e781bd0bba2b6405d82dd160a2c0436f829d27ae06241ac930111324ec449b84991742243c7494ad58bee55aa569cb0f16360c3457b49738d7e1b145c1480b830653f2241cccd090610548e78b428ca70b54a4a4483839e06f419f832900f2177456c80bb05ba2b7c36d949314e206949e9874d0e9e1de43da87b30e222b4c595865309062b545888b5716a62d44574897303ca0b542f0880b11c52cae5b58b13169a2d9c5b28aeb0d7e197c3f3875a95a70b7453880432926573c037475b8bc2272a241cadf29260b7453893d30e9a1ecc3da8285037a0af49399229039e0cfc03c85dd0905194e5698b3716562ccc598850f0eb6238c46586530dfe2cbc0e58ae489070b7453886db29264f4c3a786ad23be0f9c1e680831dce1264241917b16b92b7e0e781bd067e01e42ee802501762de41b4818903062ff49d88bff15be2e0c24c8b6895bf4ec45dc849909aa2b7c5c2877f0a1e3cf4aea916097fb0da40c1818901762ff45ffcb4d16aa2d5c3bf8e6897fb0da40c1818927622ff45c18b8716d22b843c291552baa3cca5fed3b117422ee65b58b670ef639a25d0c4d522a22e6e3c8877f17092e5e93993d695c32da4570850f170d2de616e8285037a0af45b7d27301f92d0ea9e8b27808601c252ec1bd067e2b6416e8a5d07d62dbc08f4a5d85ba2dbc52e4b098dee2374ab94b0396ce2d842ed8aea94bb01e456c81bd067e047c1f9811b003e021400b80250bb301c46f445d58baa176251fc4170c91073e16e8bfb039d286683a812b1f9527fe14b80ad01720a149e090fd07f20fecaac8a3e839f06f419f8079004a2b640e781252cbe54f44ff804300e20f9c1f58083023e4b92506cf87024e3f9a4ffc1252cbe397c0968e02839f06f4092833f00f2009456c82dd247e073c49a8e5f23c60f9c0418f0c926b1a9c8f183e7010604ac76646a78256386a2e8c4990f2245421e6c3e707d614d20e7c12501764c5c04191cf1bd106f616e802506c6439c34e829d15b205f40c1923f0312177405d81bd0d3a0a746a9812b1b4a473c67f41bdad261bac37885d080f317740128ad901760b7419e8ba506c6439c0c4817d03061bc434e86eb2d260a7491f81bd04ba097c03c81cf079a17462858dc5172e35721e6ca0d298a041c6d9812b1aad073ea388676837b0b74012833d06c605f40b7c25d2456097a07ac33d03ee439a012c16f07d20fbc50c81cf05ba06f407e8355004a09bc0f795990d4e1a74628820f23f100962e88a1902de22e40de82dd01fa0d849d8835523ba324405c80f514c20fac1f483ef07ce00940e78ad901760f3452e941b04ea27fc49a86f10dda4a04595850b05e2357252ed1dd1816177487385350de2142c52e43cd850a572c8fc869d21ce4f740fd8bfe837b32442e880f514c205bc1f483ef07ce0b74ae193c1160647e466981bd04ea2e945fe86f128ba0e841e64b0399221b5434e816f07de0fa49e082dd01ea2984ae185d101fa0d54acc90e703ea)) (q (ReplayFast.packedGroup 6 0x5864b7f40cf8912033c2ad84cf08b513c62789596921f1e94a46490d85ca1c223dbc2e50f6e2f6244ec34125bd22161a4963c90c71b4cad1484d8f520d9235ac6d52ad9198608a82f481cb039444e4595a382165436787be8cb35684916864e8caf1cd4a244545845e5cc21eec46f07c60f5c1ee83ad0a86151444285130cb21984a729441071515161d6846f07ae0f7442688630cad0ece2a283b28bbb107c6fc400787b234041ec80071afe3502003c3d91a020f6400386111aaa23fc14382850bba04fc093973f1b19001e1ec88ff0d4a0aa435a82b7050e0a146d88dad08c224344878d4101f6114c0768d0115522abc2ee8da1000e552a487c3d91afe3402486c3d91a61242e1b08d4891ff188c02d48e189da11821ecc3d900b5222e309842310b5215611d9386909f12d4641474f8d12213a38ac20f03b1177655a85688b6b08cc35943d98ad208942ee83d91a3a00e41dd860d0e9e33dc1198f8d1a2a083c38a87310b691c562b483bb0c1a1d3c67b803904663e3468a820f0c7215c4b2680130e291d3e2b482250c1a0eec01c840f0afe065c11892ff2cba1a4c0ff85b59a42362c67143d98ad208946bf94290c1a222c6ca8d3d077616d46a783d91b224a14009927b1a550f66093840f06e21cd41ec934c8b6b34f431186af0d4a1ad442a81310e9e16d46c8488b84662aac359c1970afe183420791ab1676536a2eec225081e188c2b486b30d4a0a1c142860b083e1a1c47085dd285236846bf8599111615fc61580071899222e1128371050e353c69e83bb269a0bc4093888b027e2cc22eec5dd113233da2eec569044a23841dd80390d0e107c305840f06e20ad415982a9056e08cc2ee92ff041e15c4b268289002633a4a2c8d271a225c7c67648e18ad2338ca148d2b113308c481a43b387665d4a14ac59d052922462e38a1e91170a1c1428d911a865ce46ac456980b6188c2b4481f98da337463a481d830201fa38ad27b19c5178e028842b2ced177e217855502c24a4a2eec60b1a024c9c68a45b588d2588a2d2c53f289915a669681071b311546008810982125302286c67b0ee1120e2418af3168e178c5be448389062b9c2ef8af0890717942f08b4488e3411429f904287270e4c5b3881d16c90e4e1c98b830f2a2df21c9c79b103d0a6e39592a684130fa4327859883ef3ef41188fca83e70d043b941ef8e46468a0f5c42f014d073e70e8e6f025238120e4c1071bd106f61e183c4829f15fc717411f82fa01fa07ecbd51c5d02e6160960c815b398c1018e44814f013c03f4079a18242fc859909f2a323dea012c2dd15b2009403c82b906c606240be8183014e03f407d80bb09fa07b40f581ef05ba026405c80ad247e047c0a78935037a480401841bd87d2477c72f414f924a2e2caac89291216250c497893f125625cc26a849901a611c208fd569041255aa07ec079014e07c40f582dd004a0ae41b1818302fa06241b282c115b202ec53892290f521eccae7829b039202b403780fd124a2d7c5c588912bae07da07ec2b906c605f40c18189023d029e16e802500f20ae41b1818302fa06241608ad90176029c07e8a712452067405c80ad2402047c94291e1029e0fa4aa4411fa40248fc353811f09b237a4027803081fb029c16e802501fa1b54ab49557053a0b74012807905720d8c0ce8183031202ec27e817d05822b6490089ff01ea053e91f8935023d03f616e802500f20ae41b18183031202ec27e80a702fa2b6407e814f037a312c26b811e837b029c26d82dd004a01e415c8363030605f456c811f823e04045068e5f298a434c0838f0c829f029c187828101fa0b74012807905720d943bc836302fa06240f1814f198e2ed45338b9114ca1b8c35f82d5066a32445718cbf0b9e272c46388cf112a209440680d3196a06f48fc81a52e8906f635186df08fa32ec1c385a4829f0b74012807905720d8c0be814f08722e4a0a7c0a701fa041456c802505ba01e415c836302fa060c0c480bb09fa135c08fcfe70236047c72f801707d601c207ec2dd004a01e415c8363031202ec07e8caf087232c207ec2dd004a01e415c8363031202ec0538ad901fa0c3c62240fd814e2b6405d830f0872311a053c2dd004a01e415c83630306062405d80a718d22d32053c2dd004a01e415c83630306062405d80a70e5a13f40de80fd06ca1de40be81e315b225cc0f981cf0726135437184990dee234c21c814f05aa2bc20a7c50508722cc456e93370a1a053c5ad9261023640220f9c72d03c60b74496892f16ce2d94575875b118e233c44a880d11325d14a0d8061034a2d845a0953d15c62d8c30085a5070e0f3a0e7c72d12e61de426a839309321bdc4458550814f06f407e82dd004a01e415c8363030605f40c4836515b202ec0538b7f0f522d445be8b3115ba2d945c086bf0a1e24da053c1bd01fa0b74012807905720d8c0c1817d03120d941608ad90176073c2b481f314e248a43d4819d017202b40538a87112207dc9e080f516222c3c5898b1909062c720fbc91d125225144978483127d07ce0f180bb12862c6c5aa894117062bd45b481f703e625cc9e084992a7a0694a7b456985ba009403c82b906c6060c1b28ad901762e942b48b1a839f0b7415c8363030605f40c4836501760924b1681cf0ad22d545c18b6909323c2a2b4c1f50306) (q (ReplayFast.packedGroup 6 0xf840228043006600542c4858d0c7a190436b857111fe4bdc27d844b070620ec423851d263a4e24684848f1bdd14762ce85b71a12123cad38e7a83e707cc28e8bf70f062fd2434c3e1039a010c2c686430dae1d0c486867089d31d0c2c6863d0c82577c2c68589039a1d0c337801b002a18f4278841910d213b4274873d175e11fe37780170b1216341cb844911fe54821cbc397296611fa434c67f236e2eba20cc3e1008616346fa43e18e8616348db866f039a010c019857116ba1064218842f085606f41f08baf09223a0474f886908de3a325aec7430b1a46dc33781cd0086006c00a85890c7a190436b840311fe4bdc3778baf1a2d21a674088691ce519be2c683d08a3b1e243cd8c0683e73004602878517e507be311805b0c8207bc38c86ed03aa07342c4863d0c861b5c0f9952083df1c642c4863d0c821b5c311851d0eda1d8c02d81ee8a3b073402180130c8614741318341069656f45ae451d8ece1ea43a1863d0c82006c00a851d0e32586c337467184f637a2337c1d5008a010c00b864315fa05240a584c702b2519a0f9c7190dda0114021801703e648b4a42938b0e861ea4b0f8b5e83e70114021801b002a07cc3a187650f5219bc338888d080613245afc14915f919be5af866f099205248c58afc96bf09cc33d84311bd107ce38c801303de07cc1a6834b23122d761398de896b70ae42db923096b300540098429073a110c9e841efa91a006c00a86ed0ee207bca444b4397622e9c24c8ba8957b55a40624ab58b2e08e42c940db81b6589a552c03508b210341df94c894e30dc4203885a94db108c954488585ce22123d2c7190d9e1e943a449a189ea4d92468c2cd2b811f4600382248f7b37fc0968e388dff2a9424d84a517dd1bf6821854920811bee263842f1aa1176e2f683e08ba31afc37e44d5867a09b41b5446583d24e9a18bc26d134103beaba88d28177329463082d308ca309405d88cf101a03bc16e831717da506c64c84d5194e0c6c1818b4b188602d4504964515a61a7c5d981a50bb62ad49fd8c0889ab0b74a0d8c9905a6524cae78a7116962ecc0d283010bb62d0a18bc0ef08ca30946308319062e329ca498b4a81df03bc5d9805d157903be6308abd194a119461280bb11a21f4416d84d503862fb41698319062e2d6c6538b4b171e1b6c06680ef053913562328c2505b6323c6308abd194a12943cf829923f229c43708ca70f7a31fc26a85d1260241ba05dcc61191e1e7c16980bb157a129437d86bb0d7a329c64c86ff17660b6c0e58a708dff1bfc65140bb98c20b4c647879f292a02ec63f4465994a3184647879f05a60c4c18a82fd1696329c62193a11812119446987d316b11196536949514ae2af463f848d016e13d436c846496b70c645ad8ca681df026405e80ef093e31fa312c41f0c492d6e17f8317188651fc5a54b59865a0d4a5abc2e104de0d925aac18325492d4e170826f06c51196232843f19092d4616c8362969f0cf41358362969b0b4c1a992272b812d0e55a8c43274230225a0d3dd07412ceea4f922301dd2cde16c8364966703c40124b2f8cee07e433e4b2d98be32841818c3e965734dc2db837900612c7630b86769637448c890909c9633012c0768064962f00fc30682311f192c5601f8ad895f30c2457c4b13a6c23ee2441c53f095a107412b84311106550428b4883883a220c425838f009249ea588c617082610c465692a725ee46a2587c3ff23512c161fc8b04910b07b44424b0d9982330c3c98c62961315643e1487190e2364a583c7770f7921c63fb9454874f0e9c4384b0587fe1922193c59f064e4dfa581c6f10dde0e6a580c6ad0d3e1ca49ab4af78c7a190420143ff897a0ffc1f9856a95eb0b6417081dc8c6b1834118863495df0c544e84ae795ce3b8c5778edf15ea16d47774af59dc2006ca048de495df2bbc77082371bc92bbe1f4801b15c52bae36c846095d31ce439f92a695cf3b8c1ba83a51dc92b8e0398de495c33c5c97840a9811212cc22c938f107621048cb87e1235a02a256fd4ad251d2b7615c82ab04392b6e206864f0c9a1cb42b8932a95b315eca21452b8a56541a56ac1e52e8922fe0f48663117d2b4e05a953c95a308e41394ab583ca0812557cbe718420c4462e4aabad06055400f807c955312b4212946094cb0ee47c6487988b20dc426f887510f21f7441f860926fa4cb252ec3710812576250fc4090a7e12b4a264a0d898e04724ffc4430a5213324f7c7ad0ee1268617081ed04291fae96587eb265925ce23983a092d734a4b048d7892a714940b84941a72a545a49bc0550b620e7a496c40f0e6a4ae422893e481d33efc0748fc083ef183411992bc81d30eec49b8fcb01d23ef40fb86b289a710c492340e9926e3f2c70b8ec90c1a0eec01c840706e235346a5823711860f9c20a8fc701d20e04421883b107e14dc43084d31f9a095c22d44d3883e1a1c26994d481d3385c76488c3082a3f1c49b8fcb0776101c2b885771f92248c7e6841f0d0e24b442f80e8925b20f449649379c2e24dc4a08e171d925024009804124f63d2c7e6806d1f864e6c12492b3102620fca128fc49283385c1178937a3ae3ef249ac04b26dd24ce206960a925b4ae47e2492587a253ca491c257289610c4107927b010609e400980212dad248634895a52361116e8dd804d04ea) (ReplayFast.packedGroup 6 0x213c73c8375109e4454025841b1cd20fa41b7801b250a478403888c32812449c7d08131214e44d49a59000909f39a41f4801b06ea2d0c59a884f250a01cc46194090e9a08b45ae83cb01fe28b450e8735218e15ec865484f966a101c734836f00460fc41ba8eab1d0e106c6fd807f28b249ec0aa8ea51d62213c7164b5da2d21acc85d4b3596860fa45af91e1003601c4098928516ba2cd25afcdfb16bb2d7401183f123760924734807f02b62d0c0038b5f16c22d8c6ef96371b2d2d8e01183f12376093c1bc837524f616ec292917925d52d8601183f12376093c1bc837524f616ec017801b041e51740ee860105be4c4a5afcb5d1686001c73483e906f22d7c2cc88c31a46008c1f8807f02aa0bd40ad837526260d6cafe81d1079227dc4ee82fd13852d7e01183f12376093c93d807f02b614941ba869d0da245e4b5e4b5d9cd2008c93d837528b20fc403f8155080e2d0c1fd83e9003650241418e57007e2d742b883811c5a3a1c7528eb11076184c8834b5d80460fc48dd824f06f20dd493d85bb07f60fa4326826925d52d6611695fc96870dd45a19115075a44725a1c3a5076e44f259acec71e7a23e476e4ab185fa27c2553d3b101891bde35f86f691f3049c47c4a31946a129452048f9881a00f405444a586ee0dd4252848d11f253bc51848fb890e127c47d48ff923e27641878a0e90d310bc03484c52c391fae349868d22091f5e3eb82fd062a2cd23b0c06b09822312248c4912b9112a622980ed07821524254444988c6112237dc159296113962c684911c1e39cc2b8886911fe3a5c22c932d025a21048d687eb1c4e1d8439284e5154e3a7a272ce73081a1bec29d855709ca1ccc75546fb8df637d23b0c58d0ae239cc2488e0f11fe3a5c3f58e271562132c30d932d108246b40968459081a2d0c74f8b590e561d845578eaa96b31cb439c84e50a9a3aaa5a1c58d0ae239cc2488e0f11fe2a9c74b4ad18ebe1caa558c58d1a2e15c473984911c1e23fc74b87eb1c4e19fc9968841235a04b422c840d10d234542c485911562587c0ac93791d3d2ac62c688ff1d2e39cc20684911c1e11640968571265a21048d68aaf1d560bdc39282b906860cec5588ea90c2e19f433c8429241d2ac62b8858d0922383c73988ff1d2e4cb441d88692b223a7c7318557237a2b423f5c2f10fd52abe2a696e8954f4cb442091ad025a1164206937891ff21a42c684911a2e34542c4859125ee23fc0998a9f08261ab439e9356953f19fca7348ff953e1cf4356858d1c4e0bc42488e0f024e345c2c485911a2a4bdc20988691ce623fc41d9197256e12d474f85551ae12a7e2c68e2705e2124470781270b2221a417d8e0f1ce62a7c41d9197256e12d474f85551d1a11546fa8aa723da4c3a553cd3b188a153c7554a9f9ce623fea128e8c90d3163471e485189f202f427f44e38186214405f44918b1a37d42c68e8d1ce60edc2488d171a2a16242c8857109c63a5c97b8039070220fc4308e63047238f409e80e11b263aa4b018eaa89c739cc7468491076e11441be8841235a138c755883b1c7a398c11c8d171a2a0d840708277289e3aa412996ff2b2205ac74f44e388a2133c1db8e3d00723a5c20687330b2a3a7ca2f8e271222138a3dec76b286119fe14580952a4119460a9962083ab16341e881d48c7b4dfc73f4595881a12b42a0950e8a371074b5a4483883a19421cbc6951cd10e0e206950e83ab0e0c02281cd0086006c00a80130b12163431e864103aa16541cb84830f7a0aa415a9233175e19fc90784030a360e723dec043039a01141c181d50b2a0e5c241858d0c7a19044348a9e8907155c3d88482872f07342ca81d5154e1ec45d788ff072d120e0a587bd09052a9e0ea83830ab50e5e0e68043002616242c68643072e09d46f4939b237610c42d94a9fabbe2eba4d0cb2f241e19da1cbc5890b1a52d40fc8397241d16560ea853b07060114021858d0e5a15c42ca8043002616343ae45959d2e383c7398e9f095a103422c950d265907560ea8383008a010c01980130b1a16543aecdf528b238f22cac72d09223a5c7078e731d3e11641dd84ad0a7e543a28ec53f15b5106612b827487c31bbc3758bae872f005431e8641263a537400a863d0c822d6498e871d2a4107be3d9890c83ab18f42c68641072e577c3bc86d70e1a0b140f78a370b2a01141c1846303aa010c32184a307c2106470586430c8218f4021804503aa07bc1c18463072e28dc36b858d0e1a0b14aef8779094616541f084190eba147463b475d88aa3a2228ec3830b1a128c0228463087231ea20cc41908b231ec63b8c7f18b61a2c29f83310eb9106620c8be5183e0c4462d43e187c214747ca8549155d147623195331cd913a62a48c7687c33e5c88b80ed153e2a9c1888ab0872f01141c18463039a010c2c684a3072e0f84274851d1cdd21a6377801b002a16242c6863d0c8219fc20194ad0cdf130ca90451d8086114c73644e988c63e547cb8b430a9232242f08c8a87c30e0c022804307c21064705447f898a548220cc4511c110f8622a84590706010c7444397974e31ec2f08c7c87071634251873d0e860734337886908322ebc37785890dae010c320858d09d223fc97b80150c7a006c201867f08fe26841cb83831ce239e42a3869519110e0e0e6866f10d210645d786ef09d2)))) (q (q (ReplayFast.packedGroup 6 0x311637583fb07d20de401483f10e3e4b9cb7a4c4396ea281a5e5c49117963c1a615c3fb07d217e43244c2585d246725c3c0851e0d24668dd8de885630ac41708c09092224641b24b3587f60fa42fc864c9233124401183f1067a0cfc0428919166a37a248cc49105c20ae410a460787d2006c0398de885630ac44c08c250d6625e43c18a3712f90ac6158849112310ac66128c090d660dd415882a905ca25f44bc878313022e1c1e48606984b1acc4bf83fb07d225e4324878f0f2a25f466489709803307c600897e983f25e41708a068f231e444fe4c0b8f261e645314c09842e124486b4bcb80462f2a600c78f12f92ffe15691d097fb0de41ba8a03247a25925d9d66b14552d9e1bc837514d648f44ba4b5b8a4211e2384ca7d0ba629aa10bc6b30d2a085a344c3fb06f20fc41ba8b5a842f16f410b849106f20dd453d923d0b6e0ab415c8709199e2d9c1b28a06842f30045ff8bfd0d661a5435985bd0d1230045ff8b630b3a12445378a85140e1bd417082171b5a2eca10bc6b307f60fa41f8864f1512071c3bd95c9042e2a3415c81ed0a191a261fd83f1195a1a225d9c643133a1b5c95388530e3e26dc11089ea96c72d8c5d98a8497ff16f43848bff05ca281c2e58964980316f41fd83e92bbe3002603c5bf0b8a25e2600cb6717fb17042df8a8496cf0d4424886b317fa2d9a5ffc2e90e112d9e2de8377150a2dbc5398b750c8636646cd8b6697fb0d442de86b306ee1bcc3ce86f50f0e2dbc5378a8d0c861bb438c971b1b5a54825fbc6ed17eb1c649534bef813e3dca5eac37521b6167c8674b798da2165a2f2c3c712d112465bc85e50fa20dd41bc85b307f60fa4248864d0c9208ec5ea8e7317de29bc2e085c5150a48244bc4bef8b7e2d842e3920914e52f561fd83e916f217943e884910c9a1924359837906ea16cc53d8a6b17aa1a348974bd596c2174c9048a7c89230fec1f486b316f217945ea864f2e361a241bb9521170e1242344c37506f216cc6d58db91b82167c3448a7a89232de435985e517aa5c6c248802f003622ec2e7d23503ad12461fd83e90d662de42f28bd50c9e1c7c1ba83790b660fe40168b8109222dd45f685cf152a27cc3cd85c714d244bc18583052aba19744a289d7024626f41a4949a8b9f1e0c2e789ed04da08844dc4bed94fa1e0c54045cf8f06196c4be85cb225d12463598b790bca2f545c083fb07d2193c38f971b06ea0de42d9801b150a29ec54689eb0f0e281c11089b704da574c4bc80732452173c2484bd586ea0de42d98ab50c861b445b7826f17363c845dccb61150a29ec5d9c5cf12f117965bc83fb07d20fc41ba8cad176617946db8bd513422e1c5dc864e97ab2de45d985e507f60fa43268bb9847639ca5d9c3fb07d2577a384c3fb07d248cc38486d10c912ec615486a50e1117961f883fb0bca167433d930b0cee1c945d885cb0b8e25f44f68269246e267c17f8a0a97630fc42f2859d07f619dc392930b0cf62a144f585cf12f209a491b899d05fe281a2f2cb790d661a541bc8375150a29ec91e89790bca2e2e1e38a26970f0fec1f4837900520fc4973871924492de635983fb07f20fc45bc82b1057a1bac3768cad1b821a345468a850eaa1e143c38db514be281c941818106cd2de61fd83e905061acc5d8823b16f219245c58b8715122dbc503956915dd2e2e1fd83f10d1a39dc5c38b6f0bd64c2c6f54b798d662ec411d83fb07d20a0c72387d106f200a41f892e70c8639bc2a68bb30d1a39dc5bc8b87973637aa5bcce4707f60fc45da8b87051e38145bc867d274209a45c58965035628025bcc3f9003600b438c872526ca2e2c06280c713fa06145bc4bb58d66485cab4871916e92e1e3598b8713812ece3598a6f1766281c5da8a850f0e2a3438c8725242e2e2c4e84bb5aad21b3c4e892a70e3e2e2a5d9c26f2b1a25e40d589d097631f441fd83e905060ddc326864f24721c7c5d8899d13d60bfc1828a072b1a27425d8c3fb07d2193c1bb864d24721c64141801b07e21a345d88b1d0bd62e84039822f1c8d2ec61fd83e90c9e19341418375214a444c1178ba1076217dc4c84ba187f60fa41bb864d17021c6491c4b6f96de2a245428793140d2e6e01183f104d646ea5c8cb9114c6299c3c78a5e972f250c49d878f127d2e4e1ba863a97232e44544879b15212e463ca879115092e3e50d8a2d0f2a289a5c5c6b305fa27ac3c5879d13e647fc4f64b878f161e744eb91ff13a52e165ba8a8d0f0e2a125c1c9c90f1a275a5c0c9a5133a1e0c4cf4b7596ea1e2c3ce8a9496ff1e0c4de4b7b96f61e2c3cb8a9696f72a343c08a8896f34644b094b7594221e0c5054b7380c6241a5b7cb6f141e1e3c5054b6f8f3a1e5c5484b6d8f3a298a5b5c2e506cd2da65b4878f0f2e24fc0c38a0a96d3250c54881870f3a283a5b3d71b0e32548250bc2f12e09128617084d48917285c250848b14a1285e515848d142d2d961fc83f12ab214e25b0c5bd06f22d944bb85d70bc229ac5b08a7c96cb0de42e385cb0b7e25f45b0897496c7171c2e5897c96c31b4455a484f83e216ea359c6b3109e390a5afc6db03b92d7600d940906d12d0e4e0830913b102de05b84628d67006c73494091cd2213c1f4801b00e6230c116905d16864214359903a8d031bbc15e82c10dda09743404b3587f60fa42c68fa4909f) (q (ReplayFast.packedGroup 6 0x14d44a8850f14be2a3427a877f151114d60668ca5042e1acc3a68bbd1512299c3c48a968a1f2b8c0fe817907f20fc40668ca50a6a060c09e86b512a2297c4ab8903147a2744546809f0a1e3e624a8c0cd15c607f409e86b5027e329410b86b318d231d2066cae303fa060c0bc8ba10b7a085c3598b910e9a04f427a9229196210e453189c911fa254451a82cd019a127c59d4cb194be255c4818a85147a274406682cd09322cee04f8b3a994b085c3d282e507d21acc1fc8bd909f22ef45448b6b8872299a0fecae3042e1acc1fd801b07e200b40fe8cb118ea32b45b5828505b22ccc06093cd254e329438c8bd9172132965d086b3042e0fa41f88cb118ea323c5b582d906ca00b40fe8ae31666006c9e2820f23c20fec01783750cee19f4652921104d6076a5b5c6b3042e0fa46588c7503fa2b8c8f0801b005a02fc0638b6b05c6218c36c87490e323292658c1fd15c6085c359801b005a297c65b80bf018e2dac43186d90e921c646584cb783fa2b8c5d0801b005a0b6459993c5031a240c19f8365041e32d602e897899632a34657c7851509329610b86b3191e32941b241fd87f207f410b83e90e9a13ec653c6d906ee119a652c3f107f619f41358c0b03e531a61f883fb0cfa214c33b8c8f042e1acc017801b06ea0b94908836503ba09ac60089950f1226920fecae31742085c35983f907d200bc00d802317221bac17286b500e232946348c752bca549464782c306ca082c12881fc994b24ec544832113a131a61fc83e909fe073c4a18795125d2dae359801b005a02fc063818910c62e42571cae3042e0fa400d8b6b18d132465cd8de498a700bc00d82e52dc52dae1b48b9b15cd2d7e017801b0dae2d7a571c2170d6631d46478b6b0d66085c63a8c8f07e20fec656822515c60da45d0837506ce0abc648826b0cfa1c643a486d70792314a648c6b3042e2b8c1f4801b194a561c64889950f36267a652cc431c6532460398c0a98035cdc73a4ae38d66324410b8c75191e2b8c1b48ba106a20d9ca7882130e62300464cc05d120d324610b9058991f0fec1f88c85867a5b7a571c369042e1acc1728c75190a1acc10b8ae318e932161fd83f106ce09acb6f4ae386d20fa400d802324f62b8a63ec26b15c531d6349868d226531463148998826f04d409b83672ade0cecb094c4387d2006c0384c2ba3763792603c52724192e8610b86b3185631f46288c7504d62e6c137837906ea310c5d085b31e42301c53d4c7d98a231d4135826f042e1acc7398c7d15121cc473a4c7d87f60de41f88375180e29ec2d9867d0e321e943a486d727f131d610b83e9003631a60398c0b1339314610b8dcf06d23964621c2170d66006c942874d177a2a22603cc0716c629bc368890c97430fec1bc83f106ea1a2433d8ba106cd30ae34986952259302e1198e74976b25fc5168a771fe22752317ca6f0c5e2a225d0c2ad0b6d207601183f110392e1e3c18a728b0327444e9878313ad152e5208a3d0f06291a248cc090543018c479421787f60fa410b8649042e12446cd8d990b020a840ff86b307f60fa41bc802f003600a41f892e70a9628045038b872112077490b87192762310a5c3c1a503562ed44e041a9ae6a069c0d489cc8a9712446cc8d9b06d20fc41f4837907f600a497382170d662e1c017801b05ca0b6457a854b21112e1e01183f106ca475419f8b86842f12446cd8d99042e435c359858d2112302c321822f174217dc6158990981731446054c61941e1acc1bb837516de281c90887950efa280c4fe8a1107122d6c4fd4c51892230aa605c6b30b02085c24890d7181231446058b8e98a3124410b90d70d6617dc6058b90988f27ac18489d0981712441b483e90036061c0388e58981327dc2fb8b6e8b03085c24886b306a2160486b8c091856302c5b787970bee28b2615c375170b2e148674c0b96de17dc5134c098b020fec1f4864897971acc3c98303189a1c944f64b85875a43425b9cb7314592cd66058a910f3e299a2c0c2170922435c24886b3166a160414286db1b364a9c38c8351170916062488d99054207fc1588b3509221acc1fd83e906f200a41f8903d1b364224973854ba1a60ddc868854b0b022bac00d8377005a0dd406280c729de06145318a31090e29222c0d0d121a6118c2c08f80966b0a840ff849107f60fa41bc801b06ee00a41f8802d0dd61b3c8ce93b124a20aa415892e708c2031486990d11f0242242c0c453051e2712158c02f003616340ee42a198560ac4150919d27620aa41748961188a0bf44b142b1854230ac5e58c09042e1acc1fd83e906f20ddc1ba85810562460c1a5864d0c0252349d095cf0a0a2cd4169879f0f3a297c8c8852112ae2934069886d184b238451e4b3593da0bf44e945a3830a03da158c6b305420ac45c2458185420ac43598b851856302431183770dda1c6402d9238854330ac1588c0909221acc1fd83e906ee25941508b3518861bb438c864d1b3248e2150c2b112ca30ac3598a07054230945ba42a1856230ac4b295cf1382190c50086cb140e2f2c10b86230d660de41ba91830696280c131948d0aca19542c0888f112a168c15082a5188e30945054c478a0a0ddc3cd89fd0a4227ec43689f911c31b644704c2b856230243598c4718562dba626ca950f022a42623c2b10d6625944bf879712f1) (ReplayFast.packedGroup 6 0x484603811c8f6f31343c98787152d1e160928c428a97033435982850db62fdc508878513fa00b41c4812507f2085c24e812106ee0dd40e78e330a9613b42aa88f313f211e416b86bf013a033c4fd4535842e12741c480cd0d661d3414286db17ee00b409283f90242006c3db8a1113b21e144fe84ed018227f409283e923be38cc0bf8535129d1ede14286db17ee1c3e3c3830113e512161c48125019a1acc00d802d06ea1c3c06380bf0db256e43d284ed090a27ec4fe848d0f0a36b46d78bf514211e961c48125003600b406387498db20ddc230470f819a085c34789c10d5f02143a642f9890e23ccaac89fa810b1acc06683890fa204943578a110f0a27f427689f901420c1c4ec93a10e3e02147b0802d07f204741bb837502fe549423e88fb1f29021601183f105f2021475d46af8e321bb409283f907d200b495386d909f6464408e830723162762347c6b306ee1e1c34786d908cd1a3e10b874d071204941fc83e909f61a3c18983011ec2275c4df855524191a3e09283f9005a1a3c8c8811d23160c044df80a113bd1a3e52380a113ad1a1618989d28af30c044f6454b8db64ff224ec6db24bd12163cf879d14bd0e262428389093a152c06686b30af22dbc3ce879f09e6297a2bcc485071212742a586b30af213cc3428a628af312142bc45f396de1aca248c3792b5512161c4849d0a96085c359848509e61e9424887a10f1629a2242c4850712152c35993b10b9e17cc49545cf805e006c2e781de890b1214ab48485071212742a582170d6615e427986db243e180a242c0cd0d6612145b78485071212742a586b309e61a145b68a5e8d0b1e843cf8a848c07180c534878714c5180e3cf878d15291246546878d14bd121624286cf0a9612742798389042e1acc24886af0e91124636786eb254e1e9438f8b8305fa27843c689f2890b12442b88389019a1acc38789d50d0a12145da837512fe06ac2b8837916f6180c8c18279211112161c486b306f20ddc5bd848512851a16342898712fd1a161c482c7042e1acc0d590a30d1e3df42f88a8914fe1a14437468f8d661a3c544470f87121acc2f9c79715dd12461c4849d0a96033410b86b30be62dbc47884908be70de427985f321d629643cf8a728be723c452c878d0f4a29e2248ca770f2e29ba1c4c0cd042e1acc1bc84910712166447886d716dd0e260668a01092212742a580cd042e1acc1ba8a070be6283c5b786292222428c1c48965035655a44e04389819a1acc1c491c88be713cc2f989fc89231edc06684911402283c10b86b306ea281c5b787950efa18a44fe8a1122221c2c4fd88eb27621c3a475c02f003655ea3dbc49d0a96033410b86b309e627f450385f38f121e6c50887a51415124624e854b019a085c359849109e61b5c3a489fd0e3228443c48a068923033410b86b306f22dbc91a86d12b4625942488592893b033410b849d11d61d3450743898be617f45038a0313ee1e543be838913fa284438589fa8e1f1acc017801b0e1e30244fb85fd03b91c3e017801b18c20e240ee85f31405127610b86b3177a1272385c37706ea2d6a24ec2170e9a12742bc46cb8dbe16622bcc6b3019a2dba24ec54b11da1edc49595691256275416386cb05d21c2c242c21711e229dc00d802d0da629142428907128e2af404f8f9d0af23e6c2fe8f95093a28b2242c6d3148a0ba41bb83750e1e53bc4c385f314a628b453f848507124422365c9d5042e23c453b86cb0d660ddc1ba897f0356428c84e895105d6218c522870f29de426c529848508a628b414885f110422a2453f8ab1912a1a14453495186ee251c4a4c6d308c1251e483801b005a291455e8bee91e30de4478492b8d660de41bb892b03a21b444ea8b7b128747f4558492b805e006c01693b113aa0774174892b14ce2f644c38a45145a250c48380c5013e12747ca4943830a4704107903c92571acc3d08a888f6f23b410b802f0036268c3db892b14ee077c0ed88bb041e2a2431590d8925700bc00d92352762075a478c6d10b311ede47689a3042e1eda476c2170e991ede1f4801b00e630022a5c54b0f6d23ae10b8bbd0d65152e066891f0d66152c49f879d1275152e066891f0a96085c35988eb125e1e343d2894491d7033448f854b2b7623ac2768929005a006c06083f907d20ddc1ba96cf27620abc48b847d013e24ac2448f948a971acc1fc83e900360ddc01689430a021e4c49f886327621b4c287c0bf08cd033635983f907d22b8c06681870a1e0d042a588ed0aaa4f24a468b9691db152c57180cd030e1ede10b86b30e9a2ef44a1454b95c603340c383e9003601c472c8ae3019a061c01683f903020474287918b07d2006c038881d0312085c605854b04de38743db894700ba23b23dbc10511e201744b1454b931625240828ece8a6b041470e450f95c603340c383e9003601c440e81890302085c35983f906ee008c01683750a1e1d342aa84ed279211e4060854b01ce48a42c086cd0a6a31d449d8903149a028416580ce8a6b0fec1f88cad0cfa214c6f4835b000e480a287cae3019a061c01683f9030204741f4801b00e2062410b86b30a1e2ef45448943152e32543c180c10f6e2a42287c18707d2006c03883fb07f20fc428087b703fa31d433e8e5904d6302c5c041fd950a2a343bd8a88819b1acc0fe80cd194a))) (q (ReplayFast.packedGroup 6 0x1e961718bfa8f430c6460645d18f1631c2052c1290149173e1db85ce85af0b5c2e8479985d647c21cac2e30729035606a8a608f271ed4ac3425984b2512a0f7c6cf03dd14ae221852a8f2310a449b478586825a12031c72d00c50016155933e80030004002477f845e5d3a3bec40d26991d5e205969a8e8f03ccb51470f884a595a381d1970e051b4e1f58d3e815700f405546c5881a5322357c40b2ce9013e02791468d1f0abcb54468588224e7a313c3ed27951846b6e92ee8c07154c68245f388265bba2f8c6112675173e20396b689df0edc31344d586e6501a244c61126290e261bc83752231018e03181ad86ea0f22067c1ab14f1027601183f105c654c2031c489035a018c067809d07d2006c01183f1071225f417084d504de0a821c4c063035a01845154063819e027435980eb035a0e241a084850f1e289c1b382e3183e018c4814489819e02741b44389952a1e3c54642cb80ba018447b41ad819e0b9404e80eb06ce0d0419d93b113ae0c244f941a9835225d44b081ad12bd0a860398c2a819f121435980cf0be6121416589c10d8e281c15089f72cd6261c2fb85bd0be225945008a03059206ac0f386290aca51ca150c485093a27e4042837b140248d436889652b460a82165d3b10be507f61bb80bd09de0e2204ec4850d66173c04e80cf93fa1e54503409d81d612142e78a1103fa127438589f913f61b1404e818511e612242aa93b113820b2c04f80ce8913061424e801b005a2a9c24e89f9030a23cc24486b32762270404f87331f4d02762e7848503fa12744fc80eb14221c2c4fd83f907d2006c01183f1005a247c28084db013a4ec40bf89c1018e01fc0508ebe813b247c4fc801b005a23cc060809d09123e9a2e7c1fd01d60fe41f485cf093a061c2808187005a006c0c480c107d201c41fc8181023a325435a8945122e462c184891c8b9f07f407585cf05660d0419d829b13e61b5418489d68b9f173c0fe82e506c9173e04286b300360dd42e78c43027e502434283c9171d173e35980eb0d1e0d540fe82e50b9e52dc4f745cf83fa0fec1f483f106ea173c135867b242219240fe85cf04de314c12245cf8b9e180a347ca8d0f2a29a22e7c1fd2762173a342c7330e620eac8a1460383fa0b9407583f9005a55a434287250c06060c0bc812317b20fe41f4801b005a1a3a301c0eb03fa55a434287250c051a3e06284f902911a164d2831f13ad143e64a891283fb143c2f986b30f1e2e440fe818710de462c5cb830f13d5180e3018913061e262a301c323061a24722c1c1c3042915e6092802d07f20474909454b903a37a2287c48514161acc28780eb152a1acc49f8b9110de462c18789ec8a1f061c5c844fb80ba2412075c6b30ea603ac0e781fc887b08844f6429b87f60fe415e833b0535073e3c1877d152103ae04286b3005e006c0e784fb093a10f49d8850f13aa1b348e68cc90b7a29dc1bd80eb1459143e35984fb093a10f4362877d039e0214017801b239a33242de8469144e03ae4c385f103ba03aa21eca450efa28f2075c75307e20fec33b80850d6603ac53b8a8913aa25fc53f82c90356196c45390b1112e1154411829081d71d4c1f883fb0cee1b943be871313a229bc4bc8a7b04fe06ac2b281e701d65564526843d0faa223c398858281d72744164827f08961b9400d802d018a240c04f8bc71efe3ddc410875701d6209227dc4fb0efa1dfc52f44fb95121e2453341cf890a073c359448586a21acc5b784fb090a48d4368897f2b462dcc2fb966a890b13ec04286b314ee1214544849d148a1b241bd8a2d2cd6261c2de85f112fe4ec453f82cf03ce27542b281ab040a51cc5588806893b006c1bb802d10c61b4c5ec849d05be143a29aca2f14f20dec52344fb97961acc3cb93b115dd12761bb84ef129111a6537837b14790e263708468842f27240508a34819b28f405089d0810b1acc10b808516f6021410b80cd0d6628440e7ca0f0efa281a042c8ed010a1b3c0e786eb071204941fc83e9003600b4b67807105524a9c38f81211c0a049c70e41cf839e02141c48125003600b424e4217839e02141c48125003600b410b849d818e218c05f4217819a13ec24e8a0f010a0e2409282170d6614d45de44fb810a0e24092821707f20fa4367871917ee1d1c15496ce893b13ec24e453587f20fa41bb85010da6119a27dc31b071112761c481cf06262752242c48515121e8453344858f2e1e6452f41cfa76202161c4849d090a15e4242808509f6073c34782850db62fda27dc4850d661e4c2428389093a23aa242c389024a127406688ff019a282c04287d117ee1b6c24241cf8a6a1212042c02d071204941fc849d0242033435984fb141628443bd8a0f0d0a152c04287a5039d021606684fb0a96270450586b314221dec50786030712049400d802d09da031c042454b8d66033427d8685141628443bd8a0f0a6a152a342c785071113ee3598389093a1c3c1c48579093b0e2409280cd042e1acc00d802d09f6180c35787b70e3e127478080c70d1e1a12357c6b3019a13ec3018389024a085c00d802d141628443bd8a0f0e3e127478089c1018e1aba301c60325c513ee06686b306f20ddc8fe88f109f62cd45058791141d13ee1c48125042e0fe41f486d909f61d32478c389024a21bc8c548eb860227c2437c3f9005a) (q (ReplayFast.packedGroup 6 0x29bc2e1884c8a1b0fec1f483790f5a1b440e3850c914f0dd41bc809d03fa16f491e8a7b0b9a2136b358a268bcb274418a8a06878b10e452d426986ea0de404e81fd0b7a48f41fd83e92cd606f45138a210b8e16fc5158a1d078a1b44134850d8c9e164a1e2ca21144e0fc41fd8023237619ec42689ac83fb02741e2850d041607f4248826907e2008c8dd85e5116a23940d68375114d23961fd83f10c5226ec475867b109a29fa45ac3fb07e229bc4d988b50cf617d421b8a1c916b29bc1bc83750b7629ac426c65d1e4917961f88023013a0f140fe849104d246ec286820f0bca0fec1f88a8914ee26ec2bf88eb0cf629fc32e8f048bcb0f140fe84910a1a02741378063116a18a45038315060621342f289ea916b0dd41e4863b143907f604e83fb07d20f14324802307e207f473a88b504da46ec6fb48b5916a07f404e850d0426082c1fd83e9078a19241ec88e5035a17fc3758df700460fc41ba852527062e62472c1fd07f60fa41e28649004649ec6fb48b5813a14341e2837906ea0e242fa8b6f0d6622d43dd91830c76289c51589ad143a0cb45a641fd813a14341fd83e9078a192400d802307e201cc13491bb11ca07f479148e587f60fa432483f1151226ec475867b11ca29fa475c5f50c5710dc51641fd87f60fa41e2801b00e60274134826f00e214341f880630c5619ec33e83890bea1c943e188b5062a0c0c4df89dd13ca07f41bd89de916b281c21b89f68c57027400d83e900e609bc13483fb078a192431583f1004646ec286820b06f20dd42dd88b5140e280c472c65d1e8d22d604e850d00360fa4039826f04d20f1431580630ef20cb418a8303109a1eec39289eb13ca2d344f6484d8bfa49a4317cb93138518ae03189ab062a0c0c4d389a924d21792286c3fb07d20f14324809d00460fc4286826923763d0404e850d078a18ac5448a6f04d20fc401191bb1e4209bc503969d03862bba315c3f107f60dd41bc809d247a1434134867b004646ec1e2862b14d626cc32e8f428c570dd41bc809d247a0fa43148a7f13761974897884d11865a72286c3c507f60fa4324801b00e63a9c248c491134631444ce44918c5e18b43158a76878b02741fd83e906f20fc41ba83c50ef2121403180eb141e2a5c137826d0682193c248923d0b2619ec34f877089230fec1f8820f0bde4f9c28643c5813a0dd41e284910bf6229e31d8a2689232a241bc849104de2ad450386df15dd124654483fb07d2193c4ce84910d1f0c7c4e843c5878a02741bc837512f622d44538ab50d720f1c1ba8379247a10dc515868f1441229e1fd83e90c9e124489683bb2cd628b44538990916b02744bd83c507f60de410785ef0bf62e4c5168a2b14421aec347899104121b7c453c31f13851a3e137826913ee26b4169865d0df222d434b43c5813a0de431183c5041e17ec2cc86df172628b44e1862d132209bc245c31513ed0f16311837501fe071cb3583c5145a18b44c8417387f60fa400d802307e249ec63e867c813b1d7404e814186ea0f24165409d8d1e018c0b9836102821bac3e8809d15cd0506aac868f00c605cc1b0875d06ea05043dc87d10dda027403083c91436122c773414182e61a3c03187af2ab20d841fc83e90036008c1f891dd01ee01fc29c8de50aba050403848978cba2a02447c1a50c461662302c6eb148117ae18a8303137d05ce2f581730d1e018c1ba837904f21eec8c181ad0c09218e18189e68bd71f44347806302e609e43ae877906f20ddc37587010d6e1c4443187ab111e06b403089f7145e0b3c19885eb14420d4c32d95788bd716f4031877906f20dd48c085eb0caa28744728758911f0dd4445c3c9110f0184513486386f21a3c03181730e020ddc3df91fd06ea09e48c1827b110e0de4347806302e61c041bb91fd13b20dd413c91830e0a09ec18488631381221e031870506ea0c0c18a89bf10c7506c975475d86ea0f2431d89688bcb1c943dd417382e617161ba81bd0bc905ce34780630ef20fec1f483790036008c1ba85c5034a218c311940902e619242cb95c90f5a1ae40de83cb144e28ac4e588cf116e1a5c32a85b31442197432d89ad145e1d741a5877690c717140d2868f02e6069407f83e906ea06f41e58a1d144e18a40d5912d13860b2c83f82dd0926478414c480980e2198418189dc8b8b0fec1f4802f0036171440481db03ae193c24848098b8a1a3c1bc802307e20dd443191bb04ae2e6c0de83cb2302289c4fb8a2116c20b3c0f382051012221c18a89c303a2287436186291971218e11c83e911861a3c03188631be21cd46fb486387f20fa41bc802f0036218c44584ff23d207744288a330d6a1f0a445c3f907d213e4431c5591bc917167be81738d1e018c2e283fb07d205cc43180ff0f5a2ee4327486394de172c53547ad86f22de20b9c68f00c60fec1fc83e906f2006c1bb83f1005a0dd437785b70b660afc15a82b903f2020433e8d77266205cc13c87af0ebe1eb435b93f90dba03fc27c94090e4a4f84b0992d9127e178449d45c587f60de41f883750b8a175c6678a7b0b6e16cc0fc867d0f5a09e2426c65d1d511a3e4bf852f86ea01841e48a2c87fb0ff429742b7856e1a3a342c12d0d090a6e1a0829a894b1264252482187722c5a0fbc41103ed20762f08ad4900f0d0442647d586e6222a3dbc4172b25) (ReplayFast.packedGroup 6 0x73c1b583170c5a0c6450345118b7a17345c5436b8a1a09840e781c706d514361308623013a0fa400d9641013a098431184a19bd2122e0838e5885470cf4475420984c20a8c1044389805e006c011802d117218a449d42d186f21b2a104c3fb06f212440e586df04110a8e16d810503da02742c1426187f60fa413086490c9e0a8c16d941a85470fa41fd8261039e018c151864904d21eec39282d0862f263418a898484c3098404e82410a210b462f58b428547098418b810484c30fa41fd8261038e193c00d8073013a3992130c1cf0a1a122c1fd83e90c92069408281ed013a0fc4130851103860a8c1c4923109420972151c06306f20dd43dd91830bca0a8c16842618a22070c13083c50bc914461f4801b00e63992286c3fb07d21924082809d246e128608390d889170fec1f48649020a0274245833d11d63992245c2e707f60fa4324805b020a07b404e802307e2122c375888500fe39946ed91e28917016c0e78063020a07b404e80230f761bb41a5888502dd0b463d686c300c61de41688a031416270465c94eb11a10b46168848b062a274a245c6c300c61de437c8315119e273c4498cb886d712440e185e50c521eb21a3c2a314f6170453742a38e1216fc2e38a72839f073c544810503da0fec1f882a30cee122c31542a3951218ac1ba8379020a460c53f809d0ad20fc41fd81cf195a1954544966b0bf617f453b8a91068e1de4151836b141d0a8e16995c1118e2254a5482a316990d1e1a586b317221c2c1a3448b86f20dd4245434783da008c01681fd09420b840c481810fd1073e5448105013a0fec1f4837906ea460453f81cf0cb62a5c1a58265068e19241e2c1072c6643621a3c3f100460274082837906ea460453f8a89039e196c54b834b04ca01fc3768569110a241c02f8a2d0bf60f1a0e7c10506f20dd48c08a7f151202740e782691522171c88185fb0c55073e082837906ea460453f8a8914ee16fc1fd83e90c9207b404e90e921b6441488184910afe58ac84b89f1038627541d58a2d0bfa2a440e7929f152d073e0e783370e2e1f9ca084105813a0fec1f881050cfa1fac1a38269078a2a244dd8a7f14ee2a5c32f85bf220610dc2fe8a2c878b0fec1f4834704d219241f881050cfa1fac04e85c9020a0fc41fd867d0fd60d1c13483e90c9203ac3bc809d0e260f142868a7b14de07a433188b50aca436c88288e30aee293a286c09d07e20fec082867d0fd60d1c13483e90c920f1432f91050c5210dcb1785fd14390f164db89b51366196c2884347820a03ac1f883fb0cfa1fac01191bb013a0fa43dd83470c920f1428685c9951a2a044de8a790cba1442286c3f1004646ec28689b7136a26cc32d86291e8d14362868a7b14d6197c288c629220914363318f14878b0fc41fd867d151229fc54b836f8cb63c521a3c3f107f6041433e87eb004646ec04e8347151226ec4278a7e868f04143dc877907e20fec33e87eb004646ec04e834705660ca414d833b0dbe0dbc1e28a8d109e2a021e2c7eb078a172453d43c5909e311a1b7c9b7137a26e44da89a70cb6525c2e388dd28210d1e3bc82e1068e26f41b183f907d2006c1bb802d06ea155c2ac8187030211e40388915023a252c4d7851125c10d1e1f883fb0cfa1fac01191bb068e29ec5428a8d03d21c4c3318339116a34d447192f10312060448187c712ad0d1e3f5884f0b922a02134c5f90a190416082834103fa09a429d87670eca0d1c1a683f1004646ec04e836f135626ec18189a886df0dd441c87eb005a0fe4091836f1e0e101c7878f151e123b3430983a5096a513432e8a7f10c6280a134c105068207f41e28434820b0fec1bc83f106ea041403182690f5e23c433d81f10b6e23fe2fa843591fe297c21a8a2691ff10dc21c8a1a91e3041403182690f5e23c44db8439136123c63f588f114be10d40d68a2691e30fc401191bb013a10e452d884f8cba3c523f5c37906ea213a134c26907e2008c8dd8ae68af307c4245c5f50b6d0f161ba87c30bfa0f1a134c10507e2008c8dd809d078a37a404e83f1004646ec031848b0ab20fa400d8071026247847838ecd04d23c3447c8eb889170dd478443c5813a0fc401191bb020a018c1fd83750f860e2433d8f0900c61f0c1c483c5013a0fec1f4848b0a1a19242bc43c5878a29ea2bccf110b3e2f5488286912c95122e1f4801b0bfa37a4783807323c20e94b2284858916270a082ca89137604140fe8a0f065a1de41ba8437087228b453387ab078e2a442de85fb09090416544810506d71ebc5b5410585c22a241f88023237602741fd83e90d660dac0828a91071248d433d86490fd504163598a890de62e440c3818116d221bc4ad857913e2041476644a5855e0afc10e449b9462129424f849b14c5129647e84a5120923b60f6950a8d8f0b3490c8a568d771b1c35d89d291d70fa400d8b5500e122d633194aa914f02746f446bda376149496045c3876e437a242c2d306a620d446586f90d761af453b4269874a3c1a0fec48500c6283a075c06301d62a5a04ec09d06f20dd40fe85bd247a09a42e188a71169239618a8a0a916b16f41dd884d0b8e2eca453c5c304d20dd41bc809d03fa16f491e850d077616f442685bf2cd62872426d66b14411eb653b8a01062a27322e1c37506f202740fe85bd247a29ec4538a850a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xddc3d4878517ee1acc04286d70db62d7c3cd8a5913920dec0d58a1b1efa18041c282610936121c06d8a48842b07f421c8a62820b0de41ba82090b65027603183fb07d20de400d802307e20dd404e87790eba0414647821504de09b493d80730cfa19eca46923d0bde17d49bd8de50e9a155421a4215991e4a82082c77900c61e14082821511da073c2258779020a085437983f907d2006c110807124920da40c194a123c2126c6d1422187e2008c1248918842b1bcc031878504de09b45c095cd039e08844f5878313e5073e5bf89b6820b018c1f4801b039e09bc03981052b9a09b43f58785042a26dc4dc89bd136a482432d820f048108563f58785042a091e12188971519090e32f866314f50416042899f241217f42fc8104842b09041078214848308bc72a421583de10f20feca3700c5073e3f580630f0a0b8401183f123aa46ec51b8a8514fa0dbc54a410593320dec4c840eb831253c204ec0630d661ed404e810500c61acc3da88ff0d66073c17080630f660fa400d824301d637a403981fd042a090416082b515d107f61ba81fc81d70d6403187a907e20fec33b802301d5090e03186b30f520fc41fd8677039e091c121426595d20902123c02307e21af2121c0630d66073c3d983e900360dd46f2807315c207f60e383c90bfd073e1f4801b00460fc41b0826f039d027603186b30f6a0fa400d802307e202741b08357020a2d4c0e7c26d054104161218978813b018c35987b50f661ea404e835f06b217141ba8379041216cc35983f1020a575c0e781fd048e2a3452f8a8514f629bc24c86f7118e225445f89b704ca07b49c181071b71091eb17910083fb0ad410e41cf80c6188c6d3805b15d1041603183790dae164c1348cfb15d234bc01183f101d74b048dd409d86ea0de403187a9041216cc3d98377208e0c5caeb82e10dae164c13485970e7233d4a9082b306c5018e07581fd048e1f0c031809d06ee04143708461039e119a123c0eb03fa018c04e83f907d20ddc36a810508c2119c42881cfa39e15647184105820a03ac0fe8063013a0fec1f4802f0036008c1f8802d06ea0f245c98a2d142a27dc0d686490c9e07440e7807f048e38c414d831b10150a6e0bd95690f85091e1f4801b1011073e03183fb07d2192432781d106ea0f245c9809d0036091c6f4807115a655a447b849f145506b686c81071e2504163118063020a0dd41e481cf172628b4314862d143a06b44c84247813a3c2a0d6c1d105a103ae0828375035a03ac4458978835b018c16c8285020a02741bc837506c60aec15c829b191e009436f86d50b76180416540eb835a018c04e82a3048e03ac1a08b3685470fc401191bb013a181a123c35900c60fc401181ad23760b6404e941b1bd2041403181ad05b202741f4801b00e223ac8f08a33030e0a6435a829d048e06949fc849b0d7210e4130ca63193a26c20d6c06305b20a8c142809d07d2006c19e836304c237a403881ad00e5098601183f100fe056c13042a387f60fa4324941b0c9d098608383c51b364fda0d6c09d067a2d540d682ca848f0414121c43912e106b61fd83e900c60b64a0d8649013a0cf41b181050036008c121807123c250b435a96e702dd018e082875d04c206b454889d311ca09840d682b1048e018451585ed14fa2a440318a85013a0fec1f882a30f722a5433b865b07e2017448287a501ae3c52151c261035a02741a0805d0a1a24120d6c05d0b06143c15885bd013a098403083890a5e1aec4e588c7249a1acc1ba81ad0f5e0f245138a2f09222a0c15189ac835b06b424245838a1e0ac42de809d04c2091c03083890a5e1aec4e588cf116e1acc47788f70bda160c3d7831511e5160e480890307f60fc448486770cb6436c34b86230acb041c78a450f813a09841c486b30f861ee41a0850f120610e447e450f813a1436475849180460fc46f4811f1c610e263bc8b6f1722018c075834119320dae0c4919a864342247e7908f288e3dc2158c09d04c2041415893f9005e006c0ee8f7d07f60fa4324824103510ac6158809d04c2041419083171cc50c861bc83750b6e16cc04088a6862f2d8c4bb8a7b0bc229f2165c1052cd60b2c2e242b184d21a7c1ba966b037a28b44e18315061227dc56b89dc84d30de4158426186f2091c368826104d20ac62cb91d70b2509a604e824707d2006c1308071020a17dc5c98969145a270c184831513ba27dc19d8b550595098612386d10dd602741bc83770ad21adc13495c90b2606941304269813a091c01183f10bee2e4c7188de9145a270c03f8525061205544b789dc84c30274017801b00460fc4016837504c20f2c0de8a2d138637a4190830900fe202c33089dc84c3041404e82b11c89091e082809d07f60fa4017801b0c9207741308247092206a484a4261813a0414017801b03ba0fec1f486492c8108261fd801b0052008c1f8802d06ea2cbc5958676839f221c4bc4105813a04140f681cf04c208242868317067a09a40e38023071218a44e88321061224ec1b589ea8713008c4e6832106120e244f2836b8cc205ba1a3d23d068d09a60828317067a0b84286820904c2073c031809d07d2006c039849104d215943dc806307f200b41b583630c5a061c0c481810ab232a408e850e8acb018c3d7836b0c5a10e44ca436b8d1e267218bc20904c2) (ReplayFast.packedGroup 6 0xfa400d809f00e2018c01287b50a960da2012c02907d2006c04f80711c620094065802900c61b6401687a917ee0aa41b2402d80460fc406d811f07e2008c06780db2376018c014809f01f20d941fd801b005a02fc0c6828502b62e9433b814115d20b0412f414180520fa400d809f00e2122a09bc3e90036176207cc01b005a4bea06dc02907d2006c04f85d8819f329c031402980520d841f4801b013e01c4648806300521ed43e8836107d2006c04f8071004a033c4978a35132a1b641bc837719ea0c2c35b871f13c1033e03180290fa20d841f4801b013e01c467a8ae9087238fc119899c805300a435980cf03fa036c3c4878314c5036e6578a5e819f00a404283d900c6033c36c8bf70d6629a4546879b146e2a52067c029010a0f64359802500c628d451e87890f36291c52086cf17ed00a604f802500c600a40608a4712520d0443781cf138a527418389de8183018c04ec37711c100a635980cf0f06018c04e80290e990276012806309da0272014c08507b2009403183fb07d20de401483f1018213b430292e6818302141ec83e90036027c038802500c60fe401680db148224a4add8c450182048464a40db8e92018a067c02500c603361bb8c24813f018c00d8377005a033c04f808507b20334279879301b62d7407c949b29e22bac06240cd813e02141ec86b3019a033c0318025146a1b6427a8bf70e9a29a45ae80f906ce0b94531878314bd027e0668063004a0ddc3da809f146903e61fd83f907d20de401483f1057a0cec19f92e72c2503ae02e89808197032c51a40cf80c6061c01280cd146a13d403180250e9228d2066c063004a0ddc04f80cb887228f204fc6d909ea118204eca371481009604e809f00c60094a498140804b018c04f922908960fa400d83f1005a01c406080251666035c6f2409f8036112c016809f018e04dc26c83e900e2033c49d80cd14be135c705409f826e033c04e806307d2006c0b981a70ef21ea43d980eb13a2297c5468a8504fe0b2404f86e50ca6240c46982e30306078c0398b4f136e079419c882b019603e20f1c063019e027c481818302961cec1ca80cf013e240c0c1802d15ae332a0d3c0cf013a069c1718183266a0d9c1a081e282e7018c09b80cf013a0264075817283c72d940f140eb86f21de43d989d114be2a1436684990d8e069407581ab042a29ba0b9c01b005a112c062818305c60d9c15d817283c70d0419e82b9026e033c1bc8375136e323c5468a5f0b76090c8434173803600b4225824b018904de225806307f2006c01687b502e6061c279879301b62d740a392f5026d05ce2258063003600b40b99229039e030415d802482e7006c067809d089600b40638173034f0174481417380c61ed41718189247503ae4e881a71339033e0318a37019d036e03187b5030e13cc3c98b5d0295033e10485bd013a018c06d87b5010a0f64067817303c6274c16481e700ba03ac48241e786f20dd415c8329067a323c1a089b90b760794123881b0409078e0b9809d00c6036c22581cf0576009427d41cfa4521ed400d802d293646bc0c480c082e7018c04e80db0f6a02141ec82090b7a033c359844b05aa1afc3c1824104421b6c914958d05b22fdc0b98c4f29ee073c0f181e7067a2fb4a4d91af0dde557a110c7b513ae0d04a46919123ce1414110424180c6036c3da86b30f06027404283d9041216f406781ff07f60fa41bc837504821b5c5af860104c208b4326879304d2460c18e894484d3006c1f4822d00e609d48fb42618b7a1ed40ff826106821e14a4691e7070a141413480eb11f509a635f949f189e53dc46389af054a47cc45e42618d6605cc4d2949f189e232413081ce84831ed435987830d7e02141ec80cf17ee05cca4f8c4f048223240e789a504c3208c19e826b178e0dac4844173893e05ca120cbf70f060de41bb94f703ce0c145f689f30dde1c7c35b40cf8f6a1acc1bc81a52b1a090406786d70b322fdc3218581034e2e02120c1a506f2274c0d581a714e6267c10ac6d71799082604e806301b61ed404283d90d6607fc0f7821704120694ac682150dae033c4e981ab14e5033e0d2958d0f6a1acc16a8783019e0d04a46919123ce141411081ab12aa2b245254221929a2b244e340cf819e160210ac1a506f22fdc2cb858103562e1c53c420980c602740ff80db0f6a02141ec81ef042e1acc10a8208842f0de41bb831727f21bbc08286d72409082603187b5010a07bc1ec86b307d23df45af8bf7152a08240828bed0cb6440c4618ea8842b07fc2f086bf0f063df45af8bf7020a2fb40f3805d29ee05ce48484872ab2295206dc09d00c61f440fe82150bc21afc06d82210eb6233c4068173020a085cba2806103ce213210bc063013a05cc1bc81a52b1a554c030966b143a06ac4e141738872027410a86bf00c61f440fe80db04421d6c46788b7101a231c92682d50bc207fc1bc8a6902e6085c120826114b6079c32d8205111e1a5a130c3750bb610d2120c3fb07e219dc2f68434842f0de41bb837528ba180435b87110e3e1cdc4f089b1066e265c8c04173813a085435f80630fa207f406d82210eb6232441188cf101a0b540ff844b06f20dd436b86db14b218044e481ab178e0a4440e88fd042e26c4497833d2302060c0b98b5484431e0c3cd8a6881b71afc2f081ff0896)) (q (ReplayFast.packedGroup 6 0xbc00d80850d66033c03183fb07e22dd4505871923221b8c1668099129e27e41bd89f70e1627ec069886d090e1414a4f922d0ee6231c194834b0d1248c441289ab0bea07944b24023805a00bc014801b010a1acc06780630f3a0f6404e919117ee02643678a4113a629cc4ac837b04fe0b1c1978a2b0e16294437480d30046027c53e80a113724e8407c40a183d219748e5409f86f20dd42bc4023805e006c359879d00c6033c014802d013a464404283d917ee1b3c53989d307e2008c03f802506f20dd45af897d03563df4300918304f23bd204ec01b0d661e2c04280cf004a018c5ba849d2b7614d4484898701d500b601780290036021435980cf004a018c1bc83770dae0f645fb8b750dd656ec91a86b70e3e00b43c589d705fa27ca017c025140e018c067801b0d6600bc5428787151a46444ab802913a20b1c04c8a3d0e162934069886d0a0a483467840998182033a017c01b010a033c031849d2b76240c0178469144e261c65a402f80c6033cadd8903003648d465a402980361acc067802500c60a1436d8bf70052281c54687872d8a2a12014c0630db60a145fb801b0d66033c01296c516e9006e03180cf0f62006c04c86db014200a401782d30ef20274198809f06a502862ce83790b7a2d8caeb81cb0b2d027e419924d106a232c0148331005e0b4c00d8063019e1de437c86990d7e1d6432d80cc813b00a401782d30ef2027c077802f0036033c03187a7151a171c01482d30ef21be435f809d148d027e0318029019e1e9c196809f274226f204cc02f003600a406780630f4e1de404c8a8d13ae171c17e89f3026e0cbc4ae947f0626251204cc029066202640148331005e0b4c00d877906ea02841a9883511961444a0840a1805e00a419882d300361de42e380a0813300a401782d30036033c03187a70ef227442e3809901b61a6407786f881330b4cabb402f8052033c03187b1005e274c07c8029019e018c3d8802f13a60b1c3d38a950662006c542877906f20ddc143871f274226e404c86b70dae29cc4f19575113500be06780630f4e1ec454a801b150a196c014877906f20ddc14286db005e27b438f86b701330af417b402f86621c5c3ac88e70fa60d4c167897d2b9e0bfc4cf401b8052033c03187a70f621de41bc837500362a1454a8a7d0662041404c87110e3e27b421b8a2b0bea25f4167802f06a5026606780630f62006c53e86ef06f20ddc04c89d3050a050636d86b68133033c03187b1003629f4377802906f20ddc17e89ed050e1adc9d0801b019e018c3d886d714e62a1453e87a7152a00941fd83f10cfa26e43f5865f16be09e44be81ab212d00be419924d2ac21d6486e89b8803700a406780630f4e1de41bc8375003629ec5468105066216f401789d12822231c926809902820a1c15a89eb0b761c5c4cb414180c6033c4e887a70dde00a41fd837906ee0fc435b86d70622267417e89eb274219f43f581e2813300a4031871f19e100be03180cf0f4e04142de8029151a0cc437782d30ef20de41bb82850db61adc39d80ef0df21afc8e28a3c803700a406780630f4e1de404c814102e6069c00d89d7066200bc5a689cc805f17b4317401b8dde073c014806306f20ddc17e801b0dae17b43e886b70e3e277403089628037073c0d3802507d200bc00d81dd03ce01cc13d81a91c89079e01487792822234c3e982d3019e018c3d381e32742027c1a941e3805e006c0ee86ef00c6009413c856904c9073e0d380cf00c61e9c1fd83f10fd617d433e802900c64e840e784371385073e17e843713b9069e06780630f4e00a437786db06f20ddc14286b70e3e027c169877901de018c37786db06f20ddc14286b70e7600a416987792b821be435f91c5147217b42f78a1500c225b20b9c09900520b4c06780630f4e1de4540833106a620d446586f90d7e027451d4141813200a416980cf00c61e9c3bc810515020cc409b89cf0db603bc3bc83792b821be453586bf0b2628ec3a18748826f0b4c050c0ef2821026601480cf00c61e9c1bc85bd0ba617840828b6712ee1b5c2c985970c86072c4cd8311139d00a606780630f6200945038a0b005216f42e385e117f900a6012877900c6033c50387a7142204dc3d88a0b02e60de41bb80990d6e1c7c4ec802911c6232c39d81410dee0b5c17c4099804a033c03187a714221ec45058a070ef21b5c36d8a01138223444638895249a00a44ec80991406278c9d089aa81331de401280cf00c61ec45058a070db6270436b8a0111a2232441186d913f2069c4b281ab178e546c47980990142168c48f41a780c6033c3d380250ef2281c50887b114161b6c4e086d714022344463924d005227641fd83f10fd64e8433e4173850a0a1c4e089d9059a1b0401488e311961d6c37c85bd0b8e2ff2014c717066e0de41ba87370eb200a44d54137804a033c03187a71422281c1fd83f10dde32b4501865b1b8204dc6e98dcb004a018c22881418e9227e209bc025019e018c3d38a11140e1bbc501865b0de227ec1f883fb195a1ec450584ed13f2121c6e5411f80ba259206dc0db13a103e617e89ec81b7275c1bc83750e6e1d644d386550cb646044e740cf86ea0f2421a40cb82b2325204fc331065627ca016c96500ba23ca014c6550cb646045014025804a027c01183f10a4a00a409b40258052) (q (ReplayFast.packedGroup 6 0x1f6c032857b032e2c540d987c5045a026c03980411ebd05b608781cf076205b40d490810496080c0cb822f03c6416a0b6c10f039e412c12390470d160ea481e410f839e0ec4112810f1c62379471f8b99042e222421882571c721674a1880832b4e1d4c0a6884911061fb471d816901d24b64ace410f8036098401b81cf00960ec41b9810f1dc23bbc11d8417281201d40208ee3024a3ad4203816d1de24deca4785710e5a0e040cb883b10821f148d6808901d204e49ec8ee927323baa0b6cee12812010475a8417047601d401b804b06e605b409c877f01d105b6770940900823ad420b823b00ea04947718d29006e0ec41128ee92a321164779858502da3bac256853f0d8905b61d8841b1dc23b8ca0480411d6a3ba49c7883b108e52fc236801709861122087c261006e073c025841b07620dcc112820908620994110825724f6464c116823b009a360c10a9075021e05a40b680e914324ccc8bc870304f207a44168351064a4212087c1e720ea360c12b80810862089483d853f021e059c435917904f2431417190850abe1d343998acc821f41d483d84ad029a03a450c933302e2043c1a687f10cfa18241f24265844a35b482481ed04ca40f20f6c01b0c2e105c8d4843100ce34e40f683ff0b4e28fc9ca95e11639099600d8407082e46a425586170862410c132847104fe08b413780e9283a3d7c096893284df04ac381883b10ea0e0427085710e5a28fa132c01b080e105c8d484ab0c2e35b4218822527b221a413284c301d201cc0389239045a049451f87030e5a21d437e84e08413098401b81cf00960ec41b9826f0352420c11d84172812065c03a804120b63dbc203820920ee04e4074822f051e022417891a70f9615c440b864d0c1208a2104c1a90476416c203940900823dbc20b8075024a004c0e7820908b221043e791ad011203a4aee937920f909be824904b006e012c1b9903d04de473c7af84170efe03a409c84c12826005c3a890c328c6059c58082f684df101c20b904b006e106c1d88373208609bc2389045095a09fc11681970c264ee49a38a1f1092199213fc07300ea010409289331ebd09be20b904b085e09940398071045a04941348d7d01d109a630984b305e21fd43ea426580260104a1195dd2cc509861308de51dbe475c77742618b7a09847188e2f1c7e2e64272892284c3089412381a90496088411b823b206d092e81c91d72105091e82491d72051090e2da8ee284831bbcb5041e984ae10c446b822524f6013404081e92325088693d80130862134c03983ed1959085e30b8431111232b42d381ec842b10c48c991cf0d0605347b680e92666065c093808926e9082620b823b039e0ec40d4905b00e64e3c0208f6e840b102471c41a7834e4fb20fec23704ae10c422d41fb8c1a5d020fac4bb28d907c60cb82310c1a0cccb1a41e78812102c83a41e5807238ca0e7c1e720c6079481f81cf205a3b9471a927b002622a4a04906483cf079c71a41ed8036185c218806908262c3c9d241e783ce413a0f4d0c504f2084c8bc93f10eca157495541e783ce41940e78bc92059079e0f2903f1af2089411d84d31dc9079681f906703523b920e7ce35209e073c831903f23ae41948d88691108614dc461841503ee417a0e7cd79044a40fc11b8ee50352134c83341a980da073c56286130352418c34581e5205a475c827932720c9079603681a920c60f0c0e781970406413c0f1c407211906a6036904f039e2b140368039077606a411b823b205a40d483241a9880e06a403681e320ca532c6cf8571205a230c10783e7259a46ea0f1d1d7281240b40098275032e46ec0ff91a50ae221520e7cac500da078a0d4c1a900da184c4b582572bf2094c1278249209e0dc401c83bb03c6073c0f2902d23ae230c83284150d0e532c532905f143e15c483190610e2a05ac87388de83cb413c1dd8407256640d4a07881320ca15c441f8417281201d4020864b28fe3d8c09c84f317b603a20f1c1e3045e40b20f1d1d7046641920e7c06d209e0eec01c8613039e40b48eb88c320ca0f9ca658a6500fe15c4831820f2599073e036904f0776101c81a940f20ca15c4a049387269106a60368257045a2e6411b823b205a419481a904e834f10c430b8d7304ae08e4107867d04e61c643d4921682e704bc91f413783e217bc90741298dc2486a08fc443088a4f445db41098dba4b42082c40f0c1a065c8d588431076205c3ee81090f8902a609480a881f343540838f0e81df368c07790d308aa3e1a077c45108a63e02075c3b70875036e1d585c2819f0b6c0e595ca819b006c0fa81fb0061030600d834b156502865d791b91755027e00d92df278e1dca04ecbab241e2eba04cc373095a4c62042c051273610ac12482950741018e0f6867a805f4534b808fa8805b0abc9614029a1f604ac7f740259e9e04ac7c340239eb204ac7d7401b804a00b45038063004600a40168a85005e006c04286b30f0e2a341ec8bf6805f16f41bc83750d4a1b5c1a38216805b00a401185bd00360214359802500c60de41ba8b7507b22fdc10b86d7247a575a014c0230b7a006c04280630d9e59ac5d8924b17ee0eec2e28105144e172c510402380360214067802500c600b40118a0100521274add89f911e60dec4fb8987023d00a601280290046270413f802d1402) (ReplayFast.packedGroup 6 0x95c555451189564e8a287c4311ed60b1a286c22d2879117e22f93f483e307c415144ff8cce0d84b2981f5106259540ae87052db2571c2d5918e89f737cc2308e9e89e308e40708dea8677104c19d44dd824e0bc495b44d9a9c61cfc18b44d7a65e37ea269c4cb274513462599686898b101c2048e6e863b005c97642f98072102441e831d2a260be4268882886d7186c1b544b99092544225bce8b0b9e3832258c40726ed0c76258831c895f08b456c449d8d16399a24dcdef28763a4224cc79f1835124625d8069287610bc0b5930f0bbe1244112446988d237aa248c47d0e421882245c40b08123a62242c6870d1a3aba234c0071a064ea473b4461800e344c9d48ea2889f001c7588d232751112612b844584824ea221ecf0f05463c5221bcf0b08a23c3221ac6090449103e04a909288074a1400b841507ff13049ae43fb8272130420a84ff0c7e499c86143f982624d021f8c5b51ffd0fa6942801324f63b2c2da8ece83c7183411881e287b359cc40c87d48757049c38743a9a1f2475c84743958f960f8ca94438f824e02240cb82f10f921fbc95b43898c1209ba1bec74317f221c21bdd69f285d0de62168347062e1d2c2d3941686ef0fac1f3876d02c614e21bac5b51dfd0dbe77e85b51e390d1e216834686d713141124367ac623ffa1abc5b51e0909a6095826886a71bb404787252c3d0d2e1a69430868f131430f8224867f105c89141fd8862185c10b8cad03f90cee30b93928673503493d43378c2e07b42188cac8667105403384bb085e0892198c03b0efd0cb60cb82310c1a20442a8882886571d343498c02865308d432b43258dce1ba41c5431d8c2a20a218dc85f10ba20f44238381260a0e3a18bc42d04fe0c2a110c4170476088487643138b4e3432185c42d195a468c11242f9880e0e04a6186c9089e159a16bc65d2e390b564918de48037006c43442d380362bda168c01b15bd0b3e00d84f081bb006c06e42cd80362aca072c01b01c90b2e00d93c08593006cae142c7803646a2158c01b1f210a9600d93d88547006c69c42a1803615aa14dc01b25f10a5600d95468523006c9de42878036545a13fc01b295909be00d948a84cb006ca57426180364f52125c01b2341090e00d919e8453006c8c342258036100a10ac01b155900c600d80308413021c45081f6840b51dc86142019a6638da0fec01b082646a41ff823f28ed07c61e38a2283d30f8c399950e83cf1144b4c808683cb04d4b1880e883c7102c3489194839f535c1be4105846204120d9c735046a4a5c21c863283531fd4538419b8e520bea0ccc4ad0a7e13820b6c00d2c61021e2048086825311442a486c481a312b429f893281171ff48d9822880cb022c7188de5173206a46778cf300ca188c0e7804b08360ec41b98e3303ca04a4717959f0afe210c41d8803102e211cad394bf01fa18340cb972d28fa1f1410080d103e104a60f28e331c623794306825719ea08941198a651c7a083c49182790ae2431431c87311c85022e03281cf01163b841d88129082a230c0b641299dc6106c1d883731dd204a40b6c2431dbd04a601c8ee108164d0411b860d046658c439a80e90c7204d42b88eb508b204a45328eec8253083c13d8715025248a45f8410f91323b7a045c16d006e043c0e780650352022c93d801300960dcc0cc8415239e504c03980e9045a065c0cd82f117d23d820ccc16d021e073c03281a9011649ec026919304ae102c20d83b106e6089430688a90332066c82b8d752c6203a40b4816720aa45e450f82790d26431482e419b876216d20ccc5b520a505b608781cf00ca06a40459193029a49ec009840b0096106c1d8837302da10548e79413118601cc0388f5d01d2358c6b3822d024a00d404482f126ce12e425b958b0c1a2f4c08588490332066c3f795a7107e40ac2058a65267a0e020b6c10f039e01940d4808b24f601348c982570102102c20d83b106e60894306816d045a08dc6b49031205600e439a8a651efa58c4074816902ce21ac8199179095a14fc26e827928c23d7416c92ce82db073c032810f0352022c1128221079605b493d801300e60fb41d880810c4608cc39a8beb256216dc986416d844a40c46bd81fc81170ec404590390b6a416a045c60d1b123614205841b0762230c11b804307ce105482d9077007208cc0458a65041e4202045c0390c1a012c1b98735046618e42b8857d0ae64b340ed91bb032a0924a0a9347102612c425784b3107e212c3e4869b271e022ca5f410f80ca188c04dc1072079019600d81cf0762089408780651c62379471f8e3d19ea2e6403488890862020412b86170b3a483c04194312b4e0d34424883d013638bc4a08205272238ca04dc23908b5019608781cf00960ec41b9816d1dc23bbc77691d728123b7c01980411dc6080c75a8407272215ec421883b108a200c3ed8065032e1f1404d81b282db043c0e7804b06e605b40f18415239e079c93d88c3002650247b69037006a08520f3c01b239e10542189049048e411c7af91a9006e080c34184ab045e0a3c0748197035e0bc409394530ff9078e0b6810f039e0ec40f1927b002650240f381e920fe40dc10181972d2a41620f4d27b002650246c1822503f9078e08781cf00960ec41b99049048e411c8218417081240f410180372722210c41d88451006)))) (q (q (ReplayFast.packedGroup 6 0x19fc17c410384aa0d5413b4011820610c4311805b010252941bc91d702a633fc9c182af00d200441c38e6303e20ebc20985cd097e0a8c16383cb1cb212ac25e840709020ffc70191eb027a39741bd84e72b1e123a1ffce691c360ffc73041f180220de48eb810302a633fc1c381bd0796475c0a98e59098a10c4311805b010252949c182af03e25a3472f86a71c36000c72e41f1a3ae054c72c8e03007a118c72e8dbf284a31ec41d8845108e1f6c73195a70b962c620a9c23901c1040e081837923ae37a4209939d0ae208e46758011070e06f42728deb1bf6101c01c8695070207c441f8df310c2120a081c37923ae37a42628011070e0f2c0de82390c46016c6fa8deb1be200e426e8de102a6040c6f141539be2339ca2f81531be637ec29f84da89bb23e422c938f025a378c42091ad155e37ec9978df30a7e12b455244db8d2a156c6444153808a0d84a278277041a081c12a96d923d6054ca7d44d38a8212b41d44469a38e120a1ffc48310be1fb426e4003896611442a481290006137a1d4c459007a1b121bcc3ff06f252940088387037a0f2c2348da112de35ac6d0862309a63dc48448fcf024e23e417883a9027e2ca2269cd6b1b4208bc1b9819709a6101cb088f8b0bb63faa269c3731f02176c7f0446980220e1c1e581bd047e086472280ad045e2e521ffc379010252942188011070e185c12b888901c249eca1d91930b821f4465694310b6e08ec009815505ea4e0c35086ab0d620d6c3b982c704f2191c0de83cb1bae428417487c302f6138c64a8b2916920c0c59c437980220e1c1bc81bd072b3c1c2038f11072a3bd21bcc3791ad600441c381bd1bce37ac6fa8407072b080cb4b437980220e1c0de87d107fe019c20b823b28ca4deca4795c906f21b5c3a584050476105ca47872d26f615c49e78131024a5024019946506e60e52202c617085a1b4c11243ff80220ec46f38de11bea37bc1018037051e08bc0cb87ff16310de634e86a885f3104c09983fe804b1024399953900490b569df8479097a1402012c54d0d2a10ea008c01123ae163401282d51c610096008858d23ae185c01284312bf652940408cad19f64e0c2d182af04220ec472c8e5f00720be4b4681551c0601fc9c793df10761ad4b8842f99c361a9c25981291cb90a0e1e48bc0804b00442c691d7034a16f41b986170c4637a411c82832c2e516c9f68d73041e1f44afe9477270e0fbc2028413008a0d841aa95cd0e5a485c984945d04ea0b3438c8651163a167420d83b12a2221242788ce119ca37c46f1887705f204aca48401183da00943e883730c2e170c0088067082e08eca0493cf23c251949bd864f0066049409885710b161cb41bc83b1072b012c1ca8ecb1d6e3bdc47c8efc872b085c1ca8ebb1b0e3b3a1cac409070221048d681991daa23e476042179da600ec75f4011842e004430b80250fa2170c2de86550762379c26284691be200dc0cb822f04863784a2f84fb0a7e12b41ca84d309b6544c41d88470fca37ba269d50f08a237ba1cac04b0a7a37ba121c037051e171a10bc01100d60a8c30b80250fa2170c2de86550762379c23484fb006e101c6f787e5109220f4a1283811bc215c4b7840118c2e009400887d10b8619541d88de71bc611a46f88037020704ac1ca401188260e1c01286170fa2170c1b986550762012c6f38ce71bc611a401b819705e200ec2038de1027a21c46f783c91bf6153c0088df3085a0a8c33382b113b500460258373096a1f941c68849107a00441c081030ae22ca48df8648804b00940f6c38700c900960128d6b1bd2529401281ed09a60bdc0b941ed9bd252941c3896f047e0ec470d8e45045e0bc41e48bd6804b185c01281ed082e3684098824300e2005c01983ff1e0e0ec475c8f0d1e1e034609680d083db009467d8de9294a055430b8431195a01fc00f8217047e1c9417b81ed163a1a7c2f6829f1c060ec455c8e44842f048c26584c9047e48e40f6c64b28ee5112012c3730c2e188c32a8217086232b42ec805b03da00941d8804b006a17247e78fe11fce0a3c0cb822f080e171e09684590b8d172601d83a911f24222012c617082e0b1c2188cad0c46016c0f684ab1f0e00947c083b1007217222edc04b0075176632a82170c2e10c46568cfb0b46380c70d8e5f014a397210bc373042e3bd475c8f0d1d9a012c01b8d86842f37a49008373250a00cc77a8eb91d9a085c21e45cd882613041634395896604a46f7403b8076065c178822f071e02241ca45c982523e122e3d38f0156210c02e8aba8b8b4ae49b987e4842f012c25a838e834f085c0d345c3886232b49d445c180d2095c218888901025294a18920f06760a1a001c8750006438a2ddc413053e1b843a285008b670f2c5ce45ab8fda204450b45a787e6227433e45a3a75a07f225fc413058e12fc19d85890b222c420b9c15502e50c2e1a3830a8b3357242cbc6b1099a1a8c2cb45938122023c26645858e321e9c3a5458380d6023c01845818f4e52322bec67b246209722bcc55125bd0b2eb7f804e833f00bc66f40b3833e0114034804f21fa077416580af01660dea2b9caf115da174c579456b888e025a0b3c2a50ee6059c8c4801f023515a615482b5043a5b6a2b3c2c7003619ba0e7c459039d154615c920f2461152e8b7868d22e114d634a91728a5f) (q (ReplayFast.packedGroup 6 0x1548fa819b039e3df4311805b03420f0c12391cf1f9e04fc7b882f1024e0f4459441cf815a188c02d80550342073c0f483c3072907a6056862300b601540d08f11039f02b4311805b00aa068410c8067082e4f4430b91f5085201440cd91cf237601fc124814d039e080c1e1822f2bee3f8481e8f8105e204fc6b241cf9fd63e2c0cb822f05e2088c04481272e450686033841727a210a415186170476523c6568ceb25ce16bc7b54055802207a402a80ad1df2188c02d82212115045e39482f680ab045c056862300b601541a381e91de9045e02a80ad29fe188c02d834703d2091a02ac0ad00ce105c9e884290c46016c30b81cf0b52096c6568b1d00aa08ec9bd948f2b361ea4ae24055822e068402a411780ce105c9e88051022e139a0e7c0ad03d2073c84780ad03d2073c77a80ad03d2073c7be83c30c464244123853f1ad6368419041cf9efa0f0c033841727a212ac311805b044208ec9e7937b291e04942b885990e5a01dc0988efd081240ac0e78f5c84b710a430b85a91ed507a6311805b015a105c00881e904b60dec15283470a390dee20b8617006e3ca47848f2b279e08ec256853f1e3204941dd8ada868f105c30b8067085a08941a3823b195a101212dc62300b602b411081e900220dec87090cf1fc6019406d8d6b11f23e0a02ac067082e4f442148617276616a4273923100aa09720d0c067082e4f4426484cb0852185c2d48cad1ed648e40d08a3e83fb1c94ac082f683431cfc0d093aa82cf185c46c92be822f019c20b93d10992132cb0484290c2e4ecc2d4923904b651dc51f8b1d05ee045c0b38067082e4f4408b86170c861cfc0fe41e983d212c4278851c880b101426d451d815a105c7668f0d1dc204ac8f08eb909f602241178bbf001a1fcc3f7803b0003200c3ef800089f70a3c75c44f1896207a40568067082e4f4402884e7043223a417a84f129fe147c074904704060bc45d18439173d13c625880ad00ce105c9e8805109ce16642148617147e09fc26684431249139e21485a9163a0e8439189fe89b71934912960e80ef010409a8076896302b4033841727a2131c0f484ab283a0dec7838f0f1e1a3ae41dd853f095f04b41d4437b882e50746d09043207a3d7c20483bb050f065c121c22f048508fe14f82ec834310a42d7856f034215f20fec429195a4eac2d78ac70add045e08b88e883d302b4311805b279e049403384290c2e32b420b823b27a2583c13f864d0dae1d2c2028221095600dc0f48131289e165c2fd959a83d33b8c7748eeb077614720ccc409033106c69d593d0811700fc0cb8ad905e2022a070d3771086200c2bd953a815b00440568e49015a391405695351bcd02b6070862300b6004405681b103fa37b20d8c0ad002203847408e6b04060f0c01b84070962210c41f880310c237b403482a31cfe120c1bd8e86815b0384311805b015a07f46f485a90852188c02d8b1d0c2e48c4143801d074211b40138753276609240f48df3083a29d46f784b50a86065c178822f0a265c5411140ad8a6206c40568dea836306c428280e10852104c311805b00d20144b0482c72a6a12f471888e902b608fa056c4fb080e06c401b80e12a6a02b473184b1108620fc4018861090639a41bdc4af19d506c627880e1006e188c02d8df504061d846f98de306f6139c0cb822f05e215c412484db036113ee01b8df5040612c44218803045e2b62278c0e100d254d41518e60850f185c6568413044a0a1c3fb833a89cf0dec151801d097610a430b8cad082650c433d87690b5e0c4c3a286dd07a213e429091c286f70a8c013801d0852185c65684130c921d1439e92ad06271adc23983d1238507a62148617195a4ecc2d48255163a0adc1d0876922f25b6423992390c020c4c93c40e181c2379c07080111c9254d47224129829a4b12070c1291be204a407095351cbd06d62368512825303840948051085223a493d8e31029a0554a7f8e1b1cc212cc20e853f03d2398c2d48e5d1cb22c7495c8753036907a671894ff1cc214fc20e88e902aa386c25985bd1cb212c441d885707a254fa0dad0b50a2d04a66f4812901c237ac1dd80370852185c65684090c46016c6f28df3036a37d493b85a91bde092412a8b1d056e4ae42a484510ec65b644218dfb2bfa205c0f441b5825237cc6f28deb0776080c258857b10861f346f785bd0a920f440da8dfb0d2a4c820dac7630aae0d848de8ba8825303846f580370852185c65686231bca06d46fa92770b52092412a8b1d032e1d4c6fa85a9095a14fc20e83bb081210a402d8def257211442738128836b141401b85bd096215ec1bd88431082200c40b91ad036907a611681e9269d0096259812b0049139ea8788431076205c42b8513061e11b41118b59168106d60cb8409045e510c0da81ff266209241118309060e066226ec12b09b90386008848f1cb6004473e80e11cfe137ea1d806481c312b429f841d0c2e10c412b867d0ea6020c032814d02aa038428b8e1f045a220409585aa89bb0bc4a4344a792a601fa11fc47b0826185c25392e7047e523a26dd4e90ff912fe2b683a0891f00446f6448187860eec887445ba13a426c7b980a51fa10ffe1db812886f737d46f38deb1be637ec01f857b080e0ee4ad8848282bb05749b44379921637ea0f6ccad08b5004600881ec83e3) (ReplayFast.packedGroup 6 0x77e034820480c71294031821c805710a430b805500a600ac06181de84470d648ea83412861086610c811883bf0aac15c821d27be46246f440c3869a0d2433e402b80aa014c311805b0852185c65680450186077c015819d017e47ac71840c382060154311805b0852185c656804502ba32a4061801f005602340ee8223031610a40c98e530125088e6568b5706be49cc031d18d00c508661bd8e9c83071b6490241198fae2c845928303163d040e0298e3081cf05e413d40538852185c65687d100aa08e402980e70b2204640a48103015e02f40e58a090526088c9ee84a305920f44386955b145223d424f8a128207015412382390206015402981190292011407382470852185c65687d104724b24152825506b6060c9ee821884ab015411c87d10852185c656805302320524152804501ce091c964827b041a081c9ee91eb043303140e0d1c50213042404941b9a80a024a08cc24700aa10a40e0811904aa0d541a394310e4a098208cc1c100aa039c2c8953504720864029805512de04640e08c9501ce091c2148617195a1f44130836106b64f740dc834a84c3015411c8afc8233070402a80e70b2254d411c81190433072c90d86708383015402280e7048e08640e082390fa210a430b8cad0396088c152829327ba00c4ab3826106c22ccc92e921684c301540738247043208e40e5827a8233015412382390206014c12380e70432325402a84290c2e32b43e8823912de046457e835b27ba0d2c0dd81cd2dfe214ca18948d2ace09821a5c239052e19040ea922504fe0c8601381d6852f305c5858af915f5046602a82472a6a10a430b8cad0fa24b241b0829706420834b7f93dd02310c8611c8670852f091c1b080e700aa54d42148617195a1f4411c95670ce208340dd81cd2dfe4f74130c0e50125086602a84290c2e32b411c8103008a1f4415280bf02bb0f443c891ea81cf091c02984290c2e32b43e8805504724e7432583ef237e039c10c8149008a58540b182a5150e0574161416384aa058c1a7415da3d6057210cc0550472192c9ce83ef0852185c65682190db60d2c130921b2a02290a130c7d108525854190421981ce014c02a82390c9646fc12384290c2e32b43e894a703b22bf41aa81b9adfe11dc04940e780a6015411c864b237e091ca9a80e7029208640dc835515f9086636d921b1486083433841b980a6039c0a480550472192c12384290c2e32b43e892c9294e0764b7f8119291a19f4136855b2c9d04663e8873f0e721adc23a809281cf015411c82470206046402a82392c2a01149ce83ef0c96091c02995350852185c65687d125920a949ee8a8704c20b0c8f5821901ce11d425183d1072253e414b81b90d6e1ce449e855b156e01745d443918db2581210cc4290c2e32b48f593dd047205ec0bc8931043209ec13b83a1037219cca7c8b8d0f820e446fd83958a8e153474a43918f8237ec114c0d919ae33043c38c628233015411c864b085204641a5822886f704ac716434b84aa50c43b2883684530154214822886430a9410243198ae60c642f090f086332df42eb8b7082330114b388118854b011400f802b011a5bfc0eb829305865b6499142298c2e32b43e88239273a58541f78205011a5c0a102c045150e0b0c9ee9527012504660228ca9294e031c8cc809387a20e72029c4290c2e32b43e8805504724b2402982a5098e091ca2f932f02b208142c886410452024c33f84a30d6a486c3b483530cee1cac29c811907220c6412dce15025a3a72114c159098e01ac2148cad023a587c39281fd079a0bcc0c3822904f5081630b8cad06960d1c10241a184b62f443d08c1d060a30d20abc08f008a068454f91c5018d014e21487d100aa091c0298157068e0c8218ccb4915fe0c6459c435398da207c63585d10f1e31ca1a3c2390556088c52181cb0c950c862148617195a0c84102c2390c9651dc914834704f5055e12384290c2e32b43e880552592024c1a585912756055c02a84290fa2091c1a5809300d6185c6568205045308349ee8228840b185c035805525921f442148cad048e0d2c2c893ab05a6024c1028239289e09ec0c384a307a224f46108be7063e32321a5c0930c2e32b411c864b28ee07641a3815784aa055c9f09430868f5bfc44686508127185c6568239002e00ac049809503ae077ca90820d2dfe5b643de4205848e01542148617195a1f4411c92c9040a16449d58a9f2a4a048439282f3165e481cb7f957c80a710a430b8cad0fa2015411c92c9011e04bc029820504aa055c2c8835328610c8611c85910396486c13d4205840a192a111c2550445096e1a88dbb17a1091ea9a8de480a7023c02287d10472068406380bf07a246641ce802100a65bfc0eb4223a8620d041394221ad160a6a10cc4290c2e32b40e782550695073eae393dd23850686047806b052e0a4c9d5940b21864f7414d864a815b1f440d0405580aa02b410c862300b60cdc0e78011044108660e78011015a015410c81e92115086600881cf015a015410c822183d23c2210cc0ad00aa073c0f4822304060f0c0568417058e01542e6819b0432073c00882211fc5088e05680550022073c0f490e484430bc42d941e9a8ca01920e7c0ad00ce0154151862300b6105c30b842927a212f40e7825b195a0a8419d41cf815a019c20b93d10c2e))) (q (ReplayFast.packedGroup 6 0x10a430b8cad057238c200cc09700a6015402285690852185c656802b2592035c08181d70042070400c410395ba0b8403140d780aa00ac04b8053008a15a406b84290c2e0d2457e40d78852185c656859125924eac0ab40978852185c65680550056164402992c90c4606fc0e881d30c8a190c02d80cb0692035c64a920127a2046404b82ab0061025e2148617195a111c60880972a42093415782bb005a1c8c9ad817481af0154964802b0b22185c322862300b6014c06b810317fe48049e8830b0236169c028833d04b9046e06b805500561644081890d00a62ffc0e88643259210a430b8cad0c8a188c02d80cb069238c49e8830b0b4e227419e816f030239a45bb8911072a0e5c6618c2706123122081c0530556014c015805503a2190c96485910852185c65686450c46016c065834901ae38c40e991b709c60f4410c815d01e20e741cf8353140a047c3b6847a81af185c214805500561644656862300b6074c0e880531c62035c1ac815d09c5035e311805500a600ac0e886430b2210a430b8cad00b638c40e98de901ae138a065c06b036100ae08d805301962b7408191d3094a01540158cfb0852185c03182db1bd238c4028807f111a05540a481788237014c0658add0206474c0158cfb0852185c03182db1bd238c4028807f02aa052408d40cb820600ac02984291c62032c08e92db02fa0624171822325a5047606580531c62047409140cb80a638c406584050196014c0158e3100aa063491481ef03b2191c1798de8831b032c029802b020610a430b808d1c62030c0c0836505ca096c1c9837b1929048e06581030056014c8e0834b07a22eac18c40cb80a600ac0818e310852032c0a48123011a185c061815902aa52340a0cb2f248219f2091c02b0196052402981031c62015430b864907d60f4409186b51756128c755808d02f6056449e93ba82471e442148617063a4f7c8e1814111d2048a0a0c155248246d4a1840cb80a600ac0818e310316064c2ad80cb0695046e64a83490231040e02981031c62046c0be808c8237014c0818e31023604760bb808c8237014c08e8de90c2e10a439c8055005607f40298e312592046c1a6411d8c46014c01581031c6210a430b8cad29c6352402d8141023a0f4400f9261238505063e1964f068e1e64126411d82fe04741a640d78852014403f808101ae05fc1a34103836e10a430b802b00a6040c0a08205031a05241a78390840b1ea41af8b2f043906360a08103036e10a430b819303161e9c597867d00a608741548add0852185c65684a528f21ce40158055259207f4187924100a205e61458afc8283040c0db802b00a610a402a861702820d3c0c6817924521ea41ac93df04090636015814900a60e420a0c103036e00ac029842900aa185c0a08193031a48a40f787a903b22cbc33e864705e649020a0c103036e1ce421486170f4e1ed4597867d031610a430b8cad0056014c02a92c903fa49040a0834d992a0d2a0dbc1b700a600ac718834d02920e44202c17901190e460c8837b82aa37a21a6c1b70852014c7188617195a188c0c9835906be016c0e78de8836f014c02a864b07a21e441a681b7038a08745478af5068237a21a6c6170852014c0158e3107a21e44a71834d069f547c6f4434d87a232b41a58c9506325794a928bab24e61eac0c5867d0186055412e434b87a2128c23180ef16790d1e3df87c30eca4aea18cce0f025a3a5a145c0690c8e0d1c10a411b861e0554145811a861f185c656873f0e724eac0fe96d485e710a430b802b00aa4b24656834b111a050464a831907a201a4214827f0c2e4c7464a805500a232b496486232386016c22184cd0d6e14a439f84a31d562d145a58783168d05060aa96070236132438e828b02820c72164c2c91882303c1878c228247048c39281fd0cfa0bcc12e434b8852030cb1243498e4a56044b743478ad60b1a181cb0d0606331c3ce8c6684b7096c18c8eaa8683014421491bb0f7619cc2f14305985a126461343038f2e1e543c78c6485932d24594830916450ae69ad8de8855701446f442a58de257d2144c4292c121a020efc1df1852312a0efc1df062a0c2461841df98260c0c60c402b8852185c029802b0186077a130c0c3195a587c17981fc83bb0774102cb2f02de19f20eec8070b0a06420dcc2ad033a018c0ee40b1860a30ca015c053005602364748de88057015402980b1005610a430b8cad011a0a4c9ee81b9028e073c04995c7126214b459741cf81024e0a0dcc055016210a430b8cad052602bc022806b150e0f440e7408d80aa014c05884290c2e32b4081815d011902c615a8204811b014c2148055011a02c4a02824d037102c60818053016205846f44183965e05d612e867c816300ac04680b100aa014c081817902f604bc2148617195a4b2413084a500c605d4a4c925900a2085432586d903061f048e2874a850b0c4417f8c14830710a43398183087e0e82130c055008a10a430b8cad03ba0bb40ce92651bd1023602a80530056040c09780450852185c06294df003e02340488063055a098412e8175286214b40494261a9fe11ec49242558f861d7c9cb42058552087414441b9951e4f7c0dc402b8852185c01580c300a6077eb128de88057014c015828500aa0a4c6f484290c2e32b402a81df011a0b0c9fb85b10cf5) (q (ReplayFast.packedGroup 6 0x14c2a882a302c20424a11935b003e0a4c16e94670292062a084c11d01af519c96b81a0818b0054444813704f5025e02a80150022185c06b8019085a185c0628055002a071c0e580971341035e3db8dec8197475c6f640c580aa005400880c5291e105c33840c5847a37b205ecc85195a0d7c0e74019817a0062061cbab1d0102f6008801500aa08f411c8e5a812f1c940d040198032523c20b8096816b02449e140198032185cadb8cad0c96523c20b80b5017a09ec8628de4817b005409b88891bc902d602a80150032192ca4780ad082e054c1b087250ce2072c0d040af802a123a056c61707ce268204fd1d700a9024e2a38e7e8033006404980550c2e1edc04bc0150022396a00cc05523ae004400a809321ca00641e586171bda01a421885511342027c32280970206020404e4097802a185cadb89a1241a004402a83cb037a00646f68589010216dc0d08b2d03962eb4740401980aa185c00c8417047a193a00cc0152422004430b80190c8a143c6f6401980aa164400a86172b6e268490680188127015411c95b7002a185c32589a10aa21dcc3568be3082600441e581bd0ab646dc8e2893d08f231dc6468c89191632043c78487227900ae486802a803b068459681cb175a09cc0fc809c803322ec48681a0802b015431180150032016c21485a9163a1c6430b9231195a1634964801d056e1d8c0f0860127621b3c9ef89730d6d007621486170b5248c458e8cad0b1a4ecc964948d0b02243c3d4838504aa08440f084751681006600a80552a2a4fb467d80150c2e01542c684290b522c749f69231195a54549648019056e1d8c3b481e10c024ec49ef83a108e65a2412c8de88033005430b80550b1a19241f79505085216a458e93ed246232b4a8a92c900321d7c6f485a90852014412c83a124c2085430087050e020b0c23a86b6803310a42d492310ee61ab434f80190afa0afc23d824c803310a42d4923100a209641d08bdf24c20abc10a8d6e802b006400a82a3240210a400c801505460074152841300aa4b249ce8be30fa2164439e8312802b015404b801523ae33ea00ac0970032104c02a92c90852185c05e809300aa006404b80150c2e02b43db8e30815b015405e80b4812f005400c80ad048d0056311805b00aa005400c8617017a104c9ce80970e8a192204bc055015e0062049d20125cd005600c80552592188c2c880bd002a08e402d8096802b0064675809300aa164496480c323a600541b282b3012d005696482a905b24bdc46280150641030e04980550032104c214861706aa0d6c5f187d127ba1cf4a4683d12a422cbc8e184750585024e02a859100324b2430b8623012608e402d8289012d024e02a859100321d84964809305760af415992f7118a00741e891c308f61ab417d83d10946276c4c782ff13e9024e02a859100324b2431180bd0186024c02d92f68127024c00c40c380aa00643b080bd07a233ac8db8413259210a430b8be30fa20d2439e92e7291a548400e91c308ea5bfc2518a2313b628a44fa89671526178481140bd8852185c65640b58b2202be9648097a5ee024e90088c4811b22ec8e481d880a7130c23f402ba46a09ea013c8bb2496076200cc05523ae014c00c808d004e10140a5402780a600640468617085232145aa8093005601540228569020602bcae680d703ae00840138096815f015400c80930c2e10a4029808d008a15a408180af190a32b4015948f07de088402a80190126185c2148053011a01142b48103015e523c1f78a872c1e32145aa8cad00564b240eb80c50042042405a8c85025e0da43af867d0e5604540b740b5880a051a057c0af0239023600c8053016a052405e8113011902f60298055005602f490082ab053502f60158053016a480421480552592185c6568cfb0b2200640a493ab05a6024c08c40b5812600642148617195a0154015859100a64b24022856902360a4c05a864101960ae40a340b5817a02bc05a8055052610a430b8cad00561644964948f2c1e0fbc14d93dd2462030c1308399028e0ddc9d781912a4255ac3b587bb0ab5046e049805300aa01142b480190852185c656802b0b224b2408d86410196051c6f4920100a201fc0bb80968237024c02986170233046c0d0409780aa01142148617195a1644964864105a60c5c13f859302120312049c0190852185c65680550056164402992c90c46191402d80cb028e101430b842900aa4b240158591195a188c02d864501960d2400c8149028e190c0e981d1037e014c6f4920100a253fca8f82c70062077c2c987230f7e0e5473440198852185c6568055005616440298097003233ec90081192436040c08f864103aa0b4c13f81d72a4200842218092823f015404b80190056164408c921b0c2e10a40298cfb02060474b07811b0242325414b411d802e58a208cc0530032480402a8cfb0852185c656802b0b224b2408c829d2d62047432082d3062e032c13f8e312a42062c22183d129e6495a08ec01900560464b5886b500a637a471894ff03260d042ad411980a6185c08c811b885237a4718805100fe05541a44119812e2bf206bc2930c2e10a46428363166632b49ad93dd0b22035c403814103b9035e30b8429190a32b4a47960f07de0a4c30b93dd06ca0a6c0488ad12a41006602a80190526025c02980450ad2) (ReplayFast.packedGroup 6 0x441e88b0327ba0054035401d9bd2006420980110472192c32c864f0b2200b40de83cb01421c1c067801d1d55033e30d82f7068a5a0415e928d03e102860468352805b006420982390c9e192c00886592c1e56dc046835307a200b413980a11d5500b6ad480cf073632ac0d083b502665a0200cd1d71bd237ec00c802d0472192c0088591121a125c6f684e5078e1a541d780bd993e328c3bd8ca0805b475c0168de9011a004413b958506a637ea00cd1d7005a56dc00c83d11605006632585892b6e006400880bd23a6559c1aa8014817b37a432585892b6e004400c835b06aa4f741e8806b873e52d413a401980321bac37683531a45015608b896f00d6089200cc019005b08e46f4401b87ce0fd200cc64b0b220064383893d0ab60c0c73440198c961624adb80112ace09ec067801503420d0c13b40158376083465e96ff039a03945a040118c46015400c858d2a2a161c02d801b034e004400a8e310ec601a430b855702c223341e684d8802b006402a862300b6006c0d380152a2a38c200ac01b0c2e006402a84310c46016c656802d002a015400c801b002216341e48bc12762035a016c21126c5004600c801b002a188c008805b0c2e10c4656811d00aa069c2c395150b1a048c6428137025e1ea439f87390f6a1ecc35b80bd06c64a9401682e105b2076432382c70882132422188c1028e4b640b8850b227104be00c80550c46016c00d81a70b1a04dc30b843102463214656811d2a0a02f41b18b5316a20b949ef855d025e059a05ec617026e188c02d801b086202f409141378032185c00d84310246321402a80150c46016c0d3836505c20b94141412f870a46ea091c12f0246015400c801b0862185c00a862300b632b408e81a72a2a38c49b194a5042222341e4863b127a156c5e08c5d18760b7c17e8c208247048c097c0550032006c2188617002a188c02d8cad034e54547189363079208443828bc08247015400c801b0862185c00a862300b632b408e81a704b2545471894a526c608441e48bc11c624e0c16f863b127a156c62e8c8d062a308208fd6810691047619b85a2823704c420140a18b7a028208cc41102d90456208963081d7101c075410988460c9a054c3b703cd00f601e80a88173101c05c40b3884602ca046d1b70119040e20884d0819b101c9b84063856a018a065c4c327c5031620a833e8187103443c40bb97f24ad205cc3bf124102d6343862481670dcc64140af86e21df2056c409155d027e1b08b08813b102cb3f4097877e5842031c2bf0171014e2df84648037004400a8096803301548eb80150022396c02a91d700aa08e4311801500b6006400d873f0c2e02743d4835d00a64e1c33b94311a6e09b40644053803602743118011002a016c00c87a903de015411c87390c2e07544d0805307ee018a04ec055047202bc12b8276803701548eb801a80c7188c02d83cb1d020f8404e8baf2a420ab40ce80b50199006e02a86230022005402d8019015e01a404f80630035027e00a86230022016c00c80af015a015400dc01b013e10c40f7861707963a040818baa815b1904056409f8862185c11c825703d9018e30b85890b2219041854053826e09b433c401b80aa475c0318011002a015400d82a31d0e2b2c1e3848113ea28a43ce8a228037004400a83cb1bda3a0402a8623002a016c00c805300c6006c04f8baa803722ec90486cf03b21d2c323801a813f175491e86a10d561d2a031c05523ae188c008801500b60064031805300aa185c0598413273a02bc0348431059e3a1c90481bd07962b74a46809e8167005403183cb037a014c311801100b600649048e810ab624f46448c8b0ba6321a031c05300aa185c03184171f49018e0298011002a018c1e580c280c7188c02d957f0031014e3118011002a016c00c80550c2e16242c8864101660c2c0318053241204dc0de83cb14523a044488a2280a7185c311805b0032190402a85890b2202cc185806900c6014a04fc0bb013e08a2059c055002a188c008805b0032190406580ad8c2e10c416385791341027e06c878d18bd014e311805b0032190c3384019802a01540088617003210b4029809f0ec632b464289a1165e19dc3db833b29c6046432585b70d56060c17b88cd16a62d44059814b079e1204164409f8c2e027c3248055013e2f8c00c80c50229027e02a80ad023200541e78053239a006421680110212027a08cc2390c9502b620b81191c62046408a80550032005405686ed085a014c08483cf239a004408d82ad013a439208dc42d26b5046608a8055002a006421680530212191420c40c5802a015400880c4822b015400a8019002216242c880631bd9042630b8103047209b410393b50c95014e00c842d002a015430b80530ec635244d087b70c9608e4718409f9756439204bc09f1bd9018e30b8067082e0c2a029c015079e015430b80530032025c00a81bd085a0044325823921ca042456e81c300c607140dc82e90baa16dc35582f7072e2cb2089c1612ba10426008801500aa192c11c90e50c2e1edc7188bab1176035e9ef9458818b36742b3405380aa16442c48019012e01a400a842d0c2e32b418589a10aa2014c20b86450ed2031471881610212072ca2c801f01ad042604b861700aa162403480190b220c2c20b8645085a32b400a89a10ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d542a3868d004a06943bc802908265194035802b2716568424b922d2b0a09e4324939b0bf639ac1d88b2c805706943aa80bd115e387473684b505e20ecc62c8e6b05ea23a2014c62300b6004401486ed0eea4e2c24b876f2b0a057cb00869f0d5609dc9cd801f045a08ec735961f098a39bc1348e1c80532a2c6628029279e547c0c28acf00be0f2465140299cde00a430982492cf24e6c8fd4029884a00a47374025800e1a3400a8025005642247228371080e0eec6d0851b1f9e57b442e402b800e1a342a38425002a00aca328e4706e2101c1dd86130a36513443284b5116238649888249155500ae00a80070d1a151c3aa8779002200b420380390776146c42f883d070215c4015803f8eea48b4ac2815f0036020a016c7791c8e427420b8da104761cccaa5865919b646fc62c4025800e1a3400a87790022475c0128e59080e00e41dd851b10be20f4a8983810ae200b472f8413007e56849168648807f1b243468e59080e146c43288b119fa33e43aa8ca3079239741e88051085611342de91bb0c1e5aba016c68d084a0362012c01523ae001c34687550ef2004411c95fb004a104c32c83d10946328a012c015000e1a342a387550ef20044262802500720eec28d885f107a0e042b8864b245a033a012c547084a39bc73983c30e9e009473595031c3900ae3bc80ce8053184c0154027822e33141a8922d29720c0a003c007002a0044014802701220dc401f802d1cce36846b58fef00023e3a016c407007e00b41b88413083a151c00a801128ca347c75483bb045e065c0588e13115e38ac74884b501ca0474742804b0fca0e34b7e8848823b04f42098069085630e49cd835b01e609240c993470c1208941678b0481cb22bc71582f11d2204f40728e85079211bc5948b3f237e0b52072c051085630e4b0082b1042603cc54c805d15c902c6a328197045e00fc1b8828f234e15c40008e2b2bb62aac93793a100350006147822f096a0e3c1788127256e1fcc00087ee8123436ca328e76804f00540148011004e039420383710826005400894651caa08e4afd803907763aa4241885f10ba20f41c08571270e1934aed86092bd638aa014c0110162048c203809121f6399c6d08d6b1fde00a408e8f8e8123101c01f802d034a151c1dd8091082e36846b593cf0476502409280132c0225bc0979165202e3ec411795fd05e20a3cb3d8bc4825f00fc20e84ad07522b6c7ad860905e208bc0d4409187760242091d12521b6102473b8da11ad64f3c7ff8f9f024a047617892cb29a64a8a058c011004e02c4072d09723ae399a058c0e5082e230c6b593cf024a02c2072c3bb0072024674d87330b2a11447484027a14a475c73b401581223c3c3bc862300b600540138123027e04743aa868d083a151c20b809100223c1c77a8371080e0eec28d885f102220f4a89844b0c2659cc2a2944d1d9a0bbc25580e528d250642dd84fb1ca230ba091c11d0a8e009c20b80911e0e3c341b884070e66478475c861308b22aa208ec09100223c5208bccc5092e318a072ccc5245a56ba06cc0a91cb90336044870e8123009c20b8779002208ec32c93cf02624784a328007002a033404880d707763cd4a8c8ec081af101c8af8fb5203a0eec01e4091882e1de4008823b0cb24f3c09291e128ca151c048868d0eaa033e2ad8cc481233cec0488ec4818712b406140cd803a3c7c792868d0eaa3314602818704f631bca918311185d01e61dd8078816342e47bf80918776134a013c027016237ac6f980110ef2001c00a8df90eaa1a342a3803f080e0dc4b8784130776146c42f8811107a530c1c0844b0ae2184cb398545289a378c17784ab02665bc4a3a94190b7614046f0919101210326b018e8a817b38141478c2f053e0a64ab4874505b20d4a035ce711cee1d5420987791ce601ac73686f519b255a48e491b7185e2f0c0d58cd081631de400380151bcd02461478c2e80d756843b7922d1b0100b61dc84690199009e6f58df10ef2001c00a8de700225c3c013402b8a0656d2013c03f1bf21a3400cc0a91bdd00568eb8de90022005491680c9005a02f4022801101921d1411c8dfb19ce00ac013859b01220f442518019014100ae02287450e7a08e401580b12a4201ac048c13d2e0e024422e8b33018d01ae13d81cb00d502f600a8011019200b43a28413047248b46fd80cf270e193401384010c3202f406b922903b232f41e885d51be9035e13d806b041a290a067c0151bf600440648571003213946f583b9080e00e41c0883f10c2146c6f940c98472163410795fd28b6163c13a936b019100b6067801501ae37ec262823928ee004401695cd2de60e5406c402d8472585491980110059036600c970f1bd6036442e971708750366b878df91be24b746f140d78022035c6fd402da45a00b206bcdeb077637e46f895191bc1033e0088dfb098a5c3c2b88395003213946f58039077256fa05ec7450be646fc15e8345081e0a42035cafd09e607cc06c806a81631cf48df888d0266130415e8a9e8143317c64f8787194501ae1828285016100b649e855b045100762a68547223d006634a868d1d51005600a9505047a4fb46f440158032005409f93d2802b37a4008801d092e00546fd8239078e192c2c8890d037a02f434a84e4802b08e400e864b0b1256dc1aa835b2ace) (ReplayFast.packedGroup 6 0x6d4a9b8231023106d66d095351ffe23a411d93cf0cc2547c11792e8831306240d5d05b2a6a01920c4c4091b4206241b9841b076206ac6c790a51fa200449d4943b0966428c7be909f0c1a1a442d241ab9b42475c11b88c307ce0fb40ce836722650676a1e8257092906260c490a52a6a42620c4c0cf1b42475c11b9537287a444c7ff94ff0466547408c40998fa206240ce8deb1a06391c2048e33013239c4a7f95d502d639ac124824f04a60b0c73683c9076215240d886131ce645e40d5885f102215d20d5c655290639e43828610813306ac73583b10812012c20f8613013239b20d8d37f288257c20d5c4ad1c66107c72384090c26065c0d595031c3a4e6c1248c392bfa08b400693468357184c739868b078659e41e88a24834f540ca7f8e1d2bda39c20cec7d11cee37ac0d38e3283131f446f58e33034e39dc30981ab2bf639cc0c4819d1cd506ae0d38e77083e39d4605868702323874a818e6b0762082473641a79a061024008953528764ea473a8e6b1ce239cc0de860d06e6106c29f84ad0d2251320d0c249231d067611c8c39031b0d6ca80418987861a2c1b9804b0b3e59e453696911ce1061684483311f01060e20f8f1482ff384c7488d331d4505f614f956905320b6434f8b0682f33a9470a8d331d25035606a831c82eb021c7fa41679d7a059c9c7416f9d860454759416d876e11442744167908614dc0fb415d811200349274157883a37ca0a9c3db0705052e205841b074a5694acf4149908614dc31a414782323b420a0cedb007a3b1209bc4091f3e3eac7ad83b7000504be29f84ad074a0ea2091c54308de0eb41ee8373095a59e4281884911020e2c32d851281f3564441d40eb8a7e026e25684ae80df06b4037809b1dc201be07c84a100de03ac94e90d281d701bc08380eb00862354786406f883a048c8688f071b423f840528f8102760104037822d1b4204647f04123895a102c20e8371020e3c2c08ed4c72571045e2378fec81d74a1478640db81b62e12072c4ad284103667f981271f25033eb048daa81931084a0f87e481871a1443d938e817f450c7d19005014a44ea05ed1ad033102c62a18e36812350fc963819880f349840639199017d018e053938280bf05341c6402580c64e0a00ec025003a001c822402580b6017c11d8413003a001c3bc80251dd5017e003801d002241f48389055083e1a3401c80a920d5016e003801d1c750096461806500ea014409c80b0803b001c02f8079003a016c770401d804a104c00387790122007411d88c3281201d4009813900ca02c6215939b11d2129c12794f5055e038c8bb827b29e617d410d401d800e017c03c8091080e004400e8e408123017c01284130a8e001c3bc8011012208ec32c8ef10eaa5cba048c0071bc901e602f80070ef200442b0809080bf009400380110d1a416c82580110d1a0dc420980651c8208eca3580391ede3bc4461842b20721a0c013c00101d1009600387790022157c02f80270122009402dc01100b6412a012c41d0a8e1de403280790eaa00946624091a07a151c3bc905b1c661d5420b823b0cb23312013c5470ef23bc43aa802680bf001c008868d00be412c346841d0a8e01e67209077082e08eca048075008204940618f6e80bf1a3482d405b883a151c032801501d6410200ec065002a0eec28d4015885601443aa841d0a8e2174015866b10ae09242ce91750a320e82003c01d000e0054008805b1b4222bc73884b71d450176209935880b7001c008801d00ba0dc402f805b1cc23fa46b591d7250a3e2484880330112049cb39803b051e01ae40980592c91016e0088007003a017c346805d080e0054311805b28ca389417883bb00d601e4afd8e4f2ce6205c43280c880f339fc71282f11d3e0f2c2cf8c9b187e087c826406b80d21de42158c39273623a41ad958505ea31646198c3f0f1a1e043c38c4918ae31544c382cf0c7e09ea02fd0ff28ca3a8a02ece7128ca435200ec015003a3684262800700ba3a546d080111d461a342a6970f06e20eec3099519289a1444706405d9b4239c200ec011002a001c00e805f0d1a017487b8e952022475c11d94092166004c178822f2c024aba02ec011000e007402f868d0ef21534399801100be107c309805d1ad6475c03c822f00d63fa409584b305e206a2035d1d7279e08ec5f98c03030e46fc5f0827b17ba548c17e8bce80bb107c2038e250966017202fcea31ad6035a00ed51d2256007488f8ff908121ccc259812b09c24b7443a405d86e2184c1dd944c807f065c117802d8c264d1c9dc865d097100ae21580510d1a151c212875510ca217433588b110ae167498883a107c606d2014c85d0a350096ac2939a800f0094003868d0a8e10943aa80150ef2004401b8029080e0eec28d885f10ca20f445883810ae200fc65183c900a210ac33591bb0b3a09241d0866908da0f8c921402980520094003868d0eaa00543bc8011005a00ac3ba958502be396403e8013250900ae00a80070eaa1a340128029005500b600890d3081212b401587752b0a057c8ba90cf076250fc9dc885e805700dc5458e591b4235ac7f080011f0100a60128037000e1a342a3862300b61d5400a8779002200a420383bb0a36217c41e83810ae200fc6628ca307920f4461c88e9042605fc5e1805d159d00a60088015000e)) (q (ReplayFast.packedGroup 6 0x4243e88deb1c66004473a840b2a6a1124a1d8e6b1ce639c434896651cd908460088e99091654d4224943b1cfa3a5c74a86910421042603087d1021237aa104c413085601a425d8473044a1864336917502d2148c104824b08be050a114c3d10221069e215805100d20a8423994bb29e504267378e331cee08a4739868b048e39d4209823d1ce20f0c73683d1034e0f541eb81111cd604242cf83b30ea64a6c73c82490ab20d845dd411198720444a7982af055a4eda11ec069085e12ec21a823c848f39cc345840b0c1608f473881a79ce61a2c1e1841f1cda0f442a194e52cca21747358857034e0f7ca9f423da9fe177c7358753021108a611495fb1cda0f047238e77083e017470e96731026212c11e8e71000e150c73c874303e108f6a7f930f27de39aa11ac559044508a673b8e750d0e102c6818e6d0782302c3578e790ab2122470e82f1044639ac1e49665187e39c439285de84470d8402894ff18725804382938c844308e43a183612eae1f0c46d82730b22099c386421f8ab221c41b09652843b3a3410690f51c4d086e74896651d45032625a80c88433344cb328d0a842b3a2caf58e20837708bcb398e2302aa06ea108d6651d1107f60fe854a841b3a342a18e9e841312ec239852305221d1427c4207ac6a393a102c5452ce60bbc6f18159283107f6345853483e7121475641f186c215643df87c3271655a40ef41ef9bea1a2c6fc41ed83da1a2cb8641ed803a3aaa0eece9b0d163a5a0e6ce8f0a863a8206dd26d0a863a22030c061039a077406d80111cb2433c86c841b00ca36840d58fe081b707740e680610812396406d90cf21b60dcc20d80651b423f842598185078a436430584d5016a59e442488ad0a764354af795d502c211b412496390a65061686780651b423f84025837323ae35ac0c241e784d23f920f0cf831fc6029486f41cd80c207740f08061039a004403741e1a9fe40f20e6c06103ba078481e90d1085601443e88da129fe4e6c2928fe1014a3e0402081cc83c3018472c41dd80c23c1a0eace67002a39820e9c12b01d1074682080ed1ebd0736aa8842b00a25824034825f055a07e40e641cfa1e63e3c0528fee839b0e8493082cc82e705549d1933902e5072eaea82530225071e1b6864c80ab0bdc3938054838b403400690ae83873c0c0068ed8810f102411881972c6a4d1c40b84b310ca021c71041c18c260ec41b98409099e070434581b12cf249b20e0ce9f26a63a320dfce4b001a3882089c1612846007c0b5842f098e1f64a3387250d5a044a0dec3dd019106ee309934f2e620924177807d0106007cb9d40cf819e3b2a0dcc549036106de8ab88a9216106d668f8e851d46106c1d8842f2baa094c748802506b606ac1048e2b0d221a4c3ec8ea9089e155cb0d41af895a10241b9860d01923a420c6c8470fca3a420c4c41d0a7e56b20bace811c4e3a7c259853f071a3a320aec72d0e5e0de2067cef90836046204ccedb00223b6203bceef00223bc2030c18901321f4403b80611b42107c20484cf0c26033c0ae8175001a428c6b5845a801b12cc3099673045e205c006882682eb36842048ffd1fa208ec6b593cf281200dc0cb822f1ea2004c14794591ff214fc256817510b64d1c4028249285606ba0bac3731326547c7f9415da3ae08dc4618dbd07ce58640c68024819f01846d0841f019e06ac30984091fa20ca444f91b32c6a09249cd95d51fe655c47fc40cf8d0e01846d0841f268204940d5873503ee229429b91ad10ca06647fc94ff1fe60ec40ba4061819e018420f84091d9e3c8c8eb8d6b02563b3c77b8ebb096608bc0ae40cf80c2107c0df406182624f3c791813107f21a1c77b8735046a0ca444f88a3114a14dc8d98801235a219401b81970a8a0bbc37d8f1f033250fc1838061035d01de0c4841f0132133c3e8807701d202f40d59058817b08ec20b940900ea01040a24077883e102405e8ee300da033c032905900a210ac9cd823b23ae184caee95e3049201dc81590551ec2065c256822f051e4d1c4c1952305b209ea05ecee3017a01949cd819704620ca41249650817b1a1c81580652682014439a81f7024a577445280bd20a906263e8809903123c9404c87d1031200447918099037206d43e88189036d01c6098842d02b2131c50694b1002e1c94038853907da19dc2d480de836f06ec0db8f1f037a3c641b984ad081218340648f1a837b3c7c20e81bd037f06ac76741bd8c1a3c7c256853f083a10240988735037a47841f592750e4a4fa20decf1b099e3aec2318453025a249ca3041b79e3618341188549037a3b3c259812b036d06f678d8011099e4cbca2f8f271d76118c397869308a6370a0ddc8a91e4106e63e8809903123b8a0dbc10305e221f20dac7d1013206247718189036e06240da84cf1dee3b3c94584b30c1a06ac97282f1046610cc43e83d2836f06dc0088f22836f42948eb9132836b0fe477b41ab846604620c4c1ab031210246d081b5287653fca2c911300920dcc20d8367037506d66d08189036a06dc0dc8373009606ec00891931ffa44a40a684b30a7e0e3488d41bb9ffe44cc6b5803b1f3d06e688980112a6d06de0da8da1036e095c0dc83730836111445481151ff506e68868ff30462107408c41b78812444ca8e837306cd06d66d083872a6a44aca8e8fff0a7e) (q (ReplayFast.packedGroup 6 0xb5cad341119c9e0a1c706402dabf606bc20f83bb080e0dc40888e251c3e386429f84ad0c26065c117802d2899002e30984b302560bc4005924e835f57ec9cd8249035d06d6afd94ff2baa09241298113035f044470c8e210c264ae4091c80f0ae9044620f840706e212cc30987dd10764ae40df40db8776101c1b88e3902223a5c0ee81231d2a036c711950302aa39f41e5965b0362167c05985b90a11036e3098e95083e12d406d944c824753fcaea8e7d0492167caa24111883e101cafd8e4d02223a540918e232a0639f420381730376382c409883f074e3a22091c61306e212d442d881903750446687841f00720eec203842f29fe0584a2c816b2baa39f474483c92cb60124129806322f2184418d87052c063a72084ce991c7e3ab420f81111c52540c741812302123a82091d503039504467568613083e101c1b884b30fba20ec95c8e8e8213048c747408787a239eca7f8110803300640194061847237d4272820f2c2e516c13a804526d900666f88df9003210e43468de51bf637c401c83bb080e0dc46f78451257220ec4208873010e37cc2ab80611bc2118c47c84a918ee378c23683c9084e3f62043d3ff1bf10186a2f8de3009f12cc09586c48033177401c8018806b00cc3e880610212021c03280351d363a140d781b4806b0194019841f0c161a1c0278034834b228c41f938e809f00e405483bb06e259e474595d504a6044c08a8e20806b00cc73e822b1d2e083c3e880651a1e1a1c3058069034a0eec20383c91d12599474a816128b205acaea801f0026092412982cd25360d6c2d0804f1c16118c6df85cf174e316c01a8b88809f343c01c83bb009e06162b89728821300cc1b88109030a3a6c72094ff2a065c3c08a8e2a830b00e41dd8371083e182c3438185015238dca7f96791d150616343860b083e0eec20383711c720614a7f885d01b610ea0c6ce212a0638da0c2ce3929fe540c74a94011c4504260198087807217746fc8df10d0e0062030c03307761f44043806100ca042474d8e551d0a06d40acd1ab031a20ea084c039083e1a1c44c8e4d0152392a043c033077604249cd8249010e58dc72a4087a73609241dd83710c161a1c04396371c9a59e472740878d0e182c20f939b04920144a7f95dd1c72021c7174109806601866f388991bf100ce0198185002201bc0ac803300c2434c0849299207907d620a806704de1874214813f2702155492a862705a211cc0fa4185821200cc03090d302b206140219287207906160ac803321b6018486981090412433c0c290d9078a102c032929921aa59948684209806642240ac90db02120184869805108564e6c474903d0492056c09f929926aa4354116820921b2107c20a824c841336846b58fe12a563e020acc0331e0d04260198e5881b308cc54e406d8bc60f4410494f2806f04cc2aa815929624954ae6818e806b0cbc905403380c21f440848037002200cc01a912300ca3c8c13e9284806b01b411e8415006a0dcc1d8804b11860194942811b07d2004c93d8ebb00763bda01ac4151f2600d478c833911863fcc84c80d90462092a11ec40b22163c747cb83730836414c6d0943b1fee447c062c1272cd901b68e7801122163c741d8919320a63684224928b1fee0bd41e580ff16360bc461e4055a15222a48a04033806e0044a9a8f2300c2042401b805500661054a9a88c31e4222a477b40338212018401b80552a6a3b8c20a9535250a4d548f088c3002600cc116811b157e0e8c1f48ef704ba3aea02ad5351e3900de0848061048e015401b80c5118601b403291cf28ca368488890a322663e747fe837300960cc2036c0c5118644948859123213a0dcc025806d1b4235ac12c8ff6806f00dc03284151186473c20592991b4208f485290991fa23dcc84f837301120eaa11ed355239e1834116951d047a102c12d825d1fe63ffc7fc86872cca3fd212ec1270495096e7cf8f931ea23e641b98255ace612d49a240378816449488595e706e60ec40368da11fee00dc84e9341046e04949b3823305e212d488f95d50792094c4b78bd6806f01b46d08ff700960ec41b986870c16102c01b832d1092217ca5f843b08da14ec12a825980763e5a12acda11fee47841f383eb2ce6205c41384b524d6447a125c28f032e022417894c110261f7c400975901450156084824700c21f44125825508561a0c20a80510a4a015412c88c3239e03dc82c8f6120564144a96823b045e03b454e4259882a230c8e7823d28ca4a6409f8ffd21463e7489482f1024e246c0004255848e04243e8806104961054461842b0d06473c474814d2736092412a8f61205603a409388152c6909569cd9355045a4a64a8e813f0c46105446191cf047a0144215852500aa1a0c12488e9045208d412a90a51f3e3ffc8959137024e000463a893884ab056c09f9299082a10ac0288687049a3f447b9954b024e2cc2126c6872c6a22cc8d9859d113e0e84a24852b0e5a0ed2125c0510856149412580c52246230c11d9409213a00cc0208f9720a63684a7f8ff7223e01541788001045e2622125d1250d0e102c9cd8249222e0f0482994ff187208a41ad911f29ca217c40893432c6a4272123c10900c23c748e78f251e363aec01a80ed1dc63aec20a811b11863b3c77b812701120a3c3f19672847b00dc01a8f728213) (ReplayFast.packedGroup 6 0x23c2f38583299a068a035c051085623a425380e3097e037202cd6371efd015e1f88fdc809f516400995d504a6058421791e102760fac3a393f300c500b600c80330776101c3e8802d0caa00440278f3900ee015c7a081111d86116402c8f3f0a7e511c04c83f9196603fc0484059a71e21048d6845900221954203812d007a02b404c932f1e91015e00883bb00d63cfc29f84ad00ae12bc76140578caa01dc02091e1251604ec1f383eb07da015c00886550072016404c406b8caa01dc01c80710caa0264259801100b304ac1ff8f30809f101c02780591dda1a442bb91b1108614dc0fd4059809e044c00883bb080e0dc402c806b01b6020a048c3d108c631e2041c407077600e40088cb3070220ec1b88375083a0392035c0390776101c1b8928b19660dd41c0841d095a531a02cc04f022600441dd806b01060fe402c810a8107004407f8cb30776024499787350e9a0f4464b406b80720eec20391ef251608b465980ff0702210c41f853710c201ac79781e31df501ae2a483d10eae321c34886930aae3d12027c113080e0dc4027806b1dd61074256942110765b32035c04f02260eec059808307f201aa041c3bb0146020a061c5b51d6d01ae008840706e201ac20e80c302dd028e1dd840706ea107405140b38776101c02091e123de4a2c09d83e707d60fb41168375083a028c0a38057aa4a5bcc3928677165e16a42b680570b05028e25683710239013e08983bb009e028c75a806508b216a42318ee701ee15240768ac315821a4c2b180b30ec63b7c93a88c28147013c00883bb00e2028c11b9341041e0164a27827b02121cd43a681872d59028e038804f0121020e75e80831df502461dd80590b6a3bea02cd2e50a9224b2027c3bb009e3b9c2da8549014624b2027c42d0776517c8f091ef251604ec1f6822d023e058c02c80910836012c027859d26be212441e959f019d013e2168cad009e19ea089c01100720eec774836f046e18341198a651e6e083ca278f3d25aa0caa088d1ef251608b40708f0282173cbc34881668213403c47c8ec681b70fe49a0806b024a107429f84ad075205ba059cef3034258da048c5b51df101661f683e7195a16a493e804f8cee094413591eb0326149c0c540359eee02bc7e9402d803200cc1dd802d009e3bc420380591e8e00d4762814107f23c14041c12d0365013e1dd804f0106024475a81091dd5024602780830776101c059809107f24d0403581250a7e12b41d48ec301b63aca048c3bb01223cfc761810981f24e3a048c687077602449c7883f10c250fc44c8efe8123226475b408387760104a0480831dde3bac343873511320244051d4331dbd020e20f83bb080e0dc48f091ef25160fac11680832de60bbc0518f3f1e0612b4309928881470eec34383751b3e13bc77d4083883e101c041404f8776101c051804f23ae02cc75a82871dbd02ce20b823b00ea475c1dd8407026202cc75982871d9502ce20f84070c2612cc1b880af104e5d2c75b404f8146107c01c804f1dde1a1c0548ee6809f0eec059804e81b7182c20f83bb06e202bc0b7404f9d8654647a488f906c2155c0278ed88167107c01c83bb0d0e02a40b340a3883e0eec2038371008250240518eef11323b7c0f293408147107c20391ef2516517c11680838386367c08c8eca80d73b0401e8ed480b34f3c6b581310281013e0989450806b4a2c1ab402d803200cc774802d0776101c79d80351e6e013c79c91d7279e3bf409893912e9a3b4a027c0390776101c44c91b10aee5b0405c8efd108620ec420853b25160fe49a08537232e1f8475f8ed3024a5a9c044831f061a4b54051810b06c204a201ac3bb080e0dc401a8f3923ae4f3c6b58efd02623afc10b805900123cb201ac03907760dc444c8efd008608dc945820f07f24d0475f8ed3024a022411982f1299615c438a81db051a0654a60806b17a500b620f8f3a803300cc00c801100720eec20387d1005a095c218927b2a6a020c032814d02be05540b08211089200d468d8e831d4238a420d853f095a4d84708804f070220ec4238857220e569c28b86092cd1013e02685710596124a01ac43104ae020c0b081552a6a0eec01a91b10d2215dc41f8861287e39fc712841b0c1a12cc52e4035889210c412b808302c205540a6953502e900b66f28019006637c401681571be600446fb84ad080e0dc4a10883b257237ba016c0111bee37c432a815d093600446fb80390776152422892b9070620fc1ed84b310c2378c04e84d6803300cc3e88035003204240168e411d36013c75184ad007202cc74285c51d2102cea818e2b02560ffc748404f80720eeca7f95d51d22094c2a484510226013c715402d8776101c1b8841f01b600b405980651c7a01449cd868b0492184cb3c8e3b0bc657742ce80e909664ca2059c3bb06e2044405995030c2607047408e7f0d1659e2059c407045205cc7128e1f1c4e12b405941738c26107c203837109661f7441d92b90382021a088c3bb080e53fcaea824904a6044c0b9841f080e04420b9ce1f1c4e06e471041118c260dc4259885b1032002a016c0db005a044471d959110764ae471b411180ca014401c83bb2bba38dc074854908a212cc96c86c4805b57ec0da802d2a060eec203837102e6184c08895910a06528cb3c883b1092205c9c78e071c02)))) (q (q (ReplayFast.packedGroup 6 0x3d5a020cf7b015e3f5a017d28b0466013a012c01d00ca36840108039080e0dc401780250082012c0088081089240546e8916300aa3ebc00090b700b308dc1384055a3de4a2c11680e1216d012e6d08099010501068af801122b90096010801d00ca00bc6d083bb080e0dc432a80990082012c02a8d5b202a400c7ea8f550476502449a81970026404cb00822f051e469cafe8571270e009202ac61300ca010420f84b507ca216c3f88819008212d404893cf024a0bc4b3992b71ef1012e6d08d6b202a450c85b84b507b10106808915d227e42cc6b5804b06623eb2017cda1005e010420e860d00aa230c9a0823707ce0fb4092819d202e08cc17884b503510156306841d1b4200e41dd840700b2112402a969d070208cc41d8a65220e404a02cc03906e2451480b90b900960412020d15f089218348ad8691006b08cc993402f9b4200e41dd840706e200bc02080350086230c9a0823707ce049402c8d5b200608ac11990132996083c2b892cd0b5a076403f926505b2237a02cc41f2cd900d644c868700690106017803907760dc48088fad227e0224025822b22b622648598043046e083c11982f129964c6c5e9402f8d0e0eec20391ef251608b46cf90b321525994855401d80420eeca9a960900a210ac9cd88e9049200bc02c801d00c6420c83e84170476502429f84ad00ea010409283a91edd018e1dd802100b254d4b048051085623a49cd8249003a00e42038371083e184c03180712b2220ec7b24071a0f63da48eb938f024640ca031c8e9029a4e6c1248071105e033a00ec14d0a4a101c1b895ff20ea41c483b8417047650248eb861300ea010481881251ece043407481652bc608bcb5d90732b2a00741ae907880b34e6c1249535004200e41dd840706e20164031907d0c1a58dc20e84ad2cf240e4a109341107621d409283810c520662031c03907760dc420f860b0d0e02a4b3c906a80b34e6c12782490856014429288e92c1254d401083bb20e241dc343963720624d0402c8f671a6641a202cc3bb2c6e40c4343860b080e0dc405181352b8e2d04074859d1b5100be474814d0856014429296092a6a00841dd8da102b630e41ad802f00c602b405a80591626409205acda111d205349cd82492a6a35ac8f7928b21924094116819709b902b60318c3906b623a40ad814d2736093c21580510a4a5824a9a80390776101c1b8841f0c2602b4ac88503107622041bf8381257206242b8846d074202d40cf8417047656540e340b59b4235ac94581c4815b30e41ad88e902b636840a6842b00a21494b04808f015a475c7d980b3a6c2406a056c0ad20363f5c11d9595032e40641178096815b4d840068f7a811f36846b5928b217a003480d40639b4254d401c840706e20264031915f0107405c8b390b91ad600047d8406386e2101ca9a95ff2736092404c808f18720d6c474815b1b4210ac02885252c12024402cc23b2b2a08a2017c8e902b636849cd82490856014429296092a6a00841dd802f00c6020c02c9341046e5bfc0734083a516015cb1b90bf083a06aa031cda1005e1a1c305841f2a6a00e41dd837100c64d04a8f9679046606acb60947b203e088c80c40638d0e182c20f939b04920eec1b89637046659e4027c1191fad00be6d088e9029a4e6c12495350776101c1b895ff005e457c80b860d2c6e12d485c83e510b64d043f88819024a5c9201acf791a6642aa017d60908560144292939b049e368461c835b005e54d4aff88e902b6092401a8043268208dcb7f817704661a1c30580390776101c1b894cb0ae207640ed86b5032a50549a38813102e204441f8865115a0dfc21d930308961bfc283914a806b0eec20383712c6e42cc7ea80c51ef100be1dd837123d647bc945813b045a064c6cf853b21663f5425a80b480430084a9a84de804305ac28280670776020c0328da102c25754a2c804f04a60f24231801f002650244b78021005e590ca898c37171202fc41d883f066a211c43094bf2b4e0c9406981510ff61fe4473803500c6409447c8fb880c70a04a4185a12ae60a9c63f82c50dda030201ac2f120290086aea82531b4225bc02784630492058421783bb004200d405688c3268208dc1f5812527e604dc031845906b6316c61b82ff17c902b61dd805980b223e402b4035a8b25754129804f1b4205ac01c83bb083e182c34380a9113200d4461823707d64fccb7f818525990086aea82531b4225bc02784630776579c0108fb1202e02b48a74021abaa094c6d09459002625bc0108249009e05840b5842f00720eec20386870166230c11b83eb27e6018cb7f835b259a075c2b896b10702064441f94388167118c1dd96371faa42ac7bc80ad88aa0bc461b408387760144a7f939b11d25774124814d015a02cc05e90831156020a05ec3bb01d24d842038371083e033c05e8f6c819f03a4020940914324ccc979800a816702b402895dd29fe02f483a40ada9fe0144aee80e911d205349cd8249015a074c94a81aa815b4e6c12480512bba5824a1394ff077641dcb1b903126820514051c23700720eec0c2961480e34e6c127842b00a25824033804100d601c4af140999b424d048eb928b024a45748b39015019a3eba048d15d202a42dca958fae811f36846b591ef22ba405485b822d24e1020e07493611edd01c60288041026a) (q (ReplayFast.packedGroup 6 0x8ca9a95db005e1a1c114939b049254d401fc235080e05e425b80378056146a01ac42b0776101c1b880232a6a4e6caed8c39027a03ccb87802f04920d6c3058687032614ec21d885f10ba204441e82072356500470c402f880e0dc4b878e551c565a3c75140279d1a2084725400f8016000c01980390776101c3e88027001e019467a8e3f00a254d49cd88e9284e577472080e90c161a1c0178dff05ea050c0938d46805f03a41248293005e08b413582f505e2089c61991b31536498a017d6150ae208cc97f400f82d610bc25d943b261e0584a7f85df0aaa4fccaea800f08fa596c24882530d5a4e0c3b8835b2a12515c3cc84f7013d009e0058003097600cc3e8816b004650ec987816129fe177c2aa93f32baa11f4b2d82530d5a0b0c122877108d6513a011c0390776019471f9535029e390407e94ca801f12ec987816129fe15549f9813d2baa05aca2c80df031e491400980f5018d002e00180330016008c007841511865194775823b28d63ad420a803906e23b7c03a8139004d003e011800b000600cc20a80390776101c1b8802f045a08dc01a91e1023600dc01f841d0082003c0628eca801f0dc401c841523c2046c1dd80370082107420391ab206a20ec00783e9096a5082020cf0300023b6201fc3751e7d00de0618ec2805f10544619355077600d2011c003001600cc3e88023005e08eca35862309761054033803900ca01dc75a8427044a3b9ca12845501da173c4208ef30fc2154c3a183fb286e4f6c074402f8fa200cc001800b00460eec0178237006b3bbc2da8ede805f1f440198003001600bca35802301ee51ac25d841500ce01947738ef11dde3ad498e80ed08aa187401a80432a9e5a0491080d8806b3bbc76f857f04622a8c9a88aa0805f008c20a8eef1186043a016c37f23563d7422a902e80530dfc8d58f7f08aa42c2011c4150776519409f938123c201d49a092550896046c116872d2a26210c29b88170046003ca248ed92ce63c0a011c415027e49549c085550976019c216927f05a207d4301400f86ae3d1a005c00b000600cc3e88de51be6003c6fb8011004637d40f78def002237e401c83bb080e150ca72885f10ca20f443f838126ee15c46f382392eae5bec6fd872d0dea1d543d14023802237cc02d8dfb0e8637bc9f6854303e1003e6f98157001e37d405c85431bdd003e6f98157001e37e41dd840706e218340118de7041e161c11980291bf61a4c28d87312ac500a69838ce70ab20d84998961b0e82092412892f7004a378c0999525024202ec04a9542804b12d4a6840238c1a00e41dd857f2c6e08c40cb824925fe520434981ff266237ea00cc6930051003e6f98def0d0e182c67383bb080e0dc4b328d3329ca37b46f0885f10ba20f4a0091ab1bc617c46f3400b8016000c0198de51bee003c0088df50aaa37e420984bb0776184c01b8de30032379c11c8df5002237bc1e882211bf602342a792fc8033080c117808a801f37dc0088df900720eec2038def001e379c1028813102e20fc432837f0702580c22585712be637ea007cdf70b7a0182005cde5001600cc00187d1001e37d4348860d0069003e6fc855500720eec20384ff1bf61a4c0078de70c1a08cc39892ff0c6e15c44518537107e219400c8ded083602746f74019877600e4203837f0896083c2aa84ff0b52126c300854f297a4ec46618de124a2537a007c3bb080e15fc0a491aa8017379401980030fa200640078de10d0e0eec203800b004637d2005c5550d0e107c203820f001637bc11694bd0b9e210c6fd853711620d84a2482790e5a0924b1c87be8047378430580390aee46c4b6088430a6e18c4191831f1bde008622a80ed0155002e6f785cf0015003ea2f800f003237b41158df5041e0eec6f182f10d0e0f2400ed04d187d006644c8de6801f22646f38045084e517c6f1813d19ce1a1c25d8039077608cc17896c1299637d42b8820f1bde1abc6fd970b06c2003c07980f101aa25bc9ee827913d20992005cddd1bf5000e01983bb0fa200640168021003a01946d08025005e002c001803f0a7e12b40208011232611241e582f5095e3d6401182f1165205ec61d4041895a14fc20e8041204a401c0278f5a808300e41dd94471f72105c11d91d7279e3dfc092822f05e206a43048ada807f368406b801123263ecc0a680b2800736842038d6b23c247bc945813b07ce08b400190251fb611240cb80972041000e1dd840705e204ac00191590892047c1e58b28801701946d080390776101c1b8841f0c26015402084ad2b2259e4a51850310761a34345881710920dfc1c0938f08ae002c11b91d71f7637747db400b883e002c7a6803f1ea5002e20f800d00163dd402995a68083184c02b804123ae406c0578fb280af065c00682431ead015620f8da1080e35ac945808f2b2220ec95c81c4809f4f3c092812e805f01946d080390776101c1b8802f0c1a013c02a841d0a7e12b4b3c80b9284220ec43a8381271e46ac3148199024a4d047be84491efd0156027860d1b4200bc01c83bb00aa020422482330b6a29947be8dd500b1015641c901d015e3ed2027c60d1b4200bc01c83bb080e0dc48f7928b045a2994025841d095a508441d83812d3a112408a8056809716d485f84491ef900be1dd8371083e182c34388992cf200bc0d581f7034a) (ReplayFast.packedGroup 6 0x593c0c7927b003201ec07d82e704f10066b0083612ca64e341759384802b003c94c8064801f1054034953500a210ac9cd88e90a4a1a0c127800f0476519403a801502e2038c8bb94f328de5d5ca7a80190cda13ac11240198bea09ea00ad409002e105411d807527360ccc00a9609034e166c32584f50195003e20a88c3239e54d4215868327360924007801b00a2149447480390776101c1b8801d0b7a00649cd824908561a0ca9a91cf082a230c1dd840726aa08b4015802d005245648648fb9051e40940938020805300e41dd840700521a4c41f88610a36012a016d1730b6a4332015c3bb080e00ac00f802f1fae2264011402b8776101c015802f005a008a017c68d006d00b620f83bb080e0dc444c96610d5e182c44f95e9215900ae01580231f7654ac865402b883e101c1b888990c1600948604027883e101c1b888990c1657a4860401fa04e22647ef401b80720eec203929901d2007c00d885f004e580c8368899205d009e84288992075007ea6c90828037204441e802d2ce640da007c42b0d06014429288e92a6a473c20a88c3001e006c00ec22907a205c407194f280374e6c124842b00a2149447480390776101c1b88235003305c407480e3003200b442188b1010a536200cd0371eda000483d400fa736093c21580510a4a58248e7841511864a64199816b284e154c8ec80f7001e005633685e2801f45e43828741047d0016005800300661f4400780190022001441c80650776101c1b880150796006c0f6801d04363a1200ec01100320dc4203800500ca20e400a83bb0796006c0f6801d0776101c0bc84b70a8e00ac0d880871a66381a00ec01106e2101c41c80150776006c0f68039115e010c00e837f0896007c29d843b10ba211c013802b26fe57b470f402b9d02599474640278c7a3a7a00fc13d299e4c5c9c2401d907620fc4238861087608349bf80931d0d006e00887430ab20d843e187bf2716006c35a8b2d0872077a00dc559027a4c04aaa970a802b0044afd805b002a3a947588e570c26017412a8e2c802b104c3a1855906c2087c04f8bf90e821efc09e8705270a0fcc00d84f90bf2119c13c86ad04a61dda002c019077600140088407003a07b40178e3b1c82390c71e80150905007620980110e864e6c12785e3271219b4324400588560144b048019002201a41dd840706e2016c00e82350e8638ec9f6801f008e37fc07b8e37016203b4b23846d00d653cc1d095e30bea0d74002401f80220dc4203842b00b6007411a874327da38bc72086131c765c3c209939b04920a54117802501d10076008970f1c863a9475895031872184c9cd8e2d2bfa09241168024803312ec20980110032019498785df0aaa57540b5924509f2094c69d826280330044b0494ff00da006400880390776101c7208e371c5e08bc9cd82492566204c40b883f10ca0dfcb01844b1a76390a00cd609034e104c034842f097608941b58239077a4fb4bab859b261211cc06584ed07f9003e005800300661f440078019003e00747418e111d4200e41dd84071d1e0734018401d803e0064032801d004e101c1b8804f0a5e464c0a6802b043a1a448d880451076183410a402b883a3a0473d85430171009e01c8e9f1cfe344c1158ea30c1a2084532850d1c9d0076015802708920eec20383712d7e0072015c027077611843438d13041e12dc0bc855909120102013c449004e0eec41c8039080e00ac709817f1d0a3a4421c803188aa500a015c3bb080e182c343803100861224555853b0ab2092421d885902f1009e224802a803f0064032840706e2007c4578ea11d0638a40138e8f039a12d402f9192804f22bc7508e831c523ab425a81bd1d1d007e00c8065027a00d4013803f009e095c93d8081294a007c0268241263d013e203804f1d523a1474886912cc9013e34380451cf608ac7464045883a101c2a196650089010e10c8d06807f3a7c73f8d1304563a8c93d8081294a007c026931e804f22bc01c83bb080e124c1c0883b108e00fc20e8031008649ec02480270a8619d4022c0b91d01010e74287e5036d00fe20383bb00720e0441d884710861f347278e9f1cfe3a2c1018691083652fc2f4848d029500d645783bb080e0dc4224803f0086007610783c9003a3a143068e2b01923a4200ec687006a1a1c00e4043915e083c2248ea300830f243438e25003b0bc400e403f907222bc1dd802b00623a140ac8e5480630eec2038687006200d671096651c3d00c6343860b080e0dc425a95eb289a20ec2a191ab1c9500ae72788991d45008e015916a8033008c00c802f1c7d008e00c802280573ecc8a985cf22d9008e1dd84071d4238fca9a823527363a3c75681f31d5e092401594e48033101c1b88023003200bc71d8e3d083a1a448d880b92a6a4e6c421883b1c82092445894210a0e4c0a017d53504510066017953500320404a818e3b1bfe39043438d33031900669cd82492a6a00bc1dd840706e2006434380311c7608046ff4031877600fa017c42b00a201a41dd840706e20114a9a88e90a4a00bc71d9325006200d4720819502024fac343818d05de08cca7288672b6500d671d95350032182c34380e92c7638da017c045041e10ac0288c39027a03cc1ad829300f20bb438d94f2803339043068e2b1d4608d4af58019089d008e21583bb006a))) (q (ReplayFast.packedGroup 5 0x2e0018033039200447338001082600147308e31080e0dc43e8868d093a39a473187430ab20df4ad78125027a386c004c0cd1c050016000800300660eec2038371000a473c0058ee11ebe041c21791d70d0640a4074803b20820744004400b8002001420a85050006480401983bb253204fc9c0928526aa4954593844b002e08b43968ef52a2635844218ecd0a6e205c00581ad2892536c1c48564801759cc21e40058002000c0198e311bd2072421781610bbe575400880a7253d000600180330776101c00280011dc2410c032810711d2004420b904b083e002c0748169283a11c4822809b1ebd002e8eb800d205100060028003006600e41b8800b001e43dc78681071b4235ac8eb8fe71f0e0004847400f80160014001803306e23c340838da11ad6475ca2c8fe71f0e423c024803a80170014001803300720eec007806f082e47840058da11e1e03ac75c400b80163d3c0688fe88017004400591d7080e00f47c7800d1ee1003e0018033001e06b40838039086e3c2c2a48015003639a49978ecd014a006475c401baa2620fc430854900720eec04e872f02a50066a898841235a517c0818ecc802b041c2b281830d0e02a2007c003000a105c8f091d7002200cc1dd840708c603bca89883f10c200546d094ff001e51640e783c90026520c0398e69045a155c0b681e6802b000c01983bb080e3bd427d8eb91e1604b4010400f9b4235aca7f81e0800b000c7188003000a39a401983bb1cbe397495c883f10c2520c6f48e670022041a002c003000a00447338e5f001e398472e803301f24ae2007c00319fe37a43e8842f02c2155c0b594ff2a1207ac939818f1cbe00cc72e83c9016e05b2005c41f083a43fa002c4a1000700cc3e880030016001400781e90fa200cc001800b000a003c00c8065002a003c8e7841511864a1409f8da126aa004c116927b003620e4b0083bb080e0dc4011801f003a184c12491bb00fa496c0ad853b0302009c0fe802504f1009e21d944d10ba12d442390050fca4032012c213041645e46a28dc90b9e377a00fc3bb080e00b48a491591f72151c08b401d880e0dc43098025200a007c806868d2cc9006e0078015250a004c93d883900364a14009927b26aa08b46d0813f239e105446183bb24b614ec00e80b9005200b200ec3bb080e1a1c21d885f10ba494cb308027003d006e6d09285002658044b7801524f61dd49aa813f001e473c20a88c3237609ac1dd83c9003600b40148693014216f42bb91b71925006e1dd868718be30fc1808b4480331f4401980030016001400780650fa200cc001800b000a00548e79285027e15641b080132e16) (q (ReplayFast.packedGroup 3 0x4429295510d0605c2003c005000601bc0048001250a005c20a813f164e473c002800300220be40038eb91e1e3bd478a952b1d99001e0018009000a000494280170066473c17c8013082a04fc59383bb0fa2002c0038e68801700443a185591b260fcc0cd8525237605f412f81f905920b0443885e307950026002800300660eec2038de903923984008800b001239a428d885d03aa211c72d87e51cb9002600180330392004473380051cc2107400084131c62101c1b887430ab256bc70d84b5001213f422585152a25002600180051cc2000471880330392104c2ac87432b5e386c0088e67080e0dc4092813d0011) (ReplayFast.packedGroup 0 0x66000c00080050012001c7708065020e10ac02888e92736)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38762 : (runProg 6 (evenMask 217) (s38762,get4 s38762 0) p38762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h40 h68 h85 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u7 := (R u40 (R u8 (R u4 Z360 4) 8) 40)
  have u6 := (R u40 (R u8 (R u4 Z366 4) 8) 40)
  have u16 := (R u40 (R u8 (R u4 Z371 4) 8) 40)
  have u24 := (R u40 (R u8 (R u4 Z372 4) 8) 40)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s38762 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7361 u98 98),(R u1 Z3 1)⟩,⟨(R u4 Z1003 4),Z4532,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1903 101),(R Z5503 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2695 u120 120),(R Z6903 u6 6),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z349 u72 72),Z3752,(R Z7484 u16 16),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4708,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z5761,Z2222,Z2222⟩,⟨Z2858,(R Z7005 u6 6),Z2858,Z2858⟩⟩,⟨⟨Z618,Z4104,(R Z7682 u24 24),Z618⟩,⟨(R u30 Z1503 30),Z5093,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2380,(R (R Z6062 u6 6) u98 98),Z2380,Z2380⟩,⟨Z3089,(R Z7091 u7 7),Z3089,Z3089⟩⟩,⟨⟨Z813,Z4312,Z813,Z813⟩,⟨Z1735,(R Z5189 u120 120),Z1735,Z1735⟩,⟨Z2562,(R Z6339 u16 16),Z2562,Z2562⟩,⟨Z3268,(R (R Z7228 u24 24) u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,Z7392,(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),Z4572,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1969 37),Z5610,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2748 u85 85),(R (R Z6925 u6 6) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z478,Z3811,(R Z7527 u98 98),Z478⟩,⟨(R u27 Z1364 27),Z4957,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2240,(R Z5784 u120 120),Z2240,Z2240⟩,⟨(R u121 Z2932 121),(R Z7028 u6 6),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4150,(R Z7755 u98 98),Z669⟩,⟨(R u30 Z1519 30),Z5116,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2414,(R Z6098 u6 6),Z2414,Z2414⟩,⟨(R u121 Z3142 121),(R (R Z7133 u7 7) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4362,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1817,Z5358,Z1817,Z1817⟩,⟨Z2613,(R (R Z6468 u24 24) u108 108),Z2613,Z2613⟩,⟨Z3284,(R Z7256 u98 98),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R (R (R Z7427 u16 16) u24 24) u108 108),(R u65 Z66 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4612,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u121 Z2096 121),Z5670,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2796,(R (R Z6944 u6 6) u16 16),Z2796,Z2796⟩⟩,⟨⟨Z507,Z3840,Z7560,Z507⟩,⟨(R u91 Z1391 91),Z5022,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),(R Z5847 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),(R Z7048 u7 7),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z715,Z4182,Z7783,Z715⟩,⟨(R u91 Z1586 91),Z5150,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2438,(R Z6194 u98 98),Z2438,Z2438⟩,⟨Z3196,(R Z7167 u7 7),Z3196,Z3196⟩⟩,⟨⟨Z918,Z4428,Z918,Z918⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5412 u120 120),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨Z2649,(R Z6564 u98 98),Z2649,Z2649⟩,⟨(R Z3315 u120 120),(R (R Z7297 u16 16) u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3691,(R Z7456 u16 16),(R u8 (R u4 Z160 4) 8)⟩,⟨(R Z1197 u85 85),Z4662,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5716,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2817,(R (R Z6977 u6 6) u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z555 91),Z3882,(R Z7654 u24 24),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z5071,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2353,(R (R Z6029 u6 6) u7 7),Z2353,Z2353⟩,⟨(R u121 Z2982 121),(R (R (R Z7070 u7 7) u16 16) u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z759,Z4264,Z7836,Z759⟩,⟨Z1652,Z5172,Z1652,Z1652⟩,⟨(R (R Z2486 u104 104) u108 108),Z6282,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3240,(R (R Z7192 u16 16) u98 98),Z3240,Z3240⟩⟩,⟨⟨Z935,Z4488,Z935,Z935⟩,⟨(R u37 Z1883 37),(R Z5460 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2665,(R (R Z6884 u6 6) u7 7),Z2665,Z2665⟩,⟨Z3417,(R (R Z7333 u24 24) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3509,(R Z7377 u108 108),(R u1 Z11 1)⟩,⟨Z1019,Z4542,Z1019,Z1019⟩,⟨(R u40 (R u37 Z1907 37) 40),Z5550,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨Z2700,(R (R Z6910 u6 6) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3759,(R (R Z7502 u24 24) u98 98),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4716 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2227,(R Z5770 u120 120),Z2227,Z2227⟩,⟨Z2864,(R (R Z7016 u6 6) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z637,Z4120,(R (R Z7734 u98 98) u108 108),Z637⟩,⟨(R u30 Z1507 30),Z5099,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2386,(R (R Z6074 u6 6) u108 108),Z2386,Z2386⟩,⟨Z3100,(R (R Z7109 u7 7) u24 24),Z3100,Z3100⟩⟩,⟨⟨Z822,Z4323,Z822,Z822⟩,⟨Z1773,Z5268,Z1773,Z1773⟩,⟨Z2574,(R Z6343 u16 16),Z2574,Z2574⟩,⟨Z3272,(R Z7233 u24 24),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7399 u16 16) u24 24),(R u65 Z30 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4578,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z5636,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2764,(R Z6929 u6 6),Z2764,Z2764⟩⟩,⟨⟨Z484,Z3817,Z7533,Z484⟩,⟨(R u91 Z1378 91),Z4982,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2245,Z5789,Z2245,Z2245⟩,⟨(R u121 Z2936 121),(R Z7032 u6 6),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z678,Z4156,(R Z7760 u98 98),Z678⟩,⟨Z1553,Z5128,Z1553,Z1553⟩,⟨Z2420,(R (R Z6112 u7 7) u16 16),Z2420,Z2420⟩,⟨(R u121 Z3150 121),(R Z7139 u7 7),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z896,Z4376,Z896,Z896⟩,⟨Z1821,Z5375,Z1821,Z1821⟩,⟨Z2626,(R Z6486 u24 24),Z2626,Z2626⟩,⟨Z3294,(R Z7275 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7431 u16 16) u24 24),Z88⟩,⟨Z1148,Z4624,Z1148,Z1148⟩,⟨Z2112,(R Z5689 u120 120),Z2112,Z2112⟩,⟨(R Z2800 u120 120),(R Z6950 u6 6),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z511,Z3859,Z7564,Z511⟩,⟨(R u27 Z1396 27),Z5033,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z5851,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),(R (R Z7053 u7 7) u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z722 u94 94),Z4196,Z7794,(R Z722 u94 94)⟩,⟨(R u91 Z1596 91),Z5155,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u40 Z2446 40),Z6226,(R u40 Z2446 40),(R u40 Z2446 40)⟩,⟨(R Z3206 u94 94),(R Z7171 u7 7),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z923,Z4444,Z923,Z923⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5433,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2653,(R Z6644 u108 108),Z2653,Z2653⟩,⟨Z3321,(R Z7303 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3708,(R (R Z7468 u16 16) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1228,Z4672,Z1228,Z1228⟩,⟨(R Z2168 u98 98),Z5737,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2830,(R (R Z6981 u6 6) u24 24),Z2830,Z2830⟩⟩,⟨⟨Z565,Z3891,(R Z7658 u24 24),Z565⟩,⟨(R u91 Z1429 91),Z5079,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,(R Z6034 u6 6),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7076 u7 7) u16 16),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z765,Z4276,Z7841,Z765⟩,⟨(R Z1656 u94 94),Z5176,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2516 121),(R Z6296 u16 16),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3251,(R Z7197 u16 16),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z954 27),(R Z4498 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),Z5468,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2673,(R (R (R Z6889 u6 6) u7 7) u24 24),Z2673,Z2673⟩,⟨Z3437,(R Z7338 u24 24),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,Z7383,(R (R u1 Z18 1) u5 5)⟩,⟨Z1030,Z4552,Z1030,Z1030⟩,⟨(R u37 Z1913 37),Z5589,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u37 Z2714 37),(R Z6914 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R Z7507 u24 24),(R u65 Z441 65)⟩,⟨Z1331,Z4724,Z1331,Z1331⟩,⟨Z2231,Z5774,Z2231,Z2231⟩,⟨(R u40 Z2871 40),(R (R Z7020 u6 6) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z643 u5 5),Z4130,(R Z7738 u98 98),(R Z643 u5 5)⟩,⟨(R u30 Z1511 30),Z5106,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2401,(R Z6082 u6 6),Z2401,Z2401⟩,⟨Z3105,(R (R Z7114 u7 7) u24 24),Z3105,Z3105⟩⟩,⟨⟨(R Z828 u72 72),Z4332,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1799,Z5296,Z1799,Z1799⟩,⟨Z2585,Z6378,Z2585,Z2585⟩,⟨Z3276,(R Z7237 u24 24),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7405 u16 16),(R u65 Z34 65)⟩,⟨(R u21 Z1102 21),Z4592,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2000 101),Z5656,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2774,(R (R (R Z6934 u6 6) u16 16) u24 24),Z2774,Z2774⟩⟩,⟨⟨Z492,Z3824,(R Z7550 u108 108),Z492⟩,⟨(R u91 Z1382 91),Z5002,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),(R Z5812 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),(R Z7036 u6 6),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z699,Z4166,(R Z7765 u98 98),Z699⟩,⟨(R u27 Z1560 27),(R Z5134 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,(R (R Z6130 u7 7) u98 98),Z2430,Z2430⟩,⟨(R u30 Z3173 30),(R (R Z7155 u7 7) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z906,Z4396,Z906,Z906⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5379,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨Z2639,(R Z6546 u98 98),Z2639,Z2639⟩,⟨Z3302,Z7281,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R (R (R Z7446 u16 16) u98 98) u108 108),(R u65 Z127 65)⟩,⟨Z1181,Z4640,Z1181,Z1181⟩,⟨Z2128,(R Z5698 u120 120),Z2128,Z2128⟩,⟨Z2804,(R Z6955 u6 6),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z528 27),Z3863,(R (R (R Z7645 u24 24) u98 98) u108 108),(R u27 Z528 27)⟩,⟨(R u27 Z1400 27),Z5059,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2330,(R Z5859 u120 120),Z2330,Z2330⟩,⟨(R u121 Z2974 121),(R (R Z7061 u7 7) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4228,(R Z7822 u108 108),(R (R Z749 u7 7) u16 16)⟩,⟨Z1606,(R Z5161 u120 120),Z1606,Z1606⟩,⟨(R Z2458 u16 16),(R Z6246 u24 24),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨(R Z3210 u94 94),(R Z7178 u98 98),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z927,(R Z4456 u120 120),Z927,Z927⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5441,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2657,Z6664,Z2657,Z2657⟩,⟨Z3337,(R Z7310 u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3726,(R Z7474 u16 16),(R Z295 u72 72)⟩,⟨(R Z1248 u72 72),Z4682,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2193,Z5750,Z2193,Z2193⟩,⟨Z2849,(R (R Z6996 u6 6) u98 98),Z2849,Z2849⟩⟩,⟨⟨Z592,Z4076,(R (R Z7670 u24 24) u108 108),Z592⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5084 u120 120),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2369,(R (R Z6042 u6 6) u16 16),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7080 u7 7) u16 16),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z773,Z4288,Z7850,Z773⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5180,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2541,(R (R Z6310 u16 16) u98 98),Z2541,Z2541⟩,⟨Z3259,(R Z7203 u24 24),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z971 91),Z4508,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z5479,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2681,(R (R Z6895 u6 6) u7 7),Z2681,Z2681⟩,⟨Z3446,(R Z7342 u24 24),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7388,(R u65 Z22 65)⟩,⟨(R Z1038 u68 68),Z4562,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1958,Z5601,Z1958,Z1958⟩,⟨(R u101 Z2732 101),(R Z6918 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z3787,(R Z7522 u98 98),Z459⟩,⟨(R Z1354 u94 94),Z4909,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2235,Z5778,Z2235,Z2235⟩,⟨(R u57 Z2915 57),(R Z7024 u6 6),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z650,Z4142,(R (R Z7750 u98 98) u108 108),Z650⟩,⟨(R u30 Z1515 30),Z5112,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2407,(R Z6090 u6 6),Z2407,Z2407⟩,⟨(R u121 Z3132 121),(R (R Z7128 u7 7) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4348,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1811,(R Z5323 u120 120),Z1811,Z1811⟩,⟨(R Z2592 u98 98),(R (R Z6454 u24 24) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3280,(R Z7252 u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R Z7409 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,Z4600,Z1134,Z1134⟩,⟨(R u40 (R u8 Z2031 8) 40),Z5664,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨Z2778,(R (R Z6940 u6 6) u16 16),Z2778,Z2778⟩⟩,⟨⟨Z499,Z3830,Z7555,Z499⟩,⟨(R u91 Z1387 91),(R Z5017 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R Z5839 u120 120),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2946,(R (R Z7041 u7 7) u24 24),Z2946,Z2946⟩⟩,⟨⟨Z706,(R Z4175 u120 120),(R Z7777 u108 108),Z706⟩,⟨(R u27 Z1571 27),Z5138,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2434,(R Z6174 u16 16),Z2434,Z2434⟩,⟨Z3186,(R Z7160 u7 7),Z3186,Z3186⟩⟩,⟨⟨Z911,Z4412,Z911,Z911⟩,⟨(R u40 Z1830 40),(R Z5404 u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2645,(R Z6556 u98 98),Z2645,Z2645⟩,⟨(R Z3311 u120 120),Z7290,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3668,(R (R Z7450 u16 16) u98 98),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1193,Z4652,Z1193,Z1193⟩,⟨Z2135,(R Z5704 u120 120),Z2135,Z2135⟩,⟨Z2808,(R (R (R Z6972 u6 6) u24 24) u98 98),Z2808,Z2808⟩⟩,⟨⟨(R u91 Z546 91),Z3874,(R (R Z7649 u24 24) u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1421 91),Z5066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2345,(R Z5870 u120 120),Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R Z7065 u7 7),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z754,Z4244,(R Z7830 u108 108),Z754⟩,⟨Z1642,Z5165,Z1642,Z1642⟩,⟨Z2477,Z6270,Z2477,Z2477⟩,⟨Z3233,Z7185,Z3233,Z3233⟩⟩,⟨⟨Z931,Z4472,Z931,Z931⟩,⟨(R u37 Z1878 37),Z5445,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2661,Z6700,Z2661,Z2661⟩,⟨Z3353,Z7316,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z345,Z3745,(R Z7478 u16 16),Z345⟩,⟨(R (R Z1252 u72 72) u120 120),Z4692,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2217 u108 108),Z5755,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2854 u120 120),(R (R Z7000 u6 6) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4088,(R Z7675 u24 24),(R Z614 u108 108)⟩,⟨(R Z1496 u94 94),Z5089,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2376,(R (R Z6053 u6 6) u24 24),Z2376,Z2376⟩,⟨Z3074,(R Z7086 u7 7),Z3074,Z3074⟩⟩,⟨⟨Z806,(R Z4300 u120 120),Z806,Z806⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5184,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2554,(R Z6316 u16 16),Z2554,Z2554⟩,⟨Z3264,Z7209,Z3264,Z3264⟩⟩,⟨⟨(R u91 Z980 91),Z4520,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),(R Z5495 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2688,(R (R Z6899 u6 6) u7 7),Z2688,Z2688⟩,⟨Z3465,(R Z7357 u98 98),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z7364,(R u1 Z5 1)⟩,⟨(R u4 Z1005 4),Z4536,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1904 101),(R Z5504 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2696 u120 120),(R (R Z6905 u6 6) u24 24),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z350 u72 72),Z3753,(R Z7486 u16 16),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4710 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2224,Z5765,Z2224,Z2224⟩,⟨Z2860,(R Z7006 u6 6),Z2860,Z2860⟩⟩,⟨⟨Z619,(R Z4108 u120 120),(R Z7683 u24 24),Z619⟩,⟨(R u30 Z1504 30),Z5095,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2381,(R (R Z6064 u6 6) u98 98),Z2381,Z2381⟩,⟨Z3093,(R Z7092 u7 7),Z3093,Z3093⟩⟩,⟨⟨Z815,Z4319,Z815,Z815⟩,⟨Z1736,Z5190,Z1736,Z1736⟩,⟨Z2563,(R Z6340 u16 16),Z2563,Z2563⟩,⟨Z3269,(R Z7229 u24 24),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,Z7394,(R u65 Z27 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4574 u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z5615,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2753,(R Z6926 u6 6),Z2753,Z2753⟩⟩,⟨⟨Z480,Z3813,(R Z7528 u98 98),Z480⟩,⟨(R u27 Z1371 27),Z4960,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2241,(R Z5785 u120 120),Z2241,Z2241⟩,⟨(R u121 Z2933 121),(R Z7029 u6 6),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4152,(R Z7756 u98 98),Z670⟩,⟨(R u30 Z1520 30),Z5117,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2415,(R Z6100 u6 6),Z2415,Z2415⟩,⟨(R u121 Z3143 121),(R (R Z7134 u7 7) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4364,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1818,(R Z5359 u120 120),Z1818,Z1818⟩,⟨Z2616,(R Z6470 u24 24),Z2616,Z2616⟩,⟨Z3285,Z7262,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7428 u16 16) u24 24),(R u65 Z67 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4614,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u121 Z2102 121),Z5671,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2797,(R (R Z6945 u6 6) u16 16),Z2797,Z2797⟩⟩,⟨⟨Z508,Z3841,Z7561,Z508⟩,⟨(R u91 Z1393 91),(R Z5025 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z5848 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),(R Z7050 u7 7),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z718 u94 94),Z4184,Z7784,(R Z718 u94 94)⟩,⟨(R u91 Z1590 91),Z5152,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u40 Z2440 40),Z6210,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3198,(R Z7168 u7 7),Z3198,Z3198⟩⟩,⟨⟨Z920,Z4432,Z920,Z920⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5414 u120 120),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨Z2650,Z6590,Z2650,Z2650⟩,⟨(R Z3316 u120 120),(R Z7298 u16 16),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3692,(R Z7457 u16 16),(R u4 Z161 4)⟩,⟨(R Z1198 u85 85),Z4664,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z5734 u120 120),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2824,(R (R Z6978 u6 6) u24 24),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R Z7655 u24 24),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z5072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2354,(R (R Z6030 u6 6) u7 7),Z2354,Z2354⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7072 u7 7) u16 16) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z760,Z4268,Z7837,Z760⟩,⟨(R Z1653 u94 94),Z5173,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6293 u16 16),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3245,(R Z7193 u16 16),Z3245,Z3245⟩⟩,⟨⟨Z936,Z4490,Z936,Z936⟩,⟨(R u37 Z1885 37),Z5462,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2666,(R (R Z6885 u6 6) u7 7),Z2666,Z2666⟩,⟨Z3418,(R Z7334 u24 24),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R Z7378 u108 108),(R u1 Z15 1)⟩,⟨Z1022,Z4544,Z1022,Z1022⟩,⟨(R u40 (R u37 Z1908 37) 40),Z5574,(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨(R u37 Z2703 37),(R Z6911 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z429,Z3760,(R Z7503 u24 24),Z429⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4719 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2228,Z5771,Z2228,Z2228⟩,⟨(R u40 Z2865 40),(R (R Z7017 u6 6) u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R Z639 u5 5),Z4124,(R Z7735 u98 98),(R Z639 u5 5)⟩,⟨(R u30 Z1508 30),Z5100,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2388,(R (R Z6076 u6 6) u108 108),Z2388,Z2388⟩,⟨(R Z3101 u108 108),(R (R (R Z7111 u7 7) u24 24) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z824 u72 72),Z4324,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1786,Z5272,Z1786,Z1786⟩,⟨Z2578,(R Z6354 u24 24),Z2578,Z2578⟩,⟨Z3273,(R Z7234 u24 24),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R (R Z7401 u16 16) u98 98),(R u65 Z31 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4580,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1997 101),(R Z5639 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2766,(R Z6930 u6 6),Z2766,Z2766⟩⟩,⟨⟨Z485,Z3818,(R Z7546 u108 108),Z485⟩,⟨(R u91 Z1379 91),(R Z4987 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z5793,Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R Z7033 u6 6),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4160,(R Z7761 u98 98),(R u30 Z681 30)⟩,⟨(R u27 Z1554 27),Z5129,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2421,(R Z6114 u7 7),Z2421,Z2421⟩,⟨Z3155,(R Z7140 u7 7),Z3155,Z3155⟩⟩,⟨⟨Z898,Z4380,Z898,Z898⟩,⟨(R u4 Z1822 4),Z5376,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2627,(R Z6536 u98 98),Z2627,Z2627⟩,⟨Z3296,(R Z7276 u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3645,(R (R Z7432 u16 16) u24 24),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u21 Z1163 21),Z4628,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2117,Z5691,Z2117,Z2117⟩,⟨(R Z2801 u120 120),(R (R Z6952 u6 6) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z512,Z3860,Z7565,Z512⟩,⟨(R u27 Z1397 27),Z5039,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),(R Z5853 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),(R Z7054 u7 7),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z723 u94 94),Z4200,(R Z7818 u108 108),(R Z723 u94 94)⟩,⟨(R u91 Z1597 91),Z5156,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2447,(R Z6234 u16 16),Z2447,Z2447⟩,⟨(R Z3207 u94 94),(R Z7173 u16 16),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z924,Z4446,Z924,Z924⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5434,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2654,(R Z6648 u108 108),Z2654,Z2654⟩,⟨Z3325,(R Z7304 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3713,(R (R Z7469 u16 16) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z4676,Z1229,Z1229⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z5747 u120 120),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2831,(R (R Z6992 u6 6) u98 98),Z2831,Z2831⟩⟩,⟨⟨(R u4 Z574 4),Z4052,(R Z7659 u24 24),(R u4 Z574 4)⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R Z6038 u6 6),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7077 u7 7) u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z768,Z4278,Z7846,Z768⟩,⟨Z1657,Z5177,Z1657,Z1657⟩,⟨(R u121 Z2525 121),(R (R Z6302 u16 16) u24 24),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3252,(R Z7198 u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u91 Z964 91),(R Z4500 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1891 101),Z5471,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2675,(R (R (R Z6891 u6 6) u7 7) u98 98),Z2675,Z2675⟩,⟨Z3441,(R Z7339 u24 24),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,Z7384,(R u65 Z19 65)⟩,⟨Z1033,Z4554,Z1033,Z1033⟩,⟨(R u101 Z1939 101),Z5591,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6915 u6 6),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R Z7508 u24 24),(R u65 Z443 65)⟩,⟨Z1347,Z4726,Z1347,Z1347⟩,⟨Z2232,(R Z5775 u120 120),Z2232,Z2232⟩,⟨(R u40 Z2873 40),(R (R Z7021 u6 6) u108 108),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z645,Z4132,(R Z7739 u98 98),Z645⟩,⟨(R u30 Z1512 30),Z5108,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2403,(R Z6084 u6 6),Z2403,Z2403⟩,⟨(R u57 Z3106 57),(R (R Z7115 u7 7) u24 24),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z829 u72 72),Z4343,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1800,(R Z5308 u120 120),Z1800,Z1800⟩,⟨(R Z2588 u98 98),Z6390,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3277,(R Z7248 u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7406 u16 16),Z35⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4594,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u40 (R u8 Z2020 8) 40),(R Z5659 u120 120),(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,⟨Z2775,(R (R (R Z6936 u6 6) u16 16) u98 98),Z2775,Z2775⟩⟩,⟨⟨Z495,Z3825,Z7552,Z495⟩,⟨(R u91 Z1383 91),Z5012,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z5820,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),(R Z7037 u7 7),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z701,Z4168,(R Z7766 u98 98),Z701⟩,⟨(R u27 Z1564 27),Z5135,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,(R Z6158 u7 7),Z2431,Z2431⟩,⟨(R u30 Z3174 30),(R (R Z7157 u7 7) u108 108),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z907,Z4400,Z907,Z907⟩,⟨(R u4 Z1827 4),Z5381,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2641,(R Z6548 u98 98),Z2641,Z2641⟩,⟨Z3303,Z7284,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R (R Z7447 u16 16) u98 98),(R u65 Z129 65)⟩,⟨Z1182,Z4644,Z1182,Z1182⟩,⟨Z2130,Z5699,Z2130,Z2130⟩,⟨(R Z2805 u120 120),(R Z6956 u6 6),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R (R Z7646 u24 24) u98 98),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5061,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2332,Z5860,Z2332,Z2332⟩,⟨(R u121 Z2975 121),(R Z7062 u7 7),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z751,Z4230,(R Z7824 u108 108),Z751⟩,⟨(R (R Z1631 u16 16) u24 24),Z5162,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨Z2464,(R Z6248 u24 24),Z2464,Z2464⟩,⟨Z3211,Z7179,Z3211,Z3211⟩⟩,⟨⟨Z928,Z4460,Z928,Z928⟩,⟨(R u37 Z1873 37),Z5442,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2658,Z6668,Z2658,Z2658⟩,⟨Z3339,(R Z7313 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3729,(R Z7475 u16 16),(R Z296 u72 72)⟩,⟨(R Z1249 u120 120),Z4684,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2207,Z5751,Z2207,Z2207⟩,⟨Z2850,(R (R Z6997 u6 6) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z603,Z4080,(R (R Z7671 u24 24) u108 108),Z603⟩,⟨Z1489,Z5085,Z1489,Z1489⟩,⟨Z2371,(R (R Z6043 u6 6) u16 16),Z2371,Z2371⟩,⟨Z3052,(R (R Z7081 u7 7) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z775,Z4290,Z7852,Z775⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5181,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2547,(R (R Z6311 u16 16) u98 98),Z2547,Z2547⟩,⟨Z3260,(R Z7205 u98 98),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z973 91),Z4512,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),(R Z5490 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2682,(R (R Z6896 u6 6) u7 7),Z2682,Z2682⟩,⟨Z3447,(R Z7353 u98 98),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7389,(R u65 Z23 65)⟩,⟨(R Z1039 u68 68),Z4564,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R Z5604 u120 120),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R u101 Z2734 101),(R (R Z6920 u6 6) u24 24),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z462,Z3792,(R (R Z7524 u98 98) u108 108),Z462⟩,⟨(R Z1355 u94 94),Z4953,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2236,(R Z5779 u120 120),Z2236,Z2236⟩,⟨(R u57 Z2929 57),(R Z7025 u6 6),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z665,Z4143,(R (R Z7751 u98 98) u108 108),Z665⟩,⟨(R u30 Z1516 30),Z5113,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2409,(R Z6092 u6 6),Z2409,Z2409⟩,⟨(R u121 Z3136 121),(R (R (R Z7130 u7 7) u98 98) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4352,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1812,Z5324,Z1812,Z1812⟩,⟨(R Z2593 u98 98),(R (R Z6456 u24 24) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3281,(R Z7253 u98 98),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7410 u16 16),(R u1 Z43 1)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨(R u40 Z2032 40),Z5665,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2779,(R (R Z6941 u6 6) u16 16),Z2779,Z2779⟩⟩,⟨⟨Z501,Z3833,Z7556,Z501⟩,⟨(R u91 Z1388 91),Z5018,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),Z5841,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),(R (R Z7043 u7 7) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z708,(R Z4176 u120 120),(R Z7779 u108 108),Z708⟩,⟨(R u91 Z1580 91),Z5146,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,(R Z6176 u16 16),Z2435,Z2435⟩,⟨Z3187,(R Z7161 u7 7),Z3187,Z3187⟩⟩,⟨⟨Z913,Z4416,Z913,Z913⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5405,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨Z2646,(R Z6558 u98 98),Z2646,Z2646⟩,⟨(R Z3312 u120 120),Z7291,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3670,(R (R Z7451 u16 16) u98 98),(R u4 Z149 4)⟩,⟨Z1194,Z4656,Z1194,Z1194⟩,⟨Z2140,Z5708,Z2140,Z2140⟩,⟨Z2811,(R (R Z6973 u6 6) u24 24),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z548 91),Z3875,(R (R Z7650 u24 24) u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z5067,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2348,(R Z5871 u120 120),Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R Z7066 u7 7),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z755,Z4248,Z7833,Z755⟩,⟨Z1649,(R Z5168 u120 120),Z1649,Z1649⟩,⟨(R (R Z2482 u104 104) u108 108),Z6272,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3234,Z7186,Z3234,Z3234⟩⟩,⟨⟨Z932,Z4474,Z932,Z932⟩,⟨(R u37 Z1879 37),Z5447,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2662,Z6702,Z2662,Z2662⟩,⟨Z3359,Z7317,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z346,Z3746,(R Z7480 u16 16),Z346⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4696 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2219 u108 108),(R Z5757 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2855 u120 120),(R (R Z7002 u6 6) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4092,(R Z7676 u24 24),(R (R Z615 u68 68) u108 108)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5090,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2377,(R (R Z6054 u6 6) u24 24),Z2377,Z2377⟩,⟨Z3075,(R (R Z7088 u7 7) u108 108),Z3075,Z3075⟩⟩,⟨⟨Z807,Z4302,Z807,Z807⟩,⟨Z1726,Z5186,Z1726,Z1726⟩,⟨Z2557,(R Z6328 u16 16),Z2557,Z2557⟩,⟨Z3265,Z7210,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z982 91),Z4524,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),Z5496,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2689,(R (R Z6900 u6 6) u7 7),Z2689,Z2689⟩,⟨Z3467,(R Z7358 u98 98),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,Z7367,(R u1 Z9 1)⟩,⟨(R Z1011 u24 24),(R Z4538 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1905,(R Z5505 u120 120),Z1905,Z1905⟩,⟨(R Z2698 u120 120),(R (R Z6907 u6 6) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z352,Z3754,(R Z7487 u16 16),Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4712 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2225,Z5767,Z2225,Z2225⟩,⟨Z2861,(R Z7007 u6 6),Z2861,Z2861⟩⟩,⟨⟨Z621,Z4112,(R Z7685 u24 24),Z621⟩,⟨(R u30 Z1505 30),Z5096,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2382,(R Z6066 u6 6),Z2382,Z2382⟩,⟨Z3096,(R Z7093 u7 7),Z3096,Z3096⟩⟩,⟨⟨Z816,Z4320,Z816,Z816⟩,⟨Z1737,Z5191,Z1737,Z1737⟩,⟨Z2568,(R Z6341 u16 16),Z2568,Z2568⟩,⟨Z3270,(R (R Z7231 u24 24) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7395,(R u65 Z28 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4575 u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5616,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2755,(R Z6927 u6 6),Z2755,Z2755⟩⟩,⟨⟨Z481,Z3814,(R Z7529 u98 98),Z481⟩,⟨(R u27 Z1374 27),Z4963,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2242,Z5787,Z2242,Z2242⟩,⟨(R u121 Z2934 121),(R Z7030 u6 6),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z4154,(R Z7757 u98 98),Z671⟩,⟨(R u30 Z1524 30),Z5125,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2416,(R Z6102 u7 7),Z2416,Z2416⟩,⟨(R u121 Z3144 121),(R (R Z7135 u7 7) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z883,Z4368,Z883,Z883⟩,⟨(R u40 Z1819 40),Z5360,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2618,(R Z6472 u24 24),Z2618,Z2618⟩,⟨Z3291,Z7263,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R Z7429 u16 16) u24 24),(R u65 Z69 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4616,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u121 Z2106 121),Z5673,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2798,(R (R Z6947 u6 6) u24 24),Z2798,Z2798⟩⟩,⟨⟨Z509,Z3854,Z7562,Z509⟩,⟨Z1394,Z5026,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R Z5849 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),(R Z7051 u7 7),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z720 u94 94),Z4188,Z7785,(R Z720 u94 94)⟩,⟨(R u91 Z1591 91),(R Z5153 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2441,Z6222,Z2441,Z2441⟩,⟨Z3201,(R Z7169 u7 7),Z3201,Z3201⟩⟩,⟨⟨Z921,Z4436,Z921,Z921⟩,⟨(R u4 Z1838 4),Z5431,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2651,(R Z6636 u108 108),Z2651,Z2651⟩,⟨Z3317,(R (R Z7300 u16 16) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3694,(R Z7458 u16 16),(R u4 Z165 4)⟩,⟨Z1199,Z4666,Z1199,Z1199⟩,⟨(R Z2166 u108 108),Z5735,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2827,(R (R Z6979 u6 6) u24 24),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z558 91),Z3884,(R Z7656 u24 24),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z5076,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2355,(R (R Z6031 u6 6) u7 7),Z2355,Z2355⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7073 u7 7) u16 16),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z761,Z4272,Z7838,Z761⟩,⟨(R Z1654 u94 94),(R Z5174 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2490 57),(R Z6294 u16 16),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3246,(R (R Z7195 u16 16) u108 108),Z3246,Z3246⟩⟩,⟨⟨(R u27 Z941 27),Z4492,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5464,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2667,(R (R (R Z6886 u6 6) u7 7) u16 16),Z2667,Z2667⟩,⟨Z3420,(R (R Z7336 u24 24) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R Z7380 u108 108),(R u1 Z16 1)⟩,⟨Z1026,Z4546,Z1026,Z1026⟩,⟨(R u37 Z1910 37),Z5587,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6912 u6 6),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R (R Z7505 u24 24) u108 108),(R u65 Z434 65)⟩,⟨Z1307,(R Z4720 u120 120),Z1307,Z1307⟩,⟨Z2229,Z5772,Z2229,Z2229⟩,⟨(R u40 Z2867 40),(R (R Z7018 u6 6) u108 108),(R u40 Z2867 40),(R u40 Z2867 40)⟩⟩,⟨⟨(R Z640 u5 5),Z4126,(R Z7736 u98 98),(R Z640 u5 5)⟩,⟨(R u30 Z1509 30),Z5101,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2389,(R Z6078 u6 6),Z2389,Z2389⟩,⟨(R Z3102 u108 108),(R (R Z7112 u7 7) u24 24),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z825 u72 72),Z4328,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1787,(R Z5273 u120 120),Z1787,Z1787⟩,⟨Z2580,(R Z6362 u98 98),Z2580,Z2580⟩,⟨Z3274,(R Z7235 u24 24),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,(R Z7402 u16 16),(R u65 Z32 65)⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨(R u101 Z1998 101),(R Z5647 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2768,(R Z6931 u6 6),Z2768,Z2768⟩⟩,⟨⟨Z488,Z3820,(R Z7547 u108 108),Z488⟩,⟨(R u91 Z1380 91),Z4988,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),Z5799,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),(R Z7034 u6 6),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4162,(R Z7763 u98 98),(R u30 Z690 30)⟩,⟨(R u27 Z1558 27),Z5131,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,(R (R Z6122 u7 7) u24 24),Z2427,Z2427⟩,⟨Z3158,(R (R Z7152 u7 7) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z901,Z4384,Z901,Z901⟩,⟨(R u40 Z1823 40),Z5377,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2630,(R (R Z6542 u98 98) u108 108),Z2630,Z2630⟩,⟨Z3297,Z7278,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R (R Z7433 u16 16) u24 24),(R u65 Z125 65)⟩,⟨(R (R Z1173 u7 7) u24 24),(R Z4636 u120 120),(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨Z2119,(R Z5694 u120 120),Z2119,Z2119⟩,⟨(R Z2802 u120 120),(R Z6953 u6 6),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3861,Z7566,(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z5040,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z5854,Z2325,Z2325⟩,⟨(R u57 Z2956 57),(R (R Z7056 u7 7) u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z724,Z4204,(R Z7820 u108 108),Z724⟩,⟨(R u91 Z1598 91),Z5158,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u40 Z2449 40),(R Z6236 u16 16),(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨(R Z3208 u94 94),Z7174,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z925,Z4448,Z925,Z925⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5436,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2655,Z6660,Z2655,Z2655⟩,⟨Z3326,(R Z7305 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z293,Z3716,(R (R Z7471 u16 16) u108 108),Z293⟩,⟨Z1232,(R Z4678 u120 120),Z1232,Z1232⟩,⟨Z2170,(R Z5748 u120 120),Z2170,Z2170⟩,⟨Z2845,(R (R (R Z6994 u6 6) u98 98) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u4 Z580 4),Z4056,(R (R Z7667 u24 24) u108 108),(R u4 Z580 4)⟩,⟨Z1446,Z5082,Z1446,Z1446⟩,⟨Z2367,(R Z6040 u6 6),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7078 u7 7) u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z770,Z4280,Z7847,Z770⟩,⟨(R Z1658 u94 94),Z5178,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2529 121),(R (R Z6304 u16 16) u24 24),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3257,(R Z7199 u16 16),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z967 91),Z4504,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),Z5472,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2676,(R (R Z6892 u6 6) u7 7),Z2676,Z2676⟩,⟨Z3443,(R Z7340 u24 24),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,Z7385,(R u65 Z20 65)⟩,⟨(R Z1036 u68 68),Z4556,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1940 101),(R Z5594 u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6916 u6 6),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3784,(R Z7509 u24 24),(R u65 Z450 65)⟩,⟨Z1348,Z4728,Z1348,Z1348⟩,⟨Z2233,Z5776,Z2233,Z2233⟩,⟨(R u40 Z2876 40),(R Z7022 u6 6),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z647,Z4136,(R Z7740 u98 98),Z647⟩,⟨(R u30 Z1513 30),Z5109,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2404,(R Z6086 u6 6),Z2404,Z2404⟩,⟨(R u57 Z3112 57),(R (R Z7116 u7 7) u24 24),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z830,Z4344,Z830,Z830⟩,⟨Z1801,Z5317,Z1801,Z1801⟩,⟨(R Z2590 u98 98),Z6394,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3278,(R (R Z7250 u98 98) u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3616,(R Z7407 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u30 Z1113 30),Z4596,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u40 (R u8 Z2029 8) 40),Z5661,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨Z2776,(R (R Z6937 u6 6) u16 16),Z2776,Z2776⟩⟩,⟨⟨Z497,Z3828,Z7553,Z497⟩,⟨(R u91 Z1384 91),Z5013,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z5821,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2944 121),(R (R Z7038 u7 7) u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z702,Z4172,(R Z7767 u98 98),Z702⟩,⟨(R u27 Z1565 27),Z5136,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R Z6161 u7 7),Z2432,Z2432⟩,⟨(R u30 Z3178 30),(R Z7158 u7 7),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z908,Z4404,Z908,Z908⟩,⟨(R u4 Z1828 4),Z5401,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2642,(R Z6552 u98 98),Z2642,Z2642⟩,⟨Z3306,Z7285,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R (R Z7448 u16 16) u98 98),(R u65 Z130 65)⟩,⟨Z1183,Z4648,Z1183,Z1183⟩,⟨Z2132,(R Z5702 u120 120),Z2132,Z2132⟩,⟨Z2806,(R Z6957 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3866,(R (R Z7647 u24 24) u98 98),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),Z5064,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,(R Z5863 u120 120),Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R Z7063 u7 7),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z752,Z4232,(R Z7826 u108 108),Z752⟩,⟨Z1640,Z5163,Z1640,Z1640⟩,⟨Z2465,(R Z6254 u98 98),Z2465,Z2465⟩,⟨Z3219,Z7182,Z3219,Z3219⟩⟩,⟨⟨Z929,Z4464,Z929,Z929⟩,⟨(R u37 Z1875 37),Z5443,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2659,Z6676,Z2659,Z2659⟩,⟨Z3341,Z7314,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3742,(R Z7476 u16 16),(R Z297 u72 72)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4686,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2211,Z5752,Z2211,Z2211⟩,⟨Z2852,(R (R Z6998 u6 6) u98 98),Z2852,Z2852⟩⟩,⟨⟨(R Z612 u68 68),Z4082,(R (R Z7672 u24 24) u108 108),(R Z612 u68 68)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5086,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2374,(R (R Z6044 u6 6) u16 16),Z2374,Z2374⟩,⟨Z3069,(R (R Z7083 u7 7) u24 24),Z3069,Z3069⟩⟩,⟨⟨Z776,Z4292,Z776,Z776⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5182,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2551,(R (R Z6312 u16 16) u98 98),Z2551,Z2551⟩,⟨Z3262,Z7206,Z3262,Z3262⟩⟩,⟨⟨(R u91 Z977 91),Z4514,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z5491,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2683,(R (R Z6897 u6 6) u7 7),Z2683,Z2683⟩,⟨Z3449,(R (R Z7355 u98 98) u108 108),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7390,(R u65 Z24 65)⟩,⟨(R Z1040 u68 68),Z4568,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5606,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R u101 Z2738 101),(R (R Z6922 u6 6) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z472,Z3799,(R Z7525 u98 98),Z472⟩,⟨(R Z1356 u94 94),Z4954,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R Z7026 u6 6),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z666,Z4144,(R (R Z7753 u98 98) u108 108),Z666⟩,⟨(R u30 Z1517 30),Z5114,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2411,(R Z6094 u6 6),Z2411,Z2411⟩,⟨(R u121 Z3137 121),(R (R Z7131 u7 7) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4356 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1813,Z5353,Z1813,Z1813⟩,⟨Z2594,(R Z6460 u24 24),Z2594,Z2594⟩,⟨Z3282,(R Z7254 u98 98),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R (R (R Z7424 u16 16) u24 24) u98 98),(R u1 Z44 1)⟩,⟨Z1140,(R Z4608 u120 120),Z1140,Z1140⟩,⟨(R u57 Z2067 57),Z5666,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2784,(R (R Z6942 u6 6) u16 16),Z2784,Z2784⟩⟩,⟨⟨Z504,Z3835,Z7558,Z504⟩,⟨(R u91 Z1389 91),Z5020,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R Z5843 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),(R (R Z7046 u7 7) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z710,Z4178,(R Z7781 u108 108),Z710⟩,⟨(R u91 Z1584 91),Z5148,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2436,Z6178,Z2436,Z2436⟩,⟨Z3192,(R Z7162 u7 7),Z3192,Z3192⟩⟩,⟨⟨Z914,Z4420,Z914,Z914⟩,⟨(R u4 Z1833 4),(R Z5408 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2647,(R Z6560 u98 98),Z2647,Z2647⟩,⟨Z3313,(R Z7293 u16 16),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3689,(R (R Z7452 u16 16) u98 98),(R u8 (R u4 Z158 4) 8)⟩,⟨(R Z1195 u85 85),(R Z4658 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2150,Z5710,Z2150,Z2150⟩,⟨Z2813,(R (R (R Z6975 u6 6) u24 24) u108 108),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z550 91),Z3880,(R (R Z7651 u24 24) u98 98),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),(R Z5069 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2350,Z5872,Z2350,Z2350⟩,⟨(R u121 Z2980 121),(R Z7067 u7 7),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z757,Z4252,Z7834,Z757⟩,⟨Z1650,Z5169,Z1650,Z1650⟩,⟨(R (R Z2483 u104 104) u108 108),Z6276,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3236,(R Z7188 u16 16),Z3236,Z3236⟩⟩,⟨⟨Z933,Z4476,Z933,Z933⟩,⟨(R u37 Z1880 37),(R Z5450 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2663,Z6704,Z2663,Z2663⟩,⟨Z3410,Z7318,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3749,(R Z7481 u16 16),(R Z347 u72 72)⟩,⟨Z1254,Z4700,Z1254,Z1254⟩,⟨(R Z2220 u108 108),Z5758,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z2856 u120 120),(R Z7003 u6 6),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4096,(R Z7679 u24 24),(R (R Z616 u68 68) u108 108)⟩,⟨(R u30 Z1501 30),Z5091,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2378,(R (R Z6055 u6 6) u24 24),Z2378,Z2378⟩,⟨Z3076,(R Z7089 u7 7),Z3076,Z3076⟩⟩,⟨⟨Z809,Z4304,Z809,Z809⟩,⟨Z1733,(R Z5187 u120 120),Z1733,Z1733⟩,⟨Z2558,(R Z6337 u16 16),Z2558,Z2558⟩,⟨Z3266,Z7211,Z3266,Z3266⟩⟩,⟨⟨Z985,Z4528,Z985,Z985⟩,⟨(R u101 Z1901 101),(R Z5499 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2693,(R Z6901 u6 6),Z2693,Z2693⟩,⟨Z3488,(R Z7359 u98 98),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3508,Z7368,(R u1 Z10 1)⟩,⟨Z1016,(R Z4540 u120 120),Z1016,Z1016⟩,⟨(R u40 (R u37 Z1906 37) 40),Z5507,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨(R Z2699 u120 120),(R Z6908 u6 6),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,(R Z7488 u16 16),(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4714 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2226,Z5768,Z2226,Z2226⟩,⟨(R u40 Z2862 40),(R Z7008 u6 6),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z622,Z4116,(R Z7687 u24 24),Z622⟩,⟨(R u30 Z1506 30),(R Z5098 u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2385,(R Z6068 u6 6),Z2385,Z2385⟩,⟨(R Z3099 u108 108),(R (R (R Z7108 u7 7) u24 24) u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z819,Z4322,Z819,Z819⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨Z2571,(R Z6342 u16 16),Z2571,Z2571⟩,⟨Z3271,(R Z7232 u24 24),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7396,(R u65 Z29 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4576 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1995 101),(R Z5634 u120 120),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2758,(R Z6928 u6 6),Z2758,Z2758⟩⟩,⟨⟨Z483,Z3816,(R Z7530 u98 98),Z483⟩,⟨(R u27 Z1377 27),Z4981,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2243,Z5788,Z2243,Z2243⟩,⟨(R u121 Z2935 121),(R Z7031 u6 6),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z677 30),Z4155,(R Z7758 u98 98),(R u30 Z677 30)⟩,⟨(R u30 Z1526 30),Z5127,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2418,(R (R Z6110 u7 7) u16 16),Z2418,Z2418⟩,⟨(R u121 Z3149 121),(R (R Z7136 u7 7) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z894,Z4372,Z894,Z894⟩,⟨Z1820,Z5373,Z1820,Z1820⟩,⟨Z2621,(R Z6480 u24 24),Z2621,Z2621⟩,⟨Z3293,(R Z7272 u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3642,(R (R Z7430 u16 16) u24 24),(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1147 u94 94),Z4620,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u121 Z2109 121),(R Z5676 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2799,(R (R Z6949 u6 6) u98 98),Z2799,Z2799⟩⟩,⟨⟨Z510,Z3858,Z7563,Z510⟩,⟨(R u27 Z1395 27),Z5029,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z5850,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R Z7052 u7 7),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z721 u94 94),Z4192,Z7789,(R Z721 u94 94)⟩,⟨(R u91 Z1592 91),Z5154,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u40 Z2443 40),Z6224,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3205,(R Z7170 u7 7),Z3205,Z3205⟩⟩,⟨⟨Z922,Z4440,Z922,Z922⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5432,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2652,(R Z6640 u108 108),Z2652,Z2652⟩,⟨Z3319,(R Z7301 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3696,(R Z7459 u16 16),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1200 u85 85),Z4668,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5736,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2829,(R (R Z6980 u6 6) u24 24),Z2829,Z2829⟩⟩,⟨⟨Z560,Z3886,(R Z7657 u24 24),Z560⟩,⟨(R u91 Z1428 91),Z5078,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2356,(R (R Z6032 u6 6) u7 7),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7075 u7 7) u16 16) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z764,Z4274,Z7840,Z764⟩,⟨(R Z1655 u94 94),Z5175,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u57 Z2493 57),(R Z6295 u16 16),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3247,(R Z7196 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R u27 Z945 27),Z4496,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1889 101),Z5466,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2670,(R (R Z6887 u6 6) u7 7),Z2670,Z2670⟩,⟨Z3433,(R Z7337 u24 24),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R Z7382 u108 108),(R u1 Z17 1)⟩,⟨Z1028,Z4548,Z1028,Z1028⟩,⟨(R u37 Z1911 37),Z5588,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u37 Z2712 37),(R Z6913 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R Z7506 u24 24),(R u65 Z437 65)⟩,⟨(R u30 Z1324 30),Z4722,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2230,Z5773,Z2230,Z2230⟩,⟨Z2870,(R (R Z7019 u6 6) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z642 u5 5),Z4128,(R Z7737 u98 98),(R Z642 u5 5)⟩,⟨(R u30 Z1510 30),Z5103,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2392,(R Z6080 u6 6),Z2392,Z2392⟩,⟨(R Z3103 u108 108),(R (R Z7113 u7 7) u24 24),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z827 u72 72),Z4330,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1788,Z5276,Z1788,Z1788⟩,⟨Z2582,(R Z6364 u98 98),Z2582,Z2582⟩,⟨Z3275,(R Z7236 u24 24),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3602,(R (R Z7404 u16 16) u108 108),(R u65 Z33 65)⟩,⟨(R u30 (R u21 Z1100 21) 30),Z4588,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1999 101),(R Z5649 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2771,(R (R Z6932 u6 6) u16 16),Z2771,Z2771⟩⟩,⟨⟨Z491,Z3823,(R Z7549 u108 108),Z491⟩,⟨(R u91 Z1381 91),Z4993,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z5800,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2941 121),(R Z7035 u6 6),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z698,Z4164,(R Z7764 u98 98),Z698⟩,⟨(R u27 Z1559 27),Z5132,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,(R (R Z6124 u7 7) u24 24),Z2429,Z2429⟩,⟨Z3172,(R (R Z7154 u7 7) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z904,Z4392,Z904,Z904⟩,⟨(R u40 Z1824 40),(R Z5378 u120 120),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2632,(R (R Z6544 u98 98) u108 108),Z2632,Z2632⟩,⟨Z3300,Z7280,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R (R Z7444 u16 16) u98 98),(R u65 Z126 65)⟩,⟨Z1180,Z4638,Z1180,Z1180⟩,⟨Z2122,Z5695,Z2122,Z2122⟩,⟨(R Z2803 u120 120),(R Z6954 u6 6),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3862,(R (R Z7643 u24 24) u98 98),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),(R Z5053 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,(R Z5857 u120 120),Z2329,Z2329⟩,⟨(R u121 Z2973 121),(R (R Z7058 u7 7) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z737,Z4212,(R Z7821 u108 108),Z737⟩,⟨Z1603,Z5159,Z1603,Z1603⟩,⟨(R u40 Z2452 40),Z6238,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨(R Z3209 u94 94),(R Z7176 u24 24),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z926,Z4452,Z926,Z926⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5439 u120 120),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2656,Z6662,Z2656,Z2656⟩,⟨Z3327,(R Z7308 u24 24),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3718,(R (R Z7473 u16 16) u108 108),(R Z294 u72 72)⟩,⟨Z1238,(R Z4680 u120 120),Z1238,Z1238⟩,⟨Z2175,(R Z5749 u120 120),Z2175,Z2175⟩,⟨Z2847,(R (R Z6995 u6 6) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R Z588 u16 16),Z4072,(R (R Z7668 u24 24) u108 108),(R Z588 u16 16)⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨Z2368,(R (R Z6041 u6 6) u16 16),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7079 u7 7) u16 16),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z771,Z4286,Z7849,Z771⟩,⟨Z1659,(R Z5179 u120 120),Z1659,Z1659⟩,⟨Z2537,(R (R Z6309 u16 16) u98 98),Z2537,Z2537⟩,⟨Z3258,(R Z7200 u16 16),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z970 91),Z4506,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1893 101),Z5478,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2677,(R (R (R Z6894 u6 6) u7 7) u108 108),Z2677,Z2677⟩,⟨Z3445,(R Z7341 u24 24),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,Z7386,(R u65 Z21 65)⟩,⟨Z1037,Z4560,Z1037,Z1037⟩,⟨(R u101 Z1941 101),Z5596,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2729 101),(R (R Z6917 u6 6) u16 16),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z455,Z3786,(R Z7510 u24 24),Z455⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨Z2234,Z5777,Z2234,Z2234⟩,⟨(R Z2881 u24 24),(R Z7023 u6 6),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z648,Z4140,(R (R Z7748 u98 98) u108 108),Z648⟩,⟨(R u30 Z1514 30),(R Z5111 u120 120),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2406,(R Z6088 u6 6),Z2406,Z2406⟩,⟨(R u57 Z3118 57),(R (R Z7117 u7 7) u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4346,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1808,Z5322,Z1808,Z1808⟩,⟨(R Z2591 u98 98),Z6400,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3279,(R Z7251 u98 98),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,(R Z7408 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1133,Z4598,Z1133,Z1133⟩,⟨(R u40 (R u8 Z2030 8) 40),Z5663,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2777,(R (R (R Z6939 u6 6) u16 16) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z498,Z3829,Z7554,Z498⟩,⟨(R u91 Z1385 91),Z5014,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),Z5838,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2945 121),(R Z7039 u7 7),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z704,(R Z4174 u120 120),(R Z7768 u98 98),Z704⟩,⟨(R u27 Z1566 27),Z5137,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z6170,Z2433,Z2433⟩,⟨Z3179,(R Z7159 u7 7),Z3179,Z3179⟩⟩,⟨⟨Z910,(R Z4408 u120 120),Z910,Z910⟩,⟨(R u40 Z1829 40),Z5403,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2644,(R Z6554 u98 98),Z2644,Z2644⟩,⟨Z3309,Z7287,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3666,(R (R Z7449 u16 16) u98 98),(R Z139 u68 68)⟩,⟨Z1184,Z4650,Z1184,Z1184⟩,⟨Z2134,(R Z5703 u120 120),Z2134,Z2134⟩,⟨Z2807,(R Z6958 u6 6),Z2807,Z2807⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R (R Z7648 u24 24) u98 98),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),Z5065,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2342,(R Z5869 u120 120),Z2342,Z2342⟩,⟨(R u121 Z2977 121),(R Z7064 u7 7),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,(R Z4240 u120 120),(R Z7828 u108 108),Z753⟩,⟨Z1641,Z5164,Z1641,Z1641⟩,⟨Z2471,(R Z6256 u98 98),Z2471,Z2471⟩,⟨Z3220,Z7183,Z3220,Z3220⟩⟩,⟨⟨Z930,Z4468,Z930,Z930⟩,⟨(R u37 Z1876 37),Z5444,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2660,Z6678,Z2660,Z2660⟩,⟨Z3352,Z7315,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z298,Z3743,(R Z7477 u16 16),Z298⟩,⟨(R (R Z1251 u72 72) u120 120),Z4688,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2214,Z5754,Z2214,Z2214⟩,⟨(R Z2853 u120 120),(R (R Z6999 u6 6) u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4084,(R Z7673 u24 24),(R (R Z613 u68 68) u108 108)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5088,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2375,(R Z6046 u6 6),Z2375,Z2375⟩,⟨Z3073,(R (R Z7085 u7 7) u98 98),Z3073,Z3073⟩⟩,⟨⟨Z804,Z4296,Z804,Z804⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5183 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2553,(R Z6314 u16 16),Z2553,Z2553⟩,⟨Z3263,(R Z7208 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z979 91),Z4516,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1897 101),Z5493,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2687,(R (R Z6898 u6 6) u7 7),Z2687,Z2687⟩,⟨Z3462,(R Z7356 u98 98),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,Z7391,(R u65 Z25 65)⟩,⟨(R Z1041 u68 68),Z4570,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5608,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨(R u101 Z2740 101),(R Z6923 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z3810,(R Z7526 u98 98),Z475⟩,⟨(R Z1358 u94 94),Z4956,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2239,(R Z5783 u120 120),Z2239,Z2239⟩,⟨(R u121 Z2931 121),(R Z7027 u6 6),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z668,Z4148,(R Z7754 u98 98),Z668⟩,⟨(R u30 Z1518 30),Z5115,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2412,(R Z6096 u6 6),Z2412,Z2412⟩,⟨(R u121 Z3138 121),(R (R Z7132 u7 7) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4360,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1814,Z5356,Z1814,Z1814⟩,⟨Z2600,(R (R Z6466 u24 24) u108 108),Z2600,Z2600⟩,⟨Z3283,(R Z7255 u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R Z7425 u16 16) u24 24),(R u1 Z45 1)⟩,⟨(R (R Z1142 u85 85) u94 94),Z4610,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u121 Z2093 121),(R Z5668 u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2788,(R (R Z6943 u6 6) u16 16),Z2788,Z2788⟩⟩,⟨⟨Z506,Z3839,Z7559,Z506⟩,⟨(R u91 Z1390 91),Z5021,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),Z5845,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),(R Z7047 u7 7),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z712,Z4180,Z7782,Z712⟩,⟨(R u91 Z1585 91),Z5149,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u40 Z2437 40),(R Z6186 u24 24),(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3195,(R Z7164 u7 7),Z3195,Z3195⟩⟩,⟨⟨Z916,Z4424,Z916,Z916⟩,⟨(R u4 Z1834 4),Z5409,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2648,(R Z6562 u98 98),Z2648,Z2648⟩,⟨(R Z3314 u120 120),(R (R Z7295 u16 16) u24 24),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3690,(R Z7455 u16 16),(R u8 (R u4 Z159 4) 8)⟩,⟨(R Z1196 u85 85),(R Z4660 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2162,(R Z5713 u120 120),Z2162,Z2162⟩,⟨Z2815,(R (R Z6976 u6 6) u24 24),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z554 91),Z3881,(R (R Z7653 u24 24) u108 108),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z5070,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2351,Z5887,Z2351,Z2351⟩,⟨(R u121 Z2981 121),(R (R Z7068 u7 7) u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z758,Z4256,Z7835,Z758⟩,⟨Z1651,Z5171,Z1651,Z1651⟩,⟨(R Z2485 u104 104),Z6280,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3239,(R (R Z7190 u16 16) u24 24),Z3239,Z3239⟩⟩,⟨⟨Z934,Z4480,Z934,Z934⟩,⟨(R u37 Z1882 37),Z5452,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2664,Z6708,Z2664,Z2664⟩,⟨Z3415,Z7319,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3750,(R Z7483 u16 16),(R Z348 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4704,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2221 u108 108),Z5760,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2857 u120 120),(R Z7004 u6 6),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4098,(R Z7680 u24 24),(R (R Z617 u68 68) u108 108)⟩,⟨(R u30 Z1502 30),Z5092,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2379,(R (R Z6056 u6 6) u24 24),Z2379,Z2379⟩,⟨Z3077,(R Z7090 u7 7),Z3077,Z3077⟩⟩,⟨⟨Z810,Z4308,Z810,Z810⟩,⟨Z1734,(R Z5188 u120 120),Z1734,Z1734⟩,⟨Z2560,(R Z6338 u16 16),Z2560,Z2560⟩,⟨Z3267,Z7213,Z3267,Z3267⟩⟩,⟨⟨Z989,Z4530,Z989,Z989⟩,⟨(R u101 Z1902 101),Z5500,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2694 u120 120),(R (R Z6902 u6 6) u16 16),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3489,(R Z7360 u98 98),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38762 ok38762)
